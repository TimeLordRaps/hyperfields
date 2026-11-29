#!/usr/bin/env python3
"""Differential parity check between Lean 4 Hyperfields.Fields.Hyperphysics and universe-sim.

This script executes the compiled Lean 4 manifest binary with
`--hyperphysics-vectors` to obtain live kernel-evaluated expectations, then
runs the identical inputs through `universe-sim`'s live Python implementation
(`universe_sim.multiphysics.hyperphysics`) and asserts zero disagreements.

No workstation-specific path is embedded here. Set
`HYPERFIELDS_UNIVERSE_SIM_ROOT` to override the sibling `../universe-sim`
checkout discovery.
"""

from __future__ import annotations

import json
import math
import os
import subprocess
import sys
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
UNIVERSE_SIM_ROOT_VAR = "HYPERFIELDS_UNIVERSE_SIM_ROOT"


def _resolve_universe_sim_src() -> Path:
    root = Path(
        os.environ.get(
            UNIVERSE_SIM_ROOT_VAR,
            REPO_ROOT.parent / "universe-sim",
        )
    )
    src = root / "src"
    if not (src / "universe_sim" / "multiphysics" / "hyperphysics").is_dir():
        raise SystemExit(
            f"universe-sim hyperphysics package not found under {src}; "
            f"set {UNIVERSE_SIM_ROOT_VAR} to the universe-sim repository root"
        )
    return src


def _load_lean_vectors() -> dict[str, Any]:
    result = subprocess.run(
        ["lake", "exe", "hyperfields-manifest", "--hyperphysics-vectors"],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        raise SystemExit(
            "failed to run `lake exe hyperfields-manifest --hyperphysics-vectors`:\n"
            f"{result.stderr or result.stdout}"
        )
    return json.loads(result.stdout)


def run_parity_checks() -> list[str]:
    """Run all differential Lean <-> Python parity checks and return failure messages."""
    src_path = _resolve_universe_sim_src()
    if str(src_path) not in sys.path:
        sys.path.insert(0, str(src_path))

    from universe_sim.chemistry.volume_dsl import CompiledVolumeGrid, GridCell, MaterialDef
    from universe_sim.multiphysics.hyperphysics.adaptive_tier_policy import (
        AdaptiveRepresentationController,
        MultiCellPromotionGovernor,
        PromotionCandidate,
    )
    from universe_sim.multiphysics.hyperphysics.grounding_route import (
        GroundingRouteMode,
        GroundingRouteReceipt,
    )
    from universe_sim.multiphysics.hyperphysics.quantum_grounding import (
        KineticsContract,
        QuantumGroundingReceipt,
    )
    from universe_sim.multiphysics.hyperphysics.tiers import (
        TIER_AUDIT_REGISTRY,
        HyperphysicsTier,
        TierImplementationStatus,
        TierValidityBounds,
        audit_report_evidence_flags,
        evaluate_tier_promotion,
        verify_tier_audit_registry,
    )
    from universe_sim.multiphysics.hyperphysics.translation import TranslationReceipt
    from universe_sim.multiphysics.volume import UnifiedPhysicalVolume

    vectors = _load_lean_vectors()
    scale = float(vectors["ratio_scale"])
    failures: list[str] = []

    def check(label: str, actual: Any, expected: Any) -> None:
        if actual == expected:
            print(f"  OK  {label}")
        else:
            failures.append(f"{label}: Lean={expected!r} vs Python={actual!r}")
            print(f"  FAIL  {label}: Lean={expected!r}, Python={actual!r}")

    print("1. Audit registry completeness, status, mechanism, and evidence flags:")
    verify_tier_audit_registry(TIER_AUDIT_REGISTRY)
    check("registry_count", len(TIER_AUDIT_REGISTRY), len(vectors["audit_registry"]))
    for entry in vectors["audit_registry"]:
        tier = HyperphysicsTier(entry["tier"])
        report = TIER_AUDIT_REGISTRY[tier]
        flags = audit_report_evidence_flags(report)
        check(f"audit.{tier.value}.ordinal", tier.ordinal, entry["ordinal"])
        check(f"audit.{tier.value}.status", report.status.value, entry["status"])
        check(f"audit.{tier.value}.mechanism_id", report.mechanism_id, entry["mechanism_id"])
        check(f"audit.{tier.value}.evidence", flags, entry["evidence"])

    print("\n2. E0-E8 tier promotion, precedence, dimensional attribution, and fail-closed rejections:")
    bounds = TierValidityBounds()
    for case in vectors["promotion_cases"]:
        label = case["label"]
        current = HyperphysicsTier(case["current_tier"])
        obs = case["observation"]
        kwargs = dict(
            current_tier=current,
            electric_field_V_m=float(obs["electric_field_V_m"]),
            dielectric_relative_permittivity=obs["dielectric_relative_permittivity_scaled"] / scale,
            polarization_nonlinearity_ratio=obs["polarization_nonlinearity_ratio_scaled"] / scale,
            ferroic_order_ratio=obs["ferroic_order_ratio_scaled"] / scale,
            debye_underresolution_ratio=obs["debye_underresolution_ratio_scaled"] / scale,
            steric_packing_ratio=obs["steric_packing_ratio_scaled"] / scale,
            strain_coupling_ratio=obs["strain_coupling_ratio_scaled"] / scale,
            radiative_coupling_ratio=obs["radiative_coupling_ratio_scaled"] / scale,
            quantum_correlation_entropy=obs["quantum_correlation_entropy_scaled"] / scale,
            bounds=bounds,
        )
        expected = case["expected"]
        if expected is None:
            rejected = False
            try:
                evaluate_tier_promotion(**kwargs)
            except (ValueError, TypeError):
                rejected = True
            check(f"promotion.{label}.rejected", rejected, True)
        else:
            decision = evaluate_tier_promotion(**kwargs)
            metric = decision.triggering_metric
            is_field_metric = metric == "electric_field_V_m"
            obs_scaled = (
                round(decision.observed_value)
                if is_field_metric
                else round(decision.observed_value * scale)
            )
            thresh_scaled = (
                round(decision.threshold_value)
                if is_field_metric
                else round(decision.threshold_value * scale)
            )
            actual_summary = {
                "recommended_tier": decision.recommended_tier.value,
                "is_promoted": decision.is_promoted,
                "is_demoted": decision.is_demoted,
                "triggering_metric": metric,
                "observed_value_scaled": obs_scaled,
                "threshold_value_scaled": thresh_scaled,
            }
            check(f"promotion.{label}", actual_summary, expected)

    print("\n3. Consecutive-step hysteresis trace & receipt fidelity-contract coherence:")
    hyst = vectors["hysteresis_intermittent_e8"]
    mat = MaterialDef("electrolyte", 0.6, 1000.0, 1000.0)
    cell = GridCell(
        cell_id="cell_0",
        index=(0, 0, 0),
        center_m=(0.005, 0.005, 0.005),
        edge_length_m=0.01,
        material=mat,
        temperature_K=300.0,
        gate_params={},
        neighbor_ids=[],
    )
    grid = CompiledVolumeGrid(
        cells=[cell],
        cell_by_id={"cell_0": cell},
        grid_shape=(1, 1, 1),
        edge_m=0.01,
        cell_edge_m=0.01,
        materials={"electrolyte": mat},
        boundary_conditions=[],
        connections=[],
        hamiltonian_hashes={},
    )
    vol = UnifiedPhysicalVolume(grid)
    controller = AdaptiveRepresentationController(hysteresis_steps=hyst["hysteresis_steps"])
    reg = controller.get_or_create_region_state("cell_0")
    reg.active_tier = HyperphysicsTier(hyst["initial_tier"])

    actual_trace = []
    for step_idx, target_slug in enumerate(hyst["steps"]):
        q_ent = 0.5 if target_slug == HyperphysicsTier.E8_QUANTUM_MANY_BODY.value else 0.0
        [receipt] = controller.evaluate_volume_representations(
            vol, quantum_correlation_entropy=q_ent
        )
        check(
            f"hysteresis.step_{step_idx}.fidelity_contract_matches",
            receipt.fidelity_contract.tier,
            receipt.active_tier,
        )
        actual_trace.append(
            {
                "active_tier": reg.active_tier.value,
                "stable_step_count": reg.stable_step_count,
            }
        )
    check("hysteresis.intermittent_e8_trace", actual_trace, hyst["expected_states"])

    print("\n4. Multi-cell promotion governor determinism, QM cap, and non-starvation:")
    for gcase in vectors["governor_cases"]:
        gov = MultiCellPromotionGovernor(max_concurrent_qm_escalations=gcase["max_qm"])
        gov.active_qm_escalations = {f"existing_{i}" for i in range(gcase["active_qm"])}
        cands = [
            PromotionCandidate(
                cell_id=c["cell_id"],
                current_tier=HyperphysicsTier.E0_ELECTROSTATICS,
                target_tier=HyperphysicsTier(c["target_tier"]),
                residual_pressure=1.0,
                estimated_compute_time_s=0.05,
                priority_score=float(c["priority_score"]),
            )
            for c in gcase["candidates"]
        ]
        accepted, deferred = gov.schedule_promotions(cands)
        check(
            f"governor.{gcase['label']}.accepted",
            [c.cell_id for c in accepted],
            gcase["accepted_ids"],
        )
        check(
            f"governor.{gcase['label']}.deferred",
            [c.cell_id for c in deferred],
            gcase["deferred_ids"],
        )

    print("\n5. Fail-closed grounding-route receipt admissibility:")
    tr = TranslationReceipt(
        receipt_id="parity_tr",
        direction="continuum_to_atomistic",
        mass_in_kg=1.0,
        mass_out_kg=1.0,
        charge_in_C=0.0,
        charge_out_C=0.0,
        momentum_in_kg_m_s=(0.0, 0.0, 0.0),
        momentum_out_kg_m_s=(0.0, 0.0, 0.0),
        kinetic_energy_in_J=1.0,
        kinetic_energy_out_J=1.0,
    )
    dummy_proxy_proj = QuantumGroundingReceipt(
        ground_state_energy_eV=-1.0,
        ground_state_energy_J=-1.602176634e-19,
        barrier_energy_eV=0.5,
        barrier_energy_J_mol=48242.65,
        projected_rate_constant_s_inv=1.0,
        temperature_K=300.0,
        kinetics_contract=KineticsContract(),
        interatomic_forces_N={},
    )
    for rcase in vectors["route_evidence_cases"]:
        backends = tuple((f"b_{i}", cls) for i, cls in enumerate(rcase["backends"]))
        admissible = True
        try:
            GroundingRouteReceipt(
                route_id="parity_route",
                route_mode=GroundingRouteMode(rcase["mode"]),
                evidence_status="parity_check",
                backend_implementation_classes=backends,
                is_physics_grounded=rcase["is_physics_grounded"],
                result_is_independently_validated=rcase["result_is_independently_validated"],
                is_escalated_to_backend=rcase["is_escalated_to_backend"],
                is_escalated_to_qm=rcase["is_escalated_to_qm"],
                escalation_reason="parity",
                max_force_disagreement_N=0.0,
                projected_rate_constant_s_inv=1.0,
                relative_rate_change=0.0,
                primary_backend_potential_energy_J=-1.0,
                backend_potential_disagreement_J=0.0,
                backend_pair_independence_status="unknown_not_established",
                translation_receipt=tr,
                analytical_proxy_projection_receipt=(
                    dummy_proxy_proj if rcase["has_proxy_projection_receipt"] else None
                ),
                grounded_rate_constant_s_inv=(
                    1.0 if rcase["has_prohibited_grounding_claim"] else None
                ),
            )
        except (ValueError, TypeError):
            admissible = False
        check(
            f"route_evidence.{rcase['label']}",
            admissible,
            rcase["expected_admissible"],
        )

    print("\n6. Finite-volume interior-face telescoping (Hypermechanics <-> FiniteVolumeMesh):")
    import numpy as np
    from universe_sim.multiphysics.hyperphysics.fv_mesh import FiniteVolumeMesh

    fv = vectors["fv_telescoping"]
    mesh = FiniteVolumeMesh.cartesian_1d(length_m=1.0, n_cells=fv["n_cells"])
    fluxes = np.array([v / 100.0 for v in fv["fluxes_scaled_100"]], dtype=np.float64)
    div = mesh.divergence(fluxes)
    check("fv_telescoping.hypermechanics_weighted_change_all_zero", fv["hypermechanics_weighted_change_all_zero"], True)
    check("fv_telescoping.net_sum_zero", abs(float(np.sum(div)) - float(fv["expected_net_sum"])) < 1e-14, True)

    print("\n7. Scale-translation strict contract tolerance honesty (no 1e-12 floor widening):")
    from universe_sim.multiphysics.hyperphysics.atomistic import AtomisticParticle, MolecularState
    from universe_sim.multiphysics.hyperphysics.translation import (
        ContinuumAtomisticTranslator,
        ScaleTransitionContract,
    )

    nano_cell = GridCell(
        cell_id="c0",
        index=(0, 0, 0),
        center_m=(0.5e-9, 0.5e-9, 0.5e-9),
        edge_length_m=1e-9,
        material=MaterialDef("argon_gas", 0.1, 1000.0, 1000.0),
        temperature_K=300.0,
        gate_params={},
        neighbor_ids=[],
    )
    nano_grid = CompiledVolumeGrid(
        cells=[nano_cell],
        cell_by_id={"c0": nano_cell},
        grid_shape=(1, 1, 1),
        edge_m=1e-9,
        cell_edge_m=1e-9,
        materials={"argon_gas": nano_cell.material},
        boundary_conditions=[],
        connections=[],
        hamiltonian_hashes={},
    )
    for scase in vectors["scale_balance_cases"]:
        label = scase["label"]
        if label == "strict_charge_contract_rejects_loss":
            nvol = UnifiedPhysicalVolume(nano_grid)
            tr_strict = ContinuumAtomisticTranslator(
                contract=ScaleTransitionContract(max_absolute_charge_residual_C=1e-20)
            )
            tr_strict.project_atomistic_to_continuum(
                MolecularState(
                    particles=[
                        AtomisticParticle("p0", "Na", (0.5e-9, 0.5e-9, 0.5e-9), (0.0, 0.0, 0.0), 3.8e-26, 1.602176634e-19),
                        AtomisticParticle("p1", "Na", (0.5e-9, 0.5e-9, 0.5e-9), (0.0, 0.0, 0.0), 3.8e-26, 1.602176634e-19),
                    ],
                    box_size_m=(1e-9, 1e-9, 1e-9),
                    is_periodic=True,
                ),
                nvol,
            )
            _, rec = tr_strict.inject_continuum_to_atomistic(nvol, seed=7)
            check(f"scale_balance.{label}", rec.all_invariants_conserved, scase["expected_conserved"])
        elif label == "default_charge_contract_passes_zero_loss":
            nvol = UnifiedPhysicalVolume(nano_grid)
            tr_def = ContinuumAtomisticTranslator()
            tr_def._ensure_continuum_fields(nvol, ["Ar"])
            nvol.fields.get_field("density").set_value("c0", 1000.0)
            _, rec = tr_def.inject_continuum_to_atomistic(nvol, seed=7)
            check(f"scale_balance.{label}", rec.all_invariants_conserved, scase["expected_conserved"])
        elif label == "strict_mass_contract_rejects_nanoscale_loss":
            nvol = UnifiedPhysicalVolume(nano_grid)
            tr_def = ContinuumAtomisticTranslator()
            tr_def._ensure_continuum_fields(nvol, ["Ar"])
            nvol.fields.get_field("density").set_value("c0", 1e-4)
            _, rec = tr_def.inject_continuum_to_atomistic(nvol, seed=7)
            check(f"scale_balance.{label}", rec.all_invariants_conserved, scase["expected_conserved"])

    print("\n8. Citation-and-transport surface parity (TimeLordRaps/hyperphysics if sibling present):")
    hp_src = REPO_ROOT.parent / "hyperphysics" / "src"
    if (hp_src / "hyperphysics" / "transport.py").is_file():
        if str(hp_src) not in sys.path:
            sys.path.insert(0, str(hp_src))
        from hyperphysics.electrical import Quantity
        from hyperphysics.transport import Transport, UndeclaredTransport, Warrant, validate

        for tcase in vectors["law_transport_cases"]:
            label = tcase["label"]
            if label == "valid_capacitor_transport":
                t = Transport(
                    law="capacitor",
                    target_field="metamathethicology.will_electrophysics",
                    target_form="past / constant",
                    transports="accumulated past opposes in inverse proportion to the constant holding it",
                    does_not_transport="farads, stored field energy, and circuit parameter independence",
                    warrant=Warrant.BORROWED_FORM,
                    constrains_parameters=(Quantity.CAPACITANCE,),
                    constraint_reason="capacitance is fixed by the invariant constant of charge",
                )
                validate(t)
                check(f"law_transport.{label}", True, tcase["expected_well_shaped"])
            elif label == "refused_unexplained_parameter_constraint":
                rejected = False
                try:
                    Transport(
                        law="capacitor",
                        target_field="metamathethicology.will_electrophysics",
                        target_form="past / constant",
                        transports="accumulated past opposes in inverse proportion to the constant holding it",
                        does_not_transport="farads, stored field energy, and circuit parameter independence",
                        warrant=Warrant.BORROWED_FORM,
                        constrains_parameters=(Quantity.CAPACITANCE,),
                        constraint_reason="   ",
                    )
                except UndeclaredTransport:
                    rejected = True
                check(f"law_transport.{label}", not rejected, tcase["expected_well_shaped"])
            elif label == "refused_unit_transfer_claim":
                rejected = False
                try:
                    t = Transport(
                        law="capacitor",
                        target_field="metamathethicology.will_electrophysics",
                        target_form="past / constant",
                        transports="accumulated past opposes in inverse proportion to the constant holding it",
                        does_not_transport="nothing specific is declined here",
                        warrant=Warrant.BORROWED_FORM,
                        constrains_parameters=(Quantity.CAPACITANCE,),
                        constraint_reason="capacitance is fixed by the invariant constant of charge",
                    )
                    validate(t)
                except UndeclaredTransport:
                    rejected = True
                check(f"law_transport.{label}", not rejected, tcase["expected_well_shaped"])
    else:
        print("  SKIP  sibling TimeLordRaps/hyperphysics checkout absent (OPTIONAL_DEPENDENCY_ABSENT)")

    return failures


def main() -> int:
    failures = run_parity_checks()
    print()
    if failures:
        print(f"{len(failures)} disagreements between Lean Hyperphysics and universe-sim:")
        for item in failures:
            print(f"  - {item}")
        return 1
    print("Lean Hyperfields.Fields.Hyperphysics and universe-sim agree on every live vector.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
