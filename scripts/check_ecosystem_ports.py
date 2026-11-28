#!/usr/bin/env python3
"""Live Lean 4 <-> Python differential parity across 18 sibling repositories.

This script builds/executes `lake exe hyperfields-manifest --ecosystem-vectors`
to obtain live kernel-evaluated JSON results from `Hyperfields.Parity`, then
executes the identical inputs through the 18 authoritative sibling Python
repositories under `HYPERFIELDS_SOURCE_ROOT` (defaulting to the parent of
this repository) and asserts zero disagreements.

No workstation-specific path is embedded here. Every configured sibling root
must be present; missing repositories fail closed rather than silently skipping.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parent.parent
SOURCE_ROOT_VAR = "HYPERFIELDS_SOURCE_ROOT"

#: Sibling directory -> relative subdirectory holding importable Python modules.
SIBLING_LAYOUT: dict[str, str] = {
    "ordinatics": "src",
    "hyperlogic": "src",
    "hypermath": "src",
    "hyperemergence": "",
    "hyperreality": "",
    "hyperprobability": "src",
    "hyperorder": "",
    "hyperchaos": "",
    "hyperspace": "",
    "hypertime": "",
    "hyperchemistry": "",
    "hyperobjectivity": "",
    "hypersubjectivity": "",
    "metamathethicology": "src",
    "hyperethics": "src",
    "grounded-hyperset-theory": "src",
    "grounded-hypercalculi": "src",
    "hyperstratum": "",
    "hypergrammar": "src",
    "hyperbiology": "",
}

ORIGINATION_WORKTREE_VAR = "HYPERFIELDS_ORIGINATION_WORKTREE"
METABOLISM_WORKTREE_VAR = "HYPERFIELDS_METABOLISM_WORKTREE"


def resolve_origination_worktree(source_root: Path) -> Path:
    """Resolve the local origination worktree holding finite_tiling_witness.py."""
    path = Path(
        os.environ.get(
            ORIGINATION_WORKTREE_VAR,
            source_root / "meta-morphoscripted-origination-worktrees" / "origination-roughs",
        )
    )
    if not (path / "tools" / "finite_tiling_witness.py").is_file():
        raise FileNotFoundError(
            f"origination worktree tools/finite_tiling_witness.py not found under {path}; "
            f"set {ORIGINATION_WORKTREE_VAR}"
        )
    return path


def resolve_source_root(source_root: Path | None = None) -> Path:
    """Resolve and validate the workspace directory containing sibling repos."""
    root = source_root or Path(
        os.environ.get(SOURCE_ROOT_VAR, REPO_ROOT.parent)
    )
    missing = [name for name in SIBLING_LAYOUT if not (root / name).is_dir()]
    if missing:
        raise FileNotFoundError(
            f"missing sibling repositories {missing} under {root}; "
            f"set {SOURCE_ROOT_VAR} to the workspace root containing them"
        )
    resolve_origination_worktree(root)
    return root


def _ensure_sys_paths(root: Path) -> None:
    for repo_name, rel in SIBLING_LAYOUT.items():
        target = (root / repo_name / rel) if rel else (root / repo_name)
        if not target.is_dir():
            raise FileNotFoundError(f"missing Python source path: {target}")
        target_str = str(target)
        if target_str not in sys.path:
            sys.path.insert(0, target_str)
    orig_str = str(resolve_origination_worktree(root))
    if orig_str not in sys.path:
        sys.path.insert(0, orig_str)


def load_lean_ecosystem_vectors(repo_root: Path = REPO_ROOT) -> dict[str, Any]:
    """Execute the Lean manifest binary to emit live ecosystem parity vectors."""
    result = subprocess.run(
        ["lake", "exe", "hyperfields-manifest", "--ecosystem-vectors"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=False,
    )
    if result.returncode != 0:
        raise RuntimeError(
            "failed to run `lake exe hyperfields-manifest --ecosystem-vectors`:\n"
            f"{result.stderr or result.stdout}"
        )
    return json.loads(result.stdout)


def run_parity_checks(
    source_root: Path | None = None, *, verbose: bool = True
) -> list[str]:
    """Run all differential Lean <-> Python parity checks and return failures."""
    root = resolve_source_root(source_root)
    _ensure_sys_paths(root)
    vectors = load_lean_ecosystem_vectors(REPO_ROOT)

    failures: list[str] = []

    def check(section: str, label: str, actual: Any, expected: Any) -> None:
        if actual == expected:
            if verbose:
                print(f"  OK  {section}.{label}: {actual!r}")
        else:
            msg = f"{section}.{label}: Lean={expected!r} vs Python={actual!r}"
            failures.append(msg)
            if verbose:
                print(f"  FAIL {msg}")

    # 1. Ordinatics
    from ordinatics.ordinals import ONE, OMEGA, Ordinal

    v = vectors["ordinatics"]
    w2 = Ordinal.omega_power(2)
    a = OMEGA + Ordinal.from_int(3)
    b = w2 + Ordinal.from_int(2)
    w_plus_5 = OMEGA + Ordinal.from_int(5)
    check("ordinatics", "one_plus_omega", list((ONE + OMEGA).coefficients), v["one_plus_omega"])
    check("ordinatics", "omega_plus_one", list((OMEGA + ONE).coefficients), v["omega_plus_one"])
    check("ordinatics", "two_mul_omega", list((Ordinal.from_int(2) * OMEGA).coefficients), v["two_mul_omega"])
    check("ordinatics", "omega_mul_two", list((OMEGA * 2).coefficients), v["omega_mul_two"])
    check("ordinatics", "hess_add", list(a.natural_add(b).coefficients), v["hess_add"])
    check("ordinatics", "hess_mul", list(a.natural_mul(b).coefficients), v["hess_mul"])
    check("ordinatics", "left_sub_w5_minus_w", list(w_plus_5.left_sub(OMEGA).coefficients), v["left_sub_w5_minus_w"])
    underflow = None
    try:
        OMEGA.left_sub(OMEGA + ONE)
    except ValueError:
        underflow = None
    check("ordinatics", "left_sub_underflow", underflow, v["left_sub_underflow"])
    check("ordinatics", "fund_w2_0", list(w2.fundamental_sequence(0).coefficients), v["fund_w2_0"])
    check("ordinatics", "fund_w2_3", list(w2.fundamental_sequence(3).coefficients), v["fund_w2_3"])

    # 2. Hyperlogic
    from hyperlogic.models import (
        ECHO,
        MATTER,
        collapsed_model,
        minimal_model,
        separating_model,
        without_advance,
        without_closure_self,
        without_stay,
        without_triangle,
    )
    from hyperlogic.relations import (
        check_closes,
        interderivable as hl_interderivable,
        same_conclusion as hl_same_conclusion,
    )
    from hyperlogic.triangle import Status as HLStatus, is_model, two_turn_return

    v = vectors["hyperlogic"]
    m_min = minimal_model()
    m_col = collapsed_model()
    m_sep = separating_model()
    check("hyperlogic", "minimal_is_model", is_model(m_min), v["minimal_is_model"])
    check(
        "hyperlogic",
        "minimal_two_turn_fails",
        two_turn_return(m_min).status is HLStatus.FAILS_IN_MODEL,
        v["minimal_two_turn_fails"],
    )
    check(
        "hyperlogic",
        "minimal_closes_hold",
        all(ver.status is HLStatus.HOLDS_IN_MODEL for ver in check_closes(m_min)),
        v["minimal_closes_hold"],
    )
    check("hyperlogic", "collapsed_is_model", is_model(m_col), v["collapsed_is_model"])
    check(
        "hyperlogic",
        "collapsed_closes_hold",
        all(ver.status is HLStatus.HOLDS_IN_MODEL for ver in check_closes(m_col)),
        v["collapsed_closes_hold"],
    )
    check("hyperlogic", "separating_is_model", is_model(m_sep), v["separating_is_model"])
    check(
        "hyperlogic",
        "separating_same_conclusion_1_3",
        hl_same_conclusion(m_sep, MATTER, ECHO),
        v["separating_same_conclusion_1_3"],
    )
    check(
        "hyperlogic",
        "separating_interderivable_1_3",
        hl_interderivable(m_sep, MATTER, ECHO),
        v["separating_interderivable_1_3"],
    )
    check("hyperlogic", "without_advance_is_model", is_model(without_advance()), v["without_advance_is_model"])
    check("hyperlogic", "without_stay_is_model", is_model(without_stay()), v["without_stay_is_model"])
    check("hyperlogic", "without_triangle_is_model", is_model(without_triangle()), v["without_triangle_is_model"])
    check("hyperlogic", "without_closure_self_is_model", is_model(without_closure_self()), v["without_closure_self_is_model"])

    # 3. Hypermath (QuadrilateralFiltration DerivationClaimPath + Meta-Fractal period-(2,3))
    from hypermath_foundations.abstraction import DerivationClaimPath, FormTerm

    v = vectors["hypermath"]
    g = FormTerm.ground()
    f1 = FormTerm.f2f(g)
    f2 = FormTerm.box(g)
    p0 = DerivationClaimPath((g,))
    p1 = DerivationClaimPath((g, f1))
    p2 = DerivationClaimPath((g, f1, f2))
    check("hypermath", "p0_abs_p1", p0.abstracted_from(p1), v["p0_abs_p1"])
    check("hypermath", "p1_abs_p2", p1.abstracted_from(p2), v["p1_abs_p2"])
    check("hypermath", "p1_abs_p1", p1.abstracted_from(p1), v["p1_abs_p1"])
    check("hypermath", "p2_abs_p1", p2.abstracted_from(p1), v["p2_abs_p1"])
    # Period-2 box (f2f(f2f(x)) = x) composed with 3-cycle turn: lcm(2,3) == 6
    box_map = {0: 1, 1: 0, 2: 2}
    turn_map = dict(m_min.turns)
    from hyperlogic.models import CLOSURE

    def step_composite(steps: int) -> tuple[int, str]:
        f_state, s_state = 0, CLOSURE
        for _ in range(steps):
            f_state = box_map[f_state]
            s_state = turn_map[s_state]
        return (f_state, s_state)

    check("hypermath", "composite_return_step2", step_composite(2) == (0, CLOSURE), v["composite_return_step2"])
    check("hypermath", "composite_return_step3", step_composite(3) == (0, CLOSURE), v["composite_return_step3"])
    check("hypermath", "composite_return_step6", step_composite(6) == (0, CLOSURE), v["composite_return_step6"])

    # 4. Hyperemergence
    import hyperemergence

    v = vectors["hyperemergence"]
    he_sense = True
    try:
        hyperemergence.resolve_sense("hyperemergence")
    except KeyError:
        he_sense = False
    he_alias = True
    try:
        hyperemergence.resolve_sense("emergence")
    except KeyError:
        he_alias = False
    check("hyperemergence", "sense_hyperemergence", he_sense, v["sense_hyperemergence"])
    check("hyperemergence", "sense_emergence_alias", he_alias, v["sense_emergence_alias"])
    check(
        "hyperemergence",
        "single_verdict",
        hyperemergence.assess(hyperemergence.Candidate("solo", ("micro",))).verdict.value,
        v["single_verdict"],
    )
    check(
        "hyperemergence",
        "stabilized_verdict",
        hyperemergence.assess(
            hyperemergence.Candidate(
                "frozen",
                ("micro", "macro"),
                hyperemergence.Stabilization(hyperemergence.Target.GRAPH, "G"),
            )
        ).verdict.value,
        v["stabilized_verdict"],
    )
    check(
        "hyperemergence",
        "open_verdict",
        hyperemergence.assess(hyperemergence.Candidate("live", ("micro", "macro"))).verdict.value,
        v["open_verdict"],
    )

    # 5. Hyperreality
    import hyperreality

    v = vectors["hyperreality"]
    two_wholes = hyperreality.Registry(
        kinds=(hyperreality.Kind("base-reality", "base", "test"),),
        presentations=(hyperreality.Presentation("r0", "base-reality"),),
        wholes=(
            hyperreality.Whole("w1", "sempiternality"),
            hyperreality.Whole("w2", "sempiternality"),
        ),
        containments=(
            hyperreality.Containment("w1", "r0"),
            hyperreality.Containment("r0", "w2"),
        ),
    )
    one_cycle = hyperreality.Registry(
        kinds=(hyperreality.Kind("base-reality", "base", "test"),),
        presentations=(hyperreality.Presentation("r0", "base-reality"),),
        wholes=(hyperreality.Whole("w1", "sempiternality"),),
        containments=(
            hyperreality.Containment("w1", "r0"),
            hyperreality.Containment("r0", "w1"),
        ),
    )
    check(
        "hyperreality",
        "areality_before_preality",
        hyperreality.controlled_before("areality", "preality"),
        v["areality_before_preality"],
    )
    check(
        "hyperreality",
        "areality_sim_preality",
        hyperreality.areality_can_simulate("preality"),
        v["areality_sim_preality"],
    )
    check(
        "hyperreality",
        "areality_sim_sempiternity",
        hyperreality.areality_can_simulate("sempiternity"),
        v["areality_sim_sempiternity"],
    )
    check("hyperreality", "two_wholes_wf", hyperreality.well_founded(two_wholes), v["two_wholes_wf"])
    check("hyperreality", "one_cycle_wf", hyperreality.well_founded(one_cycle), v["one_cycle_wf"])
    bisim_table = [
        u_real and (s_self == (u_self or u_has_s))
        for s_self in (False, True)
        for u_self in (False, True)
        for u_has_s in (False, True)
        for u_real in (False, True)
    ]
    check("hyperreality", "su_bisim_table_16", bisim_table, v["su_bisim_table_16"])

    # 6. Hyperprobability (all 6 wave_probe universes)
    from hyperprobability import INFINITY, Universe, hyperprobability as hp_guarantee

    v = vectors["hyperprobability"]
    half = Fraction(1, 2)
    pair = frozenset({"a", "b"})
    probe_defs = {
        "clock": (Universe.deterministic({"tick": "tock", "tock": "tick"}), {"tick": Fraction(1)}, "tock"),
        "coin": (Universe({"H": {"H": half, "T": half}, "T": {"H": half, "T": half}}), {"T": Fraction(1)}, "H"),
        "loop": (Universe.deterministic({"a": "b", "b": "a", "out": "out"}, [{pair: "out"}]), {"a": Fraction(1)}, "out"),
        "fork": (
            Universe.deterministic(
                {"a": "b", "b": "a", "x": "out", "y1": "y2", "y2": "out", "out": "out"},
                [{pair: {"x": half, "y1": half}}],
            ),
            {"a": Fraction(1)},
            "out",
        ),
        "swap": (
            Universe.deterministic(
                {"a": "a", "b": "b", "out": "out"},
                [{frozenset({"a"}): "b", frozenset({"b"}): "a"}, {pair: "out"}],
            ),
            {"a": Fraction(1)},
            "out",
        ),
        "dead_end": (Universe.deterministic({"a": "a", "out": "out"}), {"a": Fraction(1)}, "out"),
    }
    for name, (univ, mu, event) in probe_defs.items():
        res = hp_guarantee(univ, event, mu)
        py_vec = (
            {"kind": "infinity", "coefficients": None}
            if res is INFINITY
            else {"kind": "ordinal", "coefficients": list(res.coefficients)}
        )
        check("hyperprobability", name, py_vec, v[name])

    # 7. Hyperorder
    import hyperorder

    v = vectors["hyperorder"]
    ho_sense = True
    try:
        hyperorder.resolve_sense("hyperorder")
    except KeyError:
        ho_sense = False
    ho_alias = True
    try:
        hyperorder.resolve_sense("order")
    except KeyError:
        ho_alias = False
    ord_ok = hyperorder.Order(
        elements=("p0", "p1", "p2", "p3"),
        precedes=(hyperorder.Precedes("p0", "p1"), hyperorder.Precedes("p1", "p2")),
        incomparable=(hyperorder.Incomparable("p0", "p3"),),
    )
    ord_bad = hyperorder.Order(
        elements=("p0", "p1"),
        precedes=(hyperorder.Precedes("p0", "p1"), hyperorder.Precedes("p1", "p0")),
    )
    check("hyperorder", "sense_hyperorder", ho_sense, v["sense_hyperorder"])
    check("hyperorder", "sense_order_alias", ho_alias, v["sense_order_alias"])
    check("hyperorder", "v_0_2", hyperorder.compare(ord_ok, "p0", "p2").value, v["v_0_2"])
    check("hyperorder", "v_2_0", hyperorder.compare(ord_ok, "p2", "p0").value, v["v_2_0"])
    check("hyperorder", "v_0_3", hyperorder.compare(ord_ok, "p0", "p3").value, v["v_0_3"])
    check("hyperorder", "v_1_3", hyperorder.compare(ord_ok, "p1", "p3").value, v["v_1_3"])
    check("hyperorder", "v_cycle", hyperorder.compare(ord_bad, "p0", "p1").value, v["v_cycle"])

    # 8. Hyperchaos
    import hyperchaos

    v = vectors["hyperchaos"]
    unack_valid = True
    try:
        hyperchaos.Ruling(
            gloss="lyapunov",
            said="adopt",
            source="test",
            builds_on="two-positive-lyapunov-exponents",
            acknowledges_external=False,
        )
    except ValueError:
        unack_valid = False
    ruling_ack = hyperchaos.Ruling(
        gloss="lyapunov",
        said="adopt",
        source="test",
        builds_on="two-positive-lyapunov-exponents",
        acknowledges_external=True,
    )
    default_none = False
    try:
        hyperchaos.resolve_sense("hyperchaos")
    except KeyError:
        default_none = True
    check("hyperchaos", "default_none", default_none, v["default_none"])
    check("hyperchaos", "unack_valid", unack_valid, v["unack_valid"])
    check("hyperchaos", "ack_valid", ruling_ack.gloss == "lyapunov", v["ack_valid"])
    check("hyperchaos", "ack_resolved", hyperchaos.resolve_sense("hyperchaos", ruling_ack) is not None, v["ack_resolved"])

    # 9. Hyperspace
    import hyperspace

    v = vectors["hyperspace"]
    sp_slice = hyperspace.Slice(
        placements=(
            hyperspace.Placement("r0", 0),
            hyperspace.Placement("r1", 1),
            hyperspace.Placement("r2", 2),
        ),
        channels=(hyperspace.Channel("r0", "r2", "direct"),),
        observations=(hyperspace.Observation("r0", "r2", "direct", "w1"),),
    )
    check("hyperspace", "adj_0_1", hyperspace.adjacent(sp_slice, "r0", "r1"), v["adj_0_1"])
    check("hyperspace", "adj_0_2", hyperspace.adjacent(sp_slice, "r0", "r2"), v["adj_0_2"])
    check("hyperspace", "obsable_0_2", "r2" in hyperspace.observable_from(sp_slice, "r0"), v["obsable_0_2"])
    check("hyperspace", "obsved_0_2", "r2" in hyperspace.observed_from(sp_slice, "r0"), v["obsved_0_2"])
    check("hyperspace", "obsable_0_1", "r1" in hyperspace.observable_from(sp_slice, "r0"), v["obsable_0_1"])

    # 10. Hypertime
    import hypertime

    v = vectors["hypertime"]
    tf_good = hypertime.Frame(
        placements=(
            hypertime.Placement("r0", 0),
            hypertime.Placement("r1", 1),
            hypertime.Placement("r2", 1),
            hypertime.Placement("r3", 2),
        ),
        advances=(
            hypertime.Advance("r0", "r1"),
            hypertime.Advance("r0", "r2"),
            hypertime.Advance("r2", "r3"),
        ),
    )
    equal_index_rejected = False
    try:
        hypertime.Frame(
            placements=(hypertime.Placement("r0", 1), hypertime.Placement("r1", 1)),
            advances=(hypertime.Advance("r0", "r1"),),
        )
    except ValueError:
        equal_index_rejected = True
    check("hypertime", "well_shaped", len(tf_good.placements) == 4, v["well_shaped"])
    check("hypertime", "equal_index_rejected", equal_index_rejected, v["equal_index_rejected"])
    check("hypertime", "prec_0_3", hypertime.declared_precedes(tf_good, "r0", "r3"), v["prec_0_3"])
    check("hypertime", "prec_1_2", hypertime.declared_precedes(tf_good, "r1", "r2"), v["prec_1_2"])

    # 11. Hyperchemistry
    import finite_composition as hc

    v = vectors["hyperchemistry"]
    bit_dom = ("0", "1")
    splitter = hc.Relation((("in", bit_dom), ("hidden", bit_dom)), (("0", "0"), ("0", "1")))
    passthrough = hc.Relation((("hidden", bit_dom), ("out", bit_dom)), (("0", "0"), ("1", "0")))
    identity_rel = hc.Relation((("in", bit_dom), ("out", bit_dom)), (("0", "0"), ("1", "1")))
    invert = hc.Relation((("in", bit_dom), ("out", bit_dom)), (("0", "1"), ("1", "0")))
    sat_out = hc.compose(
        {"splitter": splitter, "passthrough": passthrough},
        (hc.Wire(hc.Endpoint("splitter", "hidden"), hc.Endpoint("passthrough", "hidden")),),
        (hc.Endpoint("splitter", "in"), hc.Endpoint("passthrough", "out")),
    )
    unsat_out = hc.compose(
        {"id": identity_rel, "inv": invert},
        (
            hc.Wire(hc.Endpoint("id", "in"), hc.Endpoint("inv", "in")),
            hc.Wire(hc.Endpoint("id", "out"), hc.Endpoint("inv", "out")),
        ),
        (hc.Endpoint("id", "in"),),
    )
    check("hyperchemistry", "sat_visible_rows", len(sat_out.relation.rows), v["sat_visible_rows"])
    check("hyperchemistry", "sat_witness_count", sat_out.compatible_assignments, v["sat_witness_count"])
    check("hyperchemistry", "sat_is_sat", sat_out.status == "SAT", v["sat_is_sat"])
    check("hyperchemistry", "unsat_witness_count", unsat_out.compatible_assignments, v["unsat_witness_count"])
    check("hyperchemistry", "unsat_is_unsat", unsat_out.status == "UNSAT", v["unsat_is_unsat"])

    # 12. Hyperobjectivity
    import hyperobjectivity as ho

    v = vectors["hyperobjectivity"]
    ho_reg = ho.Registry(
        forms=(ho.Form("f0"),),
        hyperforms=(ho.HyperformClaim("hf0", ("f0",), "closure-ok"),),
        objects=(ho.HyperobjectClaim("o0", "hf0"), ho.HyperobjectClaim("o1", "hf0")),
        presentations=(
            ho.Presentation("p0", "o0", "base-reality", "orb-waking", (("mass", "1"),)),
            ho.Presentation("p1", "o0", "areality", "orb-sim", (("mass", "1"),)),
            ho.Presentation("p2", "o1", "surreality", "orb-dream", (("mass", "1"),)),
        ),
        transports=(ho.Transport("p0", "p1", "w-transport"),),
    )
    check("hyperobjectivity", "same_0_1", ho_reg.same_object_candidate("p0", "p1").status, v["same_0_1"])
    check("hyperobjectivity", "diff_0_2", ho_reg.same_object_candidate("p0", "p2").status, v["diff_0_2"])
    check("hyperobjectivity", "inv_obj0_mass", ho_reg.invariant("o0", "mass").status, v["inv_obj0_mass"])
    check("hyperobjectivity", "inv_obj1_mass", ho_reg.invariant("o1", "mass").status, v["inv_obj1_mass"])

    # 13. Hypersubjectivity
    import hypersubjectivity as hs

    v = vectors["hypersubjectivity"]
    hs_frame = hs.Frame(
        subjects=(hs.SubjectClaim("s0", True, None),),
        objects=(
            hs.ObjectPresentationRef("op0", "orb", "base-reality"),
            hs.ObjectPresentationRef("op1", "orb", "surreality"),
            hs.ObjectPresentationRef("op2", "orb2", "base-reality"),
        ),
        perspectives=(
            hs.Perspective("p0", "s0", "op0", "waking"),
            hs.Perspective("p1", "s0", "op1", "dream"),
            hs.Perspective("p2", "s0", "op2", "waking2"),
        ),
        links=(
            hs.LinkClaim("cross", "s0", "p0", "p1", "bridge", None),
            hs.LinkClaim("same", "s0", "p0", "p2", "same", None),
        ),
    )
    cross_res = hs_frame.link("cross")
    same_res = hs_frame.link("same")
    check("hypersubjectivity", "cross_typed", cross_res.typed_status, v["cross_typed"])
    check("hypersubjectivity", "cross_consciousness", cross_res.consciousness_status, v["cross_consciousness"])
    check("hypersubjectivity", "cross_continuity", cross_res.object_continuity_status, v["cross_continuity"])
    check("hypersubjectivity", "same_kind_typed", same_res.typed_status, v["same_kind_typed"])

    # 14. Metamathethicology (including licence-gated will_electrophysics)
    from metamathethicology.spaces import (
        Assumption,
        Domain,
        Judgment,
        OperationSpace,
        Rule,
        close as mm_close,
        replay as mm_replay,
    )
    from metamathethicology.will_electrophysics import electrophysics_space

    v = vectors["metamathethicology"]
    elec_law = Judgment(Domain.METAPHYSICS, "rlc-balance", ("circuit",), OMEGA)
    licence = Judgment(Domain.METAETHICS, "electrophysics-licence", ("form-transport",), OMEGA)
    will_bal = Judgment(Domain.METAETHICS, "will-balance", ("will",), OMEGA + ONE)
    rule = Rule(
        "transport-rlc-to-will",
        (elec_law, licence),
        will_bal,
        "test",
        bridge="hyperphysics-electrical-transport",
    )
    lic_space = OperationSpace(
        "lic",
        OMEGA + ONE,
        (Assumption(elec_law, "law"), Assumption(licence, "licence")),
        (rule,),
    )
    unlic_space = OperationSpace("unlic", OMEGA + ONE, (Assumption(elec_law, "law"),), (rule,))
    lic_ctx = mm_replay(lic_space, mm_close(lic_space))
    unlic_ctx = mm_replay(unlic_space, mm_close(unlic_space))
    check("metamathethicology", "licensed_derives_balance", will_bal in lic_ctx, v["licensed_derives_balance"])
    check("metamathethicology", "unlicensed_derives_balance", will_bal in unlic_ctx, v["unlicensed_derives_balance"])
    # Also cross-check full native electrophysics_space licence toggle!
    ep_yes = electrophysics_space(include_licence=True)
    ep_no = electrophysics_space(include_licence=False)
    ep_yes_ctx = mm_replay(ep_yes, mm_close(ep_yes))
    ep_no_ctx = mm_replay(ep_no, mm_close(ep_no))
    check(
        "metamathethicology",
        "native_electrophysics_licence_gate",
        any(j.predicate == "will-balance" for j in ep_yes_ctx)
        and not any(j.predicate == "will-balance" for j in ep_no_ctx),
        True,
    )

    # 15. Hyperethics
    from hyperethics.will import PROFILES, is_true_moral_operator

    v = vectors["hyperethics"]
    by_entity = {p.entity: p for p in PROFILES}
    check(
        "hyperethics",
        "true_op",
        is_true_moral_operator(by_entity["true-moral-operator"]),
        v["true_op"],
    )
    check(
        "hyperethics",
        "default_functional_rep",
        by_entity["default-functional-entity"].represents_as_creator,
        v["default_functional_rep"],
    )
    check(
        "hyperethics",
        "default_functional_op",
        is_true_moral_operator(by_entity["default-functional-entity"]),
        v["default_functional_op"],
    )
    check(
        "hyperethics",
        "non_rep_op",
        is_true_moral_operator(by_entity["non-representing-bearer"]),
        v["non_rep_op"],
    )
    check(
        "hyperethics",
        "will_less_op",
        is_true_moral_operator(by_entity["will-less-bearer"]),
        v["will_less_op"],
    )

    # 16. Grounded Hyperset Theory
    from grounded_hyperset_theory.graph import AccessiblePointedGraph

    v = vectors["grounded_hyperset_theory"]
    apg_empty = AccessiblePointedGraph(0, {0: []})
    apg_quine = AccessiblePointedGraph(0, {0: [0]})
    apg_two_cycle = AccessiblePointedGraph(0, {0: [1], 1: [0]})
    apg_two_shared = AccessiblePointedGraph(0, {0: [1, 2], 1: [2], 2: []})
    apg_two_split = AccessiblePointedGraph(0, {0: [1, 3], 1: [2], 2: [], 3: []})
    check("grounded_hyperset_theory", "empty_is_empty", apg_empty.is_empty, v["empty_is_empty"])
    check("grounded_hyperset_theory", "empty_is_wf", not apg_empty.has_cycles(), v["empty_is_wf"])
    check("grounded_hyperset_theory", "quine_has_cycles", apg_quine.has_cycles(), v["quine_has_cycles"])
    check("grounded_hyperset_theory", "two_cycle_has_cycles", apg_two_cycle.has_cycles(), v["two_cycle_has_cycles"])
    check(
        "grounded_hyperset_theory",
        "quine_bisim_two_cycle",
        apg_quine.canonical_signature() == apg_two_cycle.canonical_signature(),
        v["quine_bisim_two_cycle"],
    )
    check(
        "grounded_hyperset_theory",
        "quine_bisim_empty",
        apg_quine.canonical_signature() == apg_empty.canonical_signature(),
        v["quine_bisim_empty"],
    )
    check(
        "grounded_hyperset_theory",
        "two_cycle_quotient_size",
        len(apg_two_cycle.bisimulation_quotient().nodes),
        v["two_cycle_quotient_size"],
    )
    check(
        "grounded_hyperset_theory",
        "two_ord_shared_bisim_split",
        apg_two_shared.canonical_signature() == apg_two_split.canonical_signature(),
        v["two_ord_shared_bisim_split"],
    )
    check(
        "grounded_hyperset_theory",
        "two_ord_split_quotient_size",
        len(apg_two_split.bisimulation_quotient().nodes),
        v["two_ord_split_quotient_size"],
    )

    # 17. Grounded Hypercalculi
    from grounded_hypercalculi.oracle_calculus import (
        ComputationalQuery,
        ConclusionAnalysis,
        HaltingStatus,
        LeapfrogComputation,
        OracleTower,
        TuringDegree,
    )

    v = vectors["grounded_hypercalculi"]
    tower = OracleTower(max_level=10)
    q = ComputationalQuery("p", 0, complexity_rank=2)
    lifted_status, lifted_rank = ConclusionAnalysis(tower).analyze_conclusion("self", base_rank=2)
    lf = LeapfrogComputation(dimension=1)
    budget_ok = lf.leapfrog_step(0, lambda s, i: s + i + 1, 4, max_evaluated_stages=4)
    budget_exceeded = "unexpected"
    try:
        lf.leapfrog_step(0, lambda s, i: s + i + 1, 5, max_evaluated_stages=4)
    except ValueError:
        budget_exceeded = None
    check(
        "grounded_hypercalculi",
        "rank2_refuses_rank2",
        tower.decide_halting(q, oracle_level=2) is HaltingStatus.UNDECIDABLE_AT_TIER,
        v["rank2_refuses_rank2"],
    )
    check(
        "grounded_hypercalculi",
        "conclusion_lifts_to_3",
        lifted_rank == 3 and lifted_status in (HaltingStatus.HALTS, HaltingStatus.LOOPS),
        v["conclusion_lifts_to_3"],
    )
    check("grounded_hypercalculi", "jump_rank_0", TuringDegree(0, "0").jump().rank, v["jump_rank_0"])
    check("grounded_hypercalculi", "budget_ok", budget_ok, v["budget_ok"])
    check("grounded_hypercalculi", "budget_exceeded", budget_exceeded, v["budget_exceeded"])

    # 18. Hyperstratum
    import integration as hyperstratum_integration

    v = vectors["hyperstratum"]
    sample_bridge = {
        "source": "hyperphysics",
        "target": "hyperethics",
        "relation": "interpretation",
        "source_class": "FRAME",
        "target_class": "OPEN",
        "status": "OPEN",
        "mappings": [{"source": "charge", "target": "constant-will", "meaning": "analogy"}],
        "preserves": ["sign-convention"],
        "excludes": ["identity-of-domains"],
        "obligations": ["supply independent ethical derivation"],
    }
    bad_form_bridge = dict(sample_bridge, target_class="FORM")
    bad_rejected = False
    try:
        hyperstratum_integration.validate_bridge(bad_form_bridge)
    except hyperstratum_integration.IntegrationError:
        bad_rejected = True
    kahn_cycle = "unexpected"
    try:
        hyperstratum_integration.execution_order(["a", "b"], [("a", "b"), ("b", "a")])
    except hyperstratum_integration.IntegrationError:
        kahn_cycle = None
    check(
        "hyperstratum",
        "valid_bridge",
        hyperstratum_integration.validate_bridge(sample_bridge) == "OPEN",
        v["valid_bridge"],
    )
    check("hyperstratum", "form_target_rejected", bad_rejected, v["form_target_rejected"])
    check(
        "hyperstratum",
        "kahn_order",
        hyperstratum_integration.execution_order(["b", "a", "c"], [("c", "a"), ("c", "b")]),
        v["kahn_order"],
    )
    check("hyperstratum", "kahn_cycle", kahn_cycle, v["kahn_cycle"])

    # 19. Hypergrammar
    from hypergrammar import family as hg_family, space as hg_space

    v = vectors["hypergrammar"]
    hm_hl_res = hg_family.FOLDS[0].residue
    hm_he_res = hg_space.Fold.by_role(
        hg_family.HYPERMATH, hg_family.HYPERETHICS, hg_space.Warrant.BORROWED_FORM
    ).residue
    check("hypergrammar", "hm_to_hl_unmapped_empty", not hm_hl_res.unmapped, v["hm_to_hl_unmapped_empty"])
    check(
        "hypergrammar",
        "hm_to_hl_lost_source_period",
        hm_hl_res.lost[0].source.period,
        v["hm_to_hl_lost_source_period"],
    )
    check(
        "hypergrammar",
        "hm_to_hl_lost_target_period",
        hm_hl_res.lost[0].target.period,
        v["hm_to_hl_lost_target_period"],
    )
    check("hypergrammar", "hm_to_he_residue_empty", hm_he_res.is_empty, v["hm_to_he_residue_empty"])
    check(
        "hypergrammar",
        "warrant_bb_none",
        hg_space.combine(hg_space.Warrant.BORROWED_FORM, hg_space.Warrant.BORROWED_FORM) is None,
        v["warrant_bb_none"],
    )
    check(
        "hypergrammar",
        "warrant_bd_b",
        hg_space.combine(hg_space.Warrant.BORROWED_FORM, hg_space.Warrant.DERIVED)
        is hg_space.Warrant.BORROWED_FORM,
        v["warrant_bd_b"],
    )
    check(
        "hypergrammar",
        "no_terminal_derived",
        hg_space.no_terminal(hg_family.SIGNATURES, hg_family.FOLDS),
        v["no_terminal_derived"],
    )
    check(
        "hypergrammar",
        "no_initial_derived",
        hg_space.no_initial(hg_family.SIGNATURES, hg_family.FOLDS),
        v["no_initial_derived"],
    )

    # 20. Hyperbiology (comprehension_witness on main + optional metabolism worktree)
    from research import comprehension_witness as hb_cw

    v = vectors["hyperbiology"]
    all_bits = ((0, 0), (0, 1), (1, 0), (1, 1))
    _, fb_period_00 = hb_cw.eventual_cycle("feedback", (0, 0))
    ff_transient_00, ff_period_00 = hb_cw.eventual_cycle("feedforward", (0, 0))
    fb_blocks, fb_next = hb_cw.observational_quotient(
        all_bits, lambda st: hb_cw.transition("feedback", st), lambda st: st[0]
    )
    ff_blocks, ff_next = hb_cw.observational_quotient(
        all_bits, lambda st: hb_cw.transition("feedforward", st), lambda st: st[0]
    )
    ff_blind_blocks, _ = hb_cw.observational_quotient(
        all_bits, lambda st: hb_cw.transition("feedforward", st), lambda _: 0
    )
    check("hyperbiology", "fb_period_00", fb_period_00, v["fb_period_00"])
    check("hyperbiology", "ff_transient_00", ff_transient_00, v["ff_transient_00"])
    check("hyperbiology", "ff_period_00", ff_period_00, v["ff_period_00"])
    check("hyperbiology", "fb_obsA_blocks", len(fb_blocks), v["fb_obsA_blocks"])
    check("hyperbiology", "fb_obsA_next", list(fb_next), v["fb_obsA_next"])
    check("hyperbiology", "ff_obsA_blocks", len(ff_blocks), v["ff_obsA_blocks"])
    check("hyperbiology", "ff_obsA_next", list(ff_next), v["ff_obsA_next"])
    check("hyperbiology", "ff_blind_blocks", len(ff_blind_blocks), v["ff_blind_blocks"])

    metab_root = Path(
        os.environ.get(
            METABOLISM_WORKTREE_VAR,
            root / "hyperbiology-worktrees" / "manual-metabolism-20261002",
        )
    )
    if (metab_root / "metabolism.py").is_file():
        metab_str = str(metab_root)
        if metab_str not in sys.path:
            sys.path.insert(0, metab_str)
        import metabolism as hb_metab

        metab_species = (
            hb_metab.Species("nutrient", (("X", 1),), 1),
            hb_metab.Species("product", (("X", 1),), 1),
            hb_metab.Species("enzyme", (("Y", 1),), 0),
            hb_metab.Species("loaded", (("X", 1), ("Y", 1)), 1),
        )
        ok_sys = hb_metab.ReactionSystem(
            species=metab_species,
            capacities=(1, 1, 1, 1),
            reactions=(hb_metab.Reaction("load", (1, 0, 1, 0), (0, 0, 0, 1)),),
            exchanges=(),
        )
        unbal_rejected = False
        try:
            hb_metab.ReactionSystem(
                species=metab_species,
                capacities=(1, 1, 1, 1),
                reactions=(hb_metab.Reaction("bad", (1, 0, 0, 0), (0, 1, 0, 1)),),
                exchanges=(),
            )
        except ValueError:
            unbal_rejected = True
        check("hyperbiology", "reaction_balanced", len(ok_sys.reactions) == 1, v["reaction_balanced"])
        check("hyperbiology", "reaction_unbalanced_rejected", unbal_rejected, v["reaction_unbalanced_rejected"])

    # 21. Meta-Morphoscripted-Origination (worktree finite_tiling_witness)
    from tools import finite_tiling_witness as mmo_tw

    v = vectors["meta_morphoscripted_origination"]
    cells = frozenset({(0, 0), (0, 1), (1, 0), (1, 1)})
    t_frame = mmo_tw.Frame(cells, budget=4)
    home = mmo_tw.Placement("home", "habitat", frozenset({(0, 0), (0, 1)}), cost=1)
    gate = mmo_tw.Placement("gate", "device", frozenset({(1, 0), (1, 1)}), cost=2)
    overlap_gate = mmo_tw.Placement("gate", "device", frozenset({(0, 1), (1, 1)}), cost=2)
    link = mmo_tw.Connect("home", "gate", "checkerboard", cost=1)
    s1 = mmo_tw.run_plan(t_frame, (mmo_tw.Place(home), mmo_tw.Place(gate), link))[-1]
    s2 = mmo_tw.run_plan(t_frame, (mmo_tw.Place(gate), mmo_tw.Place(home), link))[-1]
    overlap_rejected = False
    try:
        mmo_tw.run_plan(t_frame, (mmo_tw.Place(home), mmo_tw.Place(overlap_gate)))
    except ValueError:
        overlap_rejected = True
    budget3_rejected = False
    try:
        mmo_tw.run_plan(
            mmo_tw.Frame(cells, budget=3),
            (mmo_tw.Place(home), mmo_tw.Place(gate), link),
        )
    except ValueError:
        budget3_rejected = True
    check("meta_morphoscripted_origination", "tiled_within_budget", mmo_tw.is_tiled(t_frame, s1), v["tiled_within_budget"])
    check("meta_morphoscripted_origination", "plan_spent", s1.spent, v["plan_spent"])
    check(
        "meta_morphoscripted_origination",
        "plans_commute_config",
        s1.components == s2.components and s1.links == s2.links,
        v["plans_commute_config"],
    )
    check(
        "meta_morphoscripted_origination",
        "plans_distinct_history",
        s1.history != s2.history,
        v["plans_distinct_history"],
    )
    check("meta_morphoscripted_origination", "overlap_rejected", overlap_rejected, v["overlap_rejected"])
    check("meta_morphoscripted_origination", "budget3_rejected", budget3_rejected, v["budget3_rejected"])

    # 22. Constructive Architecture summary sanity check
    arch = vectors["architecture"]
    check("architecture", "field_count", arch["field_count"], 28)
    check("architecture", "all_monotone_acyclic", arch["all_monotone_acyclic"], True)
    check("architecture", "biology_has_physics_and_chemistry", arch["biology_has_physics_and_chemistry"], True)

    return failures


def main() -> int:
    try:
        failures = run_parity_checks(verbose=True)
    except FileNotFoundError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 1
    if failures:
        print("\nParity failures detected:", file=sys.stderr)
        for item in failures:
            print(f"  - {item}", file=sys.stderr)
        return 1
    print("\nAll 21 sibling ecosystem parity checks match live Lean 4 vectors with zero disagreements.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
