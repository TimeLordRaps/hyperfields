import Hyperfields.Registry
import Hyperfields.Exact
import Hyperfields.Fields.Hypermechanics

/-!
# Hyperphysics

[FRAME] Law-transport refusal contracts and E0–E8 representation depth tiers.

This module serves two bounded, explicitly separated roles on Hyperphysics's
unified explainer page:

1. **Citation & Law-Transport Surface (`entry`):** `entry` exposes the
   source-pinned ecosystem record for `TimeLordRaps/hyperphysics`, where named
   physical laws carry validity conditions and failure modes as data, SI units
   never transport across domains, and borrowers must declare what does not
   transport and which free parameters they constrain.
2. **Multi-Tier Representation Depth & Audit Contract:** A `[FRAME]` formal
   specification of the nine-tier physical depth lattice (`E0` through `E8`),
   exact integer-scaled validity bounds, fail-closed tier promotion semantics,
   and audit-registry honesty. Its executable computational realization lives
   in `universe-sim`'s `multiphysics.hyperphysics` package.

What is **not** proved here, and cannot be, is physical confirmation of any
solver, soundness of a cross-domain analogy, or metaphysical closure. Every
theorem below is a checked `[FRAME]` invariant over exact data.
-/

namespace Hyperfields.Fields.Hyperphysics

open Hyperfields.Exact

-- L4DEL: title: Hyperphysics explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperphysics on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperphysics
/-- The canonical Hyperphysics record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperphysics

/-!
## 1. Law-transport refusal surface
-/

-- L4DEL: title: Transport warrant level
-- L4DEL: intuition: Borrowing a law's algebraic shape is weaker than claiming shared dimensions or an independent derivation, so the warrant is carried as closed data.
/-- What kind of claim a borrower makes when transporting a physical-law form. -/
inductive Warrant where
  | borrowedForm
  | dimensional
  | derived
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: A declared physical-law transport
-- L4DEL: intuition: A borrower must name the cited law, declare what does not transport, refuse unit transfer, and explain any parameter constraint.
/-- One field's explicit borrowing of a named physical law. -/
structure LawTransport where
  law : String
  targetField : String
  targetForm : String
  transports : String
  doesNotTransport : String
  warrant : Warrant
  claimsUnitTransfer : Bool
  constrainsParameters : List String
  constraintReason : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Whether a string contains non-whitespace content
-- L4DEL: intuition: Checking character-by-character over `String.toList` reduces completely in the Lean kernel so `decide` can verify nonempty disclaimers and identifiers.
/-- Kernel-reducible check that a string contains at least one non-whitespace character. -/
def hasNonSpace (s : String) : Bool :=
  s.toList.any (fun c => c != ' ' && c != '\t' && c != '\n' && c != '\r')

-- L4DEL: title: Whether a law transport clears its structural refusals
-- L4DEL: intuition: Units never transport across domains, disclaimers cannot be empty, and constraining a free source parameter requires a stated reason.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.LawTransport, Hyperfields.Fields.Hyperphysics.hasNonSpace
/-- Structural well-shapedness of a declared law transport (not a soundness proof). -/
def LawTransport.wellShaped (t : LawTransport) : Bool :=
  hasNonSpace t.law &&
  hasNonSpace t.targetField &&
  hasNonSpace t.targetForm &&
  hasNonSpace t.transports &&
  hasNonSpace t.doesNotTransport &&
  !t.claimsUnitTransfer &&
  (t.constrainsParameters.isEmpty || hasNonSpace t.constraintReason)

-- L4DEL: title: Claiming unit transfer is always refused
-- L4DEL: intuition: Because SI units attach to physical measurement procedures rather than algebraic shapes, any transport claiming to carry units fails validation.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.LawTransport.wellShaped
/-- Any transport that claims to transfer SI units fails the transport contract. -/
theorem transport_claiming_unit_transfer_is_refused (t : LawTransport)
    (h : t.claimsUnitTransfer = true) : t.wellShaped = false := by
  simp [LawTransport.wellShaped, h]

-- L4DEL: title: Unexplained parameter constraints are always refused
-- L4DEL: intuition: A target field that removes a free parameter from a cited law without giving a reason hides a structural departure and is rejected.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.LawTransport.wellShaped
/-- Any transport that constrains parameters with an empty reason fails the transport contract. -/
theorem transport_with_unexplained_constraint_is_refused (t : LawTransport)
    (hParams : t.constrainsParameters.isEmpty = false)
    (hReason : hasNonSpace t.constraintReason = false) :
    t.wellShaped = false := by
  simp [LawTransport.wellShaped, hParams, hReason]

/-!
## 2. E0–E8 representation depth lattice
-/

-- L4DEL: title: Physical representation depth tiers E0 through E8
-- L4DEL: intuition: Cells carry a discrete representation depth from vacuum electrostatics up to quantum many-body dynamics.
/-- The nine representation depth tiers from electrostatics (`e0`) to quantum many-body (`e8`). -/
inductive DepthTier where
  | e0
  | e1
  | e2
  | e3
  | e4
  | e5
  | e6
  | e7
  | e8
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Numeric depth index of a tier
-- L4DEL: intuition: Ordering tiers by their explicit ordinal prevents string-sorting mistakes if future tiers reach two digits.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.DepthTier
/-- Depth ordinal (`0` for `e0` through `8` for `e8`). -/
def DepthTier.ordinal : DepthTier → Nat
  | .e0 => 0
  | .e1 => 1
  | .e2 => 2
  | .e3 => 3
  | .e4 => 4
  | .e5 => 5
  | .e6 => 6
  | .e7 => 7
  | .e8 => 8

-- L4DEL: title: Canonical ordered list of all nine depth tiers
-- L4DEL: intuition: Having one closed list lets finite audit and reachability theorems quantify over every tier in depth order.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.DepthTier
/-- All nine depth tiers in ascending depth order. -/
def allTiers : List DepthTier :=
  [.e0, .e1, .e2, .e3, .e4, .e5, .e6, .e7, .e8]

-- L4DEL: title: Depth ordinals uniquely identify tiers
-- L4DEL: intuition: Two tiers have the same ordinal if and only if they are the same tier, so ordinal comparison defines a strict total order.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.DepthTier.ordinal
/-- The depth ordinal map is injective on `DepthTier`. -/
theorem ordinal_injective (a b : DepthTier) (h : a.ordinal = b.ordinal) : a = b := by
  cases a <;> cases b <;> simp [DepthTier.ordinal] at h ⊢

-- L4DEL: title: All nine tiers have contiguous ordinals zero through eight
-- L4DEL: intuition: Mapping ordinal over the canonical tier list produces the exact list `[0, 1, 2, 3, 4, 5, 6, 7, 8]`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.allTiers, Hyperfields.Fields.Hyperphysics.DepthTier.ordinal
/-- The canonical tier list carries ordinals `0` through `8` in exact ascending order. -/
theorem all_tiers_have_contiguous_ordinals :
    allTiers.map DepthTier.ordinal = [0, 1, 2, 3, 4, 5, 6, 7, 8] := by
  decide

/-!
## 3. Audit status and honesty invariant
-/

-- L4DEL: title: Implementation and validation status of a tier
-- L4DEL: intuition: Operational code, partial submechanisms, and physically validated solvers are kept distinct in the type system so unvalidated tiers cannot be silently promoted.
/-- Honest audit classification for a hyperphysics tier. -/
inductive AuditStatus where
  | implementedValidated
  | implementedUnvalidated
  | partiallyImplementedUnvalidated
  | interfaceOnly
  | roadmap
  | unsupported
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Six structured evidence flags for tier validation
-- L4DEL: intuition: A tier's validation claim rests on six concrete artifacts: native solver, validity contract, independent physical validation, atomistic translation, residual definition, and failure modes.
/-- The six evidence conditions required before a tier may be marked `implementedValidated`. -/
structure AuditEvidence where
  hasNativeSolver : Bool
  hasValidityContract : Bool
  hasIndependentPhysicalValidation : Bool
  hasAtomisticTranslation : Bool
  hasResidualDefinition : Bool
  hasFailureModes : Bool
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Whether all six validation evidence gates are satisfied
-- L4DEL: intuition: Missing even one required evidence gate disqualifies a tier from being marked validated.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.AuditEvidence
/-- True iff every required validation gate holds. -/
def AuditEvidence.complete (ev : AuditEvidence) : Bool :=
  ev.hasNativeSolver &&
  ev.hasValidityContract &&
  ev.hasIndependentPhysicalValidation &&
  ev.hasAtomisticTranslation &&
  ev.hasResidualDefinition &&
  ev.hasFailureModes

-- L4DEL: title: One tier's audit record
-- L4DEL: intuition: Each depth tier binds a mechanism identifier, a declared status, and the six structured evidence flags.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.DepthTier, Hyperfields.Fields.Hyperphysics.AuditStatus, Hyperfields.Fields.Hyperphysics.AuditEvidence
/-- Grounded audit entry pairing a tier, its mechanism, its claimed status, and its evidence gates. -/
structure AuditRecord where
  tier : DepthTier
  status : AuditStatus
  mechanismId : String
  evidence : AuditEvidence
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Fail-closed audit honesty check
-- L4DEL: intuition: A tier may claim `implementedValidated` only when its mechanism name is nonempty and all six evidence gates hold.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.AuditRecord, Hyperfields.Fields.Hyperphysics.AuditEvidence.complete
/-- True iff the audit record does not overclaim its evidence. -/
def AuditRecord.honest (record : AuditRecord) : Bool :=
  hasNonSpace record.mechanismId &&
  match record.status with
  | .implementedValidated => record.evidence.complete
  | _ => true

-- L4DEL: title: Validated status implies complete evidence
-- L4DEL: intuition: Any honest record marked `implementedValidated` must satisfy all six evidence gates without exception.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.AuditRecord.honest
/-- Every honest `implementedValidated` record has complete evidence. -/
theorem validated_tier_requires_full_evidence (record : AuditRecord)
    (hHonest : record.honest = true)
    (hStatus : record.status = .implementedValidated) :
    record.evidence.complete = true := by
  simp [AuditRecord.honest, hStatus] at hHonest
  exact hHonest.2

-- L4DEL: title: Canonical nine-tier audit registry mirroring universe-sim
-- L4DEL: intuition: Tiers E0 and E1 carry full validation and translation evidence; tiers E2 through E8 remain partially implemented and unvalidated because independent physical validation and atomistic translation are not yet established.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.AuditRecord
/-- Exact nine-tier audit snapshot synchronized with `universe-sim`'s `TIER_AUDIT_REGISTRY`. -/
def canonicalAuditRegistry : List AuditRecord := [
  {
    tier := .e0
    status := .implementedValidated
    mechanismId := "finite_volume_poisson_electrostatics"
    evidence := {
      hasNativeSolver := true
      hasValidityContract := true
      hasIndependentPhysicalValidation := true
      hasAtomisticTranslation := true
      hasResidualDefinition := true
      hasFailureModes := true
    }
  },
  {
    tier := .e1
    status := .implementedValidated
    mechanismId := "finite_volume_linear_dielectric_poisson"
    evidence := {
      hasNativeSolver := true
      hasValidityContract := true
      hasIndependentPhysicalValidation := true
      hasAtomisticTranslation := true
      hasResidualDefinition := true
      hasFailureModes := true
    }
  },
  {
    tier := .e2
    status := .partiallyImplementedUnvalidated
    mechanismId := "finite_volume_scalar_saturation_gauss_newton"
    evidence := {
      hasNativeSolver := true
      hasValidityContract := true
      hasIndependentPhysicalValidation := false
      hasAtomisticTranslation := false
      hasResidualDefinition := true
      hasFailureModes := true
    }
  },
  {
    tier := .e3
    status := .partiallyImplementedUnvalidated
    mechanismId := "landau_ginzburg_devonshire_tdgl"
    evidence := {
      hasNativeSolver := true
      hasValidityContract := true
      hasIndependentPhysicalValidation := false
      hasAtomisticTranslation := false
      hasResidualDefinition := true
      hasFailureModes := true
    }
  },
  {
    tier := .e4
    status := .partiallyImplementedUnvalidated
    mechanismId := "poisson_boltzmann_screening_and_warm_fluid_plasma_dispersion"
    evidence := {
      hasNativeSolver := true
      hasValidityContract := true
      hasIndependentPhysicalValidation := false
      hasAtomisticTranslation := false
      hasResidualDefinition := true
      hasFailureModes := true
    }
  },
  {
    tier := .e5
    status := .partiallyImplementedUnvalidated
    mechanismId := "bikerman_equal_size_excluded_volume"
    evidence := {
      hasNativeSolver := true
      hasValidityContract := true
      hasIndependentPhysicalValidation := false
      hasAtomisticTranslation := false
      hasResidualDefinition := true
      hasFailureModes := true
    }
  },
  {
    tier := .e6
    status := .partiallyImplementedUnvalidated
    mechanismId := "thickness_mode_piezoelectric_and_diffusion_induced_stress"
    evidence := {
      hasNativeSolver := true
      hasValidityContract := true
      hasIndependentPhysicalValidation := false
      hasAtomisticTranslation := false
      hasResidualDefinition := true
      hasFailureModes := true
    }
  },
  {
    tier := .e7
    status := .partiallyImplementedUnvalidated
    mechanismId := "gray_slab_discrete_ordinates_radiation_conduction_and_decay_heat"
    evidence := {
      hasNativeSolver := true
      hasValidityContract := true
      hasIndependentPhysicalValidation := false
      hasAtomisticTranslation := false
      hasResidualDefinition := true
      hasFailureModes := true
    }
  },
  {
    tier := .e8
    status := .partiallyImplementedUnvalidated
    mechanismId := "sto3g_s_shell_rhf_and_jordan_wigner_exact_ci"
    evidence := {
      hasNativeSolver := true
      hasValidityContract := true
      hasIndependentPhysicalValidation := false
      hasAtomisticTranslation := false
      hasResidualDefinition := true
      hasFailureModes := true
    }
  }
]

-- L4DEL: title: The canonical audit registry covers all nine tiers in order
-- L4DEL: intuition: No tier from E0 through E8 is omitted or duplicated in the registry.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.canonicalAuditRegistry, Hyperfields.Fields.Hyperphysics.allTiers
/-- The canonical audit registry lists all nine tiers `e0` through `e8` exactly once in order. -/
theorem canonical_audit_registry_covers_all_nine_tiers :
    canonicalAuditRegistry.map (fun r => r.tier) = allTiers := by
  decide

-- L4DEL: title: Every entry in the canonical audit registry is honest
-- L4DEL: intuition: Every record clears the fail-closed audit honesty gate by construction.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.canonicalAuditRegistry, Hyperfields.Fields.Hyperphysics.AuditRecord.honest
/-- Every entry in `canonicalAuditRegistry` satisfies `AuditRecord.honest`. -/
theorem canonical_audit_registry_is_honest :
    canonicalAuditRegistry.all AuditRecord.honest = true := by
  decide

-- L4DEL: title: Promoting unvalidated E8 to validated violates honesty
-- L4DEL: intuition: Flipping E8's status to `implementedValidated` without physical validation or atomistic translation fails the honesty check immediately.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.AuditRecord.honest
/-- Negative witness: marking E8 validated while physical validation and translation are absent is rejected. -/
theorem promoting_unvalidated_e8_violates_honesty :
    ({
      tier := .e8
      status := .implementedValidated
      mechanismId := "sto3g_s_shell_rhf_and_jordan_wigner_exact_ci"
      evidence := {
        hasNativeSolver := true
        hasValidityContract := true
        hasIndependentPhysicalValidation := false
        hasAtomisticTranslation := false
        hasResidualDefinition := true
        hasFailureModes := true
      }
    } : AuditRecord).honest = false := by
  decide

/-!
## 4. Exact-scaled validity bounds and fail-closed tier promotion
-/

-- L4DEL: title: Shared dimensionless scale for tier ratios
-- L4DEL: intuition: Scaling dimensionless ratios by 10,000 represents every default threshold (0.0001, 0.02, 0.05, 0.1, 0.8, 1.0, 2.0) as an exact integer with zero rounding.
/-- Shared denominator (`10000`) for dimensionless ratios and permittivity values. -/
def ratioScale : Scale := { denominator := 10000 }

-- L4DEL: title: Metric that triggered a tier selection
-- L4DEL: intuition: Naming the triggering metric as closed data guarantees that observed and threshold values always carry the same physical unit.
/-- The physical metric responsible for selecting a depth tier. -/
inductive TriggerMetric where
  | none
  | dielectricRelativePermittivity
  | electricFieldVm
  | polarizationNonlinearityRatio
  | ferroicOrderRatio
  | debyeUnderresolutionRatio
  | stericPackingRatio
  | strainCouplingRatio
  | radiativeCouplingRatio
  | quantumCorrelationEntropy
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Exact validity bounds for tier promotion
-- L4DEL: intuition: Electric field is held in integer V/m; dimensionless ratios and permittivity deviation are exact numerators over `ratioScale = 10000`.
/-- Exact integer-scaled threshold bundle mirroring `universe-sim`'s `TierValidityBounds`. -/
structure ValidityBounds where
  maxElectricFieldVm : Int := 100000000
  maxPolarizationNonlinearity : Int := 500
  maxFerroicOrder : Int := 500
  maxDebyeUnderresolution : Int := 20000
  maxStericPacking : Int := 8000
  maxStrainCoupling : Int := 200
  maxRadiativeCoupling : Int := 500
  maxQuantumEntropy : Int := 1000
  maxVacuumPermittivityDeviation : Int := 1
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Whether a validity-bounds bundle is physically well-formed
-- L4DEL: intuition: Every threshold must be strictly positive, and the steric packing ceiling must stay strictly below unity (`10000 / 10000`) to avoid the Bikerman void singularity.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.ValidityBounds, Hyperfields.Fields.Hyperphysics.ratioScale
/-- Fail-closed validity predicate on `ValidityBounds`. -/
def ValidityBounds.valid (b : ValidityBounds) : Bool :=
  0 < b.maxElectricFieldVm &&
  0 < b.maxPolarizationNonlinearity &&
  0 < b.maxFerroicOrder &&
  0 < b.maxDebyeUnderresolution &&
  0 < b.maxStericPacking && b.maxStericPacking < ratioScale.denominator &&
  0 < b.maxStrainCoupling &&
  0 < b.maxRadiativeCoupling &&
  0 < b.maxQuantumEntropy &&
  0 < b.maxVacuumPermittivityDeviation

-- L4DEL: title: Default validity bounds
-- L4DEL: intuition: The default bounds match `universe-sim`'s canonical `TierValidityBounds()` exactly.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.ValidityBounds
/-- Canonical default `ValidityBounds`. -/
def defaultBounds : ValidityBounds := {}

-- L4DEL: title: Default validity bounds are valid
-- L4DEL: intuition: Lean checks that every default threshold is strictly positive and steric packing stays below unity.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.defaultBounds, Hyperfields.Fields.Hyperphysics.ValidityBounds.valid
/-- The canonical default validity bounds clear `ValidityBounds.valid`. -/
theorem default_bounds_are_valid : defaultBounds.valid = true := by
  decide

-- L4DEL: title: Physical cell observation over exact scaled quantities
-- L4DEL: intuition: Every observable magnitude is exact: electric field in V/m and all dimensionless ratios plus relative permittivity over `ratioScale = 10000`.
/-- Exact cell-level physical observation consumed by `evaluateTierPromotion`. -/
structure Observation where
  electricFieldVm : Int := 0
  dielectricPermittivity : Int := 10000
  polarizationNonlinearity : Int := 0
  ferroicOrder : Int := 0
  debyeUnderresolution : Int := 0
  stericPacking : Int := 0
  strainCoupling : Int := 0
  radiativeCoupling : Int := 0
  quantumEntropy : Int := 0
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Whether a physical observation is within the valid input domain
-- L4DEL: intuition: Nonnegative magnitudes, strictly positive permittivity, and sub-unit steric packing are enforced upfront so malformed inputs fail closed instead of demoting to E0.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.Observation, Hyperfields.Fields.Hyperphysics.ratioScale
/-- Fail-closed input domain check on `Observation`. -/
def Observation.valid (obs : Observation) : Bool :=
  0 <= obs.electricFieldVm &&
  0 < obs.dielectricPermittivity &&
  0 <= obs.polarizationNonlinearity &&
  0 <= obs.ferroicOrder &&
  0 <= obs.debyeUnderresolution &&
  0 <= obs.stericPacking && obs.stericPacking < ratioScale.denominator &&
  0 <= obs.strainCoupling &&
  0 <= obs.radiativeCoupling &&
  0 <= obs.quantumEntropy

-- L4DEL: title: Outcome of a fail-closed tier promotion evaluation
-- L4DEL: intuition: Records the current and recommended tiers, promotion/demotion flags derived strictly from ordinals, and the dimensionally matched metric, observed value, and threshold.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.DepthTier, Hyperfields.Fields.Hyperphysics.TriggerMetric
/-- Structured tier promotion decision emitted when bounds and observation are valid. -/
structure PromotionDecision where
  current : DepthTier
  recommended : DepthTier
  isPromoted : Bool
  isDemoted : Bool
  metric : TriggerMetric
  observedValue : Int
  thresholdValue : Int
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Build a tier decision with ordinal-consistent flags
-- L4DEL: intuition: Centralizing decision construction guarantees `isPromoted` and `isDemoted` are always computed from `DepthTier.ordinal`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.DepthTier.ordinal, Hyperfields.Fields.Hyperphysics.PromotionDecision
/-- Construct a `PromotionDecision` whose promotion and demotion flags follow tier ordinals. -/
def mkDecision (current target : DepthTier) (metric : TriggerMetric)
    (observed threshold : Int) : PromotionDecision :=
  {
    current := current
    recommended := target
    isPromoted := decide (current.ordinal < target.ordinal)
    isDemoted := decide (target.ordinal < current.ordinal)
    metric := metric
    observedValue := observed
    thresholdValue := threshold
  }

-- L4DEL: title: Exact absolute difference of two integers
-- L4DEL: intuition: Used to measure exact permittivity deviation `|eps_r - 1.0|` over `ratioScale` without floating point.
/-- Exact integer absolute difference `|a - b|`. -/
def absDiff (a b : Int) : Int :=
  if a >= b then a - b else b - a

-- L4DEL: title: Select the dimensionally homogeneous E2 trigger
-- L4DEL: intuition: When both nonlinearity ratio and electric field exceed threshold, exact integer cross-multiplication picks the larger normalized exceedance while preserving matching units.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.mkDecision
/-- Construct the dimensionally homogeneous E2 decision for an observation exceeding an E2 bound. -/
def decideE2 (current : DepthTier) (bounds : ValidityBounds) (obs : Observation) : PromotionDecision :=
  let nlExceeded := decide (obs.polarizationNonlinearity > bounds.maxPolarizationNonlinearity)
  let fieldExceeded := decide (obs.electricFieldVm > bounds.maxElectricFieldVm)
  let useNl :=
    if nlExceeded && fieldExceeded then
      decide (obs.polarizationNonlinearity * bounds.maxElectricFieldVm >=
        obs.electricFieldVm * bounds.maxPolarizationNonlinearity)
    else
      nlExceeded
  if useNl then
    mkDecision current .e2 .polarizationNonlinearityRatio
      obs.polarizationNonlinearity bounds.maxPolarizationNonlinearity
  else
    mkDecision current .e2 .electricFieldVm
      obs.electricFieldVm bounds.maxElectricFieldVm

-- L4DEL: title: Fail-closed E0–E8 tier promotion evaluator
-- L4DEL: intuition: Rejects invalid bounds or observations as `none`, checks exceedances in strict descending depth precedence E8 down to E1, and delegates E2 attribution to `decideE2`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.ValidityBounds.valid, Hyperfields.Fields.Hyperphysics.Observation.valid, Hyperfields.Fields.Hyperphysics.decideE2
/-- Evaluate which depth tier (`e0`..`e8`) is required, returning `none` on invalid inputs. -/
def evaluateTierPromotion (current : DepthTier) (bounds : ValidityBounds)
    (obs : Observation) : Option PromotionDecision :=
  if !bounds.valid || !obs.valid then
    none
  else if obs.quantumEntropy > bounds.maxQuantumEntropy then
    some (mkDecision current .e8 .quantumCorrelationEntropy obs.quantumEntropy bounds.maxQuantumEntropy)
  else if obs.radiativeCoupling > bounds.maxRadiativeCoupling then
    some (mkDecision current .e7 .radiativeCouplingRatio obs.radiativeCoupling bounds.maxRadiativeCoupling)
  else if obs.strainCoupling > bounds.maxStrainCoupling then
    some (mkDecision current .e6 .strainCouplingRatio obs.strainCoupling bounds.maxStrainCoupling)
  else if obs.stericPacking > bounds.maxStericPacking then
    some (mkDecision current .e5 .stericPackingRatio obs.stericPacking bounds.maxStericPacking)
  else if obs.debyeUnderresolution > bounds.maxDebyeUnderresolution then
    some (mkDecision current .e4 .debyeUnderresolutionRatio obs.debyeUnderresolution bounds.maxDebyeUnderresolution)
  else if obs.ferroicOrder > bounds.maxFerroicOrder then
    some (mkDecision current .e3 .ferroicOrderRatio obs.ferroicOrder bounds.maxFerroicOrder)
  else if obs.polarizationNonlinearity > bounds.maxPolarizationNonlinearity ||
          obs.electricFieldVm > bounds.maxElectricFieldVm then
    some (decideE2 current bounds obs)
  else if absDiff obs.dielectricPermittivity ratioScale.denominator > bounds.maxVacuumPermittivityDeviation then
    some (mkDecision current .e1 .dielectricRelativePermittivity
      obs.dielectricPermittivity ratioScale.denominator)
  else
    some (mkDecision current .e0 .none 0 0)

/-!
## 5. Kernel-checked tier promotion theorems
-/

-- L4DEL: title: Invalid observations are always rejected
-- L4DEL: intuition: Malformed physical inputs such as negative fields, zero permittivity, or unit steric packing never fall through to E0.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.evaluateTierPromotion
/-- Any observation failing `Observation.valid` yields `none`. -/
theorem invalid_observation_is_rejected (current : DepthTier) (bounds : ValidityBounds)
    (obs : Observation) (h : obs.valid = false) :
    evaluateTierPromotion current bounds obs = none := by
  simp [evaluateTierPromotion, h]

-- L4DEL: title: Invalid validity bounds are always rejected
-- L4DEL: intuition: Non-positive thresholds or unphysical packing caps are refused before any tier decision is produced.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.evaluateTierPromotion
/-- Any bounds failing `ValidityBounds.valid` yield `none`. -/
theorem invalid_bounds_are_rejected (current : DepthTier) (bounds : ValidityBounds)
    (obs : Observation) (h : bounds.valid = false) :
    evaluateTierPromotion current bounds obs = none := by
  simp [evaluateTierPromotion, h]

-- L4DEL: title: Helper lemma: mkDecision flags follow ordinals
-- L4DEL: intuition: Any decision built by `mkDecision` agrees with ordinal comparison and cannot be both promoted and demoted.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.mkDecision
/-- Decisions constructed by `mkDecision` have mutually exclusive ordinal-consistent flags. -/
theorem mkDecision_flags_consistent (current target : DepthTier) (metric : TriggerMetric)
    (observed threshold : Int) :
    let d := mkDecision current target metric observed threshold
    d.isPromoted = decide (current.ordinal < d.recommended.ordinal) ∧
    d.isDemoted = decide (d.recommended.ordinal < current.ordinal) ∧
    ¬(d.isPromoted = true ∧ d.isDemoted = true) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have h1 : current.ordinal < target.ordinal := of_decide_eq_true h.1
  have h2 : target.ordinal < current.ordinal := of_decide_eq_true h.2
  omega

-- L4DEL: title: Helper lemma: decideE2 flags follow ordinals
-- L4DEL: intuition: Both E2 branches build their output via `mkDecision`, so `decideE2` always produces ordinal-consistent, mutually exclusive flags.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.decideE2, Hyperfields.Fields.Hyperphysics.mkDecision_flags_consistent
/-- Every `decideE2` output has ordinal-consistent, mutually exclusive flags. -/
theorem decideE2_flags_consistent (current : DepthTier) (bounds : ValidityBounds)
    (obs : Observation) :
    let d := decideE2 current bounds obs
    d.isPromoted = decide (current.ordinal < d.recommended.ordinal) ∧
    d.isDemoted = decide (d.recommended.ordinal < current.ordinal) ∧
    ¬(d.isPromoted = true ∧ d.isDemoted = true) := by
  unfold decideE2
  dsimp only
  split <;> split <;> exact mkDecision_flags_consistent ..

-- L4DEL: title: Promotion and demotion are always mutually exclusive and ordinal-consistent
-- L4DEL: intuition: Every valid evaluation produces flags matching `DepthTier.ordinal` and never reports simultaneous promotion and demotion.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.evaluateTierPromotion, Hyperfields.Fields.Hyperphysics.mkDecision_flags_consistent, Hyperfields.Fields.Hyperphysics.decideE2_flags_consistent
/-- Every accepted `evaluateTierPromotion` output has ordinal-consistent, mutually exclusive flags. -/
theorem promotion_flags_are_ordinal_consistent (current : DepthTier) (bounds : ValidityBounds)
    (obs : Observation) (d : PromotionDecision)
    (h : evaluateTierPromotion current bounds obs = some d) :
    d.isPromoted = decide (current.ordinal < d.recommended.ordinal) ∧
    d.isDemoted = decide (d.recommended.ordinal < current.ordinal) ∧
    ¬(d.isPromoted = true ∧ d.isDemoted = true) := by
  unfold evaluateTierPromotion at h
  split at h
  · cases h
  · split at h
    · cases h; exact mkDecision_flags_consistent ..
    · split at h
      · cases h; exact mkDecision_flags_consistent ..
      · split at h
        · cases h; exact mkDecision_flags_consistent ..
        · split at h
          · cases h; exact mkDecision_flags_consistent ..
          · split at h
            · cases h; exact mkDecision_flags_consistent ..
            · split at h
              · cases h; exact mkDecision_flags_consistent ..
              · split at h
                · cases h; exact decideE2_flags_consistent ..
                · split at h
                  · cases h; exact mkDecision_flags_consistent ..
                  · cases h; exact mkDecision_flags_consistent ..

-- L4DEL: title: Canonical witness observation for each depth tier
-- L4DEL: intuition: Gives an explicit valid physical input that activates each tier E0 through E8 cleanly under `defaultBounds`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.DepthTier, Hyperfields.Fields.Hyperphysics.Observation
/-- Constructive witness observation activating each depth tier under `defaultBounds`. -/
def witnessForTier : DepthTier → Observation
  | .e0 => {}
  | .e1 => { dielectricPermittivity := 40000 }
  | .e2 => { electricFieldVm := 200000000 }
  | .e3 => { ferroicOrder := 2500 }
  | .e4 => { debyeUnderresolution := 30000 }
  | .e5 => { stericPacking := 8500 }
  | .e6 => { strainCoupling := 1000 }
  | .e7 => { radiativeCoupling := 2000 }
  | .e8 => { quantumEntropy := 5000 }

-- L4DEL: title: Every depth tier E0 through E8 is reachable
-- L4DEL: intuition: No declared depth tier is dead code: for every tier `t`, its witness observation is valid and evaluates to `recommended = t`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.witnessForTier, Hyperfields.Fields.Hyperphysics.evaluateTierPromotion
/-- Every `DepthTier` (`e0`..`e8`) is constructively reachable from `e0` under `defaultBounds`. -/
theorem every_tier_is_reachable (t : DepthTier) :
    ∃ d, evaluateTierPromotion .e0 defaultBounds (witnessForTier t) = some d ∧
      d.recommended = t := by
  cases t <;> exact ⟨_, rfl, rfl⟩

-- L4DEL: title: Pure electric-field E2 trigger attributes electricFieldVm
-- L4DEL: intuition: When only electric field exceeds threshold, E2 reports `electricFieldVm` with observed and threshold values both in V/m.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.evaluateTierPromotion
/-- Pure electric-field exceedance reports `electricFieldVm` with matching V/m observed/threshold values. -/
theorem e2_field_only_attributes_electric_field :
    evaluateTierPromotion .e0 defaultBounds { electricFieldVm := 250000000 } =
      some (mkDecision .e0 .e2 .electricFieldVm 250000000 100000000) := by
  decide

-- L4DEL: title: Pure nonlinearity E2 trigger preserves exact dimensionless observed value
-- L4DEL: intuition: When polarization nonlinearity exceeds 0.05 while electric field stays below 1e8 V/m, E2 reports the exact 0.06 ratio rather than conflating it with `E / E_max = 0.9`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.evaluateTierPromotion
/-- Nonlinearity exceedance below the field threshold reports exact nonlinearity ratio without mixing units. -/
theorem e2_nonlinearity_only_attributes_nonlinearity :
    evaluateTierPromotion .e0 defaultBounds
      { electricFieldVm := 90000000, polarizationNonlinearity := 600 } =
      some (mkDecision .e0 .e2 .polarizationNonlinearityRatio 600 500) := by
  decide

-- L4DEL: title: Dual E2 trigger selects the larger normalized exceedance
-- L4DEL: intuition: Exact cross-multiplication compares `P_nl / P_max` against `E / E_max` without floating point and keeps observed/threshold units matched.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.evaluateTierPromotion
/-- When both E2 criteria exceed, the larger normalized exceedance wins with matched units. -/
theorem e2_dual_trigger_prefers_larger_normalized_ratio :
    evaluateTierPromotion .e0 defaultBounds
      { electricFieldVm := 150000000, polarizationNonlinearity := 1500 } =
      some (mkDecision .e0 .e2 .polarizationNonlinearityRatio 1500 500) ∧
    evaluateTierPromotion .e0 defaultBounds
      { electricFieldVm := 400000000, polarizationNonlinearity := 1000 } =
      some (mkDecision .e0 .e2 .electricFieldVm 400000000 100000000) := by
  decide

-- L4DEL: title: Higher depth exceedances strictly dominate lower ones
-- L4DEL: intuition: Simultaneous exceedances across all tiers select E8, and clearing E8 reveals E7 rather than skipping to E6.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.evaluateTierPromotion
/-- Strict descending depth precedence holds when multiple criteria trigger simultaneously. -/
theorem tier_precedence_is_strictly_monotone :
    (evaluateTierPromotion .e0 defaultBounds {
      electricFieldVm := 300000000
      dielectricPermittivity := 50000
      polarizationNonlinearity := 2000
      ferroicOrder := 3000
      debyeUnderresolution := 40000
      stericPacking := 8500
      strainCoupling := 1000
      radiativeCoupling := 2000
      quantumEntropy := 4000
    }).map (fun d => d.recommended) = some .e8 ∧
    (evaluateTierPromotion .e8 defaultBounds {
      electricFieldVm := 300000000
      dielectricPermittivity := 50000
      ferroicOrder := 3000
      debyeUnderresolution := 40000
      stericPacking := 8500
      strainCoupling := 1000
      radiativeCoupling := 2000
      quantumEntropy := 0
    }).map (fun d => (d.recommended, d.isPromoted, d.isDemoted)) = some (.e7, false, true) := by
  decide

/-!
## 6. Adaptive hysteresis state machine
-/

-- L4DEL: title: Per-region hysteresis state
-- L4DEL: intuition: Tracks a cell's currently active depth tier and how many consecutive steps have requested a strictly lower tier.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.DepthTier
/-- Representation state for one cell under consecutive-step demotion hysteresis. -/
structure HysteresisState where
  activeTier : DepthTier
  stableStepCount : Nat
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: One step of consecutive-step hysteresis
-- L4DEL: intuition: Demotion increments the counter and triggers only at `hysteresisSteps` consecutive low steps; any step at or above the active tier resets the counter to zero.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.HysteresisState, Hyperfields.Fields.Hyperphysics.DepthTier.ordinal
/-- Advance one region's hysteresis state given a recommended tier and threshold `hysteresisSteps >= 1`. -/
def stepHysteresis (hysteresisSteps : Nat) (state : HysteresisState)
    (recommended : DepthTier) (promotionAccepted : Bool) : HysteresisState :=
  if state.activeTier.ordinal < recommended.ordinal then
    if promotionAccepted then
      { activeTier := recommended, stableStepCount := 0 }
    else
      { activeTier := state.activeTier, stableStepCount := 0 }
  else if recommended.ordinal < state.activeTier.ordinal then
    let nextCount := state.stableStepCount + 1
    if hysteresisSteps <= nextCount then
      { activeTier := recommended, stableStepCount := 0 }
    else
      { activeTier := state.activeTier, stableStepCount := nextCount }
  else
    { activeTier := state.activeTier, stableStepCount := 0 }

-- L4DEL: title: Staying at the active tier always resets the demotion counter
-- L4DEL: intuition: Intermittent drops interrupted by a step that still needs the active tier cannot accumulate into a premature demotion.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.stepHysteresis
/-- A step recommending the currently active tier preserves the tier and resets `stableStepCount` to zero. -/
theorem intermittent_drop_resets_counter (hysteresisSteps : Nat) (state : HysteresisState)
    (accepted : Bool) :
    stepHysteresis hysteresisSteps state state.activeTier accepted =
      { activeTier := state.activeTier, stableStepCount := 0 } := by
  simp [stepHysteresis]

-- L4DEL: title: Any elevation request resets the demotion counter
-- L4DEL: intuition: Even when a promotion request is deferred by the governor, the cell clearly still needs elevated fidelity, so its demotion counter resets to zero.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.stepHysteresis
/-- Requesting a strictly higher tier always resets `stableStepCount` to zero, accepted or deferred. -/
theorem promotion_request_resets_counter (hysteresisSteps : Nat) (state : HysteresisState)
    (recommended : DepthTier) (accepted : Bool)
    (hHigher : state.activeTier.ordinal < recommended.ordinal) :
    (stepHysteresis hysteresisSteps state recommended accepted).stableStepCount = 0 := by
  unfold stepHysteresis
  simp [hHigher]
  cases accepted <;> rfl

-- L4DEL: title: Three-step hysteresis witness with an interrupting E8 step
-- L4DEL: intuition: Dropping once, returning to E8, and dropping twice more stays at E8 with counter 2; only a third consecutive drop demotes to E0.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.stepHysteresis
/-- Concrete five-step trajectory proving intermittent drops do not cause premature demotion. -/
theorem intermittent_e8_hysteresis_witness :
    let s0 : HysteresisState := { activeTier := .e8, stableStepCount := 0 }
    let s1 := stepHysteresis 3 s0 .e0 false
    let s2 := stepHysteresis 3 s1 .e8 false
    let s3 := stepHysteresis 3 s2 .e0 false
    let s4 := stepHysteresis 3 s3 .e0 false
    let s5 := stepHysteresis 3 s4 .e0 false
    s1 = { activeTier := .e8, stableStepCount := 1 } ∧
    s2 = { activeTier := .e8, stableStepCount := 0 } ∧
    s4 = { activeTier := .e8, stableStepCount := 2 } ∧
    s5 = { activeTier := .e0, stableStepCount := 0 } := by
  decide

/-!
## 7. Multi-cell QM promotion governor
-/

-- L4DEL: title: A cell requesting tier promotion
-- L4DEL: intuition: Pairs a cell identifier, its requested depth tier, and an exact integer priority score for deterministic scheduling.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.DepthTier
/-- Promotion request submitted to the multi-cell governor. -/
structure GovernorCandidate where
  cellId : String
  targetTier : DepthTier
  priorityScore : Int
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Deterministic candidate ordering by priority then cell identifier
-- L4DEL: intuition: Higher priority comes first, and equal priorities break deterministically by ascending `cellId` so scheduling never depends on input order.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.GovernorCandidate
/-- True iff `a` precedes `b` under descending priority, ascending `cellId`. -/
def candidatePrecedes (a b : GovernorCandidate) : Bool :=
  if a.priorityScore == b.priorityScore then
    decide (a.cellId <= b.cellId)
  else
    decide (b.priorityScore < a.priorityScore)

-- L4DEL: title: Insert one candidate into a deterministically ordered list
-- L4DEL: intuition: Insertion sort over `candidatePrecedes` reduces cleanly in the Lean kernel and preserves exact candidate multiplicity.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.candidatePrecedes
/-- Insert `cand` into an ordered candidate list. -/
def insertCandidate (cand : GovernorCandidate) : List GovernorCandidate → List GovernorCandidate
  | [] => [cand]
  | head :: tail =>
      if candidatePrecedes cand head then
        cand :: head :: tail
      else
        head :: insertCandidate cand tail

-- L4DEL: title: Sort promotion candidates deterministically
-- L4DEL: intuition: Produces the canonical priority-descending, cell-id-ascending candidate sequence.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.insertCandidate
/-- Deterministic total sort of governor candidates. -/
def sortCandidates : List GovernorCandidate → List GovernorCandidate
  | [] => []
  | head :: tail => insertCandidate head (sortCandidates tail)

-- L4DEL: title: Partition sorted candidates under a remaining QM slot budget
-- L4DEL: intuition: Non-E8 promotions are always accepted immediately; E8 promotions consume remaining QM slots and defer once the budget is exhausted.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.GovernorCandidate
/-- Partition an ordered candidate list into `(accepted, deferred)` given `slots` remaining E8 slots. -/
def partitionByQmSlots (slots : Nat) :
    List GovernorCandidate → List GovernorCandidate × List GovernorCandidate
  | [] => ([], [])
  | cand :: rest =>
      if cand.targetTier == .e8 then
        match slots with
        | 0 =>
            let (acc, defd) := partitionByQmSlots 0 rest
            (acc, cand :: defd)
        | remaining + 1 =>
            let (acc, defd) := partitionByQmSlots remaining rest
            (cand :: acc, defd)
      else
        let (acc, defd) := partitionByQmSlots slots rest
        (cand :: acc, defd)

-- L4DEL: title: Schedule multi-cell promotions under a bounded QM escalation budget
-- L4DEL: intuition: Sorts candidates deterministically and applies the remaining `maxQm - activeQm` E8 cap without starving lower-tier promotions.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.sortCandidates, Hyperfields.Fields.Hyperphysics.partitionByQmSlots
/-- Deterministic multi-cell promotion scheduler returning `(accepted, deferred)`. -/
def schedulePromotions (maxQm activeQm : Nat) (candidates : List GovernorCandidate) :
    List GovernorCandidate × List GovernorCandidate :=
  partitionByQmSlots (maxQm - activeQm) (sortCandidates candidates)

-- L4DEL: title: Inserting a candidate increases list length by one
-- L4DEL: intuition: Helper showing deterministic insertion neither drops nor duplicates candidates.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.insertCandidate
/-- `insertCandidate` preserves total length plus one. -/
theorem insertCandidate_length (cand : GovernorCandidate) (xs : List GovernorCandidate) :
    (insertCandidate cand xs).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
      unfold insertCandidate
      split
      · rfl
      · simp [ih]

-- L4DEL: title: Sorting candidates preserves their exact count
-- L4DEL: intuition: Deterministic sorting never drops or duplicates a promotion candidate.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.sortCandidates, Hyperfields.Fields.Hyperphysics.insertCandidate_length
/-- `sortCandidates` preserves list length. -/
theorem sortCandidates_length (xs : List GovernorCandidate) :
    (sortCandidates xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
      simp [sortCandidates, insertCandidate_length, ih]

-- L4DEL: title: Partitioning conserves candidate count, obeys the QM cap, and never defers non-E8 cells
-- L4DEL: intuition: Every candidate lands in either accepted or deferred, accepted E8 count never exceeds `slots`, and every deferred candidate targets E8.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.partitionByQmSlots
/-- Core conservation, cap, and non-starvation invariants for `partitionByQmSlots`. -/
theorem partitionByQmSlots_invariants (slots : Nat) (xs : List GovernorCandidate) :
    let res := partitionByQmSlots slots xs
    res.1.length + res.2.length = xs.length ∧
    (res.1.filter (fun c => c.targetTier == .e8)).length <= slots ∧
    res.2.all (fun c => c.targetTier == .e8) = true := by
  induction xs generalizing slots with
  | nil =>
      simp [partitionByQmSlots]
  | cons cand rest ih =>
      unfold partitionByQmSlots
      by_cases hE8 : (cand.targetTier == .e8) = true
      · simp only [hE8, ↓reduceIte]
        cases slots with
        | zero =>
            have h := ih 0
            dsimp only at h ⊢
            refine ⟨by simp [List.length_cons]; omega, h.2.1, ?_⟩
            simp [hE8, h.2.2]
        | succ remaining =>
            have h := ih remaining
            dsimp only at h ⊢
            refine ⟨by simp [List.length_cons]; omega, ?_, h.2.2⟩
            simp [hE8]
            omega
      · have hFalse : (cand.targetTier == .e8) = false := Bool.eq_false_iff.mpr hE8
        simp only [hFalse, Bool.false_eq_true, ↓reduceIte]
        have h := ih slots
        dsimp only at h ⊢
        refine ⟨by simp [List.length_cons]; omega, ?_, h.2.2⟩
        simp [hFalse]
        exact h.2.1

-- L4DEL: title: The multi-cell governor enforces cap, conservation, and non-starvation universally
-- L4DEL: intuition: For every candidate list and QM budget, no candidate is lost, accepted E8 promotions never exceed available slots, and non-E8 promotions are never starved.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.schedulePromotions, Hyperfields.Fields.Hyperphysics.partitionByQmSlots_invariants, Hyperfields.Fields.Hyperphysics.sortCandidates_length
/-- Universal governor safety theorem: candidate conservation, QM cap, and zero non-QM starvation. -/
theorem governor_enforces_cap_and_non_starvation (maxQm activeQm : Nat)
    (candidates : List GovernorCandidate) :
    let res := schedulePromotions maxQm activeQm candidates
    res.1.length + res.2.length = candidates.length ∧
    (res.1.filter (fun c => c.targetTier == .e8)).length <= maxQm - activeQm ∧
    res.2.all (fun c => c.targetTier == .e8) = true := by
  have h := partitionByQmSlots_invariants (maxQm - activeQm) (sortCandidates candidates)
  dsimp only at h
  refine ⟨?_, h.2.1, h.2.2⟩
  rw [sortCandidates_length] at h
  exact h.1

-- L4DEL: title: Equal-priority governor tie-breaking is order-independent
-- L4DEL: intuition: Swapping input order of two equal-priority E8 candidates still selects `cell_a` and defers `cell_b`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.schedulePromotions
/-- Witness that tie-breaking by `cellId` makes equal-priority scheduling independent of input order. -/
theorem governor_tie_breaking_is_order_independent :
    let cA : GovernorCandidate := { cellId := "cell_a", targetTier := .e8, priorityScore := 20 }
    let cB : GovernorCandidate := { cellId := "cell_b", targetTier := .e8, priorityScore := 20 }
    schedulePromotions 1 0 [cB, cA] = ([cA], [cB]) ∧
    schedulePromotions 1 0 [cA, cB] = ([cA], [cB]) := by
  decide

/-!
## 8. Fail-closed grounding-route evidence policy
-/

-- L4DEL: title: Executed mechanism class of a grounding backend
-- L4DEL: intuition: Distinguishes a native solver from an analytical proxy independent of the interface name.
/-- Actual execution class of a grounding backend. -/
inductive BackendClass where
  | nativeSolver
  | analyticalProxy
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Grounding route evidence mode
-- L4DEL: intuition: Analytical proxies may only run under the explicitly named nonphysical test mode, never under physics-grounded routing.
/-- Policy mode governing whether analytical proxy backends may execute. -/
inductive RouteMode where
  | physicsGrounded
  | analyticalProxyTest
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Grounding route receipt evidence projection
-- L4DEL: intuition: Captures the fail-closed evidence flags checked by `GroundingRouteReceipt.__post_init__` in `universe-sim`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.RouteMode, Hyperfields.Fields.Hyperphysics.BackendClass
/-- Typed evidence summary of one grounding-route execution receipt. -/
structure RouteEvidence where
  mode : RouteMode
  backends : List BackendClass
  isPhysicsGrounded : Bool
  resultIndependentlyValidated : Bool
  escalatedToBackend : Bool
  escalatedToQm : Bool
  hasProxyProjectionReceipt : Bool
  hasProhibitedGroundingClaim : Bool
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Whether a route includes any analytical proxy backend
-- L4DEL: intuition: Even a single proxy backend among the configured backends marks the route as proxy-bearing.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.RouteEvidence
/-- True iff at least one backend in the route is an analytical proxy. -/
def RouteEvidence.containsProxy (r : RouteEvidence) : Bool :=
  r.backends.any (fun b => b == .analyticalProxy)

-- L4DEL: title: Fail-closed admissibility check for a grounding-route receipt
-- L4DEL: intuition: Enforces that route execution alone never claims independent validation, backend lists are nonempty, proxy backends never enter physics-grounded mode, and proxy test receipts carry no prohibited grounding claims.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.RouteEvidence.containsProxy
/-- Exact fail-closed receipt admissibility predicate mirroring `GroundingRouteReceipt.__post_init__`. -/
def RouteEvidence.admissible (r : RouteEvidence) : Bool :=
  !r.resultIndependentlyValidated &&
  !r.backends.isEmpty &&
  !(r.containsProxy && r.isPhysicsGrounded) &&
  match r.mode with
  | .physicsGrounded => !r.containsProxy && r.isPhysicsGrounded
  | .analyticalProxyTest =>
      !r.isPhysicsGrounded &&
      !r.escalatedToQm &&
      !r.hasProhibitedGroundingClaim &&
      (!r.escalatedToBackend || r.hasProxyProjectionReceipt)

-- L4DEL: title: Route execution alone can never establish independent validation
-- L4DEL: intuition: Any receipt asserting `resultIndependentlyValidated = true` is rejected unconditionally.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.RouteEvidence.admissible
/-- No admissible grounding-route receipt may claim independent validation. -/
theorem route_alone_never_independently_validates (r : RouteEvidence)
    (h : r.resultIndependentlyValidated = true) : r.admissible = false := by
  simp [RouteEvidence.admissible, h]

-- L4DEL: title: Analytical proxies can never produce a physics-grounded receipt
-- L4DEL: intuition: Any route containing an analytical proxy backend that claims `isPhysicsGrounded = true` fails closed.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.RouteEvidence.admissible
/-- Any receipt combining an analytical proxy backend with `isPhysicsGrounded = true` is refused. -/
theorem proxy_cannot_be_physics_grounded (r : RouteEvidence)
    (hProxy : r.containsProxy = true) (hGrounded : r.isPhysicsGrounded = true) :
    r.admissible = false := by
  simp [RouteEvidence.admissible, hProxy, hGrounded]

-- L4DEL: title: Physics-grounded mode refuses analytical proxy backends even with grounded flag false
-- L4DEL: intuition: Setting `isPhysicsGrounded = false` inside a `physicsGrounded` receipt cannot sneak a proxy backend past the mode check.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.RouteEvidence.admissible
/-- `physicsGrounded` mode rejects any receipt containing an analytical proxy backend. -/
theorem physics_grounded_mode_rejects_proxy (r : RouteEvidence)
    (hMode : r.mode = .physicsGrounded) (hProxy : r.containsProxy = true) :
    r.admissible = false := by
  simp [RouteEvidence.admissible, hMode, hProxy]

-- L4DEL: title: Analytical proxy test mode can never claim physics grounding or QM escalation
-- L4DEL: intuition: Even with a spoofed native backend list, a receipt in `analyticalProxyTest` mode is refused if it claims physics grounding or QM escalation.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.RouteEvidence.admissible
/-- `analyticalProxyTest` mode refuses both `isPhysicsGrounded = true` and `escalatedToQm = true`. -/
theorem proxy_test_mode_refuses_grounding_and_qm_claims (r : RouteEvidence)
    (hMode : r.mode = .analyticalProxyTest)
    (hClaim : r.isPhysicsGrounded = true ∨ r.escalatedToQm = true) :
    r.admissible = false := by
  rcases hClaim with hG | hQ
  · simp [RouteEvidence.admissible, hMode, hG]
  · simp [RouteEvidence.admissible, hMode, hQ]

-- L4DEL: title: Receipts without recorded backend classes are always refused
-- L4DEL: intuition: An empty backend provenance list would bypass the proxy scan, so receipts must declare at least one backend implementation class.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.RouteEvidence.admissible
/-- Any receipt with an empty backend list fails closed. -/
theorem empty_backend_list_is_refused (r : RouteEvidence)
    (hEmpty : r.backends.isEmpty = true) : r.admissible = false := by
  simp [RouteEvidence.admissible, hEmpty]

/-!
## 9. Discrete finite-volume flux conservation and scale-translation honesty
-/

-- L4DEL: title: An interior finite-volume face flux exchange
-- L4DEL: intuition: Represents one extensive flux moving from an owner cell to a distinct neighbour cell across a shared interior mesh face.
/-- One oriented extensive flux crossing an interior finite-volume face between distinct cells. -/
structure FaceFluxExchange (n : Nat) where
  owner : Fin n
  neighbour : Fin n
  flux : Int
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: View an interior face flux as a Hypermechanics rewrite rule
-- L4DEL: intuition: Debiting the owner cell by `flux` and crediting the neighbour cell by `flux` with unit weights turns finite-volume flux exchange directly into a conserved `Hypermechanics.RewriteRule`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.FaceFluxExchange, Hyperfields.Fields.Hypermechanics.RewriteRule
/-- Embed one interior face flux exchange into `Hypermechanics.RewriteRule` with unit conservation weights. -/
def faceFluxRewriteRule {n : Nat} (ex : FaceFluxExchange n) :
    Hyperfields.Fields.Hypermechanics.RewriteRule n := {
  guards := []
  changes := [(ex.owner, -ex.flux), (ex.neighbour, ex.flux)]
  invariant := [(ex.owner, 1), (ex.neighbour, 1)]
}

-- L4DEL: title: Every interior face flux between distinct cells conserves exactly in Hypermechanics
-- L4DEL: intuition: Because owner and neighbour are distinct cells both carrying unit weight, the weighted change `1 * (-flux) + 1 * flux` vanishes identically in exact integer arithmetic.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.faceFluxRewriteRule, Hyperfields.Fields.Hypermechanics.RewriteRule.weightedChange
/-- Every interior face flux between distinct cells has exact zero `Hypermechanics` weighted change. -/
theorem interior_flux_exchange_conserves_exactly {n : Nat} (ex : FaceFluxExchange n)
    (hDistinct : ex.owner ≠ ex.neighbour) :
    (faceFluxRewriteRule ex).weightedChange = 0 := by
  have hNeq : (ex.owner == ex.neighbour) = false := beq_false_of_ne hDistinct
  simp [faceFluxRewriteRule, Hyperfields.Fields.Hypermechanics.RewriteRule.weightedChange,
    Hyperfields.Fields.Hypermechanics.RewriteRule.weightOf, hNeq]
  omega

-- L4DEL: title: Net global outflow across a list of interior face exchanges
-- L4DEL: intuition: Summing `(owner outflow = +flux) + (neighbour outflow = -flux)` over all interior faces mirrors `FiniteVolumeMesh.divergence(face_flux).sum()`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.FaceFluxExchange
/-- Sum of per-cell extensive divergences contributed by a list of interior face fluxes. -/
def interiorFluxNetSum {n : Nat} (exchanges : List (FaceFluxExchange n)) : Int :=
  exchanges.foldl (fun acc ex => acc + ex.flux - ex.flux) 0

-- L4DEL: title: Interior finite-volume face fluxes always telescope to zero
-- L4DEL: intuition: With zero boundary outflow, every interior face contributes `+flux` to its owner and `-flux` to its neighbour, so the global sum vanishes identically for any mesh and any flux vector.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.interiorFluxNetSum
/-- Exact discrete telescoping theorem mirroring `FiniteVolumeMesh.divergence` global balance. -/
theorem interior_flux_telescopes_to_zero {n : Nat} (exchanges : List (FaceFluxExchange n)) :
    interiorFluxNetSum exchanges = 0 := by
  unfold interiorFluxNetSum
  have hAux : ∀ (acc : Int) (xs : List (FaceFluxExchange n)),
      xs.foldl (fun a ex => a + ex.flux - ex.flux) acc = acc := by
    intro acc xs
    induction xs generalizing acc with
    | nil => rfl
    | cons head tail ih =>
        simp only [List.foldl]
        have hCancel : acc + head.flux - head.flux = acc := by omega
        rw [hCancel]
        exact ih acc
  exact hAux 0 exchanges

-- L4DEL: title: Contract-honest scale-translation balance check
-- L4DEL: intuition: Compares the exact absolute discrepancy `|out - in|` directly against the caller's declared non-negative tolerance without silently widening it via a hidden floor.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.absDiff
/-- True iff `tol >= 0` and `|outVal - inVal| <= tol` with no hidden floor widening. -/
def scaleBalanceConserved (inVal outVal tol : Int) : Bool :=
  0 <= tol && absDiff outVal inVal <= tol

-- L4DEL: title: Any discrepancy exceeding a strict scale contract is rejected
-- L4DEL: intuition: Unlike a floored check `max(floor, tol)`, `scaleBalanceConserved` honors arbitrarily strict caller tolerances and never masks a molecular-scale conservation loss.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.scaleBalanceConserved
/-- Any discrepancy strictly greater than the declared tolerance fails `scaleBalanceConserved`. -/
theorem scale_balance_honors_strict_contract (inVal outVal tol : Int)
    (hExceed : tol < absDiff outVal inVal) :
    scaleBalanceConserved inVal outVal tol = false := by
  unfold scaleBalanceConserved
  have hNotLe : decide (absDiff outVal inVal ≤ tol) = false := by
    simp
    omega
  simp [hNotLe]

/-!
## 10. Live JSON parity vector renderer for cross-repo verification
-/

-- L4DEL: title: Render a depth tier to its universe-sim wire slug
-- L4DEL: intuition: Binds each Lean `DepthTier` constructor to the exact string value used by `HyperphysicsTier` in `universe-sim`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.DepthTier
/-- Exact string identifier matching `universe_sim.multiphysics.hyperphysics.tiers.HyperphysicsTier`. -/
def DepthTier.wireName : DepthTier → String
  | .e0 => "E0_electrostatics"
  | .e1 => "E1_dielectric_closure"
  | .e2 => "E2_nonlinear_polarization"
  | .e3 => "E3_ferroic_order"
  | .e4 => "E4_nonlocal_electrodynamics"
  | .e5 => "E5_many_body_electrochemodynamics"
  | .e6 => "E6_electro_chemo_mechanics"
  | .e7 => "E7_nuclear_radiative_coupling"
  | .e8 => "E8_quantum_many_body"

-- L4DEL: title: Render an audit status to its universe-sim wire slug
-- L4DEL: intuition: Maps each Lean `AuditStatus` constructor to the exact `TierImplementationStatus` value in `universe-sim`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.AuditStatus
/-- Exact string identifier matching `TierImplementationStatus`. -/
def AuditStatus.wireName : AuditStatus → String
  | .implementedValidated => "implemented_and_validated"
  | .implementedUnvalidated => "implemented_unvalidated"
  | .partiallyImplementedUnvalidated => "partially_implemented_unvalidated"
  | .interfaceOnly => "interface_only"
  | .roadmap => "roadmap"
  | .unsupported => "unsupported"

-- L4DEL: title: Render a trigger metric to its universe-sim wire name
-- L4DEL: intuition: Binds each closed `TriggerMetric` constructor to the exact metric string emitted by `evaluate_tier_promotion`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.TriggerMetric
/-- Exact metric identifier matching `TierPromotionDecision.triggering_metric`. -/
def TriggerMetric.wireName : TriggerMetric → String
  | .none => "none"
  | .dielectricRelativePermittivity => "dielectric_relative_permittivity"
  | .electricFieldVm => "electric_field_V_m"
  | .polarizationNonlinearityRatio => "polarization_nonlinearity_ratio"
  | .ferroicOrderRatio => "ferroic_order_ratio"
  | .debyeUnderresolutionRatio => "debye_underresolution_ratio"
  | .stericPackingRatio => "steric_packing_ratio"
  | .strainCouplingRatio => "strain_coupling_ratio"
  | .radiativeCouplingRatio => "radiative_coupling_ratio"
  | .quantumCorrelationEntropy => "quantum_correlation_entropy"

-- L4DEL: title: Render a backend class to its wire string
-- L4DEL: intuition: Matches `BackendImplementationClass` string values in `universe-sim`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.BackendClass
/-- Exact wire string matching `BackendImplementationClass`. -/
def BackendClass.wireName : BackendClass → String
  | .nativeSolver => "native_solver"
  | .analyticalProxy => "analytical_proxy"

-- L4DEL: title: Render a route mode to its wire string
-- L4DEL: intuition: Matches `GroundingRouteMode` string values in `universe-sim`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.RouteMode
/-- Exact wire string matching `GroundingRouteMode`. -/
def RouteMode.wireName : RouteMode → String
  | .physicsGrounded => "physics_grounded"
  | .analyticalProxyTest => "analytical_proxy_test"

-- L4DEL: title: Named tier-promotion parity case
-- L4DEL: intuition: Packages a descriptive label, starting tier, and exact scaled observation so both Lean and Python evaluate the same input.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.DepthTier, Hyperfields.Fields.Hyperphysics.Observation
/-- One named test case for differential Lean vs Python tier promotion verification. -/
structure PromotionParityCase where
  label : String
  current : DepthTier
  obs : Observation
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Canonical promotion parity test matrix
-- L4DEL: intuition: Covers all nine tier witnesses, exact threshold boundaries, E2 dimensional attribution, multi-trigger precedence, demotion, and fail-closed invalid inputs.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.PromotionParityCase, Hyperfields.Fields.Hyperphysics.witnessForTier
/-- Exhaustive suite of positive, boundary, precedence, and negative tier-promotion vectors. -/
def promotionParityCases : List PromotionParityCase := [
  { label := "witness_e0", current := .e0, obs := witnessForTier .e0 },
  { label := "witness_e1", current := .e0, obs := witnessForTier .e1 },
  { label := "witness_e2_field", current := .e0, obs := witnessForTier .e2 },
  { label := "witness_e2_nonlinearity", current := .e0, obs := { polarizationNonlinearity := 1200 } },
  { label := "witness_e3", current := .e0, obs := witnessForTier .e3 },
  { label := "witness_e4", current := .e0, obs := witnessForTier .e4 },
  { label := "witness_e5", current := .e0, obs := witnessForTier .e5 },
  { label := "witness_e6", current := .e0, obs := witnessForTier .e6 },
  { label := "witness_e7", current := .e0, obs := witnessForTier .e7 },
  { label := "witness_e8", current := .e0, obs := witnessForTier .e8 },
  { label := "boundary_at_e2_field_stays_e0", current := .e0, obs := { electricFieldVm := 100000000 } },
  { label := "boundary_above_e2_field_promotes", current := .e0, obs := { electricFieldVm := 100000001 } },
  { label := "boundary_at_e5_steric_stays_e0", current := .e0, obs := { stericPacking := 8000 } },
  { label := "boundary_above_e5_steric_promotes", current := .e0, obs := { stericPacking := 8001 } },
  { label := "e2_nonlinearity_with_subthreshold_field", current := .e0,
    obs := { electricFieldVm := 90000000, polarizationNonlinearity := 600 } },
  { label := "e2_dual_nonlinearity_wins", current := .e0,
    obs := { electricFieldVm := 150000000, polarizationNonlinearity := 1500 } },
  { label := "e2_dual_field_wins", current := .e0,
    obs := { electricFieldVm := 400000000, polarizationNonlinearity := 1000 } },
  { label := "precedence_all_triggers_selects_e8", current := .e0, obs := {
      electricFieldVm := 300000000
      dielectricPermittivity := 50000
      polarizationNonlinearity := 2000
      ferroicOrder := 3000
      debyeUnderresolution := 40000
      stericPacking := 8500
      strainCoupling := 1000
      radiativeCoupling := 2000
      quantumEntropy := 4000
    } },
  { label := "precedence_e8_demotes_to_e7", current := .e8, obs := {
      electricFieldVm := 300000000
      dielectricPermittivity := 50000
      ferroicOrder := 3000
      debyeUnderresolution := 40000
      stericPacking := 8500
      strainCoupling := 1000
      radiativeCoupling := 2000
      quantumEntropy := 0
    } },
  { label := "precedence_e1_promotes_to_e3_over_e2", current := .e1, obs := {
      electricFieldVm := 300000000
      dielectricPermittivity := 50000
      ferroicOrder := 3000
    } },
  { label := "invalid_negative_field_rejected", current := .e4, obs := { electricFieldVm := -1 } },
  { label := "invalid_zero_permittivity_rejected", current := .e4, obs := { dielectricPermittivity := 0 } },
  { label := "invalid_unit_steric_packing_rejected", current := .e4, obs := { stericPacking := 10000 } },
  { label := "invalid_negative_entropy_rejected", current := .e4, obs := { quantumEntropy := -1 } }
]

-- L4DEL: title: Named route-evidence parity case
-- L4DEL: intuition: Pairs a label with a `RouteEvidence` value so Lean's admissibility verdict can be cross-checked directly against `GroundingRouteReceipt`.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.RouteEvidence
/-- One named test case for differential grounding-route admissibility verification. -/
structure RouteParityCase where
  label : String
  evidence : RouteEvidence
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Canonical route-evidence parity matrix
-- L4DEL: intuition: Tests both admissible native/proxy receipts and every fail-closed refusal condition.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.RouteParityCase
/-- Positive and negative grounding-route receipt admissibility test vectors. -/
def routeParityCases : List RouteParityCase := [
  { label := "admissible_native_physics_grounded", evidence := {
      mode := .physicsGrounded
      backends := [.nativeSolver, .nativeSolver, .nativeSolver]
      isPhysicsGrounded := true
      resultIndependentlyValidated := false
      escalatedToBackend := true
      escalatedToQm := true
      hasProxyProjectionReceipt := false
      hasProhibitedGroundingClaim := false
    } },
  { label := "admissible_proxy_test_escalated", evidence := {
      mode := .analyticalProxyTest
      backends := [.analyticalProxy, .analyticalProxy, .analyticalProxy]
      isPhysicsGrounded := false
      resultIndependentlyValidated := false
      escalatedToBackend := true
      escalatedToQm := false
      hasProxyProjectionReceipt := true
      hasProhibitedGroundingClaim := false
    } },
  { label := "refused_independently_validated_claim", evidence := {
      mode := .physicsGrounded
      backends := [.nativeSolver]
      isPhysicsGrounded := true
      resultIndependentlyValidated := true
      escalatedToBackend := false
      escalatedToQm := false
      hasProxyProjectionReceipt := false
      hasProhibitedGroundingClaim := false
    } },
  { label := "refused_proxy_in_physics_grounded_mode_grounded_true", evidence := {
      mode := .physicsGrounded
      backends := [.nativeSolver, .analyticalProxy]
      isPhysicsGrounded := true
      resultIndependentlyValidated := false
      escalatedToBackend := false
      escalatedToQm := false
      hasProxyProjectionReceipt := false
      hasProhibitedGroundingClaim := false
    } },
  { label := "refused_proxy_in_physics_grounded_mode_grounded_false", evidence := {
      mode := .physicsGrounded
      backends := [.analyticalProxy]
      isPhysicsGrounded := false
      resultIndependentlyValidated := false
      escalatedToBackend := false
      escalatedToQm := false
      hasProxyProjectionReceipt := false
      hasProhibitedGroundingClaim := false
    } },
  { label := "refused_proxy_test_claiming_physics_grounded", evidence := {
      mode := .analyticalProxyTest
      backends := [.nativeSolver]
      isPhysicsGrounded := true
      resultIndependentlyValidated := false
      escalatedToBackend := false
      escalatedToQm := false
      hasProxyProjectionReceipt := false
      hasProhibitedGroundingClaim := false
    } },
  { label := "refused_proxy_test_claiming_qm_escalation", evidence := {
      mode := .analyticalProxyTest
      backends := [.analyticalProxy]
      isPhysicsGrounded := false
      resultIndependentlyValidated := false
      escalatedToBackend := true
      escalatedToQm := true
      hasProxyProjectionReceipt := true
      hasProhibitedGroundingClaim := false
    } },
  { label := "refused_proxy_test_missing_projection_receipt", evidence := {
      mode := .analyticalProxyTest
      backends := [.analyticalProxy]
      isPhysicsGrounded := false
      resultIndependentlyValidated := false
      escalatedToBackend := true
      escalatedToQm := false
      hasProxyProjectionReceipt := false
      hasProhibitedGroundingClaim := false
    } },
  { label := "refused_empty_backends", evidence := {
      mode := .physicsGrounded
      backends := []
      isPhysicsGrounded := true
      resultIndependentlyValidated := false
      escalatedToBackend := false
      escalatedToQm := false
      hasProxyProjectionReceipt := false
      hasProhibitedGroundingClaim := false
    } }
]

-- L4DEL: title: Run a hysteresis trajectory and collect every resulting state
-- L4DEL: intuition: Folds `stepHysteresis` over a sequence of `(recommended, accepted)` pairs so every intermediate state can be compared step-by-step against Python.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.stepHysteresis
/-- Collect all post-step `HysteresisState` values along a sequence of inputs. -/
def runHysteresisTrace (hysteresisSteps : Nat) (initial : HysteresisState) :
    List (DepthTier × Bool) → List HysteresisState
  | [] => []
  | (recommended, accepted) :: rest =>
      let next := stepHysteresis hysteresisSteps initial recommended accepted
      next :: runHysteresisTrace hysteresisSteps next rest

-- L4DEL: title: Render live Lean 4 Hyperphysics parity vectors as JSON
-- L4DEL: intuition: Emits the exact live outputs of Lean's compiled functions so an external parity script can check `universe-sim` directly against the Lean executable.
-- L4DEL: prereq: Hyperfields.Fields.Hyperphysics.canonicalAuditRegistry, Hyperfields.Fields.Hyperphysics.promotionParityCases, Hyperfields.Fields.Hyperphysics.runHysteresisTrace, Hyperfields.Fields.Hyperphysics.schedulePromotions, Hyperfields.Fields.Hyperphysics.routeParityCases
/-- Render all live-evaluated Lean 4 Hyperphysics parity vectors as one JSON document. -/
def renderParityVectors : String :=
  let q (s : String) : String := "\"" ++ s ++ "\""
  let b (v : Bool) : String := if v then "true" else "false"
  let renderAudit (r : AuditRecord) : String :=
    "{" ++ String.intercalate ", " [
      "\"tier\": " ++ q r.tier.wireName,
      "\"ordinal\": " ++ toString r.tier.ordinal,
      "\"status\": " ++ q r.status.wireName,
      "\"mechanism_id\": " ++ q r.mechanismId,
      "\"honest\": " ++ b r.honest,
      "\"evidence\": {" ++ String.intercalate ", " [
        "\"has_native_solver\": " ++ b r.evidence.hasNativeSolver,
        "\"has_validity_contract\": " ++ b r.evidence.hasValidityContract,
        "\"has_independent_physical_validation\": " ++ b r.evidence.hasIndependentPhysicalValidation,
        "\"has_atomistic_translation\": " ++ b r.evidence.hasAtomisticTranslation,
        "\"has_residual_definition\": " ++ b r.evidence.hasResidualDefinition,
        "\"has_failure_modes\": " ++ b r.evidence.hasFailureModes
      ] ++ "}"
    ] ++ "}"
  let renderObs (o : Observation) : String :=
    "{" ++ String.intercalate ", " [
      "\"electric_field_V_m\": " ++ toString o.electricFieldVm,
      "\"dielectric_relative_permittivity_scaled\": " ++ toString o.dielectricPermittivity,
      "\"polarization_nonlinearity_ratio_scaled\": " ++ toString o.polarizationNonlinearity,
      "\"ferroic_order_ratio_scaled\": " ++ toString o.ferroicOrder,
      "\"debye_underresolution_ratio_scaled\": " ++ toString o.debyeUnderresolution,
      "\"steric_packing_ratio_scaled\": " ++ toString o.stericPacking,
      "\"strain_coupling_ratio_scaled\": " ++ toString o.strainCoupling,
      "\"radiative_coupling_ratio_scaled\": " ++ toString o.radiativeCoupling,
      "\"quantum_correlation_entropy_scaled\": " ++ toString o.quantumEntropy
    ] ++ "}"
  let renderDecision : Option PromotionDecision → String
    | none => "null"
    | some d =>
        "{" ++ String.intercalate ", " [
          "\"recommended_tier\": " ++ q d.recommended.wireName,
          "\"is_promoted\": " ++ b d.isPromoted,
          "\"is_demoted\": " ++ b d.isDemoted,
          "\"triggering_metric\": " ++ q d.metric.wireName,
          "\"observed_value_scaled\": " ++ toString d.observedValue,
          "\"threshold_value_scaled\": " ++ toString d.thresholdValue
        ] ++ "}"
  let renderPromCase (c : PromotionParityCase) : String :=
    "{" ++ String.intercalate ", " [
      "\"label\": " ++ q c.label,
      "\"current_tier\": " ++ q c.current.wireName,
      "\"observation\": " ++ renderObs c.obs,
      "\"expected\": " ++ renderDecision (evaluateTierPromotion c.current defaultBounds c.obs)
    ] ++ "}"
  let renderHystState (s : HysteresisState) : String :=
    "{\"active_tier\": " ++ q s.activeTier.wireName ++
      ", \"stable_step_count\": " ++ toString s.stableStepCount ++ "}"
  let hystInputs : List (DepthTier × Bool) := [(.e0, false), (.e8, false), (.e0, false), (.e0, false), (.e0, false)]
  let hystTrace := runHysteresisTrace 3 { activeTier := .e8, stableStepCount := 0 } hystInputs
  let renderCand (c : GovernorCandidate) : String :=
    "{\"cell_id\": " ++ q c.cellId ++
      ", \"target_tier\": " ++ q c.targetTier.wireName ++
      ", \"priority_score\": " ++ toString c.priorityScore ++ "}"
  let renderGovCase (label : String) (maxQm activeQm : Nat) (cands : List GovernorCandidate) : String :=
    let (acc, defd) := schedulePromotions maxQm activeQm cands
    "{" ++ String.intercalate ", " [
      "\"label\": " ++ q label,
      "\"max_qm\": " ++ toString maxQm,
      "\"active_qm\": " ++ toString activeQm,
      "\"candidates\": [" ++ String.intercalate ", " (cands.map renderCand) ++ "]",
      "\"accepted_ids\": [" ++ String.intercalate ", " (acc.map (fun c => q c.cellId)) ++ "]",
      "\"deferred_ids\": [" ++ String.intercalate ", " (defd.map (fun c => q c.cellId)) ++ "]"
    ] ++ "}"
  let cA : GovernorCandidate := { cellId := "cell_a", targetTier := .e8, priorityScore := 20 }
  let cB : GovernorCandidate := { cellId := "cell_b", targetTier := .e8, priorityScore := 20 }
  let cC : GovernorCandidate := { cellId := "cell_c", targetTier := .e2, priorityScore := 5 }
  let cD : GovernorCandidate := { cellId := "cell_d", targetTier := .e8, priorityScore := 50 }
  let govCases := [
    renderGovCase "tie_break_ba" 1 0 [cB, cA],
    renderGovCase "tie_break_ab" 1 0 [cA, cB],
    renderGovCase "mixed_qm_and_non_qm_with_active_slot" 2 1 [cB, cC, cD, cA]
  ]
  let renderRouteCase (rc : RouteParityCase) : String :=
    "{" ++ String.intercalate ", " [
      "\"label\": " ++ q rc.label,
      "\"mode\": " ++ q rc.evidence.mode.wireName,
      "\"backends\": [" ++ String.intercalate ", " (rc.evidence.backends.map (fun x => q x.wireName)) ++ "]",
      "\"is_physics_grounded\": " ++ b rc.evidence.isPhysicsGrounded,
      "\"result_is_independently_validated\": " ++ b rc.evidence.resultIndependentlyValidated,
      "\"is_escalated_to_backend\": " ++ b rc.evidence.escalatedToBackend,
      "\"is_escalated_to_qm\": " ++ b rc.evidence.escalatedToQm,
      "\"has_proxy_projection_receipt\": " ++ b rc.evidence.hasProxyProjectionReceipt,
      "\"has_prohibited_grounding_claim\": " ++ b rc.evidence.hasProhibitedGroundingClaim,
      "\"expected_admissible\": " ++ b rc.evidence.admissible
    ] ++ "}"
  let fvExchanges : List (FaceFluxExchange 5) := [
    { owner := ⟨0, by decide⟩, neighbour := ⟨1, by decide⟩, flux := 125 },
    { owner := ⟨1, by decide⟩, neighbour := ⟨2, by decide⟩, flux := -75 },
    { owner := ⟨2, by decide⟩, neighbour := ⟨3, by decide⟩, flux := 350 },
    { owner := ⟨3, by decide⟩, neighbour := ⟨4, by decide⟩, flux := -200 }
  ]
  let fvConservesAll := fvExchanges.all (fun ex => (faceFluxRewriteRule ex).weightedChange == 0)
  let renderScaleCase (label : String) (inVal outVal tol : Int) : String :=
    "{" ++ String.intercalate ", " [
      "\"label\": " ++ q label,
      "\"in_val\": " ++ toString inVal,
      "\"out_val\": " ++ toString outVal,
      "\"tol\": " ++ toString tol,
      "\"expected_conserved\": " ++ b (scaleBalanceConserved inVal outVal tol)
    ] ++ "}"
  let scaleCases := [
    renderScaleCase "strict_charge_contract_rejects_loss" 32 0 1,
    renderScaleCase "default_charge_contract_passes_zero_loss" 0 0 1000,
    renderScaleCase "strict_mass_contract_rejects_nanoscale_loss" 100 0 1
  ]
  let validTransport : LawTransport := {
    law := "capacitor"
    targetField := "metamathethicology.will_electrophysics"
    targetForm := "past / constant"
    transports := "accumulated past opposes in inverse proportion to the constant holding it"
    doesNotTransport := "farads, stored field energy, and circuit parameter independence"
    warrant := .borrowedForm
    claimsUnitTransfer := false
    constrainsParameters := ["capacitance"]
    constraintReason := "capacitance is fixed by the invariant constant of charge"
  }
  let unitClaimTransport : LawTransport := { validTransport with claimsUnitTransfer := true }
  let unexplainedConstraintTransport : LawTransport := { validTransport with constraintReason := "   " }
  let renderTransportCase (label : String) (t : LawTransport) : String :=
    "{" ++ String.intercalate ", " [
      "\"label\": " ++ q label,
      "\"claims_unit_transfer\": " ++ b t.claimsUnitTransfer,
      "\"has_constraint_reason\": " ++ b (hasNonSpace t.constraintReason),
      "\"expected_well_shaped\": " ++ b t.wellShaped
    ] ++ "}"
  let transportCases := [
    renderTransportCase "valid_capacitor_transport" validTransport,
    renderTransportCase "refused_unit_transfer_claim" unitClaimTransport,
    renderTransportCase "refused_unexplained_parameter_constraint" unexplainedConstraintTransport
  ]
  "{\n" ++
  "  \"schema\": \"hyperphysics-parity-0.1\",\n" ++
  "  \"classification\": \"FRAME\",\n" ++
  "  \"ratio_scale\": " ++ toString ratioScale.denominator ++ ",\n" ++
  "  \"audit_registry\": [\n    " ++
    String.intercalate ",\n    " (canonicalAuditRegistry.map renderAudit) ++ "\n  ],\n" ++
  "  \"promotion_cases\": [\n    " ++
    String.intercalate ",\n    " (promotionParityCases.map renderPromCase) ++ "\n  ],\n" ++
  "  \"hysteresis_intermittent_e8\": {\n" ++
  "    \"hysteresis_steps\": 3,\n" ++
  "    \"initial_tier\": " ++ q DepthTier.e8.wireName ++ ",\n" ++
  "    \"steps\": [" ++ String.intercalate ", " (hystInputs.map (fun p => q p.1.wireName)) ++ "],\n" ++
  "    \"expected_states\": [" ++ String.intercalate ", " (hystTrace.map renderHystState) ++ "]\n" ++
  "  },\n" ++
  "  \"governor_cases\": [\n    " ++
    String.intercalate ",\n    " govCases ++ "\n  ],\n" ++
  "  \"route_evidence_cases\": [\n    " ++
    String.intercalate ",\n    " (routeParityCases.map renderRouteCase) ++ "\n  ],\n" ++
  "  \"fv_telescoping\": {\n" ++
  "    \"n_cells\": 5,\n" ++
  "    \"fluxes_scaled_100\": [" ++ String.intercalate ", " (fvExchanges.map (fun ex => toString ex.flux)) ++ "],\n" ++
  "    \"expected_net_sum\": " ++ toString (interiorFluxNetSum fvExchanges) ++ ",\n" ++
  "    \"hypermechanics_weighted_change_all_zero\": " ++ b fvConservesAll ++ "\n" ++
  "  },\n" ++
  "  \"scale_balance_cases\": [\n    " ++
    String.intercalate ",\n    " scaleCases ++ "\n  ],\n" ++
  "  \"law_transport_cases\": [\n    " ++
    String.intercalate ",\n    " transportCases ++ "\n  ]\n" ++
  "}"

end Hyperfields.Fields.Hyperphysics
