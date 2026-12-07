import Hyperfields.Registry
import Hyperfields.Finite
import Hyperfields.Fields.Ordinatics

/-!
# Metamathethicology

[FRAME] Combination-field operation spaces indexed by exact transfinite ordinals
`< ω^ω`, explicit cross-domain bridge gating, and licence-dependent will
electrophysics transport.

This module ports `TimeLordRaps/metamathethicology` (`src/metamathethicology/{spaces,examples,will_electrophysics}.py`,
258 passing tests) into Lean 4 (`v4.35.0`). Per `ARCH-05` (`FOUNDATION_ARCHITECTURE.md`),
`MetaDomain` carries strictly three domains (`metamath`, `metaphysics`,
`metaethics`) — the retired `METALOGIC` domain and `derivable-in` reflection
having moved into `Hypermath`.

Every cross-domain `BridgeRule` is refused unless it declares a nonempty
named `bridge`, preserves non-decreasing ordinal stages, and executes only
when all explicit premises and adopted licences exist in the operation space.
-/

namespace Hyperfields.Fields.Metamathethicology

open Hyperfields.Finite
open Hyperfields.Fields.Ordinatics

-- L4DEL: title: Metamathethicology explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Metamathethicology on its own stable explainer page.
-- L4DEL: see: Hyperfields.metamathethicology
/-- The canonical Metamathethicology record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.metamathethicology

/-!
## Three combination domains and ordinal-staged operation spaces
-/

-- L4DEL: title: The three combination-substrate domains after ARCH-05
-- L4DEL: intuition: Omits the retired metalogic tag so domain-tagged inference combines only metamath, metaphysics, and metaethics.
/-- The three remaining combination domains (`METALOGIC` retired per `ARCH-05`). -/
inductive MetaDomain where
  | metamath
  | metaphysics
  | metaethics
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Grounded judgment carrying domain, predicate, arguments, and ordinal stage
-- L4DEL: intuition: Equal predicate names in different domains or at different ordinal stages stay strictly distinct.
/-- Uninterpreted proposition tagged with `MetaDomain` and stage `≥ ω`. -/
structure Judgment where
  domain : MetaDomain
  predicate : String
  argument : String
  stage : BoundedOrdinal
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Inference rule with ordinal monotonicity and mandatory cross-domain bridge
-- L4DEL: intuition: Refuses downward stage jumps and requires any rule crossing domains to declare a non-empty bridge name.
/-- Horn-style inference rule over `Judgment`s with explicit justification and optional bridge. -/
structure BridgeRule where
  name : String
  premises : List Judgment
  conclusion : Judgment
  bridge : Option String := none
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Validate domain-bridge and ordinal-stage constraints on a BridgeRule
-- L4DEL: intuition: Rejects empty premises, downward ordinal transitions, and unbridged domain crossings.
/-- Check non-empty premises, stage `≥ ω`, monotonicity, and mandatory cross-domain bridge. -/
def BridgeRule.wellShaped (rule : BridgeRule) : Bool :=
  !rule.name.isEmpty &&
  !rule.premises.isEmpty &&
  le omega rule.conclusion.stage &&
  rule.premises.all (fun p => le omega p.stage && le p.stage rule.conclusion.stage) &&
  let crosses := rule.premises.any (fun p => p.domain != rule.conclusion.domain)
  if crosses then
    match rule.bridge with
    | some b => !b.isEmpty
    | none => false
  else
    true

-- L4DEL: title: Finite ordinal-indexed operation space
-- L4DEL: intuition: Bundles initial explicit assumptions with well-shaped rules below an explicit ordinal ceiling.
/-- Finite presentation of an `OperationSpace`. -/
structure OperationSpace where
  ceiling : BoundedOrdinal
  assumptions : List Judgment
  rules : List BridgeRule
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Validate all assumptions and rules against the space stage ceiling
-- L4DEL: intuition: Checks that every judgment stays below the space ceiling and every rule obeys bridge and monotonicity discipline.
/-- True when every assumption and rule lies within `[ω, ceiling]` and passes `BridgeRule.wellShaped`. -/
def OperationSpace.wellShaped (space : OperationSpace) : Bool :=
  le omega space.ceiling &&
  space.assumptions.all (fun a => le omega a.stage && le a.stage space.ceiling) &&
  space.rules.all fun r =>
    r.wellShaped &&
    le r.conclusion.stage space.ceiling &&
    r.premises.all (fun p => le p.stage space.ceiling)

-- L4DEL: title: Bounded forward closure over an OperationSpace
-- L4DEL: intuition: Applies eligible rules iteratively up to `rules.length + 1` rounds, stopping cleanly without inventing unstated premises or licences.
/-- Positive Horn closure of `space` starting from `space.assumptions`. -/
def closeSpace (space : OperationSpace) : List Judgment :=
  let stepOnce : List Judgment → List Judgment := fun known =>
    let newlyDerived := space.rules.filterMap fun r =>
      if r.premises.all (fun p => known.any (· == p)) && !known.any (· == r.conclusion) then
        some r.conclusion
      else
        none
    known ++ newlyDerived
  (List.range (space.rules.length + 1)).foldl (fun acc _ => stepOnce acc) space.assumptions

/-!
## Will-electrophysics licence dependency specimen
-/

-- L4DEL: title: Minimal deliberation and will-electrophysics licence gate
-- L4DEL: intuition: Demonstrates in Lean 4 that removing the explicit normative assumption or physical-to-will licence blocks metaethical derivation completely while leaving descriptive premises intact.
/-- Conditional deliberation and will-electrophysics spaces depend strictly on explicit licences. -/
theorem metamathethicology_licence_gates_verified :
    let avoidsHarm : Judgment := {
      domain := .metaphysics, predicate := "avoids-harm", argument := "act", stage := omega
    }
    let norm : Judgment := {
      domain := .metaethics, predicate := "adopted-norm", argument := "model", stage := omega
    }
    let ought : Judgment := {
      domain := .metaethics, predicate := "ought-in-model", argument := "act", stage := add omega one
    }
    let elecLaw : Judgment := {
      domain := .metaphysics, predicate := "rlc-balance", argument := "circuit", stage := omega
    }
    let bridgeLicence : Judgment := {
      domain := .metaethics, predicate := "electrophysics-licence", argument := "form-transport", stage := omega
    }
    let willBalance : Judgment := {
      domain := .metaethics, predicate := "will-balance", argument := "will", stage := add omega one
    }
    let delibRule : BridgeRule := {
      name := "apply-norm"
      premises := [avoidsHarm, norm]
      conclusion := ought
      bridge := some "descriptive-to-normative"
    }
    let willRule : BridgeRule := {
      name := "transport-rlc-to-will"
      premises := [elecLaw, bridgeLicence]
      conclusion := willBalance
      bridge := some "hyperphysics-electrical-transport"
    }
    let unbridgedBadRule : BridgeRule := {
      name := "silent-jump"
      premises := [avoidsHarm]
      conclusion := ought
      bridge := none
    }
    let licensedSpace : OperationSpace := {
      ceiling := add omega one
      assumptions := [avoidsHarm, norm, elecLaw, bridgeLicence]
      rules := [delibRule, willRule]
    }
    let unlicensedSpace : OperationSpace := {
      ceiling := add omega one
      assumptions := [avoidsHarm, elecLaw]
      rules := [delibRule, willRule]
    }
    !unbridgedBadRule.wellShaped &&
    licensedSpace.wellShaped &&
    unlicensedSpace.wellShaped &&
    (closeSpace licensedSpace).any (· == ought) &&
    (closeSpace licensedSpace).any (· == willBalance) &&
    !(closeSpace unlicensedSpace).any (· == ought) &&
    !(closeSpace unlicensedSpace).any (· == willBalance) := by
  decide

end Hyperfields.Fields.Metamathethicology
