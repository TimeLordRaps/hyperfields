import Hyperfields.Registry
import Hyperfields.Finite

/-!
# Hyperreality

[FRAME] Canonical 8-kind reality taxonomy, control prerequisite order, disjoint
classification/containment/counterpart relations, areality simulability boundary,
and finite sempiternity vs universempiternity bisimulation witness.

This module ports `TimeLordRaps/hyperreality` (`hyperreality.py`,
`tests/test_sempiternity_bisim.py`, 81 passing tests) into Lean 4 (`v4.35.0`).
Every relation is kept strictly separate:
- `Classification` (`is-a`) never infers `Containment` (`is-in`) or vice versa.
- `CONTROL_ORDER` is a control-prerequisite order across the 8 canonical kinds
  (`base-reality` through `universempiternity`), never a rank of "more real".
- `arealityCanSimulate` holds strictly below `sempiternity`: areality devices can
  simulate `preality` even though `preality` sits above `areality` in control
  order (representation is not control).
- `Counterpart` pairs temporal and atemporal presentations bijectively, without
  inferring counterpart links from shared kind or shared container.
- The finite 16-clause `sempiternity` (`S`) vs `universempiternity` (`U`) model
  is decided directly: `S ~ U` iff `uReal && (sSelf == (uSelf || uHasS))`.

What stays `[OPEN]`: whether containment direction runs container-out or inside-out,
whether transitive closure applies in `uReal`, and every Q-question in `FIELD_SPEC.md`.
-/

namespace Hyperfields.Fields.Hyperreality

open Hyperfields.Finite

-- L4DEL: title: Hyperreality explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperreality on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperreality
/-- The canonical Hyperreality record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperreality

/-!
## Canonical reality kinds and control order
-/

-- L4DEL: title: The eight declared kinds of reality
-- L4DEL: intuition: Keeps exact canonical kinds from base-reality to universempiternity without alias fallback tables.
/-- Canonical declared reality kinds in `hyperreality`. -/
inductive RealityKind where
  | baseReality
  | surreality
  | areality
  | preality
  | hypergeometricReality
  | oreality
  | sempiternity
  | universempiternity
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Canonical published name of a RealityKind
-- L4DEL: intuition: Exact spelling avoids aliasing distinct names such as `reality` and `base-reality`.
/-- Exact canonical name matching `DECLARED_KINDS`. -/
def RealityKind.name : RealityKind → String
  | .baseReality => "base-reality"
  | .surreality => "surreality"
  | .areality => "areality"
  | .preality => "preality"
  | .hypergeometricReality => "hypergeometric-reality"
  | .oreality => "oreality"
  | .sempiternity => "sempiternity"
  | .universempiternity => "universempiternity"

-- L4DEL: title: Position of a kind in CONTROL_ORDER
-- L4DEL: intuition: Encodes the prerequisite control ladder declared on 2026-10-05 without implying ontological superiority.
/-- Index in `CONTROL_ORDER` (0 = `base-reality` .. 7 = `universempiternity`). -/
def controlPosition : RealityKind → Nat
  | .baseReality => 0
  | .surreality => 1
  | .areality => 2
  | .preality => 3
  | .hypergeometricReality => 4
  | .oreality => 5
  | .sempiternity => 6
  | .universempiternity => 7

-- L4DEL: title: Control prerequisite relation on kinds
-- L4DEL: intuition: `lower` must be controlled before reaching `higher` along the declared control order.
/-- Whether control of `lower` strictly precedes `higher`. -/
def controlledBefore (lower higher : RealityKind) : Bool :=
  controlPosition lower < controlPosition higher

-- L4DEL: title: Areality simulation boundary
-- L4DEL: intuition: Representation is not control, so an areality device can simulate every kind strictly below sempiternity including higher-control preality and oreality.
/-- Whether an areality device can simulate `kind` (all kinds below `sempiternity`). -/
def arealityCanSimulate (kind : RealityKind) : Bool :=
  controlPosition kind < controlPosition .sempiternity

-- L4DEL: title: Kinds obtainable from preality simulations
-- L4DEL: intuition: Preserves the declared scope that `base-reality` and `surreality` are obtainable from preality simulations.
/-- Whether `kind` is directly listed in `OBTAINABLE_FROM_PREALITY`. -/
def obtainableFromPreality (kind : RealityKind) : Bool :=
  kind == .baseReality || kind == .surreality

-- L4DEL: title: Whether a kind carries a declared atemporal counterpart requirement
-- L4DEL: intuition: Covers the four base kinds without silently extending ellipses to higher kinds.
/-- Whether `kind` lies in `KINDS_WITH_ATEMPORAL_COUNTERPART`. -/
def requiresAtemporalCounterpart : RealityKind → Bool
  | .baseReality | .surreality | .areality | .preality => true
  | _ => false

/-!
## Disjoint classification, containment, counterpart, and well-foundedness
-/

-- L4DEL: title: Finite reality registry over indexed nodes
-- L4DEL: intuition: Separates presented realities, wholes, is-a classifications, is-in containments, and 1-to-1 counterparts so none is inferred from another.
/-- Finite registry with `n` reality/whole identities (`Fin n`). -/
structure RealityRegistry (n : Nat) where
  presentations : List (Fin n × RealityKind)
  wholes : List (Fin n × String)
  classifications : List (Fin n × String)
  containments : List (Fin n × Fin n)
  counterparts : List (Fin n × Fin n)
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Compute transitive containers of a node
-- L4DEL: intuition: Walks containment edges upward up to `n` steps without consulting classifications or counterpart edges.
/-- Every identity transitively containing `node` under `registry.containments`. -/
def containersOf {n : Nat} (reg : RealityRegistry n) (node : Fin n) : List (Fin n) :=
  let step : List (Fin n) → List (Fin n) := fun current =>
    current.flatMap fun x =>
      (reg.containments.filter (fun c => c.2 == x)).map (fun c => c.1)
  let walk := (List.range n).foldl (fun seen _ => (seen ++ step seen).eraseDups) (step [node])
  walk.eraseDups

-- L4DEL: title: Report containment well-foundedness without forbidding loops
-- L4DEL: intuition: A registry with a mutual containment loop stays representable and is reported as non-well-founded rather than silently coerced.
/-- True iff no identity transitively contains itself. -/
def wellFounded {n : Nat} (reg : RealityRegistry n) : Bool :=
  reg.containments.all (fun c => c.1 != c.2) &&
  (carrier n).all (fun x => !mem x (containersOf reg x))

-- L4DEL: title: Validate well-shapedness of a finite RealityRegistry
-- L4DEL: intuition: Checks disjointness of presentations and wholes, absence of direct self-containment, and bijective same-kind counterparts.
/-- Validate structural disjointness and counterpart injectivity/kind-preservation. -/
def RealityRegistry.wellShaped {n : Nat} (reg : RealityRegistry n) : Bool :=
  let pIds := reg.presentations.map (·.1)
  let wIds := reg.wholes.map (·.1)
  let allIds := pIds ++ wIds
  pIds.eraseDups.length == pIds.length &&
  wIds.eraseDups.length == wIds.length &&
  allIds.eraseDups.length == allIds.length &&
  reg.classifications.all (fun c => mem c.1 allIds && !c.2.isEmpty) &&
  reg.containments.all (fun c => c.1 != c.2 && mem c.1 allIds && mem c.2 allIds) &&
  (let ts := reg.counterparts.map (·.1)
   let as_ := reg.counterparts.map (·.2)
   ts.eraseDups.length == ts.length &&
   as_.eraseDups.length == as_.length &&
   reg.counterparts.all fun cp =>
     cp.1 != cp.2 &&
     match reg.presentations.find? (·.1 == cp.1), reg.presentations.find? (·.1 == cp.2) with
     | some pk1, some pk2 => pk1.2 == pk2.2
     | _, _ => false)

-- L4DEL: title: Detect counterpart-law violations without auto-repairing them
-- L4DEL: intuition: Reports temporal realities missing an atemporal counterpart inside a sempiternity whole, keeping reporting separate from enforcement.
/-- Return pairs of reality IDs missing a sempiternity-contained atemporal counterpart. -/
def counterpartLawViolations {n : Nat} (reg : RealityRegistry n) : List (Fin n) :=
  let sempIds := (reg.wholes.filter (·.2 == "sempiternality")).map (·.1)
  let atemporalIds := reg.counterparts.map (·.2)
  reg.presentations.filterMap fun (id, kind) =>
    if !requiresAtemporalCounterpart kind || mem id atemporalIds then none
    else
      match reg.counterparts.find? (·.1 == id) with
      | none => some id
      | some (_, twin) =>
          if (containersOf reg twin).any (fun c => mem c sempIds) then none else some id

/-!
## Finite 16-clause sempiternity vs universempiternity bisimulation criterion
-/

-- L4DEL: title: Exact 16-clause S vs U bisimulation predicate
-- L4DEL: intuition: Checks `uReal && (sSelf == (uSelf || uHasS))` matching `tests/test_sempiternity_bisim.py` across all 16 Boolean assignments.
/-- Criterion deciding whether `S` and `U` are bisimilar in the finite containment model. -/
def suBisimCriterion (sSelf uSelf uHasS uReal : Bool) : Bool :=
  uReal && (sSelf == (uSelf || uHasS))

-- L4DEL: title: Exact kernel verification of Hyperreality separation and bisimulation properties
-- L4DEL: intuition: Checks that preality beats areality in control order yet areality simulates preality, two distinct containers keep containment well-founded while mutual containment does not, and exactly 4 of 16 S/U clauses are bisimilar.
/-- Kernel-checked finite witnesses for simulation vs control, directionality, and S/U bisimulation. -/
theorem hyperreality_relations_and_bisimulation_verified :
    (controlledBefore .areality .preality = true ∧
     arealityCanSimulate .preality = true ∧
     arealityCanSimulate .sempiternity = false ∧
     arealityCanSimulate .universempiternity = false ∧
     obtainableFromPreality .baseReality = true) ∧
    (let twoWholes : RealityRegistry 3 := {
       presentations := [(0, .baseReality)]
       wholes := [(1, "sempiternality"), (2, "sempiternality")]
       classifications := []
       containments := [(1, 0), (0, 2)]
       counterparts := []
     }
     let oneCycle : RealityRegistry 2 := {
       presentations := [(0, .baseReality)]
       wholes := [(1, "sempiternality")]
       classifications := []
       containments := [(1, 0), (0, 1)]
       counterparts := []
     }
     twoWholes.wellShaped && wellFounded twoWholes &&
     oneCycle.wellShaped && !wellFounded oneCycle) ∧
    (suBisimCriterion false true true true = false ∧
     suBisimCriterion true true true true = true ∧
     suBisimCriterion false false false true = true ∧
     (let bools := [false, true]
      let count := (bools.flatMap fun a =>
        bools.flatMap fun b =>
          bools.flatMap fun c =>
            bools.map fun d => suBisimCriterion a b c d).filter (· == true)
      count.length == 4)) := by
  decide

end Hyperfields.Fields.Hyperreality
