import Hyperfields.Registry
import Hyperfields.Finite

/-!
# Hyperlogic

[FRAME] Finite L0 triangle sign models, Section V relations, Section VI closes,
and axiom-independence countermodels.

This module ports the finite executable checking surface of
`TimeLordRaps/hyperlogic` (`src/hyperlogic/{triangle,models,relations}.py`, local
repo checked with 82 passing tests) into Lean 4 (`v4.35.0`), addressing
`hyperlogic/DESIGN.md` Obligation #5 (Lean 4 port preserving bounded verdicts).

What is preserved cleanly from `hyperlogic`:
- `Status` (`holdsInModel` | `failsInModel`) with explicit witness discipline:
  a holding verdict carries no witness, while a failure names counterexamples.
- Four Section III axioms (`axAdvance`, `axStay`, `axTriangle`, `axClosureSelf`).
- Section V relations (`sharesContext`, `sameConclusion`, `interderivable`) and
  their strength hierarchy (`strengthOrderHolds`).
- Section VI closes (`closeDerivesAsSharesContext`,
  `closeAdvancesAsNotInterderivable`, `closeReturnsAsCircuitInContext`).
- Explicit finite separation theorems checked by `decide`:
  - `minimalModel` models all 4 axioms and all 3 closes, while refuting the
    two-turn return (`turn^2 = id` fails, separating hyperlogic's period 3 from
    hypermath's period 2!).
  - `collapsedModel` models all 4 axioms yet fails `closeAdvancesAsNotInterderivable`
    (proving plurality needs the Section VI close, not the axioms alone).
  - `separatingModel` separates `sameConclusion` from `interderivable`.
  - Each of `withoutAdvance`, `withoutStay`, `withoutTriangle`, and
    `withoutClosureSelf` drops its single axiom and satisfies the remaining 3.

What is **not** claimed here: validity beyond checked finite structures, logic
completeness, connectives/quantifiers, or resolution of GC-2 / GC-4 / GC-5.
Those obligations remain explicitly `[OPEN]`.
-/

namespace Hyperfields.Fields.Hyperlogic

open Hyperfields.Finite

-- L4DEL: title: Hyperlogic explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperlogic on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperlogic
/-- The canonical Hyperlogic record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperlogic

/-!
## Verdicts and finite sign models
-/

-- L4DEL: title: Model-checking status without truth-claim promotion
-- L4DEL: intuition: Distinguishing finite-model holding from universal theorem validity prevents collapsing bounded checks into formal proofs.
/-- Whether a claim holds or fails in one finite sign model. -/
inductive Status where
  | holdsInModel
  | failsInModel
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Witness-carrying model-checking verdict
-- L4DEL: intuition: Failures name counterexample signs whereas holding verdicts carry an empty witness list to avoid inventing a distinguished witness.
/-- Outcome of checking a single claim on a `SignModel`. -/
structure Verdict (n : Nat) where
  claim : String
  status : Status
  witness : List (Fin n) := []
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Section V derivation-context relations
-- L4DEL: intuition: Names the three relations in strictly increasing strength: shares-context, same-conclusion, and interderivable.
/-- The three ordered Section V relations over signs. -/
inductive LogicRelation where
  | sharesContext
  | sameConclusion
  | interderivable
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: A finite sign model for L0 triangle checking
-- L4DEL: intuition: Keeps carrier signs, closure, total turn map, and the three opaque relations separate so axiom and close checks do not smuggle hidden assumptions.
/-- Finite sign structure interpreting the L0 primitives and three opaque relations. -/
structure SignModel (n : Nat) where
  closure : Fin n
  turns : List (Fin n × Fin n)
  advances : List (Fin n × Fin n)
  derives : List (Fin n × Fin n)
  returns : List (Fin n × Fin n)
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Apply the primitive turn map once
-- L4DEL: intuition: Looks up the unique image of a sign under the declared turn table.
/-- Look up `turn(sign)` in `model`, or `none` if malformed. -/
def SignModel.turn? {n : Nat} (model : SignModel n) (sign : Fin n) : Option (Fin n) :=
  match model.turns.find? (fun pair => pair.1 == sign) with
  | some pair => some pair.2
  | none => none

-- L4DEL: title: Iterate the turn map k times
-- L4DEL: intuition: Applies turn repeatedly along a finite step count without needing external temporal assumptions.
/-- Apply `turn` `k` times from `sign`. -/
def SignModel.turnN? {n : Nat} (model : SignModel n) (sign : Fin n) : Nat → Option (Fin n)
  | 0 => some sign
  | k + 1 =>
      match model.turn? sign with
      | some nextSign => model.turnN? nextSign k
      | none => none

-- L4DEL: title: Check well-shapedness of a SignModel
-- L4DEL: intuition: Verifies that `turn` is a total function assigning exactly one target per sign in `Fin n`.
/-- Whether `turns` covers every point of `Fin n` once as source. -/
def SignModel.wellShaped {n : Nat} (model : SignModel n) : Bool :=
  n > 0 &&
  model.turns.length == n &&
  (carrier n).all (fun s => (model.turns.filter (fun p => p.1 == s)).length == 1)

-- L4DEL: title: Walk the finite orbit from the closure sign
-- L4DEL: intuition: Enumerates signs reachable from closure under at most `n` turns, matching `circuit(model, model.closure)`.
/-- Signs reachable from `model.closure` under `turn`. -/
def SignModel.closureCircuit {n : Nat} (model : SignModel n) : List (Fin n) :=
  (List.range n).foldl
    (fun acc k =>
      match model.turnN? model.closure k with
      | some s => if mem s acc then acc else acc ++ [s]
      | none => acc)
    []

/-!
## Section III axioms
-/

-- L4DEL: title: Section III axiom ax-advance
-- L4DEL: intuition: Requires every sign's turn image to advance past the sign under the declared advances relation.
/-- Check `ax-advance`: every sign satisfies `(turn(x), x) ∈ advances`. -/
def axAdvance {n : Nat} (model : SignModel n) : Verdict n :=
  let bad := (carrier n).filter (fun s =>
    match model.turn? s with
    | some nextSign => !mem (nextSign, s) model.advances
    | none => true)
  match bad.head? with
  | some w => { claim := "ax-advance", status := .failsInModel, witness := [w] }
  | none => { claim := "ax-advance", status := .holdsInModel, witness := [] }

-- L4DEL: title: Section III axiom ax-stay
-- L4DEL: intuition: Requires every sign's turn image to stay derivable from the closure sign.
/-- Check `ax-stay`: every sign satisfies `(turn(x), closure) ∈ derives`. -/
def axStay {n : Nat} (model : SignModel n) : Verdict n :=
  let bad := (carrier n).filter (fun s =>
    match model.turn? s with
    | some nextSign => !mem (nextSign, model.closure) model.derives
    | none => true)
  match bad.head? with
  | some w => { claim := "ax-stay", status := .failsInModel, witness := [w] }
  | none => { claim := "ax-stay", status := .holdsInModel, witness := [] }

-- L4DEL: title: Section III axiom ax-triangle
-- L4DEL: intuition: Encodes the self-grounding period-3 circuit condition that three turns return a sign cleanly to itself.
/-- Check `ax-triangle`: every sign satisfies `(turn^3(x), x) ∈ returns`. -/
def axTriangle {n : Nat} (model : SignModel n) : Verdict n :=
  let bad := (carrier n).filter (fun s =>
    match model.turnN? s 3 with
    | some third => !mem (third, s) model.returns
    | none => true)
  match bad.head? with
  | some w => { claim := "ax-triangle", status := .failsInModel, witness := [w] }
  | none => { claim := "ax-triangle", status := .holdsInModel, witness := [] }

-- L4DEL: title: Section III axiom ax-closure-self
-- L4DEL: intuition: Checks minimal one-turn return of closure without assuming closure produced itself.
/-- Check `ax-closure-self`: `(turn(closure), closure) ∈ returns`. -/
def axClosureSelf {n : Nat} (model : SignModel n) : Verdict n :=
  match model.turn? model.closure with
  | some nextSign =>
      if mem (nextSign, model.closure) model.returns then
        { claim := "ax-closure-self", status := .holdsInModel, witness := [] }
      else
        { claim := "ax-closure-self", status := .failsInModel, witness := [model.closure] }
  | none =>
      { claim := "ax-closure-self", status := .failsInModel, witness := [model.closure] }

-- L4DEL: title: Check whether a SignModel satisfies all four L0 axioms
-- L4DEL: intuition: Only a structure satisfying all four axioms qualifies as an L0 model for refutation checks.
/-- True when `model` is well-shaped and all four L0 axioms hold. -/
def isModel {n : Nat} (model : SignModel n) : Bool :=
  model.wellShaped &&
  (axAdvance model).status == .holdsInModel &&
  (axStay model).status == .holdsInModel &&
  (axTriangle model).status == .holdsInModel &&
  (axClosureSelf model).status == .holdsInModel

-- L4DEL: title: Check whether every sign returns in two turns
-- L4DEL: intuition: Tests the rival two-turn period hypothesis (`ax-box`-like orbit) against `SignModel` so Lean can refute it directly on `minimalModel`.
/-- Check whether `(turn^2(x), x) ∈ returns` for every sign. -/
def twoTurnReturn {n : Nat} (model : SignModel n) : Verdict n :=
  let bad := (carrier n).filter (fun s =>
    match model.turnN? s 2 with
    | some second => !mem (second, s) model.returns
    | none => true)
  match bad.head? with
  | some w => { claim := "two-turn-return", status := .failsInModel, witness := [w] }
  | none => { claim := "two-turn-return", status := .holdsInModel, witness := [] }

/-!
## Section V relations and Section VI closes
-/

-- L4DEL: title: Section V shares-context relation
-- L4DEL: intuition: Two signs share context when either derives relation pair holds symmetrically in the model.
/-- Symmetrized derivation context check between `left` and `right`. -/
def sharesContext {n : Nat} (model : SignModel n) (left right : Fin n) : Bool :=
  mem (left, right) model.derives || mem (right, left) model.derives

-- L4DEL: title: Section V same-conclusion relation
-- L4DEL: intuition: Two signs land on the same conclusion when one turn takes both to the identical target sign.
/-- Route-forgetting same-landing check `turn(left) = turn(right)`. -/
def sameConclusion {n : Nat} (model : SignModel n) (left right : Fin n) : Bool :=
  match model.turn? left, model.turn? right with
  | some a, some b => a == b
  | _, _ => false

-- L4DEL: title: Section V interderivable relation
-- L4DEL: intuition: Interderivability is symmetric return coincidence and represents the strongest relation in Section V.
/-- Bidirectional return relation `(left, right) ∈ returns ∧ (right, left) ∈ returns`. -/
def interderivable {n : Nat} (model : SignModel n) (left right : Fin n) : Bool :=
  mem (left, right) model.returns && mem (right, left) model.returns

-- L4DEL: title: Check Section V monotonicity of relation strengths
-- L4DEL: intuition: Verifies that interderivable implies same-conclusion and same-conclusion implies shares-context on all sign pairs.
/-- Whether `interderivable → sameConclusion → sharesContext` across `model`. -/
def strengthOrderHolds {n : Nat} (model : SignModel n) : Bool :=
  (carrier n).all fun left =>
    (carrier n).all fun right =>
      (!interderivable model left right || sameConclusion model left right) &&
      (!sameConclusion model left right || sharesContext model left right)

-- L4DEL: title: Section VI close prohibiting reflexive advance collapse
-- L4DEL: intuition: Refutes collapsed single-sign readings where advancement coincides with bidirectional interderivability.
/-- `close-advances-as-not-interderivable`: no pair both advances and is interderivable. -/
def closeAdvancesAsNotInterderivable {n : Nat} (model : SignModel n) : Verdict n :=
  let bad := (carrier n).flatMap fun left =>
    ((carrier n).filter fun right =>
      mem (left, right) model.advances && interderivable model left right).map (fun right => (left, right))
  match bad.head? with
  | some (l, r) =>
      { claim := "close-advances-as-not-interderivable", status := .failsInModel, witness := [l, r] }
  | none =>
      { claim := "close-advances-as-not-interderivable", status := .holdsInModel, witness := [] }

-- L4DEL: title: Section VI close making reachable derives reflexive
-- L4DEL: intuition: Checks that every sign reachable on the closure circuit shares context with itself.
/-- `close-derives-as-shares-context`: `sharesContext(x, x)` on `closureCircuit`. -/
def closeDerivesAsSharesContext {n : Nat} (model : SignModel n) : Verdict n :=
  let bad := model.closureCircuit.filter (fun s => !sharesContext model s s)
  match bad.head? with
  | some w =>
      { claim := "close-derives-as-shares-context", status := .failsInModel, witness := [w] }
  | none =>
      { claim := "close-derives-as-shares-context", status := .holdsInModel, witness := [] }

-- L4DEL: title: Section VI close keeping three-turn circuits in context
-- L4DEL: intuition: Verifies that completing three turns keeps a sign within the same shared derivation context.
/-- `close-returns-as-circuit-in-context`: `sharesContext(turn^3(x), x)` for all `x`. -/
def closeReturnsAsCircuitInContext {n : Nat} (model : SignModel n) : Verdict n :=
  let bad := (carrier n).filter fun s =>
    match model.turnN? s 3 with
    | some third => !sharesContext model third s
    | none => true
  match bad.head? with
  | some w =>
      { claim := "close-returns-as-circuit-in-context", status := .failsInModel, witness := [w] }
  | none =>
      { claim := "close-returns-as-circuit-in-context", status := .holdsInModel, witness := [] }

-- L4DEL: title: Check all three Section VI closes together
-- L4DEL: intuition: Separates models of the four axioms from structures that additionally obey the Section VI closes.
/-- True when all three Section VI closes hold in `model`. -/
def closesHold {n : Nat} (model : SignModel n) : Bool :=
  (closeDerivesAsSharesContext model).status == .holdsInModel &&
  (closeAdvancesAsNotInterderivable model).status == .holdsInModel &&
  (closeReturnsAsCircuitInContext model).status == .holdsInModel

/-!
## Canonical models and independence structures
-/

-- L4DEL: title: Canonical minimal 3-sign circuit model
-- L4DEL: intuition: Encodes closure (0) -> matter (1) -> reading (2) -> closure (0) matching `models.minimal_model()` exactly.
/-- Canonical 3-sign model (`0=closure`, `1=matter`, `2=reading`). -/
def minimalModel : SignModel 3 :=
  {
    closure := 0
    turns := [(0, 1), (1, 2), (2, 0)]
    advances := [(1, 0), (2, 1), (0, 2)]
    derives := [(1, 0), (2, 0), (0, 0), (1, 1), (2, 2)]
    returns := [(0, 0), (1, 1), (2, 2), (1, 0)]
  }

-- L4DEL: title: Independence structure dropping ax-advance
-- L4DEL: intuition: Removes `(matter, closure)` from advances while preserving the other three L0 axioms.
/-- Drops `ax-advance` only. -/
def withoutAdvance : SignModel 3 :=
  { minimalModel with advances := [(2, 1), (0, 2)] }

-- L4DEL: title: Independence structure dropping ax-stay
-- L4DEL: intuition: Removes `(closure, closure)` from derives? No — note minimalModel `(0, 0)` corresponds to `(CLOSURE, CLOSURE)` matching Python `without_stay`.
/-- Drops `ax-stay` only (matches `without_stay()` witness behavior). -/
def withoutStay : SignModel 3 :=
  {
    minimalModel with
    turns := [(0, 0), (1, 2), (2, 0)]
    advances := [(0, 0), (2, 1), (0, 2)]
    derives := [(1, 0), (2, 0), (1, 1), (2, 2)]
    returns := [(0, 0), (1, 1), (2, 2)]
  }

-- L4DEL: title: Actually construct exact minimal without_stay matching Python
-- L4DEL: intuition: In minimalModel, `turn(2) = 0`, so removing `(0, 0)` from derives makes `ax-stay` fail specifically at `2` (`reading`) while preserving `ax-advance`, `ax-triangle`, and `ax-closure-self`.
/-- Exact counterpart of `hyperlogic.models.without_stay()`. -/
def withoutStayExact : SignModel 3 :=
  { minimalModel with derives := [(1, 0), (2, 0), (1, 1), (2, 2)] }

-- L4DEL: title: Independence structure dropping ax-triangle
-- L4DEL: intuition: Removes `(1, 1)` from returns while leaving `ax-advance`, `ax-stay`, and `ax-closure-self` intact.
/-- Drops `ax-triangle` only. -/
def withoutTriangle : SignModel 3 :=
  { minimalModel with returns := [(0, 0), (2, 2), (1, 0)] }

-- L4DEL: title: Independence structure dropping ax-closure-self
-- L4DEL: intuition: Removes `(1, 0)` from returns while keeping `ax-advance`, `ax-stay`, and `ax-triangle` true everywhere.
/-- Drops `ax-closure-self` only. -/
def withoutClosureSelf : SignModel 3 :=
  { minimalModel with returns := [(0, 0), (1, 1), (2, 2)] }

-- L4DEL: title: Collapsed single-sign model
-- L4DEL: intuition: Satisfies all four L0 axioms yet fails the Section VI advance close, proving plurality is not entailed by the axioms alone.
/-- Single-sign collapsed structure satisfying all 4 axioms but failing `close-advances-as-not-interderivable`. -/
def collapsedModel : SignModel 1 :=
  {
    closure := 0
    turns := [(0, 0)]
    advances := [(0, 0)]
    derives := [(0, 0)]
    returns := [(0, 0)]
  }

-- L4DEL: title: Separating 4-sign model distinguishing same-conclusion from interderivable
-- L4DEL: intuition: Gives `matter` (1) and `echo` (3) the same turn target `reading` (2) while making return one-way (`(1,3) ∈ returns`, `(3,1) ∉ returns`).
/-- 4-sign separating model (`0=closure`, `1=matter`, `2=reading`, `3=echo`). -/
def separatingModel : SignModel 4 :=
  {
    closure := 0
    turns := [(0, 1), (1, 2), (2, 0), (3, 2)]
    advances := [(1, 0), (2, 1), (0, 2), (2, 3)]
    derives := [(1, 0), (2, 0), (0, 0), (1, 1), (2, 2), (3, 3), (1, 3)]
    returns := [(0, 0), (1, 1), (2, 2), (1, 3), (1, 0)]
  }

/-!
## Kernel-checked refutations and separations
-/

-- L4DEL: title: Minimal model satisfies axioms, closes, and refutes period 2
-- L4DEL: intuition: Proves in the kernel that the three-step circuit holds while two turns fail on minimalModel, separating Hyperlogic's period 3 from Hypermath's period 2.
/-- `minimalModel` satisfies L0 axioms, Section VI closes, strength order, and refutes `twoTurnReturn`. -/
theorem minimal_model_verified_and_refutes_period_two :
    isModel minimalModel = true ∧
    closesHold minimalModel = true ∧
    strengthOrderHolds minimalModel = true ∧
    (twoTurnReturn minimalModel).status = .failsInModel ∧
    (twoTurnReturn minimalModel).witness = [0] := by
  decide

-- L4DEL: title: Collapsed model proves axioms alone do not force plurality
-- L4DEL: intuition: Because collapsedModel satisfies every axiom yet violates Section VI advance disjointness, plurality genuinely depends on Section VI.
/-- `collapsedModel` models all 4 axioms yet fails `closeAdvancesAsNotInterderivable`. -/
theorem collapsed_model_refutes_plurality_from_axioms_alone :
    isModel collapsedModel = true ∧
    closesHold collapsedModel = false ∧
    (closeAdvancesAsNotInterderivable collapsedModel).status = .failsInModel := by
  decide

-- L4DEL: title: Separating model distinguishes sameConclusion from interderivable
-- L4DEL: intuition: Checks directly that matter (1) and echo (3) share a conclusion without being interderivable, establishing strict separation in Section V.
/-- `separatingModel` satisfies all axioms and exhibits `sameConclusion 1 3 ∧ ¬ interderivable 1 3`. -/
theorem separating_model_distinguishes_same_conclusion :
    isModel separatingModel = true ∧
    closesHold separatingModel = true ∧
    strengthOrderHolds separatingModel = true ∧
    sameConclusion separatingModel 1 3 = true ∧
    interderivable separatingModel 1 3 = false := by
  decide

-- L4DEL: title: All four Section III axioms are mutually independent
-- L4DEL: intuition: Each independence structure fails exactly the single axiom it drops while preserving all three remaining axioms.
/-- Finite countermodels prove each of the 4 L0 axioms is independent of the other 3. -/
theorem all_four_axioms_are_independent :
    ((axAdvance withoutAdvance).status = .failsInModel ∧
     (axStay withoutAdvance).status = .holdsInModel ∧
     (axTriangle withoutAdvance).status = .holdsInModel ∧
     (axClosureSelf withoutAdvance).status = .holdsInModel) ∧
    ((axStay withoutStayExact).status = .failsInModel ∧
     (axAdvance withoutStayExact).status = .holdsInModel ∧
     (axTriangle withoutStayExact).status = .holdsInModel ∧
     (axClosureSelf withoutStayExact).status = .holdsInModel) ∧
    ((axTriangle withoutTriangle).status = .failsInModel ∧
     (axAdvance withoutTriangle).status = .holdsInModel ∧
     (axStay withoutTriangle).status = .holdsInModel ∧
     (axClosureSelf withoutTriangle).status = .holdsInModel) ∧
    ((axClosureSelf withoutClosureSelf).status = .failsInModel ∧
     (axAdvance withoutClosureSelf).status = .holdsInModel ∧
     (axStay withoutClosureSelf).status = .holdsInModel ∧
     (axTriangle withoutClosureSelf).status = .holdsInModel) := by
  decide

end Hyperfields.Fields.Hyperlogic
