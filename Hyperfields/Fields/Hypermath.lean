import Hyperfields.Registry
import Hyperfields.Finite
import Hyperfields.Fields.Hyperlogic

/-!
# Hypermath

[FRAME] Finite kernel witness for Hypermath's 2-step `ax-box` orbit, branched
4-rung filtration (`~~`, `=~`, `~=`, `==`), and compositional reflection trace,
together with a finite composite-orbit witness separating Hypermath's period-2
box return from Hyperlogic's period-3 circuit.

This module does **not** claim to prove the open axiomatic theorems in
`TimeLordRaps/hypermath` (`lean4/Hypermath/{L0Ground,QuadrilateralFiltration,L4Compositional}.lean`)
for arbitrary infinite models, nor does it close `ARCH-01` or `ARCH-02`. Rather,
it gives `Hyperfields` an executable finite Lean 4 counterpart (`[FRAME]`) that:

1. Exposes `FiltrationRung` separating L0 relations (`similar`, `congruent`,
   `simulation`) from the branched derivation-expression layer (`abstractedFrom`
   `~=`).
2. Checks `ax-box` (2-step orbit `f2f^2`) and non-transitivity of `Similar` (`~~`)
   versus irreflexivity/asymmetry/transitivity of `AbstractedFrom` (`~=`) on
   `DerivationExpr` claim sets (matching `QuadrilateralFiltration.lean`).
3. Encodes finite grounded `DEntry` composition, `reflectionEntry`, and
   `derivableIn` (matching `L4Compositional.lean`).
4. Tests a concrete finite additive product `(f2f, turn)` between a period-2
   `FinFormKernel` and `Hyperlogic.minimalModel` (period 3): the product closes
   at least common step `6` (`lcm(2, 3)`), while step `2` closes only the
   `Hypermath` leg and step `3` closes only the `Hyperlogic` leg — an exact
   finite `[FRAME]` check leaving the universal `ARCH-02` theorem `[OPEN]`.
-/

namespace Hyperfields.Fields.Hypermath

open Hyperfields.Finite
open Hyperfields.Fields.Hyperlogic

-- L4DEL: title: Hypermath explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hypermath on its own stable explainer page.
-- L4DEL: see: Hyperfields.hypermath
/-- The canonical Hypermath record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hypermath

/-!
## The branched filtration
-/

-- L4DEL: title: Rungs of Hypermath's branched filtration
-- L4DEL: intuition: Keeping `abstractedFrom` distinct from L0 object relations preserves the branching of the quadrilateral filtration over derivation expressions.
/-- The four rungs of Hypermath's branched filtration. -/
inductive FiltrationRung where
  | similar
  | congruent
  | abstractedFrom
  | simulation
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Identify L0 form relations vs derivation-layer abstraction
-- L4DEL: intuition: Distinguishes direct form-level relations (`~~`, `=~`, `==`) from the path-level abstraction operation (`~=`).
/-- True for the three L0 form-level rungs; false for path-level `abstractedFrom`. -/
def FiltrationRung.isL0Relation : FiltrationRung → Bool
  | .abstractedFrom => false
  | _ => true

/-!
## Finite two-step form kernel
-/

-- L4DEL: title: A finite Hypermath kernel witness
-- L4DEL: intuition: Models finite forms, ground, self-application `f2f`, and the three L0 relations so finite orbits and non-transitivity can be decided cleanly.
/-- Finite frame interpreting `Form`, `ground`, `f2f`, and `~~`/`=~`/`==`. -/
structure FinFormKernel (n : Nat) where
  ground : Fin n
  f2f : List (Fin n × Fin n)
  similarPairs : List (Fin n × Fin n)
  congruentPairs : List (Fin n × Fin n)
  simulationPairs : List (Fin n × Fin n)
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Apply form-to-form operation f2f once
-- L4DEL: intuition: Looks up the image of a form under `f2f` without modifying the relation tables.
/-- Apply `f2f` once, if total. -/
def FinFormKernel.apply? {n : Nat} (kernel : FinFormKernel n) (x : Fin n) : Option (Fin n) :=
  match kernel.f2f.find? (fun pair => pair.1 == x) with
  | some pair => some pair.2
  | none => none

-- L4DEL: title: Iterate f2f k times
-- L4DEL: intuition: Computes `f2f^k(x)` along the finite carrier so two-step box closure can be checked directly.
/-- Iterate `f2f` `k` times from `x`. -/
def FinFormKernel.applyN? {n : Nat} (kernel : FinFormKernel n) (x : Fin n) : Nat → Option (Fin n)
  | 0 => some x
  | k + 1 =>
      match kernel.apply? x with
      | some nextForm => kernel.applyN? nextForm k
      | none => none

-- L4DEL: title: Check ax-box and L0 relation inclusions on FinFormKernel
-- L4DEL: intuition: Requires `f2f` to be total, every two-step box `f2f(f2f(x))` to stand in `similarPairs`, and `== ⊆ =~ ⊆ ~~`.
/-- Check totality, `ax-box` (`(f2f^2 x, x) ∈ ~~`), `== ⊆ =~ ⊆ ~~`, and ground self-similarity. -/
def FinFormKernel.wellShaped {n : Nat} (kernel : FinFormKernel n) : Bool :=
  n > 0 &&
  kernel.f2f.length == n &&
  (carrier n).all (fun x => (kernel.f2f.filter (fun p => p.1 == x)).length == 1) &&
  mem (kernel.ground, kernel.ground) kernel.similarPairs &&
  (carrier n).all (fun x =>
    match kernel.applyN? x 2 with
    | some boxed => mem (boxed, x) kernel.similarPairs
    | none => false) &&
  kernel.simulationPairs.all (fun p => mem p kernel.congruentPairs) &&
  kernel.congruentPairs.all (fun p => mem p kernel.similarPairs)

-- L4DEL: title: Check whether Similar (~~) fails transitivity on a triple
-- L4DEL: intuition: Proving non-transitivity of `~~` in a well-shaped kernel shows why transitive closure collapses to the total relation, motivating the branched `~=` layer.
/-- True when `(a, b) ∈ ~~` and `(b, c) ∈ ~~` while `(a, c) ∉ ~~`. -/
def similarFailsTransitivityAt {n : Nat} (kernel : FinFormKernel n) (a b c : Fin n) : Bool :=
  mem (a, b) kernel.similarPairs &&
  mem (b, c) kernel.similarPairs &&
  !mem (a, c) kernel.similarPairs

/-!
## Derivation expressions, `~=`, and L4 compositional entries
-/

-- L4DEL: title: Finite derivation entry with explicit endpoints and trace steps
-- L4DEL: intuition: Keeps source and target forms in the structure so composition, grounding, and reflection remain checkable without opaque endpoint axioms.
/-- Finite L4 derivation entry from `startForm` to `endForm` through intermediate nodes. -/
structure DEntry (n : Nat) where
  startForm : Fin n
  endForm : Fin n
  visited : List (Fin n)
  steps : Nat
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Extract the canonical claim-set of a derivation entry
-- L4DEL: intuition: Compacts visited nodes modulo order and multiplicity, matching `DExpr.claims` in QuadrilateralFiltration.lean.
/-- Claim-set visited by a derivation entry, canonicalized without duplicates. -/
def DEntry.claims {n : Nat} (entry : DEntry n) : List (Fin n) :=
  canonical (finLe n) (toSet ([entry.startForm] ++ entry.visited ++ [entry.endForm]))

-- L4DEL: title: Strict abstraction relation (~=) over derivation entries
-- L4DEL: intuition: `p` is abstracted from `q` when `p`'s claims are a proper subset of `q`'s claims, making `~=` irreflexive, asymmetric, and transitive.
/-- Proper claim-set containment `p ~= q`. -/
def abstractedFrom {n : Nat} (p q : DEntry n) : Bool :=
  let cp := p.claims
  let cq := q.claims
  subset cp cq && !subset cq cp

-- L4DEL: title: Grounded derivation predicate for L4 compositional subuniverse
-- L4DEL: intuition: A derivation entry is grounded when its start form is reachable in finitely many `f2f` steps from `ground`.
/-- Whether `p.startForm` lies in the finite `f2f` orbit of `kernel.ground`. -/
def groundedEntry {n : Nat} (kernel : FinFormKernel n) (p : DEntry n) : Bool :=
  (List.range n).any (fun k => kernel.applyN? kernel.ground k == some p.startForm)

-- L4DEL: title: Zero-step self-read derivation entry
-- L4DEL: intuition: Provides the identity witness at any form for constructing reflections cleanly.
/-- Zero-step self-read entry at `x`. -/
def selfRead {n : Nat} (x : Fin n) : DEntry n :=
  { startForm := x, endForm := x, visited := [], steps := 0 }

-- L4DEL: title: Sequential composition of matching derivation entries
-- L4DEL: intuition: Composing entries preserves the start form of the first entry, keeping groundedness closed under composition.
/-- Compose two entries when endpoints align (`p.endForm == q.startForm`). -/
def dEntryCompose {n : Nat} (p q : DEntry n) : Option (DEntry n) :=
  if p.endForm == q.startForm then
    some {
      startForm := p.startForm
      endForm := q.endForm
      visited := p.visited ++ [p.endForm] ++ q.visited
      steps := p.steps + q.steps
    }
  else
    none

-- L4DEL: title: L4 reflection entry construction
-- L4DEL: intuition: Reflects an entry by left-composing with its own start self-read, preserving groundedness without introducing any quotation axiom.
/-- Derivation-level reflection construction `selfRead(start) ; p`. -/
def reflectionEntry {n : Nat} (p : DEntry n) : Option (DEntry n) :=
  dEntryCompose (selfRead p.startForm) p

-- L4DEL: title: Quanta-bearing derivable-in relation anchored at L4
-- L4DEL: intuition: Relates two forms in `k` applications landing in `congruentPairs`, replacing the retired METALOGIC domain tag moved out of metamathethicology.
/-- Whether `target` is reachable from `source` in `steps` applications up to `congruentPairs`. -/
def derivableIn {n : Nat} (kernel : FinFormKernel n) (steps : Nat) (source target : Fin n) : Bool :=
  match kernel.applyN? source steps with
  | some reached => mem (reached, target) kernel.congruentPairs
  | none => false

/-!
## Canonical kernel witness and Hypermath × Hyperlogic period composition
-/

-- L4DEL: title: Concrete 3-form non-transitive period-2 kernel
-- L4DEL: intuition: Exhibits a finite period-2 orbit (`0 -> 1 -> 0` and `2 -> 2`) where `~~` fails transitivity (`1 ~~ 0` and `0 ~~ 2` while `¬(1 ~~ 2)`).
/-- Finite 3-form kernel witnessing period-2 `ax-box` and non-transitive `Similar`. -/
def periodTwoKernel : FinFormKernel 3 :=
  {
    ground := 0
    f2f := [(0, 1), (1, 0), (2, 2)]
    similarPairs := [(0, 0), (1, 1), (2, 2), (0, 1), (1, 0), (0, 2)]
    congruentPairs := [(0, 0), (1, 1), (2, 2)]
    simulationPairs := [(0, 0), (1, 1), (2, 2)]
  }

-- L4DEL: title: Additive product state of Hypermath form and Hyperlogic sign
-- L4DEL: intuition: Couples a finite Hypermath form state and a finite Hyperlogic sign without collapsing either period into the other.
/-- Product state pairing a `Fin m` form with a `Fin k` sign. -/
structure CompositeState (m k : Nat) where
  form : Fin m
  sign : Fin k
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Advance a composite state by one paired step
-- L4DEL: intuition: Steps `f2f` on the Hypermath coordinate and `turn` on the Hyperlogic coordinate simultaneously.
/-- Advance both `f2f` and `turn` in parallel for `steps` iterations. -/
def stepComposite {m k : Nat} (hm : FinFormKernel m) (hl : SignModel k)
    (state : CompositeState m k) (steps : Nat) : Option (CompositeState m k) :=
  match hm.applyN? state.form steps, hl.turnN? state.sign steps with
  | some f', some s' => some { form := f', sign := s' }
  | _, _ => none

-- L4DEL: title: Check filtration separation, reflection preservation, and period-(2,3) product orbit
-- L4DEL: intuition: Confirms in Lean that `periodTwoKernel` is well-shaped, `~~` is non-transitive while `~=` is transitive on test paths, reflection stays grounded, and the composite `(2,3)` orbit returns at step 6 without collapsing at step 2 or 3.
/-- Finite verification of branched filtration separation, L4 reflection, and (2, 3) product period. -/
theorem hypermath_filtration_and_composite_orbit_verified :
    periodTwoKernel.wellShaped = true ∧
    similarFailsTransitivityAt periodTwoKernel 1 0 2 = true ∧
    FiltrationRung.abstractedFrom.isL0Relation = false ∧
    (let p0 : DEntry 3 := { startForm := 0, endForm := 0, visited := [], steps := 0 }
     let p1 : DEntry 3 := { startForm := 0, endForm := 1, visited := [], steps := 1 }
     let p2 : DEntry 3 := { startForm := 0, endForm := 2, visited := [1], steps := 2 }
     abstractedFrom p0 p1 &&
     abstractedFrom p1 p2 &&
     abstractedFrom p0 p2 &&
     !(abstractedFrom p1 p1) &&
     !(abstractedFrom p2 p1) &&
     groundedEntry periodTwoKernel p1 &&
     (match reflectionEntry p1 with
      | some rp => groundedEntry periodTwoKernel rp
      | none => false)) ∧
    derivableIn periodTwoKernel 2 0 0 = true ∧
    (let init : CompositeState 3 3 := { form := 0, sign := 0 }
     stepComposite periodTwoKernel minimalModel init 2 != some init &&
     stepComposite periodTwoKernel minimalModel init 3 != some init &&
     stepComposite periodTwoKernel minimalModel init 6 == some init) := by
  decide

end Hyperfields.Fields.Hypermath
