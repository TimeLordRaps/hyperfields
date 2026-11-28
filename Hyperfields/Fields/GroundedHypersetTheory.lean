import Hyperfields.Registry

/-!
# Grounded Hyperset Theory

[FRAME] Finite Accessible Pointed Graphs (`APG n`) and Aczel's Anti-Foundation
Axiom (AFA) bisimilarity quotienting from `TimeLordRaps/grounded-hyperset-theory`
(`src/grounded_hyperset_theory/{graph,hyperset}.py`, 563 passing tests).

Key mechanisms ported decidably over `Fin n`:
- Exact BFS accessibility (`reachableMask`) from `root`
- Empty-set check (`isEmpty`, corresponding to `∅`)
- Exact positive-length path reachability and cycle detection (`hasCycles` /
  `isWellFounded`), rejecting neither cyclic hypersets nor Aczel atoms
- Greatest bisimulation fixed point (`bisimilar` between any `APG n` and
  `APG m`, plus self-bisimulation quotient cardinality `canonicalSize`),
  verifying that the Quine atom `Ω = {Ω}` (`n = 1`) is bisimilar to a 2-cycle
  (`n = 2`) and strictly non-well-founded while distinct from `∅`.
-/

namespace Hyperfields.Fields.GroundedHypersetTheory

-- L4DEL: title: Grounded Hyperset Theory explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Grounded Hyperset Theory on its own stable explainer page.
-- L4DEL: see: Hyperfields.groundedHypersetTheory
/-- The canonical Grounded Hyperset Theory record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.groundedHypersetTheory

-- L4DEL: title: Finite Accessible Pointed Graph over n vertices
-- L4DEL: intuition: Encodes a finite directed graph with a designated root whose outgoing adjacency matrix defines non-well-founded membership.
/-- Finite graph `(Fin n, root, edges)` representing a hyperset topology. -/
structure APG (n : Nat) where
  root : Fin n
  edges : Fin n → Fin n → Bool

-- L4DEL: title: Run one breadth-first expansion step over a vertex mask
-- L4DEL: intuition: Marks every vertex reachable along a single outgoing edge from currently marked vertices.
/-- One outgoing-edge frontier step starting from `mask`. -/
def expandMask {n : Nat} (g : APG n) (mask : Fin n → Bool) : Fin n → Bool :=
  fun dst =>
    mask dst || (List.finRange n).any (fun src => mask src && g.edges src dst)

-- L4DEL: title: Repeat a state transition a fixed number of times
-- L4DEL: intuition: Evaluates a finite bounded fixed-point loop structurally over Nat without partial recursion.
/-- Bounded `k`-fold composition `f^k x`. -/
def iterateN {α : Type} : Nat → (α → α) → α → α
  | 0, _, x => x
  | k + 1, f, x => iterateN k f (f x)

-- L4DEL: title: Compute all vertices accessible from the APG root
-- L4DEL: intuition: Expands reachability from `root` for `n` steps so every path of length `< n` is discovered.
/-- Boolean indicator of vertices reachable from `g.root`. -/
def reachableMask {n : Nat} (g : APG n) : Fin n → Bool :=
  iterateN n (expandMask g) (fun i => i == g.root)

-- L4DEL: title: Count accessible vertices in an APG
-- L4DEL: intuition: Counts vertices reachable from `root` to match Python's pruned `APG.nodes` cardinality.
/-- Number of vertices reachable from `g.root`. -/
def accessibleCount {n : Nat} (g : APG n) : Nat :=
  ((List.finRange n).filter (reachableMask g)).length

-- L4DEL: title: Test whether an APG denotes the empty hyperset
-- L4DEL: intuition: Checks that the root vertex has no outgoing membership edges.
/-- True iff `g.root` has zero outgoing edges (`∅`). -/
def isEmpty {n : Nat} (g : APG n) : Bool :=
  !((List.finRange n).any (fun dst => g.edges g.root dst))

-- L4DEL: title: Compute positive-length directed reachability matrix
-- L4DEL: intuition: Computes whether one vertex can reach another in at least one directed step via `n` transitive closures.
/-- Positive-length reachability (`∃ l ≥ 1, u →^l v`) over `g`. -/
def posReach {n : Nat} (g : APG n) : Fin n → Fin n → Bool :=
  iterateN n
    (fun rel u v =>
      rel u v || (List.finRange n).any (fun mid => rel u mid && g.edges mid v))
    g.edges

-- L4DEL: title: Detect directed cycles reachable from root
-- L4DEL: intuition: Checks whether any vertex reachable from `root` has a non-empty directed path back to itself.
/-- True iff some accessible vertex lies on a directed cycle. -/
def hasCycles {n : Nat} (g : APG n) : Bool :=
  let reach := posReach g
  let acc := reachableMask g
  (List.finRange n).any (fun u => acc u && reach u u)

-- L4DEL: title: Test well-foundedness of an APG
-- L4DEL: intuition: Well-founded sets are precisely acyclic Accessible Pointed Graphs without infinite descending membership chains.
/-- True iff the accessible hyperset has no directed cycles (`!hasCycles g`). -/
def isWellFounded {n : Nat} (g : APG n) : Bool :=
  !hasCycles g

-- L4DEL: title: Refine candidate bisimulation relation by one coinductive step
-- L4DEL: intuition: Retains vertex pairs `(u, v)` only when every child of `u` matches a related child of `v` and vice versa.
/-- Coinductive refinement operator `F(R)` for Aczel AFA bisimilarity. -/
def refineBisim {n m : Nat} (g1 : APG n) (g2 : APG m)
    (rel : Fin n → Fin m → Bool) : Fin n → Fin m → Bool :=
  fun u v =>
    (List.finRange n).all (fun c1 =>
      !(g1.edges u c1) || (List.finRange m).any (fun c2 => g2.edges v c2 && rel c1 c2)) &&
    (List.finRange m).all (fun c2 =>
      !(g2.edges v c2) || (List.finRange n).any (fun c1 => g1.edges u c1 && rel c1 c2))

-- L4DEL: title: Compute exact greatest bisimulation between two finite APGs
-- L4DEL: intuition: Starts from the full relation and iterates coinductive refinement `n * m` times to guarantee fixed-point stabilization.
/-- Greatest bisimulation relation between vertices of `g1` and `g2`. -/
def greatestBisim {n m : Nat} (g1 : APG n) (g2 : APG m) : Fin n → Fin m → Bool :=
  iterateN (n * m) (refineBisim g1 g2) (fun _ _ => true)

-- L4DEL: title: Decide Aczel AFA extensional equality of two hypersets
-- L4DEL: intuition: Two finite APGs represent the same hyperset under Aczel's anti-foundation axiom iff their roots are related by greatest bisimulation.
/-- Decidable equality `g1 ~ g2` under Aczel's Anti-Foundation Axiom. -/
def bisimilar {n m : Nat} (g1 : APG n) (g2 : APG m) : Bool :=
  greatestBisim g1 g2 g1.root g2.root

-- L4DEL: title: Compute canonical bisimulation quotient vertex count
-- L4DEL: intuition: Counts distinct self-bisimulation equivalence classes among accessible vertices, matching `bisimulation_quotient()` node count.
/-- Number of equivalence classes among accessible vertices under self-bisimilarity. -/
def canonicalSize {n : Nat} (g : APG n) : Nat :=
  let acc := reachableMask g
  let eq := greatestBisim g g
  let accessibleNodes := (List.finRange n).filter acc
  let reps := accessibleNodes.filter (fun u =>
    !((List.finRange n).any (fun prev => acc prev && prev.val < u.val && eq prev u)))
  reps.length

-- L4DEL: title: Canonical empty hyperset APG
-- L4DEL: intuition: Single root vertex with zero outgoing edges denoting the empty set.
/-- Empty set `∅` (`n = 1`). -/
def emptyHyperset : APG 1 := {
  root := 0
  edges := fun _ _ => false
}

-- L4DEL: title: Canonical Quine atom APG
-- L4DEL: intuition: Encodes `Ω = {Ω}` as a single self-referential vertex with one self-loop.
/-- Quine atom `Ω = {Ω}` (`n = 1`). -/
def quineAtom : APG 1 := {
  root := 0
  edges := fun _ _ => true
}

-- L4DEL: title: Canonical non-minimal two-cycle APG
-- L4DEL: intuition: Unfolds a two-node directed cycle (`0 → 1 → 0`) that denotes the exact same hyperset as `Ω` under Aczel's AFA.
/-- Two-cycle unfolding `0 ↔ 1` (`n = 2`). -/
def twoCycle : APG 2 := {
  root := 0
  edges := fun u v => (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 0)
}

-- L4DEL: title: Redundant representation of finite ordinal two
-- L4DEL: intuition: Encodes `{∅, {∅}}` with a shared sink node vs duplicate sink edges to witness bisimulation quotient collapsing.
/-- `{∅, {∅}}` presented on 3 vertices (`0 → 1`, `0 → 2`, `1 → 2`, `2 → ∅`). -/
def twoOrdinalShared : APG 3 := {
  root := 0
  edges := fun u v =>
    (u.val == 0 && (v.val == 1 || v.val == 2)) || (u.val == 1 && v.val == 2)
}

-- L4DEL: title: Tree-unfolded presentation of finite ordinal two
-- L4DEL: intuition: Presents `{∅, {∅}}` with two distinct sink copies `(2, 3)` so canonical quotient collapses both sinks to `∅`.
/-- `{∅, {∅}}` presented on 4 vertices (`0 → 1`, `0 → 3`, `1 → 2`). -/
def twoOrdinalSplit : APG 4 := {
  root := 0
  edges := fun u v =>
    (u.val == 0 && (v.val == 1 || v.val == 3)) || (u.val == 1 && v.val == 2)
}

-- L4DEL: title: Theorem establishing Quine atom vs empty set and 2-cycle under AFA
-- L4DEL: intuition: Proves by kernel evaluation that the 2-cycle is non-well-founded, bisimilar to `Ω`, distinct from `∅`, and quotients to size 1 while split/shared `{∅,{∅}}` graphs equate.
/-- Exact AFA bisimulation & quotient invariants checked by `decide`. -/
theorem afa_bisimulation_and_quotient_verified :
    isEmpty emptyHyperset = true ∧
    isWellFounded emptyHyperset = true ∧
    hasCycles quineAtom = true ∧
    hasCycles twoCycle = true ∧
    bisimilar quineAtom twoCycle = true ∧
    bisimilar quineAtom emptyHyperset = false ∧
    canonicalSize twoCycle = 1 ∧
    bisimilar twoOrdinalShared twoOrdinalSplit = true ∧
    canonicalSize twoOrdinalSplit = 3 := by
  decide

end Hyperfields.Fields.GroundedHypersetTheory
