import Hyperfields.Registry
import Hyperfields.Finite
import Hyperfields.Exact
import Hyperfields.Fields.Ordinatics

/-!
# Hyperprobability

[FRAME] Exact rational Markov kernels over finite universes, closed communicating
attractors, strange-loop limit exits, and transfinite ordinal guarantees
`ℍ_μ(E) < ω^ω` (or `∞`).

This module ports the exact mathematical core of `TimeLordRaps/hyperprobability`
(`SPEC.md`, `src/hyperprobability/{universe,hyper}.py`, `examples/wave_probe.py`,
local branch audited with 1,800 passing tests) into Lean 4 (`v4.35.0`), using
`Hyperfields.Exact` for rational weights and `Hyperfields.Fields.Ordinatics` for
exact Cantor normal form ordinals below `ω^ω`.

Every `FiniteUniverse n` carries an explicit positive `Scale` and integer-numerator
transition weights whose row sums equal `scale.denominator` exactly. By SPEC
Proposition 4.9, `ℍ_μ(E)` depends solely on which transitions carry strictly
positive weight (`succ`), closed communicating classes (`closedClasses`), and
exit supports at limit stages (`collapse` vs strange loops).

Upgrading this module from an `entry`-only stub discharges `Hyperfields.Bridges`'s
`reality-probability` obligation to state reality-relative possibility dynamics in
field-native terms, including direct kernel verification of `wave_probe.py`'s six
universes (`clock`, `loop`, `coin`, `fork`, `swap`, `dead end`).
-/

namespace Hyperfields.Fields.Hyperprobability

open Hyperfields.Finite
open Hyperfields.Exact
open Hyperfields.Fields.Ordinatics

-- L4DEL: title: Hyperprobability explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperprobability on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperprobability
/-- The canonical Hyperprobability record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperprobability

/-!
## Guarantees, attractors, and finite rational universes
-/

-- L4DEL: title: Transfinite guarantee value or infinity
-- L4DEL: intuition: Distinguishes ordinals below ω^ω where an event is guaranteed from `infinity` when no stage below ω^ω guarantees it.
/-- Hyperprobability value: an exact ordinal `< ω^ω` or `infinity`. -/
inductive Guarantee where
  | ordinal (value : BoundedOrdinal)
  | infinity
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Structural kind of a closed communicating attractor
-- L4DEL: intuition: Separates fixed points, deterministic periodic cycles, and branching recurrent classes just as in `hyperprobability.Attractor`.
/-- Attractor classification matching `Attractor.kind`. -/
inductive AttractorKind where
  | fixedPoint
  | periodicCycle
  | recurrentClass
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Finite-universe transition representation with exact rational weights and limit rules
-- L4DEL: intuition: Stores transition probabilities over one shared positive denominator and explicit per-level limit exit supports so containment is checked before any guarantee runs.
/-- Finite contained universe with exact rational kernel and per-level limit exit rules. -/
structure FiniteUniverse (n : Nat) where
  scale : Scale
  rows : List (Fin n × List (Fin n × Nat))
  limits : List (List (List (Fin n) × List (Fin n)))
  deriving Repr, DecidableEq

-- L4DEL: title: Validate exact containment and row stochasticity
-- L4DEL: intuition: Ensures `scale` is positive, every state in `Fin n` has one transition row, and each row's exact numerator sum equals `scale.denominator`.
/-- True when `u` is stochastic over `Fin n` with positive denominator. -/
def FiniteUniverse.wellShaped {n : Nat} (u : FiniteUniverse n) : Bool :=
  n > 0 &&
  u.scale.usable &&
  u.rows.length == n &&
  (carrier n).all fun state =>
    match u.rows.find? (·.1 == state) with
    | none => false
    | some (_, edges) =>
        !edges.isEmpty &&
        edges.all (fun e => 0 < e.2) &&
        Int.ofNat (edges.foldl (fun acc e => acc + e.2) 0) == u.scale.denominator

-- L4DEL: title: Positive-probability support graph at level 0 with optional stopped states
-- L4DEL: intuition: Forces states in `marked` to absorb cleanly at themselves while reading positive edges for all unmarked states.
/-- Level-0 adjacency list with states in `marked` made absorbing. -/
def stoppedLevel0Succ {n : Nat} (u : FiniteUniverse n) (marked : List (Fin n)) :
    List (Fin n × List (Fin n)) :=
  (carrier n).map fun q =>
    if mem q marked then (q, [q])
    else
      match u.rows.find? (·.1 == q) with
      | none => (q, [q])
      | some (_, edges) =>
          let nexts := canonical (finLe n) (toSet (edges.filterMap fun e => if e.2 > 0 then some e.1 else none))
          (q, nexts)

-- L4DEL: title: Direct successors of a state in an adjacency table
-- L4DEL: intuition: Looks up canonically ordered outgoing states without synthesizing missing edges.
/-- Direct successors of `q` in `adj`. -/
def succOf {n : Nat} (adj : List (Fin n × List (Fin n))) (q : Fin n) : List (Fin n) :=
  match adj.find? (·.1 == q) with
  | some (_, nexts) => nexts
  | none => []

-- L4DEL: title: Expand one step over a state subset
-- L4DEL: intuition: Computes the canonical union of successor sets across every state in `frontier`.
/-- One-step image of `frontier` under `adj`. -/
def stepSupport {n : Nat} (adj : List (Fin n × List (Fin n))) (frontier : List (Fin n)) : List (Fin n) :=
  let collected := frontier.flatMap (succOf adj)
  canonical (finLe n) (toSet collected)

-- L4DEL: title: Bounded reachability closure from one start state
-- L4DEL: intuition: Collects every state reachable in at least one positive-probability step within `n` iterations, remaining structurally total for `decide`.
/-- Positive-step reachable set from `start` under `adj`. -/
def reachFrom {n : Nat} (adj : List (Fin n × List (Fin n))) (start : Fin n) : List (Fin n) :=
  let init := succOf adj start
  (List.range n).foldl (fun seen _ => union (finLe n) seen (stepSupport adj seen)) init

-- L4DEL: title: Compute closed communicating classes (attractors) of an adjacency table
-- L4DEL: intuition: A finite class is closed and strongly connected exactly when every state reachable from `u` can also reach back to `u`.
/-- Canonical sorted closed communicating classes of `adj`. -/
def closedClasses {n : Nat} (adj : List (Fin n × List (Fin n))) : List (List (Fin n)) :=
  let classes := (carrier n).filterMap fun u =>
    let rU := reachFrom adj u
    if !rU.isEmpty && mem u rU && rU.all (fun v => mem u (reachFrom adj v)) then
      some rU
    else
      none
  classes.eraseDups

-- L4DEL: title: Look up canonical exit support for an attractor under a stopped limit rule
-- L4DEL: intuition: Preserves marked singleton stop states, otherwise applies the declared strange-loop rule if present or collapses the class onto itself.
/-- Exit support of closed class `cls` under `rule`, honoring stopped `marked` singletons. -/
def limitExit {n : Nat} (rule : List (List (Fin n) × List (Fin n)))
    (marked : List (Fin n)) (cls : List (Fin n)) : List (Fin n) :=
  match cls with
  | [s] => if mem s marked then [s] else
      match rule.find? (fun p => canonical (finLe n) p.1 == cls) with
      | some (_, target) => canonical (finLe n) (toSet target)
      | none => cls
  | _ =>
      match rule.find? (fun p => canonical (finLe n) p.1 == cls) with
      | some (_, target) => canonical (finLe n) (toSet target)
      | none => cls

-- L4DEL: title: Construct next-level support graph from lower-level attractors and limit rule
-- L4DEL: intuition: Connects each state `q` to the exit supports of every lower-level closed class reachable from `q`, implementing `K_{k+1}` support propagation.
/-- Level `k + 1` support graph derived from `adj` and level limit rule `rule`. -/
def nextLevelSucc {n : Nat} (adj : List (Fin n × List (Fin n)))
    (rule : List (List (Fin n) × List (Fin n))) (marked : List (Fin n)) :
    List (Fin n × List (Fin n)) :=
  let classes := closedClasses adj
  (carrier n).map fun q =>
    let rQ := reachFrom adj q
    let exits := classes.flatMap fun cls =>
      if cls.any (fun s => mem s rQ) then limitExit rule marked cls else []
    (q, canonical (finLe n) (toSet exits))

-- L4DEL: title: Order predicate for Guarantee values
-- L4DEL: intuition: Compares ordinal guarantees while treating `infinity` as strictly above every ordinal below ω^ω.
/-- Whether `g` lies strictly below ordinal bound `bound`. -/
def guaranteeLtOrdinal (g : Guarantee) (bound : BoundedOrdinal) : Bool :=
  match g with
  | .ordinal a => Ordinatics.lt a bound
  | .infinity => false

-- L4DEL: title: Ordinal maximum over a list of finite/transfinite guarantees
-- L4DEL: intuition: Computes the least upper bound of pending subtree guarantees inside `resolveAtLevel`.
/-- Maximum of a list of ordinal-valued `Guarantee`s (defaulting to `0`). -/
def maxOrdinals (gs : List Guarantee) : BoundedOrdinal :=
  gs.foldl (fun best g =>
    match g with
    | .ordinal a => if Ordinatics.lt best a then a else best
    | .infinity => best) Ordinatics.zero

-- L4DEL: title: Bounded step search resolving state guarantee at level k
-- L4DEL: intuition: Finds the smallest finite iteration count `c < n` where every unmarked state in the `c`-step support already stabilizes strictly below `ω^k`, returning `ω^k * c + β` or descending to attractors for `ω^(k+1)` vs `infinity`.
/-- Resolve `R_k(q)` from previous-level guarantees `prev` and support `adj`. -/
def resolveAtState {n : Nat} (k : Nat) (adj : List (Fin n × List (Fin n)))
    (marked : List (Fin n)) (prev : List (Fin n × Guarantee)) (q : Fin n) : Guarantee :=
  let lookup : Fin n → Guarantee := fun r =>
    match prev.find? (·.1 == r) with
    | some (_, g) => g
    | none => .infinity
  let bound := omegaPower k
  let rec loop : Nat → Nat → List (Fin n) → Option Guarantee
    | 0, _, _ => none
    | fuel + 1, count, support =>
        let pending := (support.filter (fun r => !mem r marked)).map lookup
        if pending.all (fun g => guaranteeLtOrdinal g bound) then
          some (.ordinal (Ordinatics.add (Ordinatics.mul bound (ofNat count)) (maxOrdinals pending)))
        else
          loop fuel (count + 1) (stepSupport adj support)
  match loop n 0 [q] with
  | some ans => ans
  | none =>
      let rQ := reachFrom adj q
      let missesEvent := (closedClasses adj).any fun cls =>
        match cls.head? with
        | some rep => mem rep rQ && !mem rep marked
        | none => false
      if missesEvent then .infinity else .ordinal (omegaPower (k + 1))

-- L4DEL: title: Compute hyperprobability ℍ_q(E) for every state of a FiniteUniverse
-- L4DEL: intuition: Iterates level-by-level from `k = 0` through `limits.length` mirroring `hyper._guarantees` exactly.
/-- Compute `ℍ_q(marked)` for every `q : Fin n`. -/
def guarantees {n : Nat} (u : FiniteUniverse n) (marked : List (Fin n)) :
    List (Fin n × Guarantee) :=
  let initAdj := stoppedLevel0Succ u marked
  let initVals : List (Fin n × Guarantee) := (carrier n).map fun q =>
    if mem q marked then (q, .ordinal Ordinatics.zero) else (q, .infinity)
  let rec foldLevels : Nat → List (Fin n × List (Fin n)) →
      List (List (List (Fin n) × List (Fin n))) → List (Fin n × Guarantee) →
      List (Fin n × Guarantee)
    | k, adj, [], vals =>
        (carrier n).map fun q => (q, resolveAtState k adj marked vals q)
    | k, adj, rule :: restRules, vals =>
        let nextVals := (carrier n).map fun q => (q, resolveAtState k adj marked vals q)
        let nextAdj := nextLevelSucc adj rule marked
        foldLevels (k + 1) nextAdj restRules nextVals
  foldLevels 0 initAdj u.limits initVals

-- L4DEL: title: Extract ℍ_q(E) for one initial state q
-- L4DEL: intuition: Looks up the exact computed ordinal guarantee from a single starting state.
/-- Hyperprobability `ℍ_q(marked)` starting from state `q`. -/
def guaranteeFrom {n : Nat} (u : FiniteUniverse n) (marked : List (Fin n)) (q : Fin n) :
    Guarantee :=
  match (guarantees u marked).find? (·.1 == q) with
  | some (_, g) => g
  | none => .infinity

/-!
## Wave-probe specimen universes from `examples/wave_probe.py`
-/

-- L4DEL: title: Pure 2-cycle clock probe universe
-- L4DEL: intuition: Deterministic period-2 clock reaching target state 1 from 0 in exact step 1.
/-- Wave-probe clock (`0=tick -> 1=tock -> 0`). -/
def waveClock : FiniteUniverse 2 :=
  {
    scale := { denominator := 1 }
    rows := [(0, [(1, 1)]), (1, [(0, 1)])]
    limits := []
  }

-- L4DEL: title: Fair coin probe universe
-- L4DEL: intuition: Equal exact 1/2 transitions to H and T guarantee H only at ω, never finitely.
/-- Wave-probe fair coin (`0=H`, `1=T`, scale 2). -/
def waveCoin : FiniteUniverse 2 :=
  {
    scale := { denominator := 2 }
    rows := [(0, [(0, 1), (1, 1)]), (1, [(0, 1), (1, 1)])]
    limits := []
  }

-- L4DEL: title: Strange-loop escape probe universe
-- L4DEL: intuition: Finite states loop between 0 and 1 until limit rule 1 breaks out to state 2 at stage ω.
/-- Wave-probe loop (`0 ↔ 1`, limit `{0, 1} -> {2}`, `2 -> 2`). -/
def waveLoop : FiniteUniverse 3 :=
  {
    scale := { denominator := 1 }
    rows := [(0, [(1, 1)]), (1, [(0, 1)]), (2, [(2, 1)])]
    limits := [[([0, 1], [2])]]
  }

-- L4DEL: title: Branching strange-loop fork probe universe
-- L4DEL: intuition: Escapes the loop at ω into a split branch requiring at most 2 extra steps, yielding exact guarantee ω + 2.
/-- Wave-probe fork (`0 ↔ 1`, limit `{0,1} -> {2,3}`, `2->5`, `3->4->5`, `5->5`). -/
def waveFork : FiniteUniverse 6 :=
  {
    scale := { denominator := 1 }
    rows := [(0, [(1, 1)]), (1, [(0, 1)]), (2, [(5, 1)]), (3, [(4, 1)]), (4, [(5, 1)]), (5, [(5, 1)])]
    limits := [[([0, 1], [2, 3])]]
  }

-- L4DEL: title: Two-level swap probe universe reaching ω^2
-- L4DEL: intuition: Swaps two fixed points at level 1 before a level-2 exit reaches target 2 at exact stage ω^2.
/-- Wave-probe swap (`0->0, 1->1, 2->2`, `L1: {0}->1, {1}->0`, `L2: {0,1}->2`). -/
def waveSwap : FiniteUniverse 3 :=
  {
    scale := { denominator := 1 }
    rows := [(0, [(0, 1)]), (1, [(1, 1)]), (2, [(2, 1)])]
    limits := [[([0], [1]), ([1], [0])], [([0, 1], [2])]]
  }

-- L4DEL: title: Disconnected dead-end probe universe returning infinity
-- L4DEL: intuition: Fixed point 0 never communicates with target 1 at any stage below ω^ω, yielding exact guarantee ∞.
/-- Wave-probe dead end (`0->0`, `1->1`, start `0`, event `[1]`). -/
def waveDeadEnd : FiniteUniverse 2 :=
  {
    scale := { denominator := 1 }
    rows := [(0, [(0, 1)]), (1, [(1, 1)])]
    limits := []
  }

-- L4DEL: title: Kernel-checked wave-probe ordinal guarantee theorem
-- L4DEL: intuition: Proves directly via `decide` that all six rational/deterministic universes produce their exact transfinite guarantees: 1, ω, ω, ω+2, ω^2, and ∞.
/-- Exact Lean verification of all six `examples/wave_probe.py` guarantees (`1`, `ω`, `ω`, `ω + 2`, `ω^2`, `∞`). -/
theorem wave_probe_guarantees_match_exact_ordinals :
    waveClock.wellShaped = true ∧
    waveCoin.wellShaped = true ∧
    waveLoop.wellShaped = true ∧
    waveFork.wellShaped = true ∧
    waveSwap.wellShaped = true ∧
    waveDeadEnd.wellShaped = true ∧
    guaranteeFrom waveClock [1] 0 = .ordinal Ordinatics.one ∧
    guaranteeFrom waveCoin [0] 1 = .ordinal Ordinatics.omega ∧
    guaranteeFrom waveLoop [2] 0 = .ordinal Ordinatics.omega ∧
    guaranteeFrom waveFork [5] 0 = .ordinal (Ordinatics.add Ordinatics.omega (Ordinatics.ofNat 2)) ∧
    guaranteeFrom waveSwap [2] 0 = .ordinal (Ordinatics.omegaPower 2) ∧
    guaranteeFrom waveDeadEnd [1] 0 = .infinity := by
  decide

end Hyperfields.Fields.Hyperprobability
