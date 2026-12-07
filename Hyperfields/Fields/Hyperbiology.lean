import Hyperfields.Registry

/-!
# Hyperbiology

[FRAME] Finite organizational wiring counterexample and coarsest exact
observational quotient from `TimeLordRaps/hyperbiology`
(`research/comprehension_witness.py` on `main`, 8 passing tests), plus a
bounded integer stoichiometry check inspired by the local metabolism draft
(`hyperbiology-worktrees/manual-metabolism-20261002`).

Preserves `hyperbiology/README.md`'s explicit epistemic boundary:
- This module does **not** define biological life or supply a grounded
  hyperbiology theory (which awaits a complete hyperchemistry foundation).
- It verifies constructively that identical component operations (`NOT`,
  `identity`) yield distinct macroscopic cycles under different wiring
  (`.feedback` period `4` vs `.feedforward` period `1`), and that the coarsest
  future-preserving whole-state machine (`observationalQuotient`) depends jointly
  on wiring and the declared observer boundary.
-/

namespace Hyperfields.Fields.Hyperbiology

-- L4DEL: title: Hyperbiology explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperbiology on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperbiology
/-- The canonical Hyperbiology record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperbiology

-- L4DEL: title: Organizational wiring mode for the two-bit witness
-- L4DEL: intuition: Separates cyclic feedback wiring (NOT reads bit b) from acyclic feedforward wiring (NOT reads constant zero) using the same gate inventory.
/-- Feedback vs feedforward interconnection over `(NOT, identity)`. -/
inductive Wiring where
  | feedback
  | feedforward
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Two-bit composite component state
-- L4DEL: intuition: Represents the discrete state pair `(a, b)` evolved synchronously by the component operators.
/-- Two-bit state pair `(a, b)` for `comprehension_witness.py`. -/
structure BitState where
  a : Bool
  b : Bool
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Single deterministic organizational update step
-- L4DEL: intuition: Applies NOT and identity simultaneously under either feedback `(¬b, a)` or feedforward `(true, a)`.
/-- Single transition step matching `comprehension_witness.transition`. -/
def transition (wiring : Wiring) (state : BitState) : BitState :=
  match wiring with
  | .feedback => { a := !state.b, b := state.a }
  | .feedforward => { a := true, b := state.a }

-- L4DEL: title: Canonical enumeration of all four BitStates
-- L4DEL: intuition: Fixes the exact deterministic ordering `((0,0), (0,1), (1,0), (1,1))` used by Python tests.
/-- All four `BitState` pairs in lexicographic `(a, b)` order. -/
def allBitStates : List BitState := [
  { a := false, b := false },
  { a := false, b := true },
  { a := true, b := false },
  { a := true, b := true }
]

-- L4DEL: title: Encode BitState into Fin 4 index
-- L4DEL: intuition: Maps `(false,false) → 0 .. (true,true) → 3` so generic finite quotient refinement applies directly.
/-- Bijection from `BitState` to `Fin 4`. -/
def bitStateToFin (s : BitState) : Fin 4 :=
  match s.a, s.b with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

-- L4DEL: title: Decode Fin 4 index back to BitState
-- L4DEL: intuition: Inverse of `bitStateToFin` for running `transition` as a `Fin 4 → Fin 4` map.
/-- Inverse bijection from `Fin 4` to `BitState`. -/
def finToBitState (idx : Fin 4) : BitState :=
  match idx.val with
  | 0 => { a := false, b := false }
  | 1 => { a := false, b := true }
  | 2 => { a := true, b := false }
  | _ => { a := true, b := true }

-- L4DEL: title: Bounded trace of organizational updates
-- L4DEL: intuition: Records initial state followed by `steps` synchronous applications of `transition`.
/-- Initial state plus `steps` sequential updates matching `comprehension_witness.trace`. -/
def trace (wiring : Wiring) (init : BitState) (steps : Nat) : List BitState :=
  let rec go (rem : Nat) (cur : BitState) (acc : List BitState) : List BitState :=
    match rem with
    | 0 => acc.reverse
    | k + 1 =>
        let nxt := transition wiring cur
        go k nxt (nxt :: acc)
  go steps init [init]

-- L4DEL: title: Transient prefix length and cycle period of an orbit
-- L4DEL: intuition: Captures the exact number of burn-in steps before repeating along with the repeating period.
/-- Eventual `(transient, period)` descriptor returned by `eventualCycle`. -/
structure CycleReading where
  transient : Nat
  period : Nat
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Compute eventual cycle transient and period on the two-bit system
-- L4DEL: intuition: Iterates transitions until the first repeated state within 5 steps, recovering `(0, 4)` for feedback and `(2, 1)` from `(0, 0)` on feedforward.
/-- Compute `(transient, period)` matching `comprehension_witness.eventual_cycle`. -/
def eventualCycle (wiring : Wiring) (init : BitState) : CycleReading :=
  let rec go (fuel idx : Nat) (cur : BitState) (seen : List (BitState × Nat)) :
      CycleReading :=
    match fuel with
    | 0 => { transient := 0, period := 0 }
    | k + 1 =>
        let curIdx := bitStateToFin cur
        let _ := curIdx
        let updatedSeen := (cur, idx) :: seen
        let nxt := transition wiring cur
        match updatedSeen.find? (·.1 == nxt) with
        | some (_, firstIdx) => { transient := firstIdx, period := idx + 1 - firstIdx }
        | none => go k (idx + 1) nxt updatedSeen
  go 8 0 init []

-- L4DEL: title: Group finite states into first-appearance signature blocks
-- L4DEL: intuition: Preserves Python `dict.setdefault` block ordering when partitioning states by equal `(obs, nextBlock)` signatures.
/-- Deterministic signature grouping preserving first-appearance block order. -/
def groupBySig {n : Nat} (sigOf : Fin n → Nat × Nat) : List (List (Fin n)) :=
  let insertState (acc : List ((Nat × Nat) × List (Fin n))) (s : Fin n) :
      List ((Nat × Nat) × List (Fin n)) :=
    let sig := sigOf s
    if acc.any (·.1 == sig) then
      acc.map fun entry =>
        if entry.1 == sig then (entry.1, entry.2 ++ [s]) else entry
    else
      acc ++ [(sig, [s])]
  (List.finRange n).foldl insertState [] |>.map (·.2)

-- L4DEL: title: Look up which block contains a given finite state
-- L4DEL: intuition: Maps each state inside a partition back to its block index during observational quotient refinement.
/-- Zero-based index of the block in `blocks` containing `s`. -/
def blockIndexOf {n : Nat} (blocks : List (List (Fin n))) (s : Fin n) : Nat :=
  let rec go (idx : Nat) : List (List (Fin n)) → Nat
    | [] => 0
    | b :: rest => if b.contains s then idx else go (idx + 1) rest
  go 0 blocks

-- L4DEL: title: Compute coarsest observation-preserving whole-state quotient
-- L4DEL: intuition: Iteratively splits state blocks whenever members share current observation yet transition into distinct future blocks, halting at the fixed point.
/-- Coarsest exact whole `(blocks, nextBlock)` matching `comprehension_witness.observational_quotient`. -/
def observationalQuotient {n : Nat} (step : Fin n → Fin n) (observe : Fin n → Nat) :
    List (List (Fin n)) × List Nat :=
  let initBlocks := groupBySig (fun s => (observe s, 0))
  let refineStep (blocks : List (List (Fin n))) : List (List (Fin n)) :=
    groupBySig (fun s => (observe s, blockIndexOf blocks (step s)))
  let rec fix (fuel : Nat) (blocks : List (List (Fin n))) : List (List (Fin n)) :=
    match fuel with
    | 0 => blocks
    | k + 1 =>
        let nextBlocks := refineStep blocks
        if nextBlocks == blocks then blocks else fix k nextBlocks
  let finalBlocks := fix n initBlocks
  let nextBlock := finalBlocks.filterMap fun members =>
    members.head?.map (fun rep => blockIndexOf finalBlocks (step rep))
  (finalBlocks, nextBlock)

-- L4DEL: title: Helper computing Fin 4 observational quotient for wiring and observer
-- L4DEL: intuition: Specializes `observationalQuotient` onto `transition wiring` for direct parity comparisons with Python.
/-- Quotient of `allBitStates` under `wiring` and boundary observation `obs`. -/
def wiringQuotient (wiring : Wiring) (obs : BitState → Nat) :
    List (List (Fin 4)) × List Nat :=
  observationalQuotient (n := 4)
    (fun i => bitStateToFin (transition wiring (finToBitState i)))
    (fun i => obs (finToBitState i))

-- L4DEL: title: Stoichiometry conservation check for finite metabolic reactions
-- L4DEL: intuition: Checks net charge neutrality and per-constituent-tag integer preservation across consumes and produces vectors (inspired by `manual-metabolism-20261002`).
/-- Finite catalytic reaction balance `[netCharge == 0 ∧ all tag differences == 0]`. -/
def reactionBalanced (speciesCharges : List Int) (speciesAtoms : List (List Int))
    (consumes produces : List Nat) : Bool :=
  let netOf (weights : List Int) : Int :=
    (List.zip weights (List.zip consumes produces)).foldl
      (fun acc (w, (c, p)) => acc + w * ((p : Int) - (c : Int))) 0
  speciesCharges.length == consumes.length &&
  produces.length == consumes.length &&
  consumes.any (· > 0) &&
  netOf speciesCharges == 0 &&
  speciesAtoms.all (fun row => row.length == consumes.length && netOf row == 0)

-- L4DEL: title: Theorem proving wiring changes macroscopic period despite fixed component gates
-- L4DEL: intuition: Verifies across all 4 two-bit states that feedback yields period 4 whereas feedforward yields period 1 using identical NOT and identity parts.
/-- Identical component operators yield period `4` vs `1` solely from wiring. -/
theorem same_inventory_wiring_changes_period :
    allBitStates.all (fun s => (eventualCycle .feedback s).period == 4) = true ∧
    allBitStates.all (fun s => (eventualCycle .feedforward s).period == 1) = true ∧
    eventualCycle .feedforward { a := false, b := false } = { transient := 2, period := 1 } := by
  decide

-- L4DEL: title: Theorem verifying observational quotient sensitivity to wiring and observer boundary
-- L4DEL: intuition: Proves that observing bit `a` leaves 4 distinct whole states under feedback and collapses to 2 under feedforward, while blind/full observers give 1 and 4.
/-- Exact quotient sizes and block transitions verified by `decide`. -/
theorem observer_quotient_depends_on_wiring_and_observer :
    let obsA : BitState → Nat := fun s => if s.a then 1 else 0
    let obsBlind : BitState → Nat := fun _ => 0
    let obsFull : BitState → Nat := fun s => (bitStateToFin s).val
    let (fbBlocks, fbNext) := wiringQuotient .feedback obsA
    let (ffBlocks, ffNext) := wiringQuotient .feedforward obsA
    fbBlocks.length = 4 ∧
    fbNext = [2, 0, 3, 1] ∧
    ffBlocks.length = 2 ∧
    ffNext = [1, 1] ∧
    (wiringQuotient .feedforward obsBlind).1.length = 1 ∧
    (wiringQuotient .feedforward obsFull).1.length = 4 ∧
    reactionBalanced [1, 1, 0, 1] [[1, 1, 0, 1], [0, 0, 1, 1]] [1, 0, 1, 0] [0, 0, 0, 1] = true ∧
    reactionBalanced [1, 1, 0, 1] [[1, 1, 0, 1], [0, 0, 1, 1]] [1, 0, 0, 0] [0, 1, 0, 1] = false := by
  decide

end Hyperfields.Fields.Hyperbiology
