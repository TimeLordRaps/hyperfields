import Hyperfields.Registry

/-!
# Grounded Hypercalculi

[FRAME] Turing-degree arithmetic, strict oracle-level domination
(`oracleLevel > complexityRank`), budgeted finite stage evaluation
(`LeapfrogComputation`), and self-referential conclusion lifting from
`TimeLordRaps/grounded-hypercalculi`
(`src/grounded_hypercalculi/oracle_calculus.py`, 257 passing tests).

Preserves the module's explicit honesty boundary: the tier arithmetic and
`UNDECIDABLE_AT_TIER` refusal when `oracleLevel ≤ complexityRank` are exact,
whereas settled decisions strictly above `complexityRank` carry an explicit
`settledAboveTier` marker rather than pretending a computable function can decide
arbitrary halting problems.
-/

namespace Hyperfields.Fields.GroundedHypercalculi

-- L4DEL: title: Grounded Hypercalculi explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Grounded Hypercalculi on its own stable explainer page.
-- L4DEL: see: Hyperfields.groundedHypercalculi
/-- The canonical Grounded Hypercalculi record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.groundedHypercalculi

-- L4DEL: title: Finite Turing degree carrying rank and display label
-- L4DEL: intuition: Models finite levels of the arithmetic halting hierarchy (`0`, `0'`, `0''`, ...).
/-- Turing degree `0^(rank)`. -/
structure TuringDegree where
  rank : Nat
  name : String := ""
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Test whether a Turing degree is computable level zero
-- L4DEL: intuition: Distinguishes recursive degree zero from strictly elevated oracle degrees.
/-- True iff `d.rank == 0`. -/
def TuringDegree.isComputable (d : TuringDegree) : Bool :=
  d.rank == 0

-- L4DEL: title: Apply one Turing jump to raise oracle rank
-- L4DEL: intuition: Maps degree `A` at rank `k` to its halting jump `A'` at rank `k + 1`.
/-- Turing jump operator `A ↦ A'`. -/
def TuringDegree.jump (d : TuringDegree) : TuringDegree :=
  let nextRank := d.rank + 1
  let nextName :=
    if d.name.isEmpty then s!"0^({nextRank})" else d.name ++ "'"
  { rank := nextRank, name := nextName }

-- L4DEL: title: Query submitted to an oracle tower
-- L4DEL: intuition: Tags a labelled problem with the complexity rank that an oracle must strictly exceed before claiming resolution.
/-- Proposition/program query parameterized by `complexityRank`. -/
structure ComputationalQuery where
  programId : String
  inputVal : Nat
  complexityRank : Nat := 0
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Tier resolution verdict preserving placeholder boundary
-- L4DEL: intuition: Returns genuine undecidability when oracle power is insufficient, and distinguishes above-tier placeholder tokens from real halting proofs.
/-- Outcome of querying an oracle tower at `oracleLevel`. -/
inductive TierVerdict where
  | undecidableAtTier
  | placeholderAboveTier (oracleLevel : Nat)
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Evaluate oracle tier sufficiency against query complexity
-- L4DEL: intuition: Enforces `oracleLevel > complexityRank` faithfully: insufficient oracle tiers fail closed with undecidableAtTier.
/-- Tier arithmetic from `OracleTower.decide_halting`. -/
def decideAtTier (maxLevel : Nat) (query : ComputationalQuery)
    (oracleLevel : Nat) : Option TierVerdict :=
  if oracleLevel > maxLevel then
    none
  else if oracleLevel <= query.complexityRank then
    some .undecidableAtTier
  else
    some (.placeholderAboveTier oracleLevel)

-- L4DEL: title: Compute minimal oracle level required for conclusion analysis
-- L4DEL: intuition: Lifts a self-referential query at `baseRank` one tier upward to `baseRank + 1` so the tower does not stall at tier.
/-- Minimal lifting level `baseRank + 1` from `ConclusionAnalysis.analyze_conclusion`. -/
def analyzeConclusionLevel (maxLevel : Nat) (baseRank : Nat) :
    Option (Nat × TierVerdict) :=
  let req := baseRank + 1
  match decideAtTier maxLevel
      { programId := "self", inputVal := 0, complexityRank := baseRank } req with
  | some v => some (req, v)
  | none => none

-- L4DEL: title: Evaluate staged transitions up to a strict budget
-- L4DEL: intuition: Steps a transition function only within the declared stage budget and returns none instead of extrapolating past it.
/-- Exact budgeted stage stepper matching `LeapfrogComputation.leapfrog_step`. -/
def evalStagesWithinBudget {α : Type} (initial : α) (step : α → Nat → α)
    (ordinalStages maxBudget : Nat) : Option α :=
  if ordinalStages > maxBudget then
    none
  else
    let rec loop (idx remaining : Nat) (state : α) : α :=
      match remaining with
      | 0 => state
      | k + 1 => loop (idx + 1) k (step state idx)
    some (loop 0 ordinalStages initial)

-- L4DEL: title: Theorem verifying strict oracle-tier domination and budget refusal
-- L4DEL: intuition: Proves by kernel computation that rank-k oracles refuse rank-k queries, conclusion analysis lifts by one tier to succeed, and stage overflow refuses without guessing.
/-- Exact tier barrier, conclusion lift, and budget refusal verified by `decide`. -/
theorem oracle_tier_barrier_and_budget_verified :
    decideAtTier 10 { programId := "p", inputVal := 0, complexityRank := 2 } 2 =
      some .undecidableAtTier ∧
    analyzeConclusionLevel 10 2 = some (3, .placeholderAboveTier 3) ∧
    (TuringDegree.mk 0 "0").jump.rank = 1 ∧
    evalStagesWithinBudget (0 : Nat) (fun s i => s + i + 1) 4 4 = some 10 ∧
    evalStagesWithinBudget (0 : Nat) (fun s i => s + i + 1) 5 4 = none := by
  decide

end Hyperfields.Fields.GroundedHypercalculi
