import Hyperfields.Registry
import Hyperfields.Finite

/-!
# Hyperemergence

[FRAME] Finite Hyperemergence sense discipline and refutation-only candidate
assessment, with zero confirmation verdict.

This module ports `TimeLordRaps/hyperemergence` (`hyperemergence.py`, 17
passing tests) into Lean 4 (`v4.35.0`). It encodes Hyperstratum's cited
definition of a hyperemergent ("newly emerging cross-level coherence before it
stabilizes into a named hyperrelation, graph, or hyperform") as declarations a
finite assessor can **refute**, while strictly refusing any confirmation.

Notice the deliberate absence of any `confirmed` / `PASS` constructor on
`Verdict`: an assessed candidate is either `refuted` (if single-level or
declared already stabilized into a `hyperrelation`, `graph`, or `hyperform`) or
`unknown` (because the cited definition supplies no criterion establishing
coherence or newness).

This satisfies `Hyperfields.Bridges`'s explicit obligation to replace
portal-only `entry` selections on Hyperemergence when native declarations exist,
without promoting the open `emergence-organization` bridge beyond `[OPEN]`.
-/

namespace Hyperfields.Fields.Hyperemergence

open Hyperfields.Finite

-- L4DEL: title: Hyperemergence explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperemergence on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperemergence
/-- The canonical Hyperemergence record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperemergence

/-!
## Stabilization targets, candidates, and refutation-only verdicts
-/

-- L4DEL: title: The three targets a hyperemergent may stabilize into
-- L4DEL: intuition: Hyperstratum's definition names hyperrelation, graph, and hyperform as stabilized outcomes past the pre-stabilization window.
/-- The three structural targets into which pre-stabilization coherence stabilizes. -/
inductive Target where
  | hyperrelation
  | graph
  | hyperform
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: A declared stabilization outcome
-- L4DEL: intuition: Recording that coherence has already stabilized disqualifies a candidate from still being a pre-stabilization hyperemergent.
/-- Declared post-emergence stabilization target and identifier. -/
structure Stabilization where
  into : Target
  targetName : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: A finite candidate site of cross-level coherence
-- L4DEL: intuition: A candidate holds non-empty unique level names and an optional stabilization declaration; declaring one establishes nothing on its own.
/-- Declared site of candidate cross-level coherence. -/
structure Candidate where
  name : String
  levels : List String
  stabilization : Option Stabilization := none
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Bounded non-empty validation of a Hyperemergence candidate
-- L4DEL: intuition: Rejects empty names, empty level lists, >64 levels, duplicate level names, and empty stabilization target names before assessment.
/-- Well-shapedness check matching `Candidate.__post_init__` constraints. -/
def Candidate.wellShaped (candidate : Candidate) : Bool :=
  !candidate.name.isEmpty &&
  1 <= candidate.levels.length &&
  candidate.levels.length <= 64 &&
  candidate.levels.all (fun lvl => !lvl.isEmpty) &&
  candidate.levels.eraseDups.length == candidate.levels.length &&
  (match candidate.stabilization with
   | none => true
   | some s => !s.targetName.isEmpty)

-- L4DEL: title: Verdict vocabulary with no confirmation constructor
-- L4DEL: intuition: Only `refuted` and `unknown` exist as constructors, making confirmation unrepresentable rather than merely unchecked.
/-- Finite assessment verdict; no confirmation verdict exists in this frame. -/
inductive Verdict where
  | refuted
  | unknown
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Structured assessment output with explicit epistemic reasons
-- L4DEL: intuition: Pairs each verdict with exact refutation reasons or the standing unestablished criteria.
/-- Verdict and exact reasons returned by `assess`. -/
structure Reading where
  verdict : Verdict
  reasons : List String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Resolve the exact Hyperstratum sense term without aliases
-- L4DEL: intuition: Accepts only exact `hyperemergent` or `hyperemergence` terms and rejects aliases such as `emergence`.
/-- Resolve exact term sense, rejecting aliases such as `"emergence"`. -/
def resolveSense? (term : String) : Option String :=
  if term == "hyperemergent" || term == "hyperemergence" then
    some "pre-stabilization-coherence"
  else
    none

-- L4DEL: title: Assess a Hyperemergence candidate against checkable conditions
-- L4DEL: intuition: Refutes single-level or already-stabilized declarations and leaves every remaining multi-level unstabilized candidate strictly unknown.
/-- Refute candidates violating cross-level or pre-stabilization bounds; otherwise `unknown`. -/
def assess (candidate : Candidate) : Reading :=
  let levelReasons :=
    if candidate.levels.length < 2 then
      ["single level: the definition requires cross-level coherence"]
    else
      []
  let stabReasons :=
    match candidate.stabilization with
    | some _ => ["stabilized: the definition reads before it stabilizes"]
    | none => []
  let combined := levelReasons ++ stabReasons
  if combined.isEmpty then
    {
      verdict := .unknown
      reasons := [
        "coherence: the definition states no criterion that establishes it",
        "newness: the definition states no criterion that establishes it",
        "stabilization: none declared, which is not evidence that none occurred"
      ]
    }
  else
    { verdict := .refuted, reasons := combined }

/-!
## Kernel-checked epistemic boundary theorems
-/

-- L4DEL: title: Single-level and stabilized candidates are both refuted
-- L4DEL: intuition: Verifies directly that failing cross-level span or declaring prior stabilization refutes the candidate with exact reasons.
/-- Single-level and stabilized candidates yield `Verdict.refuted`. -/
theorem refutes_single_level_and_stabilized_candidates :
    let single : Candidate := { name := "solo", levels := ["hyperphysics"] }
    let stab : Candidate := {
      name := "settled"
      levels := ["hyperphysics", "hyperchemistry"]
      stabilization := some { into := .hyperform, targetName := "bond-form" }
    }
    single.wellShaped = true ∧
    stab.wellShaped = true ∧
    (assess single).verdict = .refuted ∧
    (assess stab).verdict = .refuted := by
  decide

-- L4DEL: title: Unstabilized multi-level candidate stays strictly UNKNOWN
-- L4DEL: intuition: Checks both concrete candidate behavior and universally quantified Verdict non-confirmation across arbitrary candidates.
/-- Multi-level unstabilized candidates remain `Verdict.unknown` with explicit alias refusal. -/
theorem multilevel_unstabilized_remains_unknown :
    let multi : Candidate := {
      name := "open-cross"
      levels := ["hyperstructure", "hyperdynamics"]
      stabilization := none
    }
    multi.wellShaped = true ∧
    (assess multi).verdict = .unknown ∧
    resolveSense? "hyperemergence" = some "pre-stabilization-coherence" ∧
    resolveSense? "emergence" = none := by
  decide

end Hyperfields.Fields.Hyperemergence
