import Hyperfields.Registry
import Hyperfields.Finite

/-!
# Hypertime

[FRAME] Finite branching/order frames over reality display indices without an
outside physical clock.

This module ports `TimeLordRaps/hypertime` (`hypertime.py`, 5 passing tests)
into Lean 4 (`v4.35.0`), completing the `hypertopology : hypertime` structural
pairing in `Hyperfields.Architecture`. Every declared `Advance` strictly
increases the abstract display index, while ties in index remain distinct from
simultaneity or causal precedence unless an explicit advance path connects them.
-/

namespace Hyperfields.Fields.Hypertime

open Hyperfields.Finite

-- L4DEL: title: Hypertime explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hypertime on its own stable explainer page.
-- L4DEL: see: Hyperfields.hypertime
/-- The canonical Hypertime record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hypertime

/-!
## Display indices, strict advances, and explicit path precedence
-/

-- L4DEL: title: Abstract display frame of reality indices and declared advances
-- L4DEL: intuition: Stores non-physical integer display indices and ordered transitions whose strict index increase is checked explicitly.
/-- Finite hypertime frame over `Fin n`. -/
structure TimeFrame (n : Nat) where
  indices : List (Fin n × Int)
  advances : List (Fin n × Fin n)
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Look up display index of a presented reality
-- L4DEL: intuition: Retrieves the abstract order coordinate assigned to a node cleanly.
/-- Display index assigned to `reality`, if present. -/
def TimeFrame.indexOf {n : Nat} (frame : TimeFrame n) (reality : Fin n) : Option Int :=
  match frame.indices.find? (·.1 == reality) with
  | some p => some p.2
  | none => none

-- L4DEL: title: Validate frame size, unique identities, and strictly increasing advances
-- L4DEL: intuition: Refuses duplicate identities, duplicate advance pairs, or any advance whose target index is not strictly greater than its source index.
/-- Well-shapedness check matching `hypertime.Frame.__post_init__`. -/
def TimeFrame.wellShaped {n : Nat} (frame : TimeFrame n) : Bool :=
  0 < n &&
  n <= 64 &&
  frame.indices.length == n &&
  (frame.indices.map (·.1)).eraseDups.length == n &&
  frame.advances.length <= 256 &&
  frame.advances.eraseDups.length == frame.advances.length &&
  frame.advances.all fun step =>
    match frame.indexOf step.1, frame.indexOf step.2 with
    | some a, some b => a < b
    | _, _ => false

-- L4DEL: title: Check explicit finite advance reachability between two realities
-- L4DEL: intuition: Distinguishes declared path precedence from mere numeric display-index ordering when no advance connects two realities.
/-- True iff an explicit nonempty path of `advances` leads from `earlier` to `later`. -/
def declaredPrecedes {n : Nat} (frame : TimeFrame n) (earlier later : Fin n) : Bool :=
  if earlier == later then false
  else
    let succ : Fin n → List (Fin n) := fun x =>
      (frame.advances.filter (·.1 == x)).map (·.2)
    let reach := (List.range n).foldl
      (fun seen _ => union (finLe n) seen (seen.flatMap succ))
      (canonical (finLe n) (toSet (succ earlier)))
    mem later reach

-- L4DEL: title: Kernel verification of Hypertime advance invariants and branching independence
-- L4DEL: intuition: Verifies that non-decreasing advances fail validation and that parallel branches with ordered display indices stay unrelated unless connected by advances.
/-- Checks monotone advance validation and distinguishes index order from `declaredPrecedes`. -/
theorem hypertime_monotone_advances_and_branching_verified :
    let branching : TimeFrame 3 := {
      indices := [(0, 0), (1, 1), (2, 2)]
      advances := [(0, 1)]
    }
    let badBackward : TimeFrame 2 := {
      indices := [(0, 5), (1, 5)]
      advances := [(0, 1)]
    }
    branching.wellShaped = true ∧
    !badBackward.wellShaped = true ∧
    declaredPrecedes branching 0 1 = true ∧
    declaredPrecedes branching 0 2 = false ∧
    declaredPrecedes branching 1 2 = false := by
  decide

end Hyperfields.Fields.Hypertime
