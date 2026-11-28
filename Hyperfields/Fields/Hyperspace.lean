import Hyperfields.Registry
import Hyperfields.Finite

/-!
# Hyperspace

[FRAME] Finite placement slice, declared observation channels, witness records,
and consecutive-slot adjacency without inferring physical travel or all-possible
observability.

This module ports `TimeLordRaps/hyperspace` (`hyperspace.py`, 7 passing tests)
into Lean 4 (`v4.35.0`), completing the `hypergeometry : hyperspace` structural
pairing in `Hyperfields.Architecture`.
-/

namespace Hyperfields.Fields.Hyperspace

open Hyperfields.Finite

-- L4DEL: title: Hyperspace explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperspace on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperspace
/-- The canonical Hyperspace record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperspace

/-!
## Placements, channels, and observations
-/

-- L4DEL: title: Observation channel linking two reality presentations
-- L4DEL: intuition: Names observer, target, and channel label explicitly rather than inferring universal visibility.
/-- Directed named observation channel from `observer` to `target`. -/
structure Channel (n : Nat) where
  observer : Fin n
  target : Fin n
  name : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Bound observation witness record along a channel
-- L4DEL: intuition: Records an observation event on a declared channel without auditing external witness truth.
/-- Witness record bound to a declared `(observer, target, channel)` link. -/
structure Observation (n : Nat) where
  observer : Fin n
  target : Fin n
  channel : String
  witnessId : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Finite hyperspace slice pairing reality slots, channels, and observations
-- L4DEL: intuition: Holds injective slot coordinates alongside explicit channels and observation records on `Fin n`.
/-- Abstract hyperspace placement slice over `Fin n`. -/
structure Slice (n : Nat) where
  slots : List (Fin n × Int)
  channels : List (Channel n)
  observations : List (Observation n) := []
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Look up the integer display slot assigned to a reality
-- L4DEL: intuition: Reads the assigned slot without treating integers as continuous spatial coordinates.
/-- Return the slot assigned to `reality` if present. -/
def Slice.slotOf {n : Nat} (slice : Slice n) (reality : Fin n) : Option Int :=
  match slice.slots.find? (·.1 == reality) with
  | some p => some p.2
  | none => none

-- L4DEL: title: Validate injectivity and channel binding on a Slice
-- L4DEL: intuition: Enforces unique slots, bounded slice sizes, unique channel keys, and observations bound to existing declared channels.
/-- Well-shapedness check matching `hyperspace.Slice.__post_init__`. -/
def Slice.wellShaped {n : Nat} (slice : Slice n) : Bool :=
  0 < n &&
  n <= 64 &&
  slice.slots.length == n &&
  (slice.slots.map (·.1)).eraseDups.length == n &&
  (slice.slots.map (·.2)).eraseDups.length == n &&
  slice.channels.length <= 256 &&
  slice.observations.length <= 256 &&
  slice.channels.all (fun ch => !ch.name.isEmpty) &&
  slice.channels.eraseDups.length == slice.channels.length &&
  slice.observations.all (fun obs =>
    !obs.witnessId.isEmpty &&
    slice.channels.any fun ch =>
      ch.observer == obs.observer && ch.target == obs.target && ch.name == obs.channel) &&
  slice.observations.eraseDups.length == slice.observations.length

-- L4DEL: title: Check unit slot adjacency between two placed realities
-- L4DEL: intuition: Two realities are adjacent iff their assigned integer slots differ by 1, implying neither channel existence nor physical motion.
/-- Check `|slot(left) - slot(right)| == 1`. -/
def adjacent {n : Nat} (slice : Slice n) (left right : Fin n) : Bool :=
  match slice.slotOf left, slice.slotOf right with
  | some a, some b => a - b == 1 || b - a == 1
  | _, _ => false

-- L4DEL: title: Direct declared observable targets from an observer
-- L4DEL: intuition: Returns only targets named by declared outgoing channels rather than all transitive paths.
/-- Direct targets reachable from `observer` along declared channels. -/
def observableFrom {n : Nat} (slice : Slice n) (observer : Fin n) : List (Fin n) :=
  canonical (finLe n) (toSet ((slice.channels.filter (·.observer == observer)).map (·.target)))

-- L4DEL: title: Recorded observed targets from an observer
-- L4DEL: intuition: Separates recorded observation witnesses from mere channel possibility.
/-- Targets with at least one recorded `Observation` from `observer`. -/
def observedFrom {n : Nat} (slice : Slice n) (observer : Fin n) : List (Fin n) :=
  canonical (finLe n) (toSet ((slice.observations.filter (·.observer == observer)).map (·.target)))

-- L4DEL: title: Kernel check of slot adjacency vs channel observability separation
-- L4DEL: intuition: Proves on a finite 3-reality slice that adjacent placement does not create a channel and declared channels need not carry observation witnesses.
/-- Placement adjacency, channel observability, and recorded observations stay distinct. -/
theorem hyperspace_slice_separates_placement_and_observation :
    let slice : Slice 3 := {
      slots := [(0, 10), (1, 11), (2, 20)]
      channels := [{ observer := 0, target := 2, name := "probe" }]
      observations := []
    }
    slice.wellShaped = true ∧
    adjacent slice 0 1 = true ∧
    adjacent slice 0 2 = false ∧
    observableFrom slice 0 = [2] ∧
    observedFrom slice 0 = [] := by
  decide

end Hyperfields.Fields.Hyperspace
