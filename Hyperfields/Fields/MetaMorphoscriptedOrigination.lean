import Hyperfields.Registry

/-!
# Meta-Morphoscripted-Origination

[FRAME] Finite counterfactual grid placement, guarded habitat–device wiring,
non-overlapping spatial conservation, replayable construction histories, and
chronological declaration-window validation modeled after the local workspace
witness (`meta-morphoscripted-origination-worktrees/origination-roughs`,
`tools/finite_tiling_witness.py` and `tools/validate_declarations.py`, 18
passing tests).

Provenance note: `TimeLordRaps/meta-morphoscripted-origination` `main` holds
scoping notes (`SCOPE.md`, `PLACEMENT.md`) only; this Lean module explicitly
frames the bounded finite construction witness and declaration chronology check
from the draft worktree without asserting memetic origination or sempiternality
theory closure.
-/

namespace Hyperfields.Fields.MetaMorphoscriptedOrigination

-- L4DEL: title: Meta-Morphoscripted-Origination explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Meta-Morphoscripted-Origination on its own stable explainer page.
-- L4DEL: see: Hyperfields.metaMorphoscriptedOrigination
/-- The canonical Meta-Morphoscripted-Origination record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.metaMorphoscriptedOrigination

-- L4DEL: title: Discrete two-dimensional grid cell token
-- L4DEL: intuition: Represents an abstract integer coordinate inside a finite counterfactual frame without physical distance units.
/-- Integer grid coordinate `(x, y)`. -/
structure Cell where
  x : Int
  y : Int
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Kind of component placed inside a finite frame
-- L4DEL: intuition: Separates passive habitat zones from preality sampling devices so connections join only distinct roles.
/-- Declared role of a placed component (`.habitat` or `.device`). -/
inductive ComponentKind where
  | habitat
  | device
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Guarded grid component placement with abstract cost
-- L4DEL: intuition: Binds a unique component name, kind, occupied cell footprint, and positive abstract token cost.
/-- Named grid component placed inside `TilingFrame`. -/
structure Placement where
  name : String
  kind : ComponentKind
  cells : List Cell
  cost : Nat
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Guarded connection linking a habitat and a device
-- L4DEL: intuition: Records an explicit bounded communication cost and preality channel label between a habitat and a device.
/-- Explicit link joining a placed habitat and device under a `prealityId`. -/
structure Connect where
  habitatId : String
  deviceId : String
  prealityId : String
  cost : Nat
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Single construction step in an origination history
-- L4DEL: intuition: Wraps either placing a component or connecting an existing habitat–device pair so histories stay replayable.
/-- Construction action (`Place` or `Connect`). -/
inductive OriginationStep where
  | place (component : Placement)
  | connect (link : Connect)
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Bounded counterfactual workspace frame and token budget
-- L4DEL: intuition: Fixes the finite set of allowable cells and total abstract expenditure allowed during state construction.
/-- Finite frame of allowed coordinates and maximum budget. -/
structure TilingFrame where
  cells : List Cell
  budget : Nat
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Canonicalized grid state retaining step construction history
-- L4DEL: intuition: Separates unordered sorted spatial configuration from the ordered sequence of steps that produced it.
/-- Grid components, links, and explicit replay history. -/
structure OriginationState where
  components : List Placement := []
  links : List Connect := []
  history : List OriginationStep := []
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Compute total abstract token cost spent in a state
-- L4DEL: intuition: Sums component placement costs and active connection costs cleanly against the frame budget.
/-- Total expenditure `components.cost + links.cost`. -/
def OriginationState.spent (state : OriginationState) : Nat :=
  let cCost := state.components.foldl (fun acc c => acc + c.cost) 0
  let lCost := state.links.foldl (fun acc l => acc + l.cost) 0
  cCost + lCost

-- L4DEL: title: Insert Placement in canonical name order
-- L4DEL: intuition: Keeps configuration equality independent of insertion order while preserving construction history order separately.
/-- Sort-insert `p` by `name` ascending. -/
def insertPlacement (p : Placement) : List Placement → List Placement
  | [] => [p]
  | q :: rest => if p.name < q.name then p :: q :: rest else q :: insertPlacement p rest

-- L4DEL: title: Insert Connect in canonical endpoint order
-- L4DEL: intuition: Canonicalizes `(habitatId, deviceId)` links so independent wiring steps produce identical link tables.
/-- Sort-insert `c` by `(habitatId, deviceId)` ascending. -/
def insertConnect (c : Connect) : List Connect → List Connect
  | [] => [c]
  | d :: rest =>
      let less := c.habitatId < d.habitatId || (c.habitatId == d.habitatId && c.deviceId < d.deviceId)
      if less then c :: d :: rest else d :: insertConnect c rest

-- L4DEL: title: Validate spatial, uniqueness, role, and budget invariants of a state
-- L4DEL: intuition: Refuses overlapping footprints, out-of-frame cells, duplicate names, malformed links, or budget overruns.
/-- Finite shape check matching `finite_tiling_witness._check_shape`. -/
def checkShape (frame : TilingFrame) (state : OriginationState) : Bool :=
  !frame.cells.isEmpty &&
  frame.cells.eraseDups.length == frame.cells.length &&
  state.history.length <= 512 &&
  (state.components.map (·.name)).eraseDups.length == state.components.length &&
  state.components.all (fun c =>
    !c.name.isEmpty &&
    !c.cells.isEmpty &&
    c.cost > 0 &&
    c.cells.eraseDups.length == c.cells.length &&
    c.cells.all (fun cell => frame.cells.contains cell)) &&
  (let allCells := state.components.flatMap (·.cells)
   allCells.eraseDups.length == allCells.length) &&
  (let linkPairs := state.links.map (fun l => (l.habitatId, l.deviceId))
   linkPairs.eraseDups.length == linkPairs.length) &&
  state.links.all (fun l =>
    l.habitatId != l.deviceId &&
    !l.prealityId.isEmpty &&
    l.cost > 0 &&
    state.components.any (fun c => c.name == l.habitatId && c.kind == .habitat) &&
    state.components.any (fun c => c.name == l.deviceId && c.kind == .device)) &&
  state.spent <= frame.budget

-- L4DEL: title: Apply one guarded construction step to an OriginationState
-- L4DEL: intuition: Returns the updated canonical state when invariants hold, and none if the step overlaps, over-spends, or names invalid endpoints.
/-- Single step transition returning `none` on invariant failure. -/
def applyOriginationStep (frame : TilingFrame) (state : OriginationState)
    (step : OriginationStep) : Option OriginationState :=
  let nxt : OriginationState :=
    match step with
    | .place p =>
        {
          components := insertPlacement p state.components
          links := state.links
          history := state.history ++ [step]
        }
    | .connect l =>
        {
          components := state.components
          links := insertConnect l state.links
          history := state.history ++ [step]
        }
  if checkShape frame nxt then some nxt else none

-- L4DEL: title: Replay an entire sequence of origination steps from empty state
-- L4DEL: intuition: Fails closed whenever any intermediate step breaks spatial disjointness, endpoint typing, or budget bounds.
/-- Fold `steps` sequentially starting from `{}` inside `frame`. -/
def runOriginationPlan (frame : TilingFrame) (steps : List OriginationStep) :
    Option OriginationState :=
  steps.foldlM (applyOriginationStep frame) {}

-- L4DEL: title: Check whether placed components cover the entire frame
-- L4DEL: intuition: Tests exact cell coverage of a finite frame cleanly without extrapolating beyond the finite cell list.
/-- True iff every cell in `frame.cells` is covered by some component in `state`. -/
def isTiled (frame : TilingFrame) (state : OriginationState) : Bool :=
  let covered := state.components.flatMap (·.cells)
  frame.cells.all (fun cell => covered.contains cell)

-- L4DEL: title: Chronological origination declaration window record
-- L4DEL: intuition: Enforces oldest-first temporal windows and non-ranking alphabetical tradition lists matching `validate_declarations.py`.
/-- Finite chronological window check over declaration metadata. -/
structure DeclarationWindow where
  id : String
  fromYearsAgo : Nat
  toYearsAgo : Nat
  traditions : List String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Validate origination declaration chronological and alphabetical ordering
-- L4DEL: intuition: Checks that `fromYearsAgo >= toYearsAgo` and that linked traditions are ordered strictly alphabetically so order never implies hierarchy.
/-- True iff window runs oldest-first and `traditions` is sorted without duplicates. -/
def DeclarationWindow.valid (w : DeclarationWindow) : Bool :=
  let rec sorted : List String → Bool
    | [] => true
    | [_] => true
    | a :: b :: rest => a < b && sorted (b :: rest)
  !w.id.isEmpty &&
  w.fromYearsAgo >= w.toYearsAgo &&
  !w.traditions.isEmpty &&
  sorted w.traditions

-- L4DEL: title: Theorem checking tiling, budget exhaustion refusal, and step commutation
-- L4DEL: intuition: Proves that placing habitat then device or device then habitat reaches identical footprints within budget while keeping distinct construction histories, and budget overflow or cell overlap is rejected.
/-- Finite origination frame invariants verified by `decide`. -/
theorem origination_plan_checks_budget_and_commutation :
    let frame : TilingFrame := {
      cells := [{ x := 0, y := 0 }, { x := 0, y := 1 }, { x := 1, y := 0 }, { x := 1, y := 1 }]
      budget := 4
    }
    let home : Placement := {
      name := "home", kind := .habitat, cells := [{ x := 0, y := 0 }, { x := 0, y := 1 }], cost := 1
    }
    let gate : Placement := {
      name := "gate", kind := .device, cells := [{ x := 1, y := 0 }, { x := 1, y := 1 }], cost := 2
    }
    let overlapGate : Placement := {
      gate with cells := [{ x := 0, y := 1 }, { x := 1, y := 1 }]
    }
    let link : Connect := {
      habitatId := "home", deviceId := "gate", prealityId := "checkerboard", cost := 1
    }
    let p1 := runOriginationPlan frame [.place home, .place gate, .connect link]
    let p2 := runOriginationPlan frame [.place gate, .place home, .connect link]
    (match p1, p2 with
    | some s1, some s2 =>
        isTiled frame s1 &&
        s1.spent == 4 &&
        s1.components == s2.components &&
        s1.links == s2.links &&
        s1.history != s2.history
    | _, _ => false) = true ∧
    runOriginationPlan frame [.place home, .place overlapGate] = none ∧
    runOriginationPlan { frame with budget := 3 } [.place home, .place gate, .connect link] = none ∧
    DeclarationWindow.valid {
      id := "fire-kept", fromYearsAgo := 400000, toYearsAgo := 100000, traditions := ["A", "B", "C"]
    } = true ∧
    DeclarationWindow.valid {
      id := "bad-order", fromYearsAgo := 100, toYearsAgo := 500, traditions := ["A"]
    } = false := by
  decide

end Hyperfields.Fields.MetaMorphoscriptedOrigination
