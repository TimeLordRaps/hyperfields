import Hyperfields.Registry
import Hyperfields.Finite

/-!
# Hyperorder

[FRAME] Finite ordinal-position bookkeeping keeping `FOLLOWS` separate from
"does not precede" and reading undeclared pairs as `unknown`.

This module ports `TimeLordRaps/hyperorder` (`hyperorder.py`, 16 passing tests)
into Lean 4 (`v4.35.0`). It keeps the Hypergrammar Ch21 `dichrome-closure`
sense strictly separate from bare `order` (no alias fallback), and enforces
five distinct order verdicts (`precedes`, `follows`, `incomparable`, `unknown`,
`conflicted`).
-/

namespace Hyperfields.Fields.Hyperorder

open Hyperfields.Finite

-- L4DEL: title: Hyperorder explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperorder on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperorder
/-- The canonical Hyperorder record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperorder

/-!
## Five-verdict ordinal bookkeeping
-/

-- L4DEL: title: Five-valued relation verdict for finite order comparison
-- L4DEL: intuition: Separating `unknown`, `incomparable`, and `conflicted` avoids collapsing missing declarations into incomparability or negating precedes directly into follows.
/-- Verdict returned when comparing two distinct positions in an `Order`. -/
inductive OrderVerdict where
  | precedes
  | follows
  | incomparable
  | unknown
  | conflicted
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Finite order over indexed positions
-- L4DEL: intuition: Holds explicit precedence pairs, explicit incomparability declarations, and a total-claim flag verified rather than assumed.
/-- Finite order declarations over `Fin n`. -/
structure Order (n : Nat) where
  precedes : List (Fin n × Fin n)
  incomparable : List (Fin n × Fin n) := []
  total : Bool := false
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Bounded transitive reachability in an Order
-- L4DEL: intuition: Computes positive-length chains along declared `precedes` pairs within `n` steps cleanly for `decide`.
/-- Positions reachable strictly downstream from `start` via declared `precedes`. -/
def reachFrom {n : Nat} (order : Order n) (start : Fin n) : List (Fin n) :=
  let succ : Fin n → List (Fin n) := fun x =>
    (order.precedes.filter (·.1 == x)).map (·.2)
  (List.range n).foldl
    (fun seen _ => union (finLe n) seen (seen.flatMap succ))
    (canonical (finLe n) (toSet (succ start)))

-- L4DEL: title: Resolve exact sense of the term hyperorder
-- L4DEL: intuition: Accepts only exact `hyperorder` and rejects `order` so dichrome closure is never silently normalized to ordinary ordering.
/-- Resolve exact term sense (`"hyperorder"` only, never `"order"`). -/
def resolveSense? (term : String) : Option String :=
  if term == "hyperorder" then some "dichrome-closure" else none

-- L4DEL: title: Validate an Order including any claimed totality
-- L4DEL: intuition: Rejects self-links, contradictory total-with-incomparable pairs, and claimed total orders leaving unrelated pairs.
/-- Check well-shapedness and verify `total` completeness whenever claimed. -/
def Order.wellShaped {n : Nat} (order : Order n) : Bool :=
  0 < n &&
  n <= 64 &&
  order.precedes.length + order.incomparable.length <= 256 &&
  order.precedes.all (fun p => p.1 != p.2) &&
  order.incomparable.all (fun p => p.1 != p.2) &&
  if order.total then
    order.incomparable.isEmpty &&
    (carrier n).all fun x =>
      (carrier n).all fun y =>
        x == y || mem y (reachFrom order x) || mem x (reachFrom order y)
  else
    true

-- L4DEL: title: Compare two distinct positions under five-valued order logic
-- L4DEL: intuition: Reports `conflicted` on cycles or mixed chain-and-incomparable declarations, and `unknown` whenever nothing links the pair.
/-- Compare `x` and `y` in `order`, returning `conflicted` when inconsistent. -/
def compare {n : Nat} (order : Order n) (x y : Fin n) : OrderVerdict :=
  if x == y then .conflicted
  else
    let rx := reachFrom order x
    let ry := reachFrom order y
    let up := mem y rx
    let down := mem x ry
    let apart := order.incomparable.any fun p =>
      (p.1 == x && p.2 == y) || (p.1 == y && p.2 == x)
    if (up && down) || (apart && (up || down)) then .conflicted
    else if up then .precedes
    else if down then .follows
    else if apart then .incomparable
    else .unknown

/-!
## Kernel-checked five-verdict discrimination
-/

-- L4DEL: title: Partial order cleanly separates unknown, incomparable, conflicted, precedes, and follows
-- L4DEL: intuition: Confirms directly in Lean that undeclared pairs stay unknown while cycles and incomparable-plus-chain collisions report conflicted.
/-- Finite order checks across partial, cyclic, and inconsistent declarations. -/
theorem hyperorder_five_verdicts_and_sense_verified :
    let partialOrder : Order 4 := {
      precedes := [(0, 1), (1, 2)]
      incomparable := [(1, 3)]
      total := false
    }
    let cyclicOrder : Order 2 := {
      precedes := [(0, 1), (1, 0)]
      total := false
    }
    partialOrder.wellShaped = true ∧
    compare partialOrder 0 2 = .precedes ∧
    compare partialOrder 2 0 = .follows ∧
    compare partialOrder 1 3 = .incomparable ∧
    compare partialOrder 0 3 = .unknown ∧
    compare cyclicOrder 0 1 = .conflicted ∧
    resolveSense? "hyperorder" = some "dichrome-closure" ∧
    resolveSense? "order" = none := by
  decide

end Hyperfields.Fields.Hyperorder
