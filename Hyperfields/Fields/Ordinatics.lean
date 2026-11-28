import Hyperfields.Registry
import Hyperfields.Finite

/-!
# Ordinatics

[FRAME] Exact Cantor normal form ordinal arithmetic below ω^ω.

This module provides a decidable finite-coefficient Lean counterpart of the
Cantor normal form arithmetic in `TimeLordRaps/ordinatics`
(`src/ordinatics/ordinals.py`, local checkout audited at Lean `v4.35.0`), paired
with the canonical ecosystem explainer entry below.

Every ordinal strictly below `ω^ω` is uniquely represented by a trimmed list of
natural-number coefficients `[c₀, c₁, ..., cₘ]` ordered by ascending exponent of
`ω`:

```
cₘ · ω^m + ... + c₁ · ω + c₀   with cₘ ≠ 0 when nonzero.
```

Ordinary ordinal addition (`+`) and multiplication (`*`) are noncommutative
(`1 + ω = ω < ω + 1` and `2 * ω = ω < ω * 2`), whereas Hessenberg natural sum
(`hessenbergAdd`) and product (`hessenbergMul`) add and multiply normal forms
like commutative polynomials. Left subtraction (`leftSub`) recovers the unique
right cofactor `γ` such that `β + γ = α` whenever `β ≤ α`.

What is **not** claimed here is representation of ordinals at or above `ε₀` or a
proof of external proof-theoretic consistency. Every operation below computes
over exact finite lists of natural numbers and reduces directly under `decide`.
-/

namespace Hyperfields.Fields.Ordinatics

open Hyperfields

-- L4DEL: title: Ordinatics explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Ordinatics on its own stable explainer page.
-- L4DEL: see: Hyperfields.ordinatics
/-- The canonical Ordinatics record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.ordinatics

/-!
## Cantor normal form representation below ω^ω
-/

-- L4DEL: title: Trim trailing zeroes from a coefficient list
-- L4DEL: intuition: Cantor normal form has no leading zero term, so trailing zero coefficients at high exponents must be stripped canonically.
/-- Strip trailing zero coefficients from an ascending-exponent list. -/
def trimTrailingZeros : List Nat → List Nat
  | [] => []
  | head :: tail =>
      let trimmed := trimTrailingZeros tail
      if trimmed.isEmpty && head == 0 then [] else head :: trimmed

-- L4DEL: title: An ordinal strictly below ω^ω
-- L4DEL: intuition: Store Cantor normal form coefficients in ascending exponent order so ordinary, Hessenberg, and subtraction operations reduce structurally.
/-- An ordinal strictly below `ω^ω`, stored in ascending exponent order. -/
structure BoundedOrdinal where
  coefficients : List Nat
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Normalize a raw coefficient list into a BoundedOrdinal
-- L4DEL: intuition: Normalizing on construction ensures equal ordinals share the same canonical coefficient list.
/-- Construct a canonical `BoundedOrdinal` from ascending-exponent coefficients. -/
def normalize (coeffs : List Nat) : BoundedOrdinal :=
  { coefficients := trimTrailingZeros coeffs }

-- L4DEL: title: Zero ordinal
-- L4DEL: intuition: The empty coefficient list represents zero cleanly without needing a special case during comparison.
/-- The ordinal zero. -/
def zero : BoundedOrdinal := { coefficients := [] }

-- L4DEL: title: Finite unit ordinal
-- L4DEL: intuition: Coefficient 1 at exponent 0 denotes the ordinal one.
/-- The ordinal one. -/
def one : BoundedOrdinal := { coefficients := [1] }

-- L4DEL: title: Finite natural number as a BoundedOrdinal
-- L4DEL: intuition: Natural numbers embed at exponent zero, with zero normalizing to the empty coefficient list.
/-- Embed a natural number into `BoundedOrdinal`. -/
def ofNat (n : Nat) : BoundedOrdinal :=
  if n == 0 then zero else { coefficients := [n] }

-- L4DEL: title: Base infinite ordinal ω^k
-- L4DEL: intuition: Placing 1 at index k after k zeros represents ω^k cleanly for any finite exponent k.
/-- Construct `ω^k` for a finite exponent `k`. -/
def omegaPower (exponent : Nat) : BoundedOrdinal :=
  { coefficients := List.replicate exponent 0 ++ [1] }

-- L4DEL: title: The first infinite ordinal ω
-- L4DEL: intuition: ω = ω^1 sits at coefficient index 1.
/-- The first infinite ordinal `ω`. -/
def omega : BoundedOrdinal := omegaPower 1

-- L4DEL: title: Check whether an ordinal is zero
-- L4DEL: intuition: Under canonical normalization, zero is uniquely the empty coefficient list.
/-- Whether `α = 0`. -/
def isZero (alpha : BoundedOrdinal) : Bool :=
  (trimTrailingZeros alpha.coefficients).isEmpty

-- L4DEL: title: Check whether an ordinal is finite
-- L4DEL: intuition: An ordinal below ω has normalized degree at most zero.
/-- Whether `α < ω`. -/
def isFinite (alpha : BoundedOrdinal) : Bool :=
  (trimTrailingZeros alpha.coefficients).length <= 1

-- L4DEL: title: Check whether an ordinal is a limit ordinal
-- L4DEL: intuition: A nonzero ordinal with zero finite constant term cannot have an immediate predecessor.
/-- Whether `α` is a positive limit ordinal. -/
def isLimit (alpha : BoundedOrdinal) : Bool :=
  match trimTrailingZeros alpha.coefficients with
  | 0 :: _ => true
  | _ => false

-- L4DEL: title: Check whether an ordinal is a successor ordinal
-- L4DEL: intuition: An ordinal has an immediate predecessor exactly when its finite constant term is strictly positive.
/-- Whether `α` is a successor ordinal (`> 0` with nonzero exponent-0 term). -/
def isSuccessor (alpha : BoundedOrdinal) : Bool :=
  match trimTrailingZeros alpha.coefficients with
  | c0 :: _ => c0 > 0
  | [] => false

-- L4DEL: title: Strict lexicographic comparison of reversed normalized coefficients
-- L4DEL: intuition: Cantor normal forms compare highest-exponent terms first, so comparing equal-length reversed coefficient lists decides strict order.
/-- Compare two reversed normalized coefficient lists of equal length. -/
def cmpRevList : List Nat → List Nat → Ordering
  | [], [] => .eq
  | a :: as, b :: bs =>
      if a < b then .lt else if a > b then .gt else cmpRevList as bs
  | [], _ => .lt
  | _, [] => .gt

-- L4DEL: title: Compare two BoundedOrdinals
-- L4DEL: intuition: Higher degree always dominates lower degree; equal degree breaks ties from leading term downward.
/-- Total decidable comparison of two ordinals below `ω^ω`. -/
def cmp (alpha beta : BoundedOrdinal) : Ordering :=
  let ca := trimTrailingZeros alpha.coefficients
  let cb := trimTrailingZeros beta.coefficients
  if ca.length < cb.length then .lt
  else if ca.length > cb.length then .gt
  else cmpRevList ca.reverse cb.reverse

-- L4DEL: title: Strict less-than predicate on BoundedOrdinal
-- L4DEL: intuition: Evaluates `<` over normalized Cantor normal forms via total comparison.
/-- Whether `alpha < beta`. -/
def lt (alpha beta : BoundedOrdinal) : Bool :=
  cmp alpha beta == .lt

-- L4DEL: title: Weak less-than-or-equal predicate on BoundedOrdinal
-- L4DEL: intuition: Evaluates `≤` over normalized Cantor normal forms via total comparison.
/-- Whether `alpha <= beta`. -/
def le (alpha beta : BoundedOrdinal) : Bool :=
  cmp alpha beta != .gt

/-!
## Ordinary ordinal arithmetic and Hessenberg natural operations
-/

-- L4DEL: title: Add coefficients up to a right absorption boundary
-- L4DEL: intuition: Helper that combines left coefficients above beta's leading degree with beta's own coefficients during ordinal addition.
/-- Assemble ordinal sum coefficients from `beta`'s degree `deg`. -/
def ordAddAux (ca cb : List Nat) (deg : Nat) : List Nat :=
  let headLeft := ca.take deg
  let headRight := cb.take deg
  let _unused := headLeft
  let leftAtDeg := ca.drop deg
  let mergedTail :=
    match leftAtDeg, cb.drop deg with
    | l0 :: ls, r0 :: _ => (l0 + r0) :: ls
    | [], rs => rs
    | ls, [] => ls
  headRight ++ mergedTail

-- L4DEL: title: Ordinary ordinal addition below ω^ω
-- L4DEL: intuition: Adding β on the right absorbs every lower-exponent term of α strictly below β's leading degree, making `1 + ω = ω ≠ ω + 1`.
/-- Ordinary ordinal addition `α + β`. -/
def add (alpha beta : BoundedOrdinal) : BoundedOrdinal :=
  let ca := trimTrailingZeros alpha.coefficients
  let cb := trimTrailingZeros beta.coefficients
  if cb.isEmpty then { coefficients := ca }
  else
    let degree := cb.length - 1
    if degree >= ca.length then { coefficients := cb }
    else
      let prefixBeta := cb.take degree
      let restAlpha := ca.drop degree
      let combined :=
        match restAlpha, cb.drop degree with
        | a0 :: _, b0 :: bs =>
            -- Preserve higher powers from `ca` above `degree` while adding `a0 + b0`.
            let _ := bs
            prefixBeta ++ [(a0 + b0)] ++ ca.drop (degree + 1)
        | _, _ => cb
      normalize combined

-- L4DEL: title: Coefficientwise zip addition for lists
-- L4DEL: intuition: Hessenberg addition adds matching exponents independently without absorption.
/-- Zip two coefficient lists with natural addition, padding with zeroes. -/
def zipAdd : List Nat → List Nat → List Nat
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: zipAdd as bs

-- L4DEL: title: Hessenberg natural addition
-- L4DEL: intuition: Natural sum adds coefficients componentwise, giving a commutative operation over ordinals below ω^ω.
/-- Commutative Hessenberg natural sum `α ⊕ β`. -/
def hessenbergAdd (alpha beta : BoundedOrdinal) : BoundedOrdinal :=
  normalize (zipAdd (trimTrailingZeros alpha.coefficients) (trimTrailingZeros beta.coefficients))

-- L4DEL: title: Scale a coefficient list by a natural scalar
-- L4DEL: intuition: Multiplying a polynomial by a constant multiplies each coefficient pointwise.
/-- Multiply every coefficient in a list by a natural number scalar. -/
def scaleCoeffs (k : Nat) (cs : List Nat) : List Nat :=
  cs.map (· * k)

-- L4DEL: title: Multiply a Cantor normal form by ω^shift
-- L4DEL: intuition: Shifting all exponents upward by `shift` prepends `shift` zero coefficients.
/-- Multiply `α` on the right by `ω^shift` when shifting a normal-form polynomial. -/
def shiftCoeffs (shift : Nat) (cs : List Nat) : List Nat :=
  List.replicate shift 0 ++ cs

-- L4DEL: title: Convolution of two coefficient lists
-- L4DEL: intuition: Hessenberg product multiplies Cantor normal forms like ordinary univariate polynomials over `Nat`.
/-- Polynomial convolution of two ascending-exponent coefficient lists. -/
def convolveCoeffs : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, bs => zipAdd (scaleCoeffs a bs) (0 :: convolveCoeffs as bs)

-- L4DEL: title: Hessenberg natural multiplication
-- L4DEL: intuition: Natural product multiplies Cantor normal forms as polynomials, giving a commutative multiplication below ω^ω.
/-- Commutative Hessenberg natural product `α ⊗ β`. -/
def hessenbergMul (alpha beta : BoundedOrdinal) : BoundedOrdinal :=
  let ca := trimTrailingZeros alpha.coefficients
  let cb := trimTrailingZeros beta.coefficients
  if ca.isEmpty || cb.isEmpty then zero else normalize (convolveCoeffs ca cb)

-- L4DEL: title: Ordinary ordinal multiplication below ω^ω
-- L4DEL: intuition: Right multiplication by `β` absorbs α's lower terms into `β`'s infinite part while scaling α's leading term by `β`'s finite constant.
/-- Ordinary ordinal multiplication `α * β`. -/
def mul (alpha beta : BoundedOrdinal) : BoundedOrdinal :=
  let ca := trimTrailingZeros alpha.coefficients
  let cb := trimTrailingZeros beta.coefficients
  if ca.isEmpty || cb.isEmpty then zero
  else
    let leftDegree := ca.length - 1
    let leadLeft := ca.getD leftDegree 0
    let finiteFactor := cb.headD 0
    let lowPart :=
      if finiteFactor == 0 then List.replicate leftDegree 0
      else ca.take leftDegree
    let midTerm := [leadLeft * finiteFactor]
    let highTerms := cb.drop 1
    normalize (lowPart ++ midTerm ++ highTerms)

-- L4DEL: title: Pad a list on the right with zeros to target length
-- L4DEL: intuition: Equal-length padded coefficient lists make ordinal left subtraction index-aligned across mismatched degrees.
/-- Right-pad a list of coefficients with zeros to reach length `n`. -/
def padRight (cs : List Nat) (n : Nat) : List Nat :=
  if cs.length >= n then cs else cs ++ List.replicate (n - cs.length) 0

-- L4DEL: title: Locate highest index where two equal-length lists differ
-- L4DEL: intuition: The highest differing exponent determines where left-subtraction stops subtracting and retains alpha's tail cleanly.
/-- Largest index where two padded lists differ, if any. -/
def highestDiffIndex (xs ys : List Nat) : Option Nat :=
  (List.range xs.length).reverse.find? (fun i => xs.getD i 0 != ys.getD i 0)

-- L4DEL: title: Ordinal left subtraction below ω^ω
-- L4DEL: intuition: Returns the unique ordinal `γ` such that `subtrahend + γ = minuend` when `subtrahend ≤ minuend`, and `none` otherwise.
/-- Ordinal left subtraction: unique `γ` with `subtrahend + γ = minuend`, or `none`. -/
def leftSub (minuend subtrahend : BoundedOrdinal) : Option BoundedOrdinal :=
  let cm := trimTrailingZeros minuend.coefficients
  let cs := trimTrailingZeros subtrahend.coefficients
  if lt { coefficients := cm } { coefficients := cs } then none
  else if cm == cs then some zero
  else if cs.isEmpty then some { coefficients := cm }
  else
    let maxLen := max cm.length cs.length
    let pm := padRight cm maxLen
    let ps := padRight cs maxLen
    match highestDiffIndex pm ps with
    | none => some zero
    | some k =>
        let head := pm.take k
        let diff := pm.getD k 0 - ps.getD k 0
        some (normalize (head ++ [diff]))

-- L4DEL: title: Canonical fundamental-sequence step for a limit ordinal
-- L4DEL: intuition: Reduces the lowest nonzero infinite term `ω^e` by one copy and replaces it with `ω^(e-1) * (n + 1)` so the sequence strictly ascends toward the limit.
/-- Return the `n`-th element of the canonical fundamental sequence of a limit ordinal. -/
def fundamentalStep (alpha : BoundedOrdinal) (n : Nat) : Option BoundedOrdinal :=
  let ca := trimTrailingZeros alpha.coefficients
  if !isLimit { coefficients := ca } then none
  else
    match (List.range ca.length).find? (fun i => i > 0 && ca.getD i 0 > 0) with
    | none => none
    | some minExp =>
        let decremented :=
          (List.range ca.length).map (fun i =>
            if i == minExp then ca.getD i 0 - 1 else ca.getD i 0)
        let mu := normalize decremented
        let step := mul (omegaPower (minExp - 1)) (ofNat (n + 1))
        some (add mu step)

/-!
## Kernel-checked arithmetic invariants
-/

-- L4DEL: title: Ordinal addition is strictly noncommutative at 1 and ω
-- L4DEL: intuition: `1 + ω = ω` while `ω + 1 ≠ ω`, refuting commutativity of ordinary ordinal addition directly in the kernel.
/-- `1 + ω = ω` and `ω + 1 > ω`, demonstrating noncommutativity. -/
theorem addition_is_noncommutative :
    add one omega = omega ∧
    add omega one ≠ omega ∧
    lt omega (add omega one) = true := by
  decide

-- L4DEL: title: Ordinal multiplication is strictly noncommutative at 2 and ω
-- L4DEL: intuition: `2 * ω = ω` while `ω * 2 = ω + ω > ω`, checked directly over normal forms.
/-- `2 * ω = ω` and `ω * 2 = add omega omega > ω`. -/
theorem multiplication_is_noncommutative :
    mul (ofNat 2) omega = omega ∧
    mul omega (ofNat 2) = add omega omega ∧
    lt omega (mul omega (ofNat 2)) = true := by
  decide

-- L4DEL: title: Hessenberg natural sum is commutative on mixed terms
-- L4DEL: intuition: Unlike ordinary ordinal addition, natural sum retains the finite constant alongside infinite terms symmetrically.
/-- `(ω + 3) ⊕ (ω^2 + 2) = (ω^2 + 2) ⊕ (ω + 3)`. -/
theorem hessenberg_commutes_on_mixed_terms :
    let a := add omega (ofNat 3)
    let b := add (omegaPower 2) (ofNat 2)
    hessenbergAdd a b = hessenbergAdd b a ∧
    hessenbergMul a b = hessenbergMul b a := by
  decide

-- L4DEL: title: Left subtraction recovers the unique right cofactor
-- L4DEL: intuition: Subtracting 3 on the left from `ω + 5` yields `ω + 5`, while subtracting `ω` from `ω + 5` yields `5`.
/-- Left subtraction obeys `3 + (ω + 5) = ω + 5` and `(ω + 5) - ω = 5`. -/
theorem left_sub_matches_right_cofactor :
    let wPlus5 := add omega (ofNat 5)
    leftSub wPlus5 (ofNat 3) = some wPlus5 ∧
    leftSub wPlus5 omega = some (ofNat 5) ∧
    leftSub omega (add omega one) = none := by
  decide

-- L4DEL: title: Fundamental sequence strictly ascends below a limit ordinal
-- L4DEL: intuition: Evaluating fundamental steps at `ω^2` produces strictly increasing `ω * (n + 1)` terms below `ω^2`.
/-- Fundamental steps at `ω^2` ascend strictly while staying below `ω^2`. -/
theorem fundamental_sequence_ascends_at_omega_sq :
    let w2 := omegaPower 2
    (match fundamentalStep w2 0, fundamentalStep w2 1, fundamentalStep w2 2 with
    | some s0, some s1, some s2 =>
        s0 == omega &&
        lt s0 s1 &&
        lt s1 s2 &&
        lt s2 w2
    | _, _, _ => false) = true := by
  decide

end Hyperfields.Fields.Ordinatics
