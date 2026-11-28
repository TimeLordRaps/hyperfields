import Hyperfields.Registry
import Hyperfields.Finite

/-!
# Hyperobjectivity

[FRAME] Finite object-identity continuity and cross-presentation trait
invariance checks.

This module ports `TimeLordRaps/hyperobjectivity` (`hyperobjectivity.py`,
6 passing tests) into Lean 4 (`v4.35.0`). A finite `PASS` checks only the
registered presentation identifiers and declared transports inside one finite
registry; distinct claimed object identifiers never merge even when appearances
match, and absent transports yield `UNKNOWN` rather than inferring continuity.
-/

namespace Hyperfields.Fields.Hyperobjectivity

open Hyperfields.Finite

-- L4DEL: title: Hyperobjectivity explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperobjectivity on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperobjectivity
/-- The canonical Hyperobjectivity record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperobjectivity

/-!
## Object claims, presentations, transports, and trait invariance
-/

-- L4DEL: title: Finite three-valued check status for object continuity and invariance
-- L4DEL: intuition: Keeps verified agreement, explicit disagreement, and missing-transport or missing-presentation gaps cleanly apart.
/-- Three-valued verdict (`pass`, `fail`, `unknown`) for finite objectivity checks. -/
inductive CheckStatus where
  | pass
  | fail
  | unknown
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: One presentation of a claimed object inside a reality kind
-- L4DEL: intuition: Separates presentation identity, claimed object identifier, reality kind, appearance token, and named trait values.
/-- Presentation of object `objectId` in `realityKind` carrying `traits`. -/
structure ObjectPresentation (n : Nat) where
  objectId : Fin n
  realityKind : String
  appearance : String
  traits : List (String × String)
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Declared transport witness joining two presentations
-- L4DEL: intuition: Requires an explicit witness claim rather than inferring transport from shared appearances or object labels.
/-- Undirected presentation transport edge with explicit witness reference. -/
structure PresentationTransport (m : Nat) where
  left : Fin m
  right : Fin m
  witnessClaim : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Finite objectivity registry of objects, presentations, and transports
-- L4DEL: intuition: Groups `numObjects` claimed objects with `numPres` presentations connected by explicit transport claims.
/-- Finite registry relating `nObj` objects across `nPres` presentations. -/
structure ObjectRegistry (nObj nPres : Nat) where
  presentations : List (Fin nPres × ObjectPresentation nObj)
  transports : List (PresentationTransport nPres)
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Check whether two presentations share an explicit transport
-- L4DEL: intuition: Treats identical presentations as trivially transported and otherwise looks up an explicit transport witness pair.
/-- True iff `a = b` or an explicit `PresentationTransport` connects `a` and `b`. -/
def hasTransport {nObj nPres : Nat} (reg : ObjectRegistry nObj nPres)
    (a b : Fin nPres) : Bool :=
  a == b ||
  reg.transports.any fun t =>
    (t.left == a && t.right == b) || (t.left == b && t.right == a)

-- L4DEL: title: Look up a presentation record by index
-- L4DEL: intuition: Retrieves the presentation payload cleanly without fabricating defaults.
/-- Presentation metadata for `pid`, if registered. -/
def presentationOf? {nObj nPres : Nat} (reg : ObjectRegistry nObj nPres)
    (pid : Fin nPres) : Option (ObjectPresentation nObj) :=
  match reg.presentations.find? (·.1 == pid) with
  | some (_, p) => some p
  | none => none

-- L4DEL: title: Validate disjoint presentation IDs, unique traits, and object-preserving transports
-- L4DEL: intuition: Refuses transports bridging different claimed object identifiers, empty witness claims, or duplicate trait keys.
/-- Well-shapedness check matching `hyperobjectivity.Registry.__post_init__`. -/
def ObjectRegistry.wellShaped {nObj nPres : Nat} (reg : ObjectRegistry nObj nPres) : Bool :=
  0 < nObj &&
  0 < nPres &&
  reg.presentations.length == nPres &&
  (reg.presentations.map (·.1)).eraseDups.length == nPres &&
  reg.presentations.all (fun (_, p) =>
    !p.realityKind.isEmpty &&
    (p.traits.map (·.1)).eraseDups.length == p.traits.length &&
    p.traits.all (fun t => !t.1.isEmpty)) &&
  reg.transports.all fun t =>
    t.left != t.right &&
    !t.witnessClaim.isEmpty &&
    match presentationOf? reg t.left, presentationOf? reg t.right with
    | some pa, some pb => pa.objectId == pb.objectId
    | _, _ => false

-- L4DEL: title: Test whether two presentations represent the same transported object
-- L4DEL: intuition: Fails on distinct claimed object IDs even when appearances agree, and returns unknown whenever transport is absent.
/-- Check object continuity between two presentations `a` and `b`. -/
def sameObjectCandidate {nObj nPres : Nat} (reg : ObjectRegistry nObj nPres)
    (a b : Fin nPres) : CheckStatus :=
  match presentationOf? reg a, presentationOf? reg b with
  | some pa, some pb =>
      if pa.objectId != pb.objectId then .fail
      else if hasTransport reg a b then .pass
      else .unknown
  | _, _ => .unknown

-- L4DEL: title: Test invariance of a named trait across all transported views of an object
-- L4DEL: intuition: Returns unknown if fewer than two views exist, a view lacks the trait, or any view pair lacks a transport; returns fail if any values disagree.
/-- Check trait invariance for `objectId` and trait key `trait`. -/
def checkInvariant {nObj nPres : Nat} (reg : ObjectRegistry nObj nPres)
    (objectId : Fin nObj) (trait : String) : CheckStatus :=
  let views := reg.presentations.filter (fun (_, p) => p.objectId == objectId)
  if views.length < 2 then .unknown
  else
    let vals := views.filterMap fun (_, p) =>
      match p.traits.find? (·.1 == trait) with
      | some (_, v) => some v
      | none => none
    if vals.length != views.length then .unknown
    else if vals.eraseDups.length != 1 then .fail
    else
      let pids := views.map (·.1)
      if pids.all (fun a => pids.all (fun b => hasTransport reg a b)) then .pass
      else .unknown

-- L4DEL: title: Kernel check of Hyperobjectivity continuity, appearance non-merging, and trait invariance
-- L4DEL: intuition: Verifies directly that identical appearances with distinct object IDs fail, missing transport yields unknown, and transported agreeing traits pass.
/-- Exact checks for transported trait invariance, missing transports, and distinct IDs. -/
theorem hyperobjectivity_invariance_and_transport_gates_verified :
    let reg : ObjectRegistry 2 4 := {
      presentations := [
        (0, { objectId := 0, realityKind := "base-reality", appearance := "orb", traits := [("mass", "1")] }),
        (1, { objectId := 0, realityKind := "areality", appearance := "orb-vr", traits := [("mass", "1")] }),
        (2, { objectId := 0, realityKind := "surreality", appearance := "dream-orb", traits := [("mass", "2")] }),
        (3, { objectId := 1, realityKind := "base-reality", appearance := "orb", traits := [("mass", "1")] })
      ]
      transports := [{ left := 0, right := 1, witnessClaim := "sim-bridge" }]
    }
    let passReg : ObjectRegistry 1 2 := {
      presentations := [
        (0, { objectId := 0, realityKind := "base-reality", appearance := "orb", traits := [("mass", "1")] }),
        (1, { objectId := 0, realityKind := "areality", appearance := "orb-vr", traits := [("mass", "1")] })
      ]
      transports := [{ left := 0, right := 1, witnessClaim := "sim-bridge" }]
    }
    reg.wellShaped = true ∧
    sameObjectCandidate reg 0 1 = .pass ∧
    sameObjectCandidate reg 0 2 = .unknown ∧
    sameObjectCandidate reg 0 3 = .fail ∧
    checkInvariant reg 0 "mass" = .fail ∧
    passReg.wellShaped = true ∧
    checkInvariant passReg 0 "mass" = .pass := by
  decide

end Hyperfields.Fields.Hyperobjectivity
