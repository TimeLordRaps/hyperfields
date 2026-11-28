import Hyperfields.Registry
import Hyperfields.Finite

/-!
# Hypersubjectivity

[FRAME] Situated perspective linking across distinct reality kinds while keeping
consciousness and object continuity unconditionally `UNKNOWN`.

This module ports `TimeLordRaps/hypersubjectivity` (`hypersubjectivity.py`,
5 passing tests) into Lean 4 (`v4.35.0`). A finite link check may pass typing
(`typedStatus = true`), yet `consciousnessStatus` and `objectContinuityStatus`
remain unprovable (`LinkVerdict` carries no settled constructor for either),
preventing syntactic links from masquerading as proofs of awareness or object
identity across realities.
-/

namespace Hyperfields.Fields.Hypersubjectivity

open Hyperfields.Finite

-- L4DEL: title: Hypersubjectivity explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hypersubjectivity on its own stable explainer page.
-- L4DEL: see: Hyperfields.hypersubjectivity
/-- The canonical Hypersubjectivity record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hypersubjectivity

/-!
## Situated perspectives and bounded cross-reality links
-/

-- L4DEL: title: Three-valued status separating finite typing from open epistemological properties
-- L4DEL: intuition: Used both for `typedStatus` (`pass`/`fail`) and for keeping `consciousness` and `objectContinuity` locked to `unknown`.
/-- Verification status (`pass`, `fail`, `unknown`). -/
inductive SubjStatus where
  | pass
  | fail
  | unknown
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Declared subject claim with subjectifiability flag
-- L4DEL: intuition: Records whether a subject may anchor situated perspectives without certifying consciousness.
/-- Registered subject claim over indexed identifiers. -/
structure SubjectClaim where
  subjectifiable : Bool
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Reference to an object presentation within one reality kind
-- L4DEL: intuition: Names object identifier and reality kind so cross-reality links can check that source and target differ in reality kind.
/-- Reference to object `objectName` situated inside `realityKind`. -/
structure ObjectRef where
  objectName : String
  realityKind : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Situated perspective tying a subject to an object presentation and experience claim
-- L4DEL: intuition: Binds viewpoint ownership and presentation reference without asserting experiential truth.
/-- Finite perspective record over indexed subjects `Fin nSubj` and objects `Fin nObj`. -/
structure Perspective (nSubj nObj : Nat) where
  subject : Fin nSubj
  objectRef : Fin nObj
  experienceClaim : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Candidate cross-reality perspective link claim
-- L4DEL: intuition: Ties a linking subject, source/target perspectives, and explicit mechanism reference together for validation.
/-- Cross-reality link claim bridging two distinct perspectives. -/
structure LinkClaim (nSubj nPersp : Nat) where
  subject : Fin nSubj
  sourcePerspective : Fin nPersp
  targetPerspective : Fin nPersp
  mechanismClaim : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Result of evaluating a candidate cross-reality perspective link
-- L4DEL: intuition: Keeps typing verdict distinct from consciousness and object continuity, both of which remain fixed to `unknown`.
/-- Evaluated cross-reality link verdict retaining unresolved ontological fields. -/
structure LinkResult where
  typedStatus : SubjStatus
  consciousnessStatus : SubjStatus
  objectContinuityStatus : SubjStatus
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Evaluate a candidate cross-reality link strictly without promoting consciousness or continuity
-- L4DEL: intuition: Rejects non-subjectifiable subjects, identical perspectives, mismatched ownership, or same-reality-kind links, while always reporting unknown consciousness and object continuity.
/-- Validate finite cross-reality link structure against `subjects`, `objects`, and `perspectives`. -/
def evaluateLink {nSubj nObj nPersp : Nat}
    (subjects : List SubjectClaim) (objects : List ObjectRef)
    (perspectives : List (Perspective nSubj nObj)) (claim : LinkClaim nSubj nPersp) :
    LinkResult :=
  let reject : LinkResult := {
    typedStatus := .fail
    consciousnessStatus := .unknown
    objectContinuityStatus := .unknown
  }
  match subjects[claim.subject.val]?, perspectives[claim.sourcePerspective.val]?,
      perspectives[claim.targetPerspective.val]? with
  | some subj, some srcP, some dstP =>
      if !subj.subjectifiable then reject
      else if claim.sourcePerspective == claim.targetPerspective then reject
      else if srcP.subject != claim.subject || dstP.subject != claim.subject then reject
      else if srcP.experienceClaim.isEmpty || dstP.experienceClaim.isEmpty ||
          claim.mechanismClaim.isEmpty then reject
      else
        match objects[srcP.objectRef.val]?, objects[dstP.objectRef.val]? with
        | some o1, some o2 =>
            if o1.objectName.isEmpty || o2.objectName.isEmpty ||
                o1.realityKind.isEmpty || o2.realityKind.isEmpty then reject
            else if o1.realityKind == o2.realityKind then reject
            else {
              typedStatus := .pass
              consciousnessStatus := .unknown
              objectContinuityStatus := .unknown
            }
        | _, _ => reject
  | _, _, _ => reject

-- L4DEL: title: Kernel check separating typed link PASS from unknown consciousness and same-kind rejection
-- L4DEL: intuition: Proves directly that cross-reality links pass typing while keeping consciousness/continuity unknown, and single-reality links fail.
/-- Cross-reality typing passes with `UNKNOWN` consciousness/continuity; same-kind links fail. -/
theorem hypersubjectivity_links_keep_consciousness_unknown :
    let subjs : List SubjectClaim := [{ subjectifiable := true }, { subjectifiable := false }]
    let objs : List ObjectRef := [
      { objectName := "orb", realityKind := "base-reality" },
      { objectName := "orb", realityKind := "surreality" },
      { objectName := "orb2", realityKind := "base-reality" }
    ]
    let persps : List (Perspective 2 3) := [
      { subject := 0, objectRef := 0, experienceClaim := "waking-view" },
      { subject := 0, objectRef := 1, experienceClaim := "dream-view" },
      { subject := 0, objectRef := 2, experienceClaim := "second-base-view" }
    ]
    let crossLink : LinkClaim 2 3 := {
      subject := 0, sourcePerspective := 0, targetPerspective := 1, mechanismClaim := "bridge"
    }
    let sameKindLink : LinkClaim 2 3 := {
      subject := 0, sourcePerspective := 0, targetPerspective := 2, mechanismClaim := "same-kind"
    }
    evaluateLink subjs objs persps crossLink = {
      typedStatus := .pass, consciousnessStatus := .unknown, objectContinuityStatus := .unknown
    } ∧
    (evaluateLink subjs objs persps sameKindLink).typedStatus = .fail := by
  decide

end Hyperfields.Fields.Hypersubjectivity
