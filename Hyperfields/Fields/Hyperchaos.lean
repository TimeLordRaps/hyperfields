import Hyperfields.Registry

/-!
# Hyperchaos

[FRAME] Sense-resolution discipline for a field named prior to its ruling.

This module ports `TimeLordRaps/hyperchaos` (`hyperchaos.py`, 13 passing tests)
into Lean 4 (`v4.35.0`). No sense has yet been chosen by Tyler (`defaultRuling =
none`), so `resolveSense?` returns `none`. When a conditional `Ruling` is
supplied, external usages (`Rossler` two-positive-Lyapunov-exponents usage) may
only be built upon when explicitly acknowledged (`acknowledgesExternal = true`).
-/

namespace Hyperfields.Fields.Hyperchaos

open Hyperfields

-- L4DEL: title: Hyperchaos explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperchaos on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperchaos
/-- The canonical Hyperchaos record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperchaos

/-!
## Usage standing and gated ruling resolution
-/

-- L4DEL: title: Epistemic standing of recorded usage
-- L4DEL: intuition: Keeps owner-stated family usages strictly separate from external mathematical physics literature conventions.
/-- Whether a recorded usage comes from the owner or external literature. -/
inductive Standing where
  | userStated
  | external
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Recorded usage entry for chaos or hyperchaos
-- L4DEL: intuition: Stores exact historical usages without promoting them to chosen field axioms.
/-- A recorded historical usage with provenance standing. -/
structure Usage where
  name : String
  term : String
  standing : Standing
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Recorded family and external usages
-- L4DEL: intuition: Retains Tyler's authority-disruption chaos usage beside Rossler's external hyperchaos usage cleanly.
/-- Canonical recorded usages from `hyperchaos.py`. -/
def recordedUsages : List Usage :=
  [
    { name := "authority-disruption", term := "chaos", standing := .userStated },
    { name := "two-positive-lyapunov-exponents", term := "hyperchaos", standing := .external }
  ]

-- L4DEL: title: Candidate ruling choosing a sense for hyperchaos
-- L4DEL: intuition: Binds gloss, quote, source, and an optional external-acknowledgment flag whose honesty is verified by `wellShaped`.
/-- Owner ruling candidate selecting a sense for `hyperchaos`. -/
structure Ruling where
  gloss : String
  said : String
  source : String
  buildsOn : Option String := none
  acknowledgesExternal : Bool := false
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Look up a recorded usage by identifier
-- L4DEL: intuition: Prevents rulings from claiming to build on unrecorded terms.
/-- Look up a recorded usage in `recordedUsages`. -/
def findUsage? (name : String) : Option Usage :=
  recordedUsages.find? (·.name == name)

-- L4DEL: title: Validate provenance and external-acknowledgment discipline on a Ruling
-- L4DEL: intuition: Requires external acknowledgement if and only if the ruling builds on an external usage.
/-- Validate non-empty metadata and exact `acknowledgesExternal` match. -/
def Ruling.wellShaped (ruling : Ruling) : Bool :=
  !ruling.gloss.isEmpty &&
  !ruling.said.isEmpty &&
  !ruling.source.isEmpty &&
  match ruling.buildsOn with
  | none => !ruling.acknowledgesExternal
  | some baseName =>
      match findUsage? baseName with
      | none => false
      | some usage => (usage.standing == .external) == ruling.acknowledgesExternal

-- L4DEL: title: Current owner ruling state (unset until Tyler rules)
-- L4DEL: intuition: Preserves unresolved status explicitly rather than inventing a sense by default.
/-- The active default ruling remains `none` until Tyler selects one. -/
def defaultRuling : Option Ruling := none

-- L4DEL: title: Resolve the term hyperchaos under an optional Ruling
-- L4DEL: intuition: Returns `none` whenever no valid ruling is supplied or when asked for non-identical terms such as `chaos`.
/-- Resolve `"hyperchaos"` under a valid ruling, or `none` if unset/invalid/other term. -/
def resolveSense? (term : String) (ruling : Option Ruling := defaultRuling) : Option String :=
  if term != "hyperchaos" then none
  else
    match ruling with
    | none => none
    | some r => if r.wellShaped then some r.gloss else none

-- L4DEL: title: Kernel check of unresolved default and external acknowledgement refusal
-- L4DEL: intuition: Proves that without an owner ruling no sense resolves, and unacknowledged external citations are rejected.
/-- Unresolved default returns `none`, and external acknowledgment mismatch is refused. -/
theorem hyperchaos_ruling_gates_verified :
    resolveSense? "hyperchaos" none = none ∧
    resolveSense? "chaos" none = none ∧
    (let unackExternal : Ruling := {
       gloss := "lyapunov", said := "adopt", source := "test",
       buildsOn := some "two-positive-lyapunov-exponents", acknowledgesExternal := false
     }
     let ackExternal : Ruling := {
       unackExternal with acknowledgesExternal := true
     }
     !unackExternal.wellShaped &&
     resolveSense? "hyperchaos" (some unackExternal) = none &&
     ackExternal.wellShaped &&
     resolveSense? "hyperchaos" (some ackExternal) = some "lyapunov") := by
  decide

end Hyperfields.Fields.Hyperchaos
