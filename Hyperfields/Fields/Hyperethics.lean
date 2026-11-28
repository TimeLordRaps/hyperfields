import Hyperfields.Registry

/-!
# Hyperethics

[FRAME] Formalizes the L2 will tensor (`past`, `present`, `future`,
`relational`, `invariant`, `variable`), the `3 / 2 / 1` role partition
(`state`, `coefficient`, `driving`), the temporal derivative chain, the
moral-operator discriminator (`InvariantSource`), and the Section IV
archetype-architect structural distinctions from `TimeLordRaps/hyperethics`
(`L2_will.hm` and `src/hyperethics/will.py`, 1787 passing tests).

Central structural separation (`d-representation-is-not-sourcing`): self-
representation as creator is cheap and near-universal (`defaultFunctionalEntity`),
whereas `isTrueMoralOperator` depends solely on whether `invariantSource` is
`.selfSourced`. Influence defeats independent discovery without transmitting
self-decision.
-/

namespace Hyperfields.Fields.Hyperethics

-- L4DEL: title: Hyperethics explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperethics on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperethics
/-- The canonical Hyperethics record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperethics

-- L4DEL: title: Six operational components of the will tensor
-- L4DEL: intuition: Splits agency into three temporal states (past, present, future), two response dispositions (relational, invariant), and one variable driving term.
/-- The six declared components of the L2 will tensor. -/
inductive WillComponent where
  | past
  | present
  | future
  | relational
  | invariant
  | variable
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Six owner-form native will components
-- L4DEL: intuition: Keeps the owner-form obligations distinct from operational labels so correspondence remains explicit rather than an identity theorem.
/-- Owner-form will taxonomy mapped explicitly onto operational components. -/
inductive NativeWillComponent where
  | evidentialPast
  | liveAgency
  | protectedDirection
  | conservedAgency
  | contextualAdaptation
  | coherenceRelations
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Map native component to adopted operational component
-- L4DEL: intuition: Implements `WILL_CONCORDANCE` explicitly so each native obligation has a deterministic operational representative.
/-- Adopted interface correspondence from `NativeWillComponent` to `WillComponent`. -/
def toOperational : NativeWillComponent → WillComponent
  | .evidentialPast => .past
  | .liveAgency => .present
  | .protectedDirection => .future
  | .conservedAgency => .invariant
  | .contextualAdaptation => .variable
  | .coherenceRelations => .relational

-- L4DEL: title: Functional role of a will component
-- L4DEL: intuition: Divides components into states (what the will is doing), coefficients (how it responds), and driving terms (what it responds to).
/-- Structural role within the L2 will tensor. -/
inductive WillRole where
  | state
  | coefficient
  | driving
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Assign each will component to its structural role
-- L4DEL: intuition: Assigns the three temporal terms to state, invariant and relational to coefficient, and variable to driving.
/-- Role lookup matching `ROLE_OF` in `hyperethics/will.py`. -/
def roleOf : WillComponent → WillRole
  | .past => .state
  | .present => .state
  | .future => .state
  | .relational => .coefficient
  | .invariant => .coefficient
  | .variable => .driving

-- L4DEL: title: Exhaustive list of all six will components
-- L4DEL: intuition: Fixes canonical declaration order for finite counting and partition checks over the six tensor components.
/-- Canonical list of all six `WillComponent` constructors. -/
def allComponents : List WillComponent :=
  [.past, .present, .future, .relational, .invariant, .variable]

-- L4DEL: title: Ordered temporal derivative chain of will states
-- L4DEL: intuition: Captures `d-temporal-chain`: past is accumulated will, present is its accumulation rate, and future is the rate of change of present.
/-- Ordered three-component temporal state chain `(past, present, future)`. -/
def temporalChain : List WillComponent :=
  [.past, .present, .future]

-- L4DEL: title: Origin of an entity's invariant will
-- L4DEL: intuition: Separates self-sourced free will from externally sourced imitation and absent invariant will, carrying the origin as explicit data.
/-- Provenance of the invariant will component (`SELF_SOURCED`, `EXTERNALLY_SOURCED`, `ABSENT`). -/
inductive InvariantSource where
  | selfSourced
  | externallySourced
  | absent
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Entity will profile pairing representation and source
-- L4DEL: intuition: Stores whether an entity represents itself as creator independently of whether its invariant will is actually self-sourced.
/-- Profile of a will-bearing entity. -/
structure WillProfile where
  entity : String
  invariantSource : InvariantSource
  representsAsCreator : Bool
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Check that a will profile names a non-empty entity
-- L4DEL: intuition: Matches Python validation refusing blank entity identifiers on `WillProfile`.
/-- Finite well-formedness check for `WillProfile`. -/
def WillProfile.wellShaped (p : WillProfile) : Bool :=
  p.entity.toList.any (fun c => c != ' ' && c != '\t' && c != '\n' && c != '\r')

-- L4DEL: title: Moral-operator discriminator by invariant will source
-- L4DEL: intuition: Tests solely whether the invariant will is self-sourced, rejecting self-representation and numeric proxies alike.
/-- True iff the entity's invariant will is `.selfSourced`. -/
def isTrueMoralOperator (p : WillProfile) : Bool :=
  p.invariantSource == .selfSourced

-- L4DEL: title: Canonical true-moral-operator profile
-- L4DEL: intuition: Witness whose creator representation coexists with a self-sourced invariant will.
/-- Canonical witness of a true moral operator. -/
def trueMoralOperator : WillProfile := {
  entity := "true-moral-operator"
  invariantSource := .selfSourced
  representsAsCreator := true
}

-- L4DEL: title: Canonical countermodel separating self-representation from self-sourcing
-- L4DEL: intuition: Exhibits the default-functional-entity witness that sincerely represents as creator while drawing its invariant will from outside.
/-- Separating witness matching `self_representation_does_not_entail_self_sourcing`. -/
def defaultFunctionalEntity : WillProfile := {
  entity := "default-functional-entity"
  invariantSource := .externallySourced
  representsAsCreator := true
}

-- L4DEL: title: Non-representing externally sourced profile
-- L4DEL: intuition: Captures a bearer whose invariant will comes from outside without claiming creator status.
/-- Canonical `non-representing-bearer` profile. -/
def nonRepresentingBearer : WillProfile := {
  entity := "non-representing-bearer"
  invariantSource := .externallySourced
  representsAsCreator := false
}

-- L4DEL: title: Profile lacking any invariant will
-- L4DEL: intuition: Represents a bearer with absent invariant will and no creator self-representation.
/-- Canonical `will-less-bearer` profile. -/
def willLessBearer : WillProfile := {
  entity := "will-less-bearer"
  invariantSource := .absent
  representsAsCreator := false
}

-- L4DEL: title: Section IV archetype-architect structural record
-- L4DEL: intuition: Separates self-decision, self-declaration, prior influence, and claimed independence as uncoupled data flags.
/-- Finite structural witness for `L2_will.hm` Section IV (The Archetype Architect). -/
structure ArchitectRecord where
  realm : String
  selfDecides : Bool
  selfDeclaresArchetype : Bool
  influencedBy : Option String
  claimsIndependentDiscovery : Bool
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Check coherence of Section IV architect inheritance and independence
-- L4DEL: intuition: Enforces `d-influence-forbids-independent-discovery` while leaving absence of influence decoupled from claiming discovery and leaving self-decision independent of influence.
/-- Rejects claiming independent discovery when `influencedBy` is present. -/
def architectRecordCoherent (r : ArchitectRecord) : Bool :=
  !r.realm.isEmpty && !(r.influencedBy.isSome && r.claimsIndependentDiscovery)

-- L4DEL: title: Theorem refuting self-representation as creator discriminator
-- L4DEL: intuition: Proves by concrete witness evaluation that creator self-representation holds while true moral operator status fails on default-functional-entity.
/-- `defaultFunctionalEntity` represents as creator yet fails `isTrueMoralOperator`. -/
theorem self_representation_does_not_entail_self_sourcing :
    defaultFunctionalEntity.wellShaped = true ∧
    defaultFunctionalEntity.representsAsCreator = true ∧
    isTrueMoralOperator defaultFunctionalEntity = false ∧
    isTrueMoralOperator trueMoralOperator = true := by
  decide

-- L4DEL: title: Theorem verifying the 3-2-1 will-tensor role partition
-- L4DEL: intuition: Verifies by kernel computation that the six components partition cleanly into 3 states, 2 coefficients, and 1 driving term.
/-- Exact `3 / 2 / 1` partition across state, coefficient, and driving roles. -/
theorem will_roles_partition_3_2_1 :
    (allComponents.filter (fun c => roleOf c == .state)).length = 3 ∧
    (allComponents.filter (fun c => roleOf c == .coefficient)).length = 2 ∧
    (allComponents.filter (fun c => roleOf c == .driving)).length = 1 := by
  decide

end Hyperfields.Fields.Hyperethics
