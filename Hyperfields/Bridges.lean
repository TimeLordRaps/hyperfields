import Std
import Hyperfields.Core

/-!
# Cross-field integration bridges, as typed declarations

Hyperstratum's ``integration-registry.json`` declares three bridges between
fields. Each one is a *declaration of intent*, not a proven correspondence,
and each carries an explicit ``OPEN`` status.

This module encodes those declarations in Lean. The point is not to prove
any of them. The point is to make the declarations *typed*, so that the
properties hyperstratum's own checker enforces are properties of the data
rather than properties of a Python function that has to be run.

Three refusals are preserved exactly, because losing any of them would turn
a declaration into a claim:

1. **A bridge whose target is classified ``FORM`` cannot be certified here.**
   A declaration checker does not certify a native closed account; that
   needs an independent derivation elsewhere.
2. **A bridge cannot self-certify.** Its status is ``OPEN`` or ``UNKNOWN``
   and nothing here promotes it to a closed state.
3. **A bridge needs explicit content.** Every mapping carries a meaning,
   and the preserves, excludes, and obligations lists are nonempty.

The third refusal is the one that keeps the declarations honest. A bridge
with an empty "preserves" list would look like a correspondence and carry
none of the content that makes it meaningful.
-/

namespace Hyperfields.Bridges

/-!
## The vocabulary

The classification names are fixed. `openClass` is the only identifier that
does not match its published string, because `open` is a Lean keyword; the
string it renders to is still `OPEN`.
-/

-- L4DEL: title: The declared status of a bridge
-- L4DEL: intuition: A bridge is either still open or its own declaration is unsettled; neither is a closed correspondence.
/--
The declared status of a bridge.

There is deliberately no member for a certified bridge. A correspondence
that has been proved does not become one by a status change in a
declaration; it needs an independent derivation.
-/
inductive BridgeStatus where
  | declaredOpen
  | unknown
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: The role a bridge claims to play
-- L4DEL: intuition: A bridge must state its role, because "these two fields correspond" and "these two fields are used together" are different claims.
/-- The role a bridge claims to play. -/
inductive BridgeRelation where
  | interpretation
  | transport
  | application
  | representation
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: The classification of a bridge endpoint
-- L4DEL: intuition: A native closed account, a declared incomplete account, an unsettled account, and a multi-level candidate are four different things.
/--
The classification of a bridge endpoint.

`openClass` renders to the published string `OPEN`; the identifier differs
only because `open` is a Lean keyword.
-/
inductive FieldClass where
  | form
  | frame
  | openClass
  | hyper
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: One named correspondence
-- L4DEL: intuition: A mapping between two concepts must carry the meaning it is meant to preserve, or it is an uninterpreted pair of names.
/--
One named correspondence between a source concept and a target concept.

The `meaning` field is not commentary. It is the part that says what the
correspondence does and does not license.
-/
structure Mapping where
  source : String
  target : String
  meaning : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: One declared cross-field correspondence
-- L4DEL: intuition: A bridge is a declaration with explicit endpoints, an explicit status, and explicit content; none of it is inferred.
/--
One declared cross-field correspondence.

The status is part of the record rather than an inference, so a reader can
see at a glance that no correspondence has been established.
-/
structure Bridge where
  source : String
  target : String
  relation : BridgeRelation
  sourceClass : FieldClass
  targetClass : FieldClass
  status : BridgeStatus
  mappings : List Mapping
  preserves : List String
  excludes : List String
  obligations : List String
  deriving Repr, BEq, DecidableEq

/-!
## The refusals, as properties of the data
-/

-- L4DEL: title: A declaration checker cannot certify a native target
-- L4DEL: intuition: A `FORM` endpoint is a closed native account, and a declaration has no standing to certify one.
/--
Whether a bridge is well-shaped as a *declaration*.

A bridge is well-shaped when it has two distinct endpoints, a target that
is not a native `FORM` account, at least one mapping with a nonempty
meaning, and nonempty preserves, excludes, and obligations lists.

This is the conjunction of hyperstratum's three refusals, expressed as one
predicate on the record so it can be checked by `decide` over the finite
bridge list.
-/
def Bridge.wellShaped (bridge : Bridge) : Bool :=
  bridge.source != bridge.target &&
  bridge.targetClass != .form &&
  !bridge.mappings.isEmpty &&
  !bridge.preserves.isEmpty &&
  !bridge.excludes.isEmpty &&
  !bridge.obligations.isEmpty &&
  (bridge.mappings.all fun mapping =>
    !mapping.source.isEmpty && !mapping.target.isEmpty && !mapping.meaning.isEmpty)

-- L4DEL: title: A bridge is still an open declaration
-- L4DEL: intuition: A declaration cannot certify itself, so every bridge keeps an explicit status and none of them is closed.
/--
Whether a bridge is still an open declaration.

A bridge that was `UNKNOWN` is unsettled; a bridge that is `OPEN` is
declared but not established. Neither is a correspondence that has been
proved.
-/
def Bridge.isOpen (bridge : Bridge) : Bool :=
  bridge.status == .declaredOpen

/-!
## Hyperfields as code-AST graphs

The pairwise `Bridge` record above is retained because it is the published
shape of Hyperstratum's three original declarations.  It is not expressive
enough for a hyperbridge: a hyperbridge may select several declarations from
several field-owned code graphs and relate them to several declarations in
other fields.

The structures below add that layer without pretending that a module name is
the field's whole structure.  A `FieldAstGraph` owns code nodes and internal
arcs; an `AstSelection` chooses exact nodes from one such graph; and a
`Hyperedge` relates nonempty lists of selections.  The hyperorder is part of
the edge, so co-emergence is not silently reduced to ordinary precedence.
-/

-- L4DEL: title: The kind of a code-AST node
-- L4DEL: intuition: A module, inductive, structure, operation, relation, and theorem occupy different structural roles, so a hyperedge must not flatten them into bare strings.
/-- The structural kind of a node in a field-owned code AST. -/
inductive AstNodeKind where
  | module
  | inductive
  | structure
  | operation
  | relation
  | theorem
  | entry
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: One node in a field-owned code AST
-- L4DEL: intuition: A hyperbridge selects declarations, not only repositories, so every selectable node has an identifier and structural kind.
/-- One selectable node in a field-owned code AST. -/
structure AstNode where
  id : String
  kind : AstNodeKind
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: One internal AST arc
-- L4DEL: intuition: A field's declarations have internal structure, so the graph records which code node contains, uses, or otherwise relates to another.
/-- One directed, labelled arc inside a field's code AST graph. -/
structure AstArc where
  source : String
  target : String
  relation : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: A hyperfield represented as a code-AST graph
-- L4DEL: intuition: A field contributes its own internal code structure to a hyperbridge rather than appearing as an indivisible catalogue label.
/-- A field-owned graph of code-AST nodes and internal arcs. -/
structure FieldAstGraph where
  field : Hyperfields.RepoId
  moduleName : String
  nodes : List AstNode
  arcs : List AstArc
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Whether a field AST contains a node
-- L4DEL: intuition: Hyperedge endpoints must select declarations that the owning field graph actually contains.
/-- Whether `graph` contains a node with the supplied identifier. -/
def FieldAstGraph.hasNode (graph : FieldAstGraph) (id : String) : Bool :=
  graph.nodes.any (fun node => node.id == id)

-- L4DEL: title: Whether a field-owned code AST is well shaped
-- L4DEL: intuition: Node identifiers are unique and every internal arc stays inside its owner, so a bridge cannot cite a missing or foreign declaration as local structure.
/-- Check local ownership and endpoint integrity for a code-AST graph. -/
def FieldAstGraph.wellShaped (graph : FieldAstGraph) : Bool :=
  let ids := graph.nodes.map (fun node => node.id)
  !graph.moduleName.isEmpty &&
  !graph.nodes.isEmpty &&
  graph.nodes.all (fun node => !node.id.isEmpty) &&
  ids.eraseDups.length == ids.length &&
  graph.arcs.all (fun arc =>
    !arc.relation.isEmpty && graph.hasNode arc.source && graph.hasNode arc.target)

-- L4DEL: title: One AST-selected endpoint of a hyperedge
-- L4DEL: intuition: An endpoint names its field, exact code nodes, role, and claim class, keeping the hyperedge attached to owned structure.
/-- A node selection from one field-owned AST graph. -/
structure AstSelection where
  field : Hyperfields.RepoId
  nodes : List String
  role : String
  classification : FieldClass
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Whether an AST selection belongs to its field
-- L4DEL: intuition: A selection is valid only when every selected declaration exists in the code graph owned by the named field.
/-- Check that a selection is nonempty and owned by one of `graphs`. -/
def AstSelection.wellShaped (graphs : List FieldAstGraph)
    (selection : AstSelection) : Bool :=
  match graphs.find? (fun graph => graph.field == selection.field) with
  | none => false
  | some graph =>
      !selection.nodes.isEmpty &&
      !selection.role.isEmpty &&
      selection.nodes.eraseDups.length == selection.nodes.length &&
      selection.nodes.all graph.hasNode

-- L4DEL: title: The hyperorder carried by a hyperedge
-- L4DEL: intuition: An ordinary directed consequence and two targets coming about together are different order claims and must be represented separately.
/-- How a hyperedge orders its source and target selections. -/
inductive Hyperorder where
  | directed
  | coemergent
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: One directed multi-field hyperedge
-- L4DEL: intuition: A hyperedge may join several AST selections on either side while retaining its order, meaning, refusals, and open obligations.
/-- A directed, node-selecting hyperedge across field-owned code AST graphs. -/
structure Hyperedge where
  id : String
  sources : List AstSelection
  targets : List AstSelection
  relation : BridgeRelation
  order : Hyperorder
  status : BridgeStatus
  mappings : List Mapping
  preserves : List String
  excludes : List String
  obligations : List String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Whether a hyperedge is grounded in owned AST structure
-- L4DEL: intuition: A multi-field declaration is meaningful only when both sides select real nodes, targets are not promoted to FORM, and its content and debt remain explicit.
/-- Check the structural and epistemic declaration contract for a hyperedge. -/
def Hyperedge.wellShaped (graphs : List FieldAstGraph) (edge : Hyperedge) : Bool :=
  !edge.id.isEmpty &&
  !edge.sources.isEmpty &&
  !edge.targets.isEmpty &&
  edge.sources.all (AstSelection.wellShaped graphs) &&
  edge.targets.all (AstSelection.wellShaped graphs) &&
  edge.targets.all (fun target => target.classification != .form) &&
  !edge.mappings.isEmpty &&
  !edge.preserves.isEmpty &&
  !edge.excludes.isEmpty &&
  !edge.obligations.isEmpty &&
  edge.mappings.all (fun mapping =>
    !mapping.source.isEmpty && !mapping.target.isEmpty && !mapping.meaning.isEmpty)

-- L4DEL: title: A hypergraph of field-owned ASTs and cross-field hyperedges
-- L4DEL: intuition: The ecosystem-level object keeps each field's internal graph and the cross-field hyperedges together without flattening either layer.
/-- A hypergraph whose vertices are field-owned code AST graphs. -/
structure Hypergraph where
  graphs : List FieldAstGraph
  hyperedges : List Hyperedge
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Whether the declared hypergraph is structurally sound
-- L4DEL: intuition: Every field graph has one owner and every hyperedge selects only nodes present in those owned graphs.
/-- Check graph ownership, local AST integrity, and every cross-field edge. -/
def Hypergraph.wellShaped (hypergraph : Hypergraph) : Bool :=
  let fields := hypergraph.graphs.map (fun graph => graph.field)
  let edgeIds := hypergraph.hyperedges.map (fun edge => edge.id)
  !hypergraph.graphs.isEmpty &&
  fields.eraseDups.length == fields.length &&
  edgeIds.eraseDups.length == edgeIds.length &&
  hypergraph.graphs.all FieldAstGraph.wellShaped &&
  hypergraph.hyperedges.all (Hyperedge.wellShaped hypergraph.graphs)

-- L4DEL: title: Whether a field participates in a hypergraph edge
-- L4DEL: intuition: Ownership of an AST graph and participation in a cross-field edge are different facts, so edge incidence is checked explicitly.
/-- Whether `field` occurs in a source or target selection of any hyperedge. -/
def Hypergraph.fieldParticipates (hypergraph : Hypergraph)
    (field : Hyperfields.RepoId) : Bool :=
  hypergraph.hyperedges.any (fun edge =>
    edge.sources.any (fun endpoint => endpoint.field == field) ||
    edge.targets.any (fun endpoint => endpoint.field == field))

-- L4DEL: title: Construct the code AST exposed by one field module
-- L4DEL: intuition: Every selected declaration is contained by its actual module node, so the graph records ownership rather than presenting a flat declaration list.
/-- Build a module-rooted AST graph from its selectable declarations. -/
def fieldAst (field : Hyperfields.RepoId)
    (declarations : List (String × AstNodeKind)) : FieldAstGraph :=
  let root := field.moduleName
  {
    field := field
    moduleName := "Hyperfields.Fields." ++ root
    nodes := { id := root, kind := .module } ::
      declarations.map (fun declaration =>
        { id := declaration.1, kind := declaration.2 })
    arcs := declarations.map (fun declaration =>
      { source := root, target := declaration.1, relation := "contains" })
  }

-- L4DEL: title: Add declaration-level structure to a field AST
-- L4DEL: intuition: Module containment alone does not express which structures an operation consumes or returns, so field-native arcs are appended explicitly and then checked for ownership.
/-- Add field-native internal arcs to a module-rooted code-AST graph. -/
def FieldAstGraph.withInternalArcs (graph : FieldAstGraph)
    (arcs : List AstArc) : FieldAstGraph :=
  { graph with arcs := graph.arcs ++ arcs }

/-!
## The three declared bridges

These are the declarations hyperstratum's integration registry carries. The
text is reproduced verbatim so that a reader can compare the Lean record
with the JSON record without translating.
-/

-- L4DEL: title: The declared bridges
-- L4DEL: intuition: Each bridge names what it maps, what it preserves, what it refuses, and what it still owes.
/--
The three declared cross-field bridges.

Every one of them is `OPEN`, and every one of them has a `FRAME` target, so
no declaration here is a claim of a closed correspondence.
-/
def declaredBridges : List Bridge := [
  {
    source := "hyperethics"
    target := "hyperstructure"
    relation := .interpretation
    sourceClass := .frame
    targetClass := .frame
    status := .declaredOpen
    mappings := [
      {
        source := "RealityKind.base-reality"
        target := "layer.reality"
        meaning := "User-facing layer-name alignment only; neither Reality equals Realm nor situated slice equals universal base is inferred."
      }
    ]
    preserves := [
      "four designated kinds are pairwise distinct",
      "the kind taxonomy remains open",
      "areality is not ranked below base-reality"
    ]
    excludes := [
      "a Reality to Realm map",
      "equating sempiternality with eternity",
      "deriving composition from kind distinction alone"
    ]
    obligations := [
      "The sempiternality composition is a new user-declared extension, not a theorem of the existing consciousness layer."
    ]
  },
  {
    source := "hypermechanics"
    target := "hyperdynamics"
    relation := .application
    sourceClass := .frame
    targetClass := .frame
    status := .declaredOpen
    mappings := [
      {
        source := "admissible operation application"
        target := "labelled transition"
        meaning := "A checked operation can supply one transition; a trajectory also requires explicit state and index semantics."
      },
      {
        source := "independent(left, right)"
        target := "commuting labelled transitions"
        meaning := "Hypermechanics' disjoint-footprint criterion is a sufficient condition for two enabled rewrites to commute. It is not a claim that every pair of transitions in a Hyperdynamics trajectory commutes, and it says nothing about associativity of a trajectory's composition."
      },
      {
        source := "rule application order"
        target := "trajectory composition order"
        meaning := "Reordering two independent rules leaves the configuration unchanged, so the two orders reach the same state. That is commutativity of a pair, not associativity of a sequence: associativity is a property of how three or more steps group, and no Hypermechanics clause states it."
      }
    ]
    preserves := [
      "state identity",
      "declared invariants",
      "operation preconditions",
      "the disjoint-footprint criterion as the stated sufficient condition",
      "state identity across a reordered pair"
    ]
    excludes := [
      "global physical time",
      "automatic reversibility",
      "guaranteed reachable states",
      "commutativity as a universal law of rule application",
      "associativity derived from commutativity",
      "physical simultaneity from a commuting pair"
    ]
    obligations := [
      "Replay each transition against its mechanism and declared state encoding.",
      "State the associativity claim separately: commutativity of a pair does not entail associativity of a sequence, and no clause in either field currently asserts the latter.",
      "Show that the disjoint-footprint criterion is sufficient for the specific transition encoding a Hyperdynamics trajectory uses, rather than for the rewrite relation alone."
    ]
  },
  {
    source := "hyperdynamics"
    target := "hyperphysics"
    relation := .application
    sourceClass := .frame
    targetClass := .frame
    status := .declaredOpen
    mappings := [
      {
        source := "local transition index"
        target := "physical observation coordinate"
        meaning := "Only an explicit dimensional and measurement bridge can give a transition index a physical interpretation."
      }
    ]
    preserves := [
      "declared trajectory constraints",
      "open validity obligations"
    ]
    excludes := [
      "seconds inherited from a step number",
      "physical correctness from graph reachability"
    ]
    obligations := [
      "Supply observables, units, sources and sinks, and refutable applicability bounds."
    ]
  }
]

/-!
## Declared field AST graphs and hyperedges

The graph layer below is intentionally selective.  It records the declarations
that the current hyperedges actually select, rather than claiming to be a full
parser dump of each repository.  A portal module that currently exposes only
`entry` therefore has exactly that node; the graph does not invent a deeper
implementation.
-/

-- L4DEL: title: The field-owned code ASTs used by the declared hyperedges
-- L4DEL: intuition: Each hyperedge endpoint selects actual exposed declarations from its owning field instead of treating a repository name as an atomic vertex.
/-- The field-owned code AST fragments selected by the current hyperedges. -/
def declaredFieldAstGraphs : List FieldAstGraph := [
  (fieldAst .hyperlogic [
    ("Status", .inductive),
    ("LogicRelation", .inductive),
    ("SignModel", .structure),
    ("SignModel.wellShaped", .relation),
    ("isModel", .relation),
    ("interderivable", .relation),
    ("strengthOrderHolds", .relation),
    ("closesHold", .relation)
  ]).withInternalArcs [
    { source := "SignModel.wellShaped", target := "SignModel", relation := "validates" },
    { source := "isModel", target := "SignModel", relation := "consumes" },
    { source := "isModel", target := "Status", relation := "returns" },
    { source := "interderivable", target := "SignModel", relation := "consumes" },
    { source := "strengthOrderHolds", target := "SignModel", relation := "consumes" },
    { source := "closesHold", target := "SignModel", relation := "consumes" }
  ],
  (fieldAst .hypermath [
    ("FiltrationRung", .inductive),
    ("FinFormKernel", .structure),
    ("FinFormKernel.wellShaped", .relation),
    ("DEntry", .structure),
    ("abstractedFrom", .operation),
    ("reflectionEntry", .operation),
    ("derivableIn", .relation),
    ("CompositeState", .structure),
    ("stepComposite", .operation)
  ]).withInternalArcs [
    { source := "FinFormKernel.wellShaped", target := "FinFormKernel", relation := "validates" },
    { source := "abstractedFrom", target := "DEntry", relation := "returns" },
    { source := "reflectionEntry", target := "DEntry", relation := "returns" },
    { source := "derivableIn", target := "DEntry", relation := "consumes" },
    { source := "stepComposite", target := "CompositeState", relation := "consumes" }
  ],
  (fieldAst .hypergeometry [
    ("MetricSpace", .structure),
    ("ChartTransition", .structure),
    ("transportPath", .operation)
  ]).withInternalArcs [
    { source := "ChartTransition", target := "MetricSpace", relation := "contains-field" },
    { source := "transportPath", target := "ChartTransition", relation := "consumes" }
  ],
  (fieldAst .hypertopology [
    ("FiniteTopology", .structure),
    ("continuousBetween", .relation)
  ]).withInternalArcs [
    { source := "continuousBetween", target := "FiniteTopology", relation := "consumes" }
  ],
  (fieldAst .hyperstructure [
    ("SempiternalityView", .structure),
    ("SempiternalityView.relations", .relation),
    ("RecursiveStructure", .structure),
    ("RecursiveStructure.wellShaped", .relation)
  ]).withInternalArcs [
    { source := "SempiternalityView.relations", target := "SempiternalityView", relation := "consumes" },
    { source := "RecursiveStructure.wellShaped", target := "RecursiveStructure", relation := "validates" }
  ],
  (fieldAst .hypermechanics [
    ("MechanismState", .structure),
    ("RewriteRule", .structure),
    ("applyRule", .operation),
    ("independent", .relation)
  ]).withInternalArcs [
    { source := "applyRule", target := "MechanismState", relation := "consumes" },
    { source := "applyRule", target := "RewriteRule", relation := "consumes" },
    { source := "independent", target := "RewriteRule", relation := "compares" }
  ],
  (fieldAst .hyperdynamics [
    ("TransitionSystem", .structure),
    ("reachable", .relation),
    ("pathLifts", .relation)
  ]).withInternalArcs [
    { source := "reachable", target := "TransitionSystem", relation := "consumes" },
    { source := "pathLifts", target := "TransitionSystem", relation := "consumes" }
  ],
  (fieldAst .hyperemergence [
    ("Target", .inductive),
    ("Stabilization", .structure),
    ("Candidate", .structure),
    ("Candidate.wellShaped", .relation),
    ("Verdict", .inductive),
    ("Reading", .structure),
    ("assess", .operation)
  ]).withInternalArcs [
    { source := "Candidate", target := "Stabilization", relation := "contains-field" },
    { source := "Candidate.wellShaped", target := "Candidate", relation := "validates" },
    { source := "assess", target := "Candidate", relation := "consumes" },
    { source := "assess", target := "Reading", relation := "returns" }
  ],
  (fieldAst .hyperorganization [
    ("Phase", .inductive),
    ("Rule", .structure),
    ("protection", .operation),
    ("authorityHeight", .operation)
  ]).withInternalArcs [
    { source := "protection", target := "Rule", relation := "consumes" },
    { source := "authorityHeight", target := "Rule", relation := "consumes" },
    { source := "authorityHeight", target := "Phase", relation := "returns" }
  ],
  (fieldAst .hyperreality [
    ("RealityKind", .inductive),
    ("controlledBefore", .relation),
    ("arealityCanSimulate", .relation),
    ("obtainableFromPreality", .relation),
    ("RealityRegistry", .structure),
    ("RealityRegistry.wellShaped", .relation),
    ("wellFounded", .relation),
    ("suBisimCriterion", .relation)
  ]).withInternalArcs [
    { source := "controlledBefore", target := "RealityKind", relation := "consumes" },
    { source := "arealityCanSimulate", target := "RealityKind", relation := "consumes" },
    { source := "obtainableFromPreality", target := "RealityKind", relation := "consumes" },
    { source := "RealityRegistry.wellShaped", target := "RealityRegistry", relation := "validates" },
    { source := "wellFounded", target := "RealityRegistry", relation := "consumes" },
    { source := "suBisimCriterion", target := "RealityRegistry", relation := "consumes" }
  ],
  (fieldAst .hyperprobability [
    ("Guarantee", .inductive),
    ("AttractorKind", .inductive),
    ("FiniteUniverse", .structure),
    ("FiniteUniverse.wellShaped", .relation),
    ("closedClasses", .operation),
    ("nextLevelSucc", .operation),
    ("guarantees", .operation),
    ("guaranteeFrom", .operation)
  ]).withInternalArcs [
    { source := "FiniteUniverse.wellShaped", target := "FiniteUniverse", relation := "validates" },
    { source := "closedClasses", target := "FiniteUniverse", relation := "consumes" },
    { source := "guarantees", target := "FiniteUniverse", relation := "consumes" },
    { source := "guarantees", target := "Guarantee", relation := "returns" },
    { source := "guaranteeFrom", target := "Guarantee", relation := "returns" }
  ],
  (fieldAst .hyperphysics [
    ("Warrant", .inductive),
    ("LawTransport", .structure),
    ("LawTransport.wellShaped", .relation),
    ("DepthTier", .inductive),
    ("AuditRecord", .structure),
    ("AuditRecord.honest", .relation),
    ("ValidityBounds", .structure),
    ("evaluateTierPromotion", .operation),
    ("stepHysteresis", .operation),
    ("schedulePromotions", .operation),
    ("RouteEvidence", .structure),
    ("RouteEvidence.admissible", .relation),
    ("FaceFluxExchange", .structure),
    ("faceFluxRewriteRule", .operation),
    ("scaleBalanceConserved", .relation)
  ]).withInternalArcs [
    { source := "LawTransport", target := "Warrant", relation := "contains-field" },
    { source := "LawTransport.wellShaped", target := "LawTransport", relation := "validates" },
    { source := "AuditRecord.honest", target := "AuditRecord", relation := "validates" },
    { source := "evaluateTierPromotion", target := "ValidityBounds", relation := "consumes" },
    { source := "evaluateTierPromotion", target := "DepthTier", relation := "returns" },
    { source := "stepHysteresis", target := "DepthTier", relation := "consumes" },
    { source := "schedulePromotions", target := "DepthTier", relation := "consumes" },
    { source := "RouteEvidence.admissible", target := "RouteEvidence", relation := "validates" },
    { source := "faceFluxRewriteRule", target := "FaceFluxExchange", relation := "consumes" }
  ],
  (fieldAst .ordinatics [
    ("BoundedOrdinal", .structure),
    ("normalize", .operation),
    ("isLimit", .relation),
    ("lt", .relation),
    ("add", .operation),
    ("mul", .operation),
    ("hessenbergAdd", .operation),
    ("hessenbergMul", .operation),
    ("leftSub", .operation),
    ("fundamentalStep", .operation)
  ]).withInternalArcs [
    { source := "normalize", target := "BoundedOrdinal", relation := "returns" },
    { source := "isLimit", target := "BoundedOrdinal", relation := "consumes" },
    { source := "add", target := "BoundedOrdinal", relation := "returns" },
    { source := "hessenbergAdd", target := "BoundedOrdinal", relation := "returns" },
    { source := "leftSub", target := "BoundedOrdinal", relation := "returns" },
    { source := "fundamentalStep", target := "BoundedOrdinal", relation := "returns" }
  ],
  (fieldAst .hyperorder [
    ("OrderVerdict", .inductive),
    ("Order", .structure),
    ("Order.wellShaped", .relation),
    ("compare", .operation)
  ]).withInternalArcs [
    { source := "Order.wellShaped", target := "Order", relation := "validates" },
    { source := "compare", target := "Order", relation := "consumes" },
    { source := "compare", target := "OrderVerdict", relation := "returns" }
  ],
  (fieldAst .hyperchaos [
    ("Standing", .inductive),
    ("Usage", .structure),
    ("Ruling", .structure),
    ("Ruling.wellShaped", .relation),
    ("defaultRuling", .operation)
  ]).withInternalArcs [
    { source := "Ruling.wellShaped", target := "Ruling", relation := "validates" },
    { source := "defaultRuling", target := "Ruling", relation := "returns" }
  ],
  (fieldAst .hyperspace [
    ("Channel", .structure),
    ("Observation", .structure),
    ("Slice", .structure),
    ("Slice.wellShaped", .relation),
    ("adjacent", .relation),
    ("observableFrom", .relation),
    ("observedFrom", .relation)
  ]).withInternalArcs [
    { source := "Slice.wellShaped", target := "Slice", relation := "validates" },
    { source := "adjacent", target := "Slice", relation := "consumes" },
    { source := "observableFrom", target := "Channel", relation := "consumes" },
    { source := "observedFrom", target := "Observation", relation := "consumes" }
  ],
  (fieldAst .hypertime [
    ("TimeFrame", .structure),
    ("TimeFrame.wellShaped", .relation),
    ("declaredPrecedes", .relation)
  ]).withInternalArcs [
    { source := "TimeFrame.wellShaped", target := "TimeFrame", relation := "validates" },
    { source := "declaredPrecedes", target := "TimeFrame", relation := "consumes" }
  ],
  (fieldAst .hyperchemistry [
    ("SatStatus", .inductive),
    ("PortSpec", .structure),
    ("PortRelation", .structure),
    ("PortRelation.wellShaped", .relation),
    ("Wire", .structure),
    ("CompositionOutcome", .structure),
    ("composePorts", .operation)
  ]).withInternalArcs [
    { source := "PortRelation.wellShaped", target := "PortRelation", relation := "validates" },
    { source := "composePorts", target := "PortRelation", relation := "consumes" },
    { source := "composePorts", target := "CompositionOutcome", relation := "returns" },
    { source := "CompositionOutcome", target := "SatStatus", relation := "contains-field" }
  ],
  (fieldAst .hyperobjectivity [
    ("CheckStatus", .inductive),
    ("ObjectPresentation", .structure),
    ("PresentationTransport", .structure),
    ("ObjectRegistry", .structure),
    ("ObjectRegistry.wellShaped", .relation),
    ("sameObjectCandidate", .relation),
    ("checkInvariant", .operation)
  ]).withInternalArcs [
    { source := "ObjectRegistry.wellShaped", target := "ObjectRegistry", relation := "validates" },
    { source := "sameObjectCandidate", target := "ObjectRegistry", relation := "consumes" },
    { source := "checkInvariant", target := "CheckStatus", relation := "returns" }
  ],
  (fieldAst .hypersubjectivity [
    ("SubjStatus", .inductive),
    ("SubjectClaim", .structure),
    ("ObjectRef", .structure),
    ("Perspective", .structure),
    ("LinkClaim", .structure),
    ("LinkResult", .structure),
    ("evaluateLink", .operation)
  ]).withInternalArcs [
    { source := "evaluateLink", target := "LinkClaim", relation := "consumes" },
    { source := "evaluateLink", target := "LinkResult", relation := "returns" },
    { source := "LinkResult", target := "SubjStatus", relation := "contains-field" }
  ],
  (fieldAst .hyperethics [
    ("WillComponent", .inductive),
    ("WillRole", .inductive),
    ("roleOf", .operation),
    ("temporalChain", .operation),
    ("InvariantSource", .inductive),
    ("WillProfile", .structure),
    ("isTrueMoralOperator", .relation),
    ("ArchitectRecord", .structure),
    ("architectRecordCoherent", .relation)
  ]).withInternalArcs [
    { source := "roleOf", target := "WillComponent", relation := "consumes" },
    { source := "roleOf", target := "WillRole", relation := "returns" },
    { source := "isTrueMoralOperator", target := "WillProfile", relation := "consumes" },
    { source := "architectRecordCoherent", target := "ArchitectRecord", relation := "validates" }
  ],
  (fieldAst .metamathethicology [
    ("MetaDomain", .inductive),
    ("Judgment", .structure),
    ("BridgeRule", .structure),
    ("BridgeRule.wellShaped", .relation),
    ("OperationSpace", .structure),
    ("OperationSpace.wellShaped", .relation),
    ("closeSpace", .operation)
  ]).withInternalArcs [
    { source := "BridgeRule.wellShaped", target := "BridgeRule", relation := "validates" },
    { source := "OperationSpace.wellShaped", target := "OperationSpace", relation := "validates" },
    { source := "closeSpace", target := "OperationSpace", relation := "consumes" },
    { source := "Judgment", target := "MetaDomain", relation := "contains-field" }
  ],
  (fieldAst .hyperstratum [
    ("EpistemicClass", .inductive),
    ("BridgeRelation", .inductive),
    ("BridgeContract", .structure),
    ("BridgeContract.wellShaped", .relation),
    ("ExecutionEdge", .structure),
    ("executionOrder", .operation)
  ]).withInternalArcs [
    { source := "BridgeContract.wellShaped", target := "BridgeContract", relation := "validates" },
    { source := "executionOrder", target := "ExecutionEdge", relation := "consumes" },
    { source := "BridgeContract", target := "EpistemicClass", relation := "contains-field" }
  ],
  (fieldAst .groundedHypersetTheory [
    ("APG", .structure),
    ("isEmpty", .relation),
    ("hasCycles", .relation),
    ("isWellFounded", .relation),
    ("bisimilar", .relation),
    ("canonicalSize", .operation)
  ]).withInternalArcs [
    { source := "isEmpty", target := "APG", relation := "consumes" },
    { source := "hasCycles", target := "APG", relation := "consumes" },
    { source := "isWellFounded", target := "APG", relation := "consumes" },
    { source := "bisimilar", target := "APG", relation := "compares" },
    { source := "canonicalSize", target := "APG", relation := "consumes" }
  ],
  (fieldAst .groundedHypercalculi [
    ("TuringDegree", .structure),
    ("TuringDegree.jump", .operation),
    ("ComputationalQuery", .structure),
    ("TierVerdict", .inductive),
    ("decideAtTier", .operation),
    ("analyzeConclusionLevel", .operation),
    ("evalStagesWithinBudget", .operation)
  ]).withInternalArcs [
    { source := "TuringDegree.jump", target := "TuringDegree", relation := "returns" },
    { source := "decideAtTier", target := "ComputationalQuery", relation := "consumes" },
    { source := "decideAtTier", target := "TierVerdict", relation := "returns" },
    { source := "analyzeConclusionLevel", target := "TierVerdict", relation := "returns" }
  ],
  (fieldAst .hypergrammar [
    ("Discipline", .inductive),
    ("Warrant", .inductive),
    ("Position", .structure),
    ("Orbit", .structure),
    ("Signature", .structure),
    ("Residue", .structure),
    ("Fold", .structure),
    ("Fold.residue", .operation),
    ("combineWarrant", .operation),
    ("noTerminal", .relation),
    ("noInitial", .relation)
  ]).withInternalArcs [
    { source := "Fold", target := "Signature", relation := "contains-field" },
    { source := "Fold.residue", target := "Fold", relation := "consumes" },
    { source := "Fold.residue", target := "Residue", relation := "returns" },
    { source := "combineWarrant", target := "Warrant", relation := "consumes" },
    { source := "noTerminal", target := "Signature", relation := "consumes" },
    { source := "noInitial", target := "Signature", relation := "consumes" }
  ],
  (fieldAst .hyperbiology [
    ("Wiring", .inductive),
    ("BitState", .structure),
    ("transition", .operation),
    ("eventualCycle", .operation),
    ("observationalQuotient", .operation),
    ("wiringQuotient", .operation),
    ("reactionBalanced", .relation)
  ]).withInternalArcs [
    { source := "transition", target := "Wiring", relation := "consumes" },
    { source := "transition", target := "BitState", relation := "returns" },
    { source := "eventualCycle", target := "BitState", relation := "consumes" },
    { source := "wiringQuotient", target := "observationalQuotient", relation := "consumes" },
    { source := "wiringQuotient", target := "Wiring", relation := "consumes" }
  ],
  (fieldAst .metaMorphoscriptedOrigination [
    ("ComponentKind", .inductive),
    ("Placement", .structure),
    ("Connect", .structure),
    ("OriginationStep", .inductive),
    ("TilingFrame", .structure),
    ("OriginationState", .structure),
    ("applyOriginationStep", .operation),
    ("runOriginationPlan", .operation),
    ("isTiled", .relation),
    ("DeclarationWindow.valid", .relation)
  ]).withInternalArcs [
    { source := "Placement", target := "ComponentKind", relation := "contains-field" },
    { source := "applyOriginationStep", target := "TilingFrame", relation := "consumes" },
    { source := "applyOriginationStep", target := "OriginationState", relation := "consumes" },
    { source := "runOriginationPlan", target := "applyOriginationStep", relation := "consumes" },
    { source := "isTiled", target := "OriginationState", relation := "consumes" }
  ]
]

-- L4DEL: title: The semantic-register hyperedge from Hyperlogic to Hypermath
-- L4DEL: intuition: Shape, matter, and reading cross to substance, syntax, and semantics as three typed correspondences, not as identities between the two fields.
/-- The exact user-declared register bridge between Hyperlogic and Hypermath. -/
def semanticRegisterHyperedge : Hyperedge := {
  id := "semantic-registers"
  sources := [{
    field := .hyperlogic
    nodes := ["Status", "LogicRelation", "SignModel", "isModel", "interderivable", "strengthOrderHolds", "closesHold"]
    role := "source register: shape, matter, reading"
    classification := .frame
  }]
  targets := [{
    field := .hypermath
    nodes := ["FiltrationRung", "FinFormKernel", "DEntry", "abstractedFrom", "reflectionEntry", "derivableIn"]
    role := "target register: substance, syntax, semantics"
    classification := .frame
  }]
  relation := .interpretation
  order := .directed
  status := .declaredOpen
  mappings := [
    {
      source := "shape"
      target := "substance"
      meaning := "Shape is read across the bridge as the organization of substance; this correspondence does not identify shape with substance."
    },
    {
      source := "matter"
      target := "syntax"
      meaning := "Matter is read across the bridge as what syntax composes; this correspondence does not reduce material existence to notation."
    },
    {
      source := "reading"
      target := "semantics"
      meaning := "Reading is read across the bridge as semantic interpretation; this correspondence does not collapse an act of reading into a fixed meaning."
    }
  ]
  preserves := [
    "the order of the three user-declared register correspondences",
    "the distinction between a correspondence and an equality"
  ]
  excludes := [
    "shape equals substance",
    "matter equals syntax",
    "reading equals semantics",
    "either endpoint certifying the other field"
  ]
  obligations := [
    "Supply field-native derivations before promoting any register correspondence beyond an open bridge."
  ]
}

-- L4DEL: title: The co-emergent Hyperorganization and Hyperemergence hyperedge
-- L4DEL: intuition: Geometry, topology, structure, mechanics, and dynamics jointly feed two structurally distinct targets, while the coemergent order records that organization comes about with emergence.
/--
The multi-source, multi-target hyperedge in which organization comes about
with emergence.

This is an open structural declaration.  It does not prove that the five
source selections are sufficient for either target or that the two targets
are identical.
-/
def emergentOrganizationHyperedge : Hyperedge := {
  id := "emergence-organization"
  sources := [
    {
      field := .hypergeometry
      nodes := ["MetricSpace", "ChartTransition", "transportPath"]
      role := "geometric form and transport"
      classification := .frame
    },
    {
      field := .hypertopology
      nodes := ["FiniteTopology", "continuousBetween"]
      role := "topological neighborhood and continuity"
      classification := .frame
    },
    {
      field := .hyperstructure
      nodes := ["SempiternalityView", "SempiternalityView.relations",
        "RecursiveStructure", "RecursiveStructure.wellShaped"]
      role := "component relations and recursive structural closure"
      classification := .frame
    },
    {
      field := .hypermechanics
      nodes := ["MechanismState", "RewriteRule", "applyRule", "independent"]
      role := "admissible change and local independence"
      classification := .frame
    },
    {
      field := .hyperdynamics
      nodes := ["TransitionSystem", "reachable", "pathLifts"]
      role := "transition, reachability, and lifted paths"
      classification := .frame
    }
  ]
  targets := [
    {
      field := .hyperemergence
      nodes := ["Target", "Stabilization", "Candidate", "Verdict", "Reading", "assess"]
      role := "emergent novelty"
      classification := .openClass
    },
    {
      field := .hyperorganization
      nodes := ["Phase", "Rule", "protection", "authorityHeight"]
      role := "organized phase, rule, protection, and authority structure"
      classification := .frame
    }
  ]
  relation := .representation
  order := .coemergent
  status := .declaredOpen
  mappings := [
    {
      source := "geometric, topological, recursive, mechanical, and dynamical AST structure"
      target := "emergent novelty with organized constraint"
      meaning := "The five source selections jointly provide the structural context in which emergence and organization are represented as co-arising but non-identical targets."
    }
  ]
  preserves := [
    "the internal AST structure owned by every participating field",
    "all five source roles rather than a pairwise flattening",
    "the distinction between emergent novelty and organized constraint",
    "co-emergence rather than an arbitrary precedence between the two targets"
  ]
  excludes := [
    "reducing the hyperedge to independent pairwise bridges",
    "equating Hyperemergence with Hyperorganization",
    "claiming the selected source nodes are sufficient for either target",
    "inferring confirmation from refutation-only candidate assessment"
  ]
  obligations := [
    "Derive field-native maps from each selected source AST into both target accounts.",
    "Construct a substantive coupling in which topological continuity, structure component relations, mechanical rewrites, dynamical paths, and geometric transport commute under independently stated acceptance criteria.",
    "State and test the joint condition under which emergence and organization co-arise.",
    "Establish field-native links between pre-stabilization candidate refutation and organized phase protection rules."
  ]
}

-- L4DEL: title: The directed Hyperreality to Hyperprobability hyperedge
-- L4DEL: intuition: Hyperprobability is placed after Hyperreality by an explicit directed edge, without treating probability as prior to or constitutive of reality.
/-- The open directed declaration that Hyperprobability follows Hyperreality. -/
def realityProbabilityHyperedge : Hyperedge := {
  id := "reality-probability"
  sources := [{
    field := .hyperreality
    nodes := ["RealityKind", "controlledBefore", "RealityRegistry", "RealityRegistry.wellShaped", "wellFounded", "suBisimCriterion"]
    role := "reality account"
    classification := .openClass
  }]
  targets := [{
    field := .hyperprobability
    nodes := ["Guarantee", "AttractorKind", "FiniteUniverse", "FiniteUniverse.wellShaped", "guarantees", "guaranteeFrom"]
    role := "probability account conditioned on reality"
    classification := .openClass
  }]
  relation := .representation
  order := .directed
  status := .declaredOpen
  mappings := [{
    source := "reality"
    target := "hyperprobability"
    meaning := "The probability account is formed after a reality account supplies what its possibilities range over; no numerical probability law is inferred from ordering alone."
  }]
  preserves := [
    "Hyperreality as the prior structural context",
    "Hyperprobability as a distinct later account",
    "uncertainty where no probability measure has been supplied"
  ]
  excludes := [
    "probability preceding reality",
    "probability as frequency without a declared sample semantics",
    "physical truth from an abstract probability value"
  ]
  obligations := [
    "Specify the reality-relative possibility space and probability semantics in field-native terms."
  ]
}

-- L4DEL: title: The multi-field physical depth and grounding hyperedge
-- L4DEL: intuition: Geometry, mechanics, dynamics, and organization feed Hyperphysics's depth-tier lattice, governor, and fail-closed evidence boundary without collapsing computational frames into physical confirmation.
/--
The open multi-source hyperedge connecting geometric transport, mechanical
conservation, dynamical transitions, and organizational governance into
Hyperphysics's depth-tier and grounding-evidence frame.
-/
def physicalDepthGroundingHyperedge : Hyperedge := {
  id := "physical-depth-grounding"
  sources := [
    {
      field := .hypergeometry
      nodes := ["MetricSpace", "ChartTransition", "transportPath"]
      role := "geometric metric and chart transport context"
      classification := .frame
    },
    {
      field := .hypermechanics
      nodes := ["MechanismState", "RewriteRule", "applyRule", "independent"]
      role := "exact guarded conservation rules"
      classification := .frame
    },
    {
      field := .hyperdynamics
      nodes := ["TransitionSystem", "reachable", "pathLifts"]
      role := "state transitions and step reachability"
      classification := .frame
    },
    {
      field := .hyperorganization
      nodes := ["Phase", "Rule", "protection", "authorityHeight"]
      role := "bounded authority and escalation governance"
      classification := .frame
    }
  ]
  targets := [
    {
      field := .hyperphysics
      nodes := ["DepthTier", "AuditRecord", "AuditRecord.honest",
        "ValidityBounds", "evaluateTierPromotion", "stepHysteresis",
        "schedulePromotions", "RouteEvidence", "RouteEvidence.admissible",
        "FaceFluxExchange", "faceFluxRewriteRule", "scaleBalanceConserved"]
      role := "E0-E8 depth-tier lattice, hysteresis, governor, and fail-closed evidence policy"
      classification := .frame
    }
  ]
  relation := .application
  order := .directed
  status := .declaredOpen
  mappings := [
    {
      source := "geometric transport, conserved rewrites, transition paths, and authority rules"
      target := "fail-closed depth promotion, hysteresis, bounded QM governance, and route evidence"
      meaning := "The four structural fields supply the formal vocabulary in which Hyperphysics frames adaptive depth selection and evidence boundaries; this computational frame is realized in universe-sim without claiming physical confirmation."
    }
  ]
  preserves := [
    "every field's owned internal AST nodes and arcs",
    "the separation between code verification and independent physical validation",
    "the provenance distinction between TimeLordRaps/hyperphysics and universe-sim's E0-E8 stack",
    "fail-closed refusal of invalid observations, proxy grounding claims, and audit overclaims"
  ]
  excludes := [
    "treating universe-sim's computational frame as physical confirmation or FORM closure",
    "conflating TimeLordRaps/hyperphysics law transport with continuum-to-quantum solvers",
    "allowing analytical proxy backends to certify physics grounding or convergence",
    "transporting SI units automatically across domains"
  ]
  obligations := [
    "Maintain automated differential parity between Hyperfields.Fields.Hyperphysics and universe-sim's multiphysics.hyperphysics runtime.",
    "Establish independent physical validation and atomistic translation paths before promoting E2-E8 past PARTIALLY_IMPLEMENTED_UNVALIDATED.",
    "Extend the discrete interior-face flux conservation embedding (`faceFluxRewriteRule`) to full boundary-flux and reactive source-term PDE ledgers."
  ]
}

-- L4DEL: title: Ordinal-tier grounding hyperedge
-- L4DEL: intuition: Connects five-valued pre-order discrimination and bounded Cantor normal form ordinals into Hyperprobability guarantees, Metamathethicology stages, and Hyperorganization protection heights.
/-- Open hyperedge wiring pre-order discrimination and CNF ordinals into guarantee and stage targets. -/
def ordinalTierGroundingHyperedge : Hyperedge := {
  id := "ordinal-tier-grounding"
  sources := [
    {
      field := .hyperorder
      nodes := ["OrderVerdict", "Order", "Order.wellShaped", "compare"]
      role := "five-valued order verdict without silent totality"
      classification := .frame
    },
    {
      field := .ordinatics
      nodes := ["BoundedOrdinal", "add", "mul", "hessenbergAdd", "leftSub", "fundamentalStep"]
      role := "exact Cantor normal form ordinals below omega^omega"
      classification := .frame
    }
  ]
  targets := [
    {
      field := .hyperprobability
      nodes := ["Guarantee", "AttractorKind", "guarantees"]
      role := "ordinal guarantee values omega, omega + k, omega^2, and infinity"
      classification := .frame
    },
    {
      field := .metamathethicology
      nodes := ["Judgment", "BridgeRule", "BridgeRule.wellShaped", "closeSpace"]
      role := "monotone transfinite inference stages >= omega"
      classification := .frame
    },
    {
      field := .hyperorganization
      nodes := ["Phase", "protection", "authorityHeight"]
      role := "cyclic omega authority heights and bounded protection phases"
      classification := .frame
    }
  ]
  relation := .interpretation
  order := .directed
  status := .declaredOpen
  mappings := [{
    source := "pre-order verdict and bounded CNF arithmetic"
    target := "ordinal guarantees, transfinite stages, and authority heights"
    meaning := "Supplies exact finite-width arithmetic and non-total comparison vocabulary across ordinal-indexed targets without identifying probability exits with logical derivation stages."
  }]
  preserves := [
    "non-commutativity of ordinal addition and multiplication",
    "separation between incomparable and conflicted verdicts",
    "cycle-vs-tree barrier at omega"
  ]
  excludes := [
    "silent coercion of arbitrary ordinals past omega^omega",
    "identifying Markov guarantee ordinals with inference stages"
  ]
  obligations := [
    "Prove shared omega^omega normal form functoriality across guarantee and judgment interpreters."
  ]
}

-- L4DEL: title: Spatiotemporal and objective grounding into subject-object linking
-- L4DEL: intuition: Unruled chaos, adjacent channel slices, strictly increasing time frames, and invariant object presentations constrain subject-object link claims without resolving consciousness out of unknown.
/-- Open hyperedge feeding Hyperchaos, Hyperspace, Hypertime, and Hyperobjectivity into Hypersubjectivity. -/
def spatiotemporalPerspectiveHyperedge : Hyperedge := {
  id := "spatiotemporal-perspective-grounding"
  sources := [
    {
      field := .hyperchaos
      nodes := ["Standing", "Usage", "Ruling", "Ruling.wellShaped", "defaultRuling"]
      role := "ruling-gated sense resolution and external acknowledgement"
      classification := .frame
    },
    {
      field := .hyperspace
      nodes := ["Channel", "Observation", "Slice", "Slice.wellShaped", "adjacent", "observableFrom"]
      role := "channel topology separated from linear slice placement"
      classification := .frame
    },
    {
      field := .hypertime
      nodes := ["TimeFrame", "TimeFrame.wellShaped", "declaredPrecedes"]
      role := "strictly increasing advance frames and branching precedence"
      classification := .frame
    },
    {
      field := .hyperobjectivity
      nodes := ["CheckStatus", "ObjectPresentation", "ObjectRegistry", "sameObjectCandidate", "checkInvariant"]
      role := "presentation transport and candidate invariance"
      classification := .frame
    }
  ]
  targets := [{
    field := .hypersubjectivity
    nodes := ["SubjStatus", "SubjectClaim", "ObjectRef", "Perspective", "LinkClaim", "LinkResult", "evaluateLink"]
    role := "refusable subject-object link keeping consciousnessStatus and objectContinuityStatus unknown"
    classification := .openClass
  }]
  relation := .representation
  order := .directed
  status := .declaredOpen
  mappings := [{
    source := "unruled chaos, channel adjacency, causal time advance, and transported invariance"
    target := "explicit perspective link evaluation"
    meaning := "Constrains subject-object claims by explicit slice, advance, and transport structure while refusing any automatic settlement of phenomenal consciousness or continuous identity."
  }]
  preserves := [
    "fail-closed refusal of unacknowledged external rulings",
    "channel-vs-placement separation in hyperspace",
    "consciousnessStatus and objectContinuityStatus fixed at unknown"
  ]
  excludes := [
    "inferring objective identity continuity from subject claims",
    "normalizing channel adjacency into linear coordinate adjacency"
  ]
  obligations := [
    "Supply independent observational invariants before revising any UNKNOWN status in Hypersubjectivity."
  ]
}

-- L4DEL: title: Ethical and electrophysiological combination hyperedge
-- L4DEL: intuition: Encodes Tyler's declared architecture uniting L2 will foundations in Hyperethics with Hyperphysics frames inside Metamathethicology under mandatory licence gating.
/-- Open hyperedge capturing `will_electrophysics` dependency on Hyperethics and Hyperphysics. -/
def ethicalElectrophysicsHyperedge : Hyperedge := {
  id := "ethical-electrophysics-synthesis"
  sources := [
    {
      field := .hyperethics
      nodes := ["WillComponent", "WillRole", "roleOf", "temporalChain", "InvariantSource", "WillProfile", "isTrueMoralOperator", "ArchitectRecord", "architectRecordCoherent"]
      role := "six-component will tensor, 3/2/1 roles, and source-based moral discriminator"
      classification := .frame
    },
    {
      field := .hyperphysics
      nodes := ["DepthTier", "Warrant", "LawTransport", "ValidityBounds", "RouteEvidence"]
      role := "domain-tagged physical transport and validity gating"
      classification := .frame
    }
  ]
  targets := [{
    field := .metamathethicology
    nodes := ["MetaDomain", "Judgment", "BridgeRule", "BridgeRule.wellShaped", "OperationSpace", "closeSpace"]
    role := "explicit bridge-and-licence gated will electrophysics"
    classification := .frame
  }]
  relation := .application
  order := .directed
  status := .declaredOpen
  mappings := [{
    source := "six-component will roles plus physical transport bounds"
    target := "licence-gated cross-domain combination judgment"
    meaning := "Reads the 3/2/1 state-coefficient-driving structure onto second-order electrical combination terms only inside Metamathethicology when cross-domain bridge licences are explicitly adopted."
  }]
  preserves := [
    "independence of self-representation from self-sourced invariant will",
    "refusal of unlicenced electrical reading of moral operator status",
    "ARCH-05 removal of retired metalogic tag from MetaDomain"
  ]
  excludes := [
    "reducing Hyperethics will invariants to capacitance or charge",
    "automatically licensing physics-to-ethics transport outside an explicit OperationSpace"
  ]
  obligations := [
    "Maintain strict separation between L2 will primitives and combination-field electrical equations."
  ]
}

-- L4DEL: title: Non-well-founded set, oracle tower, and reflection hyperedge
-- L4DEL: intuition: Pairs Aczel AFA bisimulation quotients and oracle tier barriers with Hypermath filtration reflection and Hyperstructure recursive closure.
/-- Open hyperedge connecting grounded hypersets and hypercalculi to Hypermath reflection and Hyperstructure. -/
def nonWellFoundedReflectionHyperedge : Hyperedge := {
  id := "non-well-founded-reflection-tower"
  sources := [
    {
      field := .groundedHypersetTheory
      nodes := ["APG", "isEmpty", "hasCycles", "isWellFounded", "bisimilar", "canonicalSize"]
      role := "Accessible Pointed Graphs, cycle detection, and Aczel AFA bisimulation quotients"
      classification := .frame
    },
    {
      field := .groundedHypercalculi
      nodes := ["TuringDegree", "TuringDegree.jump", "ComputationalQuery", "TierVerdict", "decideAtTier", "analyzeConclusionLevel", "evalStagesWithinBudget"]
      role := "strict oracle-level dominance, budgeted evaluation, and conclusion tier lift"
      classification := .frame
    }
  ]
  targets := [
    {
      field := .hypermath
      nodes := ["FiltrationRung", "FinFormKernel", "DEntry", "abstractedFrom", "reflectionEntry", "derivableIn"]
      role := "bounded-universe D-entry reflection and derivableIn judgements"
      classification := .frame
    },
    {
      field := .hyperstructure
      nodes := ["RecursiveStructure", "RecursiveStructure.wellShaped"]
      role := "typed recursive closure distinct from dangling references"
      classification := .frame
    }
  ]
  relation := .interpretation
  order := .directed
  status := .declaredOpen
  mappings := [{
    source := "AFA bisimulation quotient and strict oracle-tier lifting"
    target := "stratified D-entry reflection and recursive structure closure"
    meaning := "Clarifies where cyclic self-inclusion (Quine atom bisimilarity) and diagonal conclusion lifting sit relative to finite D-entry reflection and typed recursive closure."
  }]
  preserves := [
    "bisimilarity of Quine atom and 2-cycle distinct from empty hyperset",
    "undecidableAtTier refusal whenever oracleLevel <= complexityRank",
    "explicit boundary between placeholder tokens above tier and actual halting proofs"
  ]
  excludes := [
    "equating hash placeholder verdicts with halting decision procedures",
    "collapsing non-well-founded APGs into well-founded trees"
  ]
  obligations := [
    "Keep oracle placeholder tokens strictly segregated from certified FORM claims."
  ]
}

-- L4DEL: title: Compositional chemistry and conservative physics hyperedge
-- L4DEL: intuition: Connects witness-preserving finite port composition and conservative rewrites with continuum-to-quantum conservation checks.
/-- Open hyperedge connecting Hypermechanics, Hyperorder, and Hyperchemistry into Hyperphysics conservation. -/
def compositionalChemistryHyperedge : Hyperedge := {
  id := "compositional-chemistry-mechanics"
  sources := [
    {
      field := .hypermechanics
      nodes := ["MechanismState", "RewriteRule", "applyRule"]
      role := "exact guarded discrete balance preservation"
      classification := .frame
    },
    {
      field := .hyperorder
      nodes := ["OrderVerdict", "Order", "compare"]
      role := "pre-order conflict and incomparability sensitivity"
      classification := .frame
    },
    {
      field := .hyperchemistry
      nodes := ["SatStatus", "PortSpec", "PortRelation", "Wire", "CompositionOutcome", "composePorts"]
      role := "multiplicity-preserving finite port composition and UNSAT wiring checks"
      classification := .frame
    }
  ]
  targets := [{
    field := .hyperphysics
    nodes := ["FaceFluxExchange", "faceFluxRewriteRule", "scaleBalanceConserved", "ValidityBounds"]
    role := "conservation ledger and scale-consistency gate"
    classification := .frame
  }]
  relation := .application
  order := .directed
  status := .declaredOpen
  mappings := [{
    source := "witness-preserving port composition and guarded rewrites"
    target := "face-flux exchange and scale conservation validation"
    meaning := "Aligns discrete port-composition multiplicity conservation and guarded state rewrites with Hyperphysics interior face-flux conservation without claiming continuous PDE convergence."
  }]
  preserves := [
    "hidden-wire witness multiplicity rather than deduplicating existential support",
    "explicit UNSAT reporting on domain-mismatched port wiring",
    "strict integer scale-balance tolerance checking"
  ]
  excludes := [
    "projecting satisfiable wiring without conserving multiplicities",
    "promoting finite port satisfiability into quantum convergence confirmation"
  ]
  obligations := [
    "Bind port-level species conservation to continuum source-sink reaction terms under explicit physical units."
  ]
}

-- L4DEL: title: Integration contract and execution-order governance hyperedge
-- L4DEL: intuition: Connects logic, mathematics, and combination inference structures into Hyperstratum's non-FORM bridge validator and Kahn DAG execution sorter.
/-- Open hyperedge routing field declarations through Hyperstratum integration governance. -/
def integrationGovernanceHyperedge : Hyperedge := {
  id := "integration-execution-governance"
  sources := [
    {
      field := .hyperlogic
      nodes := ["SignModel", "isModel"]
      role := "model declarations requiring acyclic replay order"
      classification := .frame
    },
    {
      field := .hypermath
      nodes := ["FinFormKernel", "DEntry"]
      role := "recursive mathematical carrier allowed in ontology"
      classification := .frame
    },
    {
      field := .metamathethicology
      nodes := ["BridgeRule", "OperationSpace", "OperationSpace.wellShaped"]
      role := "staged cross-domain bridge rules"
      classification := .frame
    }
  ]
  targets := [{
    field := .hyperstratum
    nodes := ["EpistemicClass", "BridgeRelation", "BridgeContract", "BridgeContract.wellShaped", "ExecutionEdge", "executionOrder"]
    role := "acyclic execution ordering and target non-FORM integration gate"
    classification := .frame
  }]
  relation := .representation
  order := .directed
  status := .declaredOpen
  mappings := [{
    source := "field ontologies and bridge rules"
    target := "Kahn executionOrder DAG check and BridgeContract validator"
    meaning := "Requires execution schedules to form a finite DAG under lexicographic Kahn sort while allowing referenced ontologies to contain recursive structures, and refuses target FORM certification."
  }]
  preserves := [
    "separation between cyclic ontology allowance and acyclic execution requirement",
    "fail-closed refusal of targetClass == form in bridge declarations"
  ]
  excludes := [
    "self-certification of correspondence validity via registry schemas",
    "rejecting recursive mathematical ontologies on execution-DAG grounds"
  ]
  obligations := [
    "Keep Hyperstratum integration-registry schema synchronized with promoted Lean field exports."
  ]
}

-- L4DEL: title: Definitional grammar folds across sealed foundations
-- L4DEL: intuition: Aligns the seven structural roles across Hyperlogic, Hypermath, and Hyperethics inside Hypergrammar without supplying domain occupants or assuming a universal ground.
/-- Open hyperedge feeding foundational L0 fields into Hypergrammar's signature and fold space. -/
def definitionalGrammarFoldsHyperedge : Hyperedge := {
  id := "definitional-grammar-folds"
  sources := [
    {
      field := .hyperlogic
      nodes := ["Status", "LogicRelation", "SignModel", "isModel"]
      role := "triangle carrier, turn operation, and period-3 orbit"
      classification := .frame
    },
    {
      field := .hypermath
      nodes := ["FiltrationRung", "FinFormKernel", "DEntry"]
      role := "self-kernel form carrier and period-2 box orbit"
      classification := .frame
    },
    {
      field := .hyperethics
      nodes := ["WillComponent", "WillRole", "WillProfile", "isTrueMoralOperator"]
      role := "creation/will vocabulary checked for role alignment"
      classification := .frame
    }
  ]
  targets := [{
    field := .hypergrammar
    nodes := ["Discipline", "Warrant", "Position", "Orbit", "Signature", "Residue", "Fold", "Fold.residue", "combineWarrant", "noTerminal", "noInitial"]
    role := "vacant role alignment, orbit period residue, and ground/substrate absence tests"
    classification := .frame
  }]
  relation := .representation
  order := .directed
  status := .declaredOpen
  mappings := [{
    source := "foundation L0 terms and orbit periods"
    target := "Signature, Fold.residue, and Warrant combinators"
    meaning := "Aligns structural roles without importing foundational axioms and records period-2 vs period-3 orbit mismatches explicitly inside Residue."
  }]
  preserves := [
    "vacancy of structural positions without domain occupants",
    "destruction of warrant across two sequential BORROWED_FORM folds",
    "absence of terminal ground and initial substrate along derived folds"
  ]
  excludes := [
    "importing hypermath or hyperlogic theorems via role correspondence",
    "promoting a BORROWED_FORM alignment to a DERIVED theorem transport"
  ]
  obligations := [
    "Keep shared role names separate from theorem equivalence between foundations."
  ]
}

-- L4DEL: title: Scientific stack feeding biological organizational comprehension
-- L4DEL: intuition: Connects physics conservation, dynamical reachability, chemistry port wiring, and organizational phase rules into Hyperbiology's wiring counterexample and observer quotient.
/-- Open hyperedge representing the Stage 7 Hyperbiology scientific stack without claiming biological life closure. -/
def biologicalComprehensionStackHyperedge : Hyperedge := {
  id := "biological-comprehension-stack"
  sources := [
    {
      field := .hyperphysics
      nodes := ["DepthTier", "FaceFluxExchange", "scaleBalanceConserved", "RouteEvidence"]
      role := "physical conservation substrate"
      classification := .frame
    },
    {
      field := .hyperdynamics
      nodes := ["TransitionSystem", "reachable", "pathLifts"]
      role := "deterministic state transitions and trajectory reachability"
      classification := .frame
    },
    {
      field := .hyperchemistry
      nodes := ["SatStatus", "PortSpec", "PortRelation", "Wire", "CompositionOutcome", "composePorts"]
      role := "compositional operations of subpart interactions"
      classification := .frame
    },
    {
      field := .hyperorganization
      nodes := ["Phase", "Rule", "protection"]
      role := "organizational protection and cycle classification"
      classification := .frame
    }
  ]
  targets := [{
    field := .hyperbiology
    nodes := ["Wiring", "BitState", "transition", "eventualCycle", "observationalQuotient", "wiringQuotient", "reactionBalanced"]
    role := "wiring-dependent macroscopic period, coarsest exact observer quotient, and bounded stoichiometry"
    classification := .openClass
  }]
  relation := .application
  order := .directed
  status := .declaredOpen
  mappings := [{
    source := "conserved subpart composition, dynamics, and organization"
    target := "comprehensional wiring cycle and observer quotient"
    meaning := "Exhibits how identical subpart operators yield different macroscopic periods under feedback vs feedforward wiring and coarsen to observer-dependent whole states without defining life."
  }]
  preserves := [
    "observer dependence of coarsest future-preserving quotient blocks",
    "dependence of Hyperbiology grounding on prior Hyperchemistry composition laws",
    "exact integer atom and charge neutrality in bounded reaction checks"
  ]
  excludes := [
    "equating finite two-bit quotient blocks with autonomous living organisms",
    "claiming a grounded hyperbiology layer prior to full hyperchemistry composition"
  ]
  obligations := [
    "Establish a grounded hyperchemistry composition law before attempting any biological closure."
  ]
}

-- L4DEL: title: Origination counterfactual grid and chronology frame
-- L4DEL: intuition: Connects pre-order comparison, reality classification, sempiternal structures, and combination spaces into Meta-Morphoscripted-Origination's bounded tiling witness and non-ranking chronology check.
/-- Open hyperedge grounding bounded counterfactual tiling and chronological window checks. -/
def originationCounterfactualFrameHyperedge : Hyperedge := {
  id := "origination-counterfactual-frame"
  sources := [
    {
      field := .hyperorder
      nodes := ["OrderVerdict", "Order", "compare"]
      role := "non-ranking partial precedence comparison"
      classification := .frame
    },
    {
      field := .hyperreality
      nodes := ["RealityKind", "controlledBefore", "RealityRegistry"]
      role := "reality layer and preality presentation framing"
      classification := .frame
    },
    {
      field := .hyperstructure
      nodes := ["SempiternalityView", "RecursiveStructure"]
      role := "sempiternal component and structure bounds"
      classification := .frame
    },
    {
      field := .metamathethicology
      nodes := ["MetaDomain", "OperationSpace", "closeSpace"]
      role := "combination-substrate separation from origination comparison"
      classification := .frame
    }
  ]
  targets := [{
    field := .metaMorphoscriptedOrigination
    nodes := ["ComponentKind", "Placement", "Connect", "OriginationStep", "TilingFrame", "OriginationState", "applyOriginationStep", "runOriginationPlan", "isTiled", "DeclarationWindow.valid"]
    role := "bounded habitat-device tiling witness and oldest-first non-ranking chronology check"
    classification := .openClass
  }]
  relation := .representation
  order := .directed
  status := .declaredOpen
  mappings := [{
    source := "partial order, preality channel separation, and bounded configuration checks"
    target := "replayable tiling construction and chronological declaration checks"
    meaning := "Captures finite grid placement, token budget accounting, history vs configuration separation, and non-ranking alphabetical tradition lists as an open worktree-backed frame."
  }]
  preserves := [
    "configuration commutation alongside distinct construction history retention",
    "non-ranking alphabetical tradition checks and oldest-first windows",
    "explicit boundary between worktree counterfactual toy and public memetic theory"
  ]
  excludes := [
    "claiming physical sempiternality realization or infinite-grid tiling",
    "inferring historical religious consensus from bounded schema checks"
  ]
  obligations := [
    "Publish and reconcile worktree origination tools with SCOPE.md and PLACEMENT.md before upgrading provenance."
  ]
}

-- L4DEL: title: The declared AST-selecting hyperedges
-- L4DEL: intuition: Collects all thirteen declared multi-field AST hyperedges linking all twenty-eight promoted code graphs without promoting any target to FORM.
/-- Every currently declared AST-selecting hyperedge. -/
def declaredHyperedges : List Hyperedge := [
  semanticRegisterHyperedge,
  emergentOrganizationHyperedge,
  realityProbabilityHyperedge,
  physicalDepthGroundingHyperedge,
  ordinalTierGroundingHyperedge,
  spatiotemporalPerspectiveHyperedge,
  ethicalElectrophysicsHyperedge,
  nonWellFoundedReflectionHyperedge,
  compositionalChemistryHyperedge,
  integrationGovernanceHyperedge,
  definitionalGrammarFoldsHyperedge,
  biologicalComprehensionStackHyperedge,
  originationCounterfactualFrameHyperedge
]

-- L4DEL: title: The declared Hyperfields code hypergraph
-- L4DEL: intuition: The owned AST fragments and the hyperedges that select them form one inspectable graph-level artifact.
/-- The current Hyperfields code-AST hypergraph. -/
def declaredHypergraph : Hypergraph := {
  graphs := declaredFieldAstGraphs
  hyperedges := declaredHyperedges
}

/-!
## The checks

These are the finite checks the Lean side makes. They are all `decide`
proofs over the three declared bridges and the 25-field AST hypergraph, so the
compiler is the witness.

The recursion depth is raised because the declarations carry prose strings and
25 field AST graphs, and `decide` unfolds list/string comparisons directly in
the kernel.
-/
set_option maxRecDepth 4096 in
section

/-- Every declared bridge clears the declaration contract. -/
-- L4DEL: title: Every bridge is well shaped
-- L4DEL: intuition: A bridge with an empty preserves list would look like a correspondence and carry none of the content that makes it one, so each is checked to have all three lists.
-- L4DEL: prereq: Hyperfields.Bridges.declaredBridges, Hyperfields.Bridges.Bridge.wellShaped
theorem declared_bridges_are_well_shaped :
    declaredBridges.filter (fun bridge => !bridge.wellShaped) = [] := by
  decide

end

-- L4DEL: title: No declared bridge targets a native closed account
-- L4DEL: intuition: A declaration has no standing to certify a `FORM` account, so none of the three may have one as a target.
/-- No declared bridge has a `FORM` target. -/
theorem no_declared_bridge_targets_form :
    declaredBridges.filter (fun bridge => bridge.targetClass == .form) = [] := by
  decide

-- L4DEL: title: No declared bridge is closed
-- L4DEL: intuition: A correspondence that has been proved needs an independent derivation, not a status change in a declaration.
/--
No declared bridge is a closed correspondence.

The `BridgeStatus` type has no closed member, and every declared bridge
carries the `OPEN` status, so this is a statement about the data and about
the vocabulary together.
-/
theorem no_declared_bridge_is_closed :
    declaredBridges.filter (fun bridge => !bridge.isOpen) = [] := by
  decide

-- L4DEL: title: There are three declared bridges
-- L4DEL: intuition: The list is explicit, so Lean can reduce its length exactly.
/-- The integration registry declares exactly three bridges. -/
theorem there_are_three_declared_bridges : declaredBridges.length = 3 := by
  decide

-- L4DEL: title: The declared bridges join distinct fields
-- L4DEL: intuition: A bridge needs two fields, so no declared bridge may begin and end at the same field.
/-- No declared bridge joins a field to itself. -/
theorem declared_bridges_join_distinct_fields :
    declaredBridges.filter (fun bridge => bridge.source == bridge.target) = [] := by
  decide

-- L4DEL: title: Every declared bridge names an open obligation
-- L4DEL: intuition: A bridge that owes nothing has not said what it is waiting for, so each one carries at least one outstanding obligation.
/-- Every declared bridge carries at least one outstanding obligation. -/
theorem every_bridge_carries_an_obligation :
    declaredBridges.all (fun bridge => !bridge.obligations.isEmpty) = true := by
  decide

set_option maxRecDepth 131072 in
section

-- L4DEL: title: Every declared field AST is locally sound
-- L4DEL: intuition: Every arc stays inside its field owner and every node identifier is unique, so selections have an unambiguous structural coordinate.
/-- Every declared field-owned AST graph clears its local integrity checks. -/
theorem declared_field_asts_are_well_shaped :
    declaredFieldAstGraphs.all FieldAstGraph.wellShaped = true := by
  decide

-- L4DEL: title: The declared code hypergraph is well shaped
-- L4DEL: intuition: Every endpoint of every hyperedge selects an existing node in exactly one owned field graph and retains explicit epistemic debt.
/-- The complete graph-and-hyperedge artifact clears its structural contract. -/
theorem declared_hypergraph_is_well_shaped :
    declaredHypergraph.wellShaped = true := by
  decide

end

-- L4DEL: title: Every field AST graph exposes substantive declarations and internal arcs
-- L4DEL: intuition: Verifies that zero participating hypergraph vertices remain entry-only portal stubs and every field contributes internal AST structure beyond module containment.
/-- No graph in `declaredFieldAstGraphs` contains an `.entry` node, and all carry internal arcs. -/
theorem no_hypergraph_vertex_is_entry_only :
    declaredFieldAstGraphs.all (fun graph =>
      !(graph.nodes.any (fun node => node.kind == .entry)) &&
      graph.arcs.length > graph.nodes.length - 1) = true := by
  decide

-- L4DEL: title: Every graph owner participates in at least one hyperedge
-- L4DEL: intuition: Guarantees that all twenty-eight field AST graphs actually participate as source or target vertices in `declaredHyperedges`.
/-- Every owned field AST graph participates in the declared hypergraph. -/
theorem every_owned_field_graph_participates :
    declaredFieldAstGraphs.all (fun graph =>
      declaredHypergraph.fieldParticipates graph.field) = true := by
  decide

-- L4DEL: title: All twenty-eight catalogued ecosystem fields participate substantively
-- L4DEL: intuition: Verifies that the complete catalogue of twenty-eight repositories and candidates is represented as substantive non-entry AST graphs in `declaredFieldAstGraphs`.
/-- All 28 catalogued fields are represented in `declaredFieldAstGraphs`. -/
theorem all_28_ecosystem_fields_have_substantive_ast_graphs :
    declaredFieldAstGraphs.length = 28 := by
  decide


-- L4DEL: title: Emergence and organization share one five-source hyperedge
-- L4DEL: intuition: The central bridge is genuinely many-to-many rather than a collection of pairwise edges.
/-- The co-emergent bridge has five source selections and two target selections. -/
theorem emergence_organization_is_many_to_many :
    emergentOrganizationHyperedge.sources.length = 5 ∧
    emergentOrganizationHyperedge.targets.length = 2 := by
  decide

-- L4DEL: title: Emergence and organization are co-emergent targets
-- L4DEL: intuition: Both fields occur on the target side of the same edge and its hyperorder explicitly refuses to put either one first.
/-- The central hyperedge targets both fields under the coemergent order. -/
theorem organization_comes_about_with_emergence :
    emergentOrganizationHyperedge.order = .coemergent ∧
    emergentOrganizationHyperedge.targets.any
      (fun endpoint => endpoint.field == .hyperemergence) = true ∧
    emergentOrganizationHyperedge.targets.any
      (fun endpoint => endpoint.field == .hyperorganization) = true := by
  decide

-- L4DEL: title: Hyperprobability follows Hyperreality
-- L4DEL: intuition: The source and target are exact and the hyperorder is directed, so the bridge records the user's ordering without a hidden reversal.
/-- The probability hyperedge is directed exactly from reality to probability. -/
theorem hyperprobability_is_after_hyperreality :
    realityProbabilityHyperedge.order = .directed ∧
    realityProbabilityHyperedge.sources.map (fun endpoint => endpoint.field) =
      [.hyperreality] ∧
    realityProbabilityHyperedge.targets.map (fun endpoint => endpoint.field) =
      [.hyperprobability] := by
  decide

-- L4DEL: title: The semantic register bridge has the exact three mappings
-- L4DEL: intuition: The bridge carries shape-to-substance, matter-to-syntax, and reading-to-semantics in the stated order, with no silent synonym substitution.
/-- The exact source and target register names are fixed by a decidable check. -/
theorem semantic_registers_are_exact :
    semanticRegisterHyperedge.mappings.map
      (fun mapping => (mapping.source, mapping.target)) =
      [("shape", "substance"), ("matter", "syntax"),
       ("reading", "semantics")] := by
  decide

-- L4DEL: title: All eight named structural hyperbridge fields participate
-- L4DEL: intuition: Mechanics, dynamics, structure, topology, organization, emergence, probability, and geometry each occur in at least one edge of the declared hypergraph rather than being present only as unused graph owners.
/-- Every field named for the structural hyperbridge has an incident hyperedge. -/
theorem all_eight_named_hyperbridge_fields_participate :
    declaredHypergraph.fieldParticipates .hypermechanics = true ∧
    declaredHypergraph.fieldParticipates .hyperdynamics = true ∧
    declaredHypergraph.fieldParticipates .hyperstructure = true ∧
    declaredHypergraph.fieldParticipates .hypertopology = true ∧
    declaredHypergraph.fieldParticipates .hyperorganization = true ∧
    declaredHypergraph.fieldParticipates .hyperemergence = true ∧
    declaredHypergraph.fieldParticipates .hyperprobability = true ∧
    declaredHypergraph.fieldParticipates .hypergeometry = true := by
  decide

-- L4DEL: title: Hyperphysics participates as a directed four-source target
-- L4DEL: intuition: Hyperphysics is wired into the code-AST hypergraph as an open frame target fed by geometry, mechanics, dynamics, and organization.
/-- Hyperphysics participates in the declared hypergraph via the directed `physical-depth-grounding` edge. -/
theorem hyperphysics_participates_in_hypergraph :
    declaredHypergraph.fieldParticipates .hyperphysics = true ∧
    physicalDepthGroundingHyperedge.order = .directed ∧
    physicalDepthGroundingHyperedge.sources.length = 4 ∧
    physicalDepthGroundingHyperedge.targets.map (fun endpoint => endpoint.field) =
      [.hyperphysics] := by
  decide

/-!
## Rendering

The Python side reads the bridges from this module rather than from a second
copy of hyperstratum's registry, so the Lean record and the Python record
cannot disagree about a status or a mapping.
-/

-- L4DEL: title: The published string of a bridge status
-- L4DEL: intuition: The published vocabulary is fixed, so each status renders to exactly one string.
/-- The published string of a bridge status. -/
def BridgeStatus.string : BridgeStatus → String
  | .declaredOpen => "OPEN"
  | .unknown => "UNKNOWN"

-- L4DEL: title: The published string of a bridge relation
-- L4DEL: intuition: The published vocabulary is fixed, so each relation renders to exactly one string.
/-- The published string of a bridge relation. -/
def BridgeRelation.string : BridgeRelation → String
  | .interpretation => "interpretation"
  | .transport => "transport"
  | .application => "application"
  | .representation => "representation"

-- L4DEL: title: The published string of a field classification
-- L4DEL: intuition: The published vocabulary is fixed, so each classification renders to exactly one string.
/-- The published string of a field classification. -/
def FieldClass.string : FieldClass → String
  | .form => "FORM"
  | .frame => "FRAME"
  | .openClass => "OPEN"
  | .hyper => "HYPER"

-- L4DEL: title: The published string of an AST node kind
-- L4DEL: intuition: Node kinds are serialized explicitly so consumers retain the field's internal code structure rather than receiving untyped names.
/-- The published string of a code-AST node kind. -/
def AstNodeKind.string : AstNodeKind → String
  | .module => "module"
  | .inductive => "inductive"
  | .structure => "structure"
  | .operation => "operation"
  | .relation => "relation"
  | .theorem => "theorem"
  | .entry => "entry"

-- L4DEL: title: The published string of a hyperorder
-- L4DEL: intuition: Serialization preserves whether an edge is ordinarily directed or has co-emergent targets.
/-- The published string of a hyperedge's ordering relation. -/
def Hyperorder.string : Hyperorder → String
  | .directed => "directed"
  | .coemergent => "coemergent"

-- L4DEL: title: Render one bridge as a JSON object
-- L4DEL: intuition: A consumer must be able to see the status, the content, and the obligations without reconstructing them.
/--
Render one bridge as a JSON object.

The status is published as data, never inferred. A consumer that reads this
file cannot mistake a declared bridge for a proved correspondence.
-/
def Bridge.render (bridge : Bridge) : String :=
  let quote (value : String) : String :=
    "\"" ++ value ++ "\""
  let quoteAll (values : List String) : String :=
    "[" ++ String.intercalate ", " (values.map quote) ++ "]"
  let renderMapping (mapping : Mapping) : String :=
    let mappingFields : List (String × String) := [
      ("source", quote mapping.source),
      ("target", quote mapping.target),
      ("meaning", quote mapping.meaning)
    ]
    "{" ++ String.intercalate ", "
      (mappingFields.map (fun (key, value) => quote key ++ ": " ++ value)) ++ "}"
  let fields : List (String × String) := [
    ("source", quote bridge.source),
    ("target", quote bridge.target),
    ("relation", quote bridge.relation.string),
    ("source_class", quote bridge.sourceClass.string),
    ("target_class", quote bridge.targetClass.string),
    ("status", quote bridge.status.string),
    ("mappings", "[" ++ String.intercalate ", "
      (bridge.mappings.map renderMapping) ++ "]"),
    ("preserves", quoteAll bridge.preserves),
    ("excludes", quoteAll bridge.excludes),
    ("obligations", quoteAll bridge.obligations)
  ]
  "{" ++ String.intercalate ", "
    (fields.map (fun (key, value) => quote key ++ ": " ++ value)) ++ "}"

-- L4DEL: title: Render one AST node as JSON
-- L4DEL: intuition: A serialized node keeps both its identifier and structural kind visible to downstream graph consumers.
/-- Render one field-owned code-AST node as a JSON object. -/
def AstNode.render (node : AstNode) : String :=
  "{\"id\": \"" ++ node.id ++ "\", \"kind\": \"" ++
    node.kind.string ++ "\"}"

-- L4DEL: title: Render one AST arc as JSON
-- L4DEL: intuition: A serialized arc retains its two owned endpoints and its internal relation label.
/-- Render one internal code-AST arc as a JSON object. -/
def AstArc.render (arc : AstArc) : String :=
  "{\"source\": \"" ++ arc.source ++ "\", \"target\": \"" ++
    arc.target ++ "\", \"relation\": \"" ++ arc.relation ++ "\"}"

-- L4DEL: title: Render one field-owned AST graph as JSON
-- L4DEL: intuition: The graph document keeps field ownership, module coordinate, typed nodes, and internal arcs together.
/-- Render one field-owned code-AST graph as a JSON object. -/
def FieldAstGraph.render (graph : FieldAstGraph) : String :=
  let nodes := "[" ++ String.intercalate ", " (graph.nodes.map AstNode.render) ++ "]"
  let arcs := "[" ++ String.intercalate ", " (graph.arcs.map AstArc.render) ++ "]"
  "{\"field\": \"" ++ graph.field.slug ++ "\", \"module\": \"" ++
    graph.moduleName ++ "\", \"nodes\": " ++ nodes ++ ", \"arcs\": " ++ arcs ++ "}"

-- L4DEL: title: Render one AST selection as JSON
-- L4DEL: intuition: A hyperedge endpoint publishes its field owner, exact selected nodes, role, and classification as one unit.
/-- Render one AST-selected hyperedge endpoint as a JSON object. -/
def AstSelection.render (selection : AstSelection) : String :=
  let nodes := "[" ++ String.intercalate ", "
    (selection.nodes.map fun node => "\"" ++ node ++ "\"") ++ "]"
  "{\"field\": \"" ++ selection.field.slug ++ "\", \"nodes\": " ++ nodes ++
    ", \"role\": \"" ++ selection.role ++ "\", \"classification\": \"" ++
    selection.classification.string ++ "\"}"

-- L4DEL: title: Render one AST-selecting hyperedge as JSON
-- L4DEL: intuition: The serialized hyperedge exposes every source and target selection together with its hyperorder, meaning, refusals, and obligations.
/-- Render one graph-level hyperedge as a JSON object. -/
def Hyperedge.render (edge : Hyperedge) : String :=
  let quote (value : String) : String := "\"" ++ value ++ "\""
  let quoteAll (values : List String) : String :=
    "[" ++ String.intercalate ", " (values.map quote) ++ "]"
  let renderMapping (mapping : Mapping) : String :=
    "{\"source\": " ++ quote mapping.source ++
      ", \"target\": " ++ quote mapping.target ++
      ", \"meaning\": " ++ quote mapping.meaning ++ "}"
  let fields : List (String × String) := [
    ("id", quote edge.id),
    ("sources", "[" ++ String.intercalate ", "
      (edge.sources.map AstSelection.render) ++ "]"),
    ("targets", "[" ++ String.intercalate ", "
      (edge.targets.map AstSelection.render) ++ "]"),
    ("relation", quote edge.relation.string),
    ("order", quote edge.order.string),
    ("status", quote edge.status.string),
    ("mappings", "[" ++ String.intercalate ", "
      (edge.mappings.map renderMapping) ++ "]"),
    ("preserves", quoteAll edge.preserves),
    ("excludes", quoteAll edge.excludes),
    ("obligations", quoteAll edge.obligations)
  ]
  "{" ++ String.intercalate ", "
    (fields.map fun (key, value) => quote key ++ ": " ++ value) ++ "}"

-- L4DEL: title: Render the whole bridge record
-- L4DEL: intuition: The bridge record is a single document, so a consumer reads it in one place rather than assembling it from parts.
/-- Render the whole bridge record. -/
def renderBridges : String :=
  "{\n  \"schema\": \"hyperfields-hypergraph-0.2\",\n  \"classification\": \"FRAME\",\n  \"bridges\": [\n"
  ++ String.intercalate ",\n" (declaredBridges.map (fun bridge => "    " ++ bridge.render))
  ++ "\n  ],\n  \"ast_graphs\": [\n"
  ++ String.intercalate ",\n"
    (declaredFieldAstGraphs.map fun graph => "    " ++ graph.render)
  ++ "\n  ],\n  \"hyperedges\": [\n"
  ++ String.intercalate ",\n"
    (declaredHyperedges.map fun edge => "    " ++ edge.render)
  ++ "\n  ]\n}"

end Hyperfields.Bridges
