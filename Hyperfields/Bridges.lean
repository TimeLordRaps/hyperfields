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
  fieldAst .hyperlogic [
    ("entry", .entry)
  ],
  fieldAst .hypermath [
    ("entry", .entry)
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
  fieldAst .hyperemergence [
    ("entry", .entry)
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
  fieldAst .hyperreality [
    ("entry", .entry)
  ],
  fieldAst .hyperprobability [
    ("entry", .entry)
  ]
]

-- L4DEL: title: The semantic-register hyperedge from Hyperlogic to Hypermath
-- L4DEL: intuition: Shape, matter, and reading cross to substance, syntax, and semantics as three typed correspondences, not as identities between the two fields.
/-- The exact user-declared register bridge between Hyperlogic and Hypermath. -/
def semanticRegisterHyperedge : Hyperedge := {
  id := "semantic-registers"
  sources := [{
    field := .hyperlogic
    nodes := ["entry"]
    role := "source register: shape, matter, reading"
    classification := .frame
  }]
  targets := [{
    field := .hypermath
    nodes := ["entry"]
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
      nodes := ["entry"]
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
    "promoting a portal entry into an implementation that its field does not expose"
  ]
  obligations := [
    "Derive field-native maps from each selected source AST into both target accounts.",
    "Construct a substantive coupling in which topological continuity, structure component relations, mechanical rewrites, dynamical paths, and geometric transport commute under independently stated acceptance criteria.",
    "State and test the joint condition under which emergence and organization co-arise.",
    "Replace portal-only entry selections when Hyperemergence exposes deeper native declarations."
  ]
}

-- L4DEL: title: The directed Hyperreality to Hyperprobability hyperedge
-- L4DEL: intuition: Hyperprobability is placed after Hyperreality by an explicit directed edge, without treating probability as prior to or constitutive of reality.
/-- The open directed declaration that Hyperprobability follows Hyperreality. -/
def realityProbabilityHyperedge : Hyperedge := {
  id := "reality-probability"
  sources := [{
    field := .hyperreality
    nodes := ["entry"]
    role := "reality account"
    classification := .openClass
  }]
  targets := [{
    field := .hyperprobability
    nodes := ["entry"]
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

-- L4DEL: title: The declared AST-selecting hyperedges
-- L4DEL: intuition: The bridge layer has one explicit collection containing the register, co-emergent organization, and reality-to-probability relations.
/-- Every currently declared AST-selecting hyperedge. -/
def declaredHyperedges : List Hyperedge := [
  semanticRegisterHyperedge,
  emergentOrganizationHyperedge,
  realityProbabilityHyperedge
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
proofs over the three declared bridges, so the compiler is the witness.

The recursion depth is raised because the declarations carry long prose
strings, and `decide` unfolds the string comparisons one character at a
time.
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

set_option maxRecDepth 8192 in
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
