import Hyperfields.Registry

/-!
# Hyperstratum

[FRAME] Finite integration contracts and acyclic execution ordering from
`TimeLordRaps/hyperstratum` (`integration.py` and `integration-registry.json`,
53 passing tests).

Preserves Hyperstratum's strict separation between execution order (which must
be a finite directed acyclic graph, checked by lexicographic Kahn topological
traversal `executionOrder?`) and ontology (which is allowed to be recursive).
Bridge declarations (`BridgeContract`) also fail closed unless distinct
declared endpoints stay non-`FORM` at target and non-`FORM`-certified at status.
-/

namespace Hyperfields.Fields.Hyperstratum

-- L4DEL: title: Hyperstratum explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperstratum on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperstratum
/-- The canonical Hyperstratum record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperstratum

-- L4DEL: title: Declared field identifiers governed by Hyperstratum integration
-- L4DEL: intuition: Fixes the exact closed list of fourteen field identifiers recognized by `integration.py`.
/-- The fourteen `FIELD_IDS` declared in `hyperstratum/integration.py`. -/
def declaredFieldIds : List String := [
  "hyperstratum",
  "hypergrammar",
  "hypermath",
  "hyperphysics",
  "hyperethics",
  "hyperlogic",
  "ordinatics",
  "metamathethicology",
  "meta-morphoscripted-origination",
  "hypergeometry",
  "hypertopology",
  "hyperstructure",
  "hyperdynamics",
  "hypermechanics"
]

-- L4DEL: title: Support tool identifiers governed by Hyperstratum integration
-- L4DEL: intuition: Fixes the auxiliary support layer identifiers kept separate from primary fields.
/-- The declared `SUPPORT_IDS` in `hyperstratum/integration.py`. -/
def supportIds : List String := ["verifier", "claim-garden"]

-- L4DEL: title: Epistemic classification tags used by Hyperstratum bridges
-- L4DEL: intuition: Keeps FORM, FRAME, OPEN, and HYPER separated so finite bridge checks refuse promoting targets to FORM.
/-- Epistemic classes for source and target endpoints of a Hyperstratum bridge. -/
inductive EpistemicClass where
  | form
  | frame
  | openClass
  | hyper
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Relation role of a Hyperstratum cross-field bridge
-- L4DEL: intuition: Restricts declared bridges to interpretation, transport, application, or representation.
/-- Explicit role carried by each Hyperstratum bridge contract. -/
inductive BridgeRelation where
  | interpretation
  | transport
  | application
  | representation
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Non-self-certifying status of a Hyperstratum bridge
-- L4DEL: intuition: Permits only OPEN or UNKNOWN on a finite bridge declaration so checklists cannot self-certify completion.
/-- Allowed declaration statuses in `hyperstratum/integration.py`. -/
inductive BridgeStatus where
  | openStatus
  | unknownStatus
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Explicit symbol correspondence row in a bridge contract
-- L4DEL: intuition: Requires named source and target symbols alongside their non-empty intended meaning.
/-- Single source-to-target symbol mapping in a Hyperstratum bridge. -/
structure BridgeMapping where
  source : String
  target : String
  meaning : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Finite Hyperstratum cross-field bridge declaration
-- L4DEL: intuition: Bundles endpoints, relation role, epistemic classes, mappings, invariants preserved, exclusions, and open obligations.
/-- Finite bridge declaration validated by `validate_bridge`. -/
structure BridgeContract where
  source : String
  target : String
  relation : BridgeRelation
  sourceClass : EpistemicClass
  targetClass : EpistemicClass
  status : BridgeStatus
  mappings : List BridgeMapping
  preserves : List String
  excludes : List String
  obligations : List String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Check whether a string has non-whitespace content
-- L4DEL: intuition: Replicates Python's `bool(s.strip())` predicate for bridge text validation.
/-- True iff `s` contains non-whitespace characters. -/
def nonBlank (s : String) : Bool :=
  s.toList.any (fun c => c != ' ' && c != '\t' && c != '\n' && c != '\r')

-- L4DEL: title: Validate a Hyperstratum bridge declaration
-- L4DEL: intuition: Enforces distinct declared endpoints, non-FORM target classification, non-empty mappings, and explicit obligation statements.
/-- Fail-closed validation matching `integration.py:validate_bridge`. -/
def BridgeContract.wellShaped (b : BridgeContract) : Bool :=
  declaredFieldIds.contains b.source &&
  declaredFieldIds.contains b.target &&
  b.source != b.target &&
  b.targetClass != .form &&
  !b.mappings.isEmpty &&
  b.mappings.all (fun m => nonBlank m.source && nonBlank m.target && nonBlank m.meaning) &&
  !b.preserves.isEmpty && b.preserves.all nonBlank &&
  !b.excludes.isEmpty && b.excludes.all nonBlank &&
  !b.obligations.isEmpty && b.obligations.all nonBlank

-- L4DEL: title: Directed dependency edge in an execution graph
-- L4DEL: intuition: Requires `source` to execute before `target` during deterministic replay.
/-- Execution ordering dependency `source → target`. -/
structure ExecutionEdge where
  source : String
  target : String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Check duplicate-free non-blank task list
-- L4DEL: intuition: Rejects empty or duplicate task names before running topological sorting.
/-- True iff every node in `nodes` is non-blank and all names are distinct. -/
def uniqueNodes (nodes : List String) : Bool :=
  let rec go (seen : List String) : List String → Bool
    | [] => true
    | n :: rest => nonBlank n && !(seen.contains n) && go (n :: seen) rest
  go [] nodes

-- L4DEL: title: Select the lexicographically smallest ready task
-- L4DEL: intuition: Matches Python's `heapq` tie-breaking in `execution_order` by picking the least zero-indegree task name.
/-- Pick the lexicographically smallest element of `xs`, if non-empty. -/
def minReady : List String → Option String
  | [] => none
  | x :: xs => some (xs.foldl (fun best cur => if cur < best then cur else best) x)

-- L4DEL: title: Compute indegree of a task from deduplicated edges
-- L4DEL: intuition: Counts distinct remaining predecessors pointing into `node` within `activeEdges`.
/-- Number of incoming active edges for `node`. -/
def indegreeOf (activeEdges : List ExecutionEdge) (node : String) : Nat :=
  (activeEdges.filter (fun e => e.target == node)).length

-- L4DEL: title: Deduplicate execution edges preserving unique source-target pairs
-- L4DEL: intuition: Matches Python's set-based `outgoing[source].add(target)` so repeated dependency edges do not double-count indegrees.
/-- Remove duplicate `(source, target)` edges while validating endpoint membership. -/
def dedupValidEdges (nodes : List String) (edges : List ExecutionEdge) :
    Option (List ExecutionEdge) :=
  let rec go (acc : List ExecutionEdge) : List ExecutionEdge → Option (List ExecutionEdge)
    | [] => some acc.reverse
    | e :: rest =>
      if nodes.contains e.source && nodes.contains e.target then
        if acc.contains e then go acc rest else go (e :: acc) rest
      else
        none
  go [] edges

-- L4DEL: title: Deterministic lexicographic Kahn topological sort
-- L4DEL: intuition: Repeatedly emits the lexicographically smallest task with zero remaining prerequisites, refusing execution cycles by returning none.
/-- Exact Kahn topological sort matching `hyperstratum/integration.py:execution_order`. -/
def executionOrder (nodes : List String) (edges : List ExecutionEdge) :
    Option (List String) :=
  if !uniqueNodes nodes then
    none
  else
    match dedupValidEdges nodes edges with
    | none => none
    | some uniqueEdges =>
      let rec loop (fuel : Nat) (remNodes : List String)
          (remEdges : List ExecutionEdge) (acc : List String) :
          Option (List String) :=
        match remNodes with
        | [] => some acc.reverse
        | _ =>
          match fuel with
          | 0 => none
          | k + 1 =>
            let ready := remNodes.filter (fun n => indegreeOf remEdges n == 0)
            match minReady ready with
            | none => none
            | some picked =>
              let nextNodes := remNodes.filter (fun n => n != picked)
              let nextEdges := remEdges.filter (fun e => e.source != picked)
              loop k nextNodes nextEdges (picked :: acc)
      loop nodes.length nodes uniqueEdges []

-- L4DEL: title: Valid sample Hyperstratum bridge from hyperphysics to hyperethics
-- L4DEL: intuition: Declares an unpromoted interpretation bridge kept OPEN so neither end claims automatic derivation.
/-- Representative non-`FORM` bridge declaration for kernel tests. -/
def sampleOpenBridge : BridgeContract := {
  source := "hyperphysics"
  target := "hyperethics"
  relation := .interpretation
  sourceClass := .frame
  targetClass := .openClass
  status := .openStatus
  mappings := [{ source := "charge", target := "constant-will", meaning := "analogy under named bridge only" }]
  preserves := ["sign-convention"]
  excludes := ["identity-of-domains"]
  obligations := ["supply independent ethical derivation"]
}

-- L4DEL: title: Invalid bridge claiming target FORM certification
-- L4DEL: intuition: Counterexample rejected by `BridgeContract.wellShaped` because declarations cannot certify a target field as FORM.
/-- Negative fixture attempting to certify target class as `.form`. -/
def invalidFormTargetBridge : BridgeContract := {
  sampleOpenBridge with
  targetClass := .form
}

-- L4DEL: title: Theorem verifying bridge gate and cyclic execution refusal
-- L4DEL: intuition: Proves that target FORM promotion fails closed, execution cycles yield none, and DAG execution emits deterministic lexicographic Kahn order.
/-- Core `hyperstratum` validation & Kahn order invariants checked by `decide`. -/
theorem hyperstratum_bridge_and_kahn_order_verified :
    sampleOpenBridge.wellShaped = true ∧
    invalidFormTargetBridge.wellShaped = false ∧
    executionOrder ["b", "a", "c"]
      [{ source := "c", target := "a" }, { source := "c", target := "b" }] =
      some ["c", "a", "b"] ∧
    executionOrder ["a", "b"]
      [{ source := "a", target := "b" }, { source := "b", target := "a" }] =
      none := by
  decide

end Hyperfields.Fields.Hyperstratum
