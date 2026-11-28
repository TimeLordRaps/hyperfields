import Hyperfields.Registry
import Hyperfields.Finite

/-!
# Hyperchemistry

[FRAME] Finite, static port-relation composition (`composePorts`,
`compatibleCount`, `SatStatus`); never a physical/chemical ground or VSTD `PASS`.

This module ports `TimeLordRaps/hyperchemistry` (`finite_composition.py`,
17 passing tests) into Lean 4 (`v4.35.0`). A finite `PortRelation` exposes named
ports over bounded discrete domains and distinct admissible rows; wiring
matching-domain endpoints equates their port values before counting compatible
full assignments and projecting the exposed boundary ports.

No time index, physical unit, causal direction, or Hyperphysics ground claim is
made here. Returning `SatStatus.sat` reports finite satisfiability only, never
scientific confirmation or Verifier Standard (`VSTD`) `PASS`.
-/

namespace Hyperfields.Fields.Hyperchemistry

open Hyperfields.Finite

-- L4DEL: title: Hyperchemistry explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hyperchemistry on its own stable explainer page.
-- L4DEL: see: Hyperfields.hyperchemistry
/-- The canonical Hyperchemistry record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hyperchemistry

/-!
## Port relations, wires, and static finite composition
-/

-- L4DEL: title: Finite satisfiability verdict distinct from VSTD PASS
-- L4DEL: intuition: Keeps combinatorial composition satisfiability strictly separate from scientific validity or Verifier PASS certificates.
/-- Finite satisfiability outcome of static port composition. -/
inductive SatStatus where
  | sat
  | unsat
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: A node port domain and identifier
-- L4DEL: intuition: Each port carries its name and explicit finite value domain so wires can refuse mismatched domain types.
/-- Named port and its nonempty domain of discrete value tokens. -/
structure PortSpec where
  name : String
  domain : List String
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Finite set of admissible assignments to named ports
-- L4DEL: intuition: Encodes a static finite relation as port declarations plus distinct admissible value rows.
/-- Finite port relation with `ports` columns and `rows` tuples. -/
structure PortRelation where
  ports : List PortSpec
  rows : List (List String)
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Well-shapedness check for a PortRelation
-- L4DEL: intuition: Requires distinct nonempty port names, distinct nonempty domains, distinct rows matching port width, and every row entry inside its column domain.
/-- Validate column distinctness, domain membership, and row uniqueness. -/
def PortRelation.wellShaped (rel : PortRelation) : Bool :=
  !rel.ports.isEmpty &&
  (rel.ports.map (·.name)).eraseDups.length == rel.ports.length &&
  rel.ports.all (fun p =>
    !p.name.isEmpty && !p.domain.isEmpty &&
    p.domain.all (fun v => !v.isEmpty) &&
    p.domain.eraseDups.length == p.domain.length) &&
  rel.rows.eraseDups.length == rel.rows.length &&
  rel.rows.all fun row =>
    row.length == rel.ports.length &&
    (List.zip row rel.ports).all (fun (v, p) => mem v p.domain)

-- L4DEL: title: A named endpoint identifying node index and port index
-- L4DEL: intuition: Binds a node inside a finite composition net to one specific port on that node's relation.
/-- Endpoint `(nodeIdx, portIdx)` addressing one port of node `nodeIdx`. -/
structure Endpoint (n : Nat) where
  node : Fin n
  port : Nat
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Wire equating two node port endpoints
-- L4DEL: intuition: Forces the left and right endpoints to take identical discrete values across compatible compositions.
/-- Undirected equality wire joining two port endpoints. -/
structure Wire (n : Nat) where
  left : Endpoint n
  right : Endpoint n
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Projected result of composing wired finite port relations
-- L4DEL: intuition: Returns the distinct projected boundary rows alongside the total count of full interior witness assignments before projection.
/-- Outcome of finite port composition (`visibleRows`, `compatibleAssignments`, `status`). -/
structure CompositionOutcome where
  visibleRows : List (List String)
  compatibleAssignments : Nat
  status : SatStatus
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Enumerate full Cartesian product rows across nodes
-- L4DEL: intuition: Generates every tuple picking one admissible row per node so finite wire compatibility and multiplicity counts stay exact.
/-- Cartesian product of per-node admissible row lists. -/
def rowProducts : List (List (List String)) → List (List (List String))
  | [] => [[]]
  | rows :: rest =>
      let tailProds := rowProducts rest
      rows.flatMap fun row => tailProds.map (row :: ·)

-- L4DEL: title: Read endpoint value from a full multi-node assignment
-- L4DEL: intuition: Looks up the string value assigned at `(node, port)` or `none` if out of bounds.
/-- Value assigned to `ep` in multi-node selection `chosen`, or `none`. -/
def lookupEndpoint? {n : Nat} (chosen : List (List String)) (ep : Endpoint n) : Option String :=
  match chosen[ep.node.val]? with
  | some row => row[ep.port]?
  | none => none

-- L4DEL: title: Check whether all wires have compatible port domains
-- L4DEL: intuition: Refuses wiring ports whose underlying discrete domains differ before composition runs.
/-- Verify every wire and exposed endpoint resolves with identical domains on wired pairs. -/
def wiresDomainCompatible {n : Nat} (nodes : List PortRelation)
    (wires : List (Wire n)) (exposed : List (Endpoint n)) : Bool :=
  let getPort : Endpoint n → Option PortSpec := fun ep =>
    match nodes[ep.node.val]? with
    | some rel => rel.ports[ep.port]?
    | none => none
  nodes.length == n &&
  !exposed.isEmpty &&
  exposed.eraseDups.length == exposed.length &&
  exposed.all (fun ep => (getPort ep).isSome) &&
  wires.all fun w =>
    match getPort w.left, getPort w.right with
    | some pl, some pr => pl.domain == pr.domain
    | _, _ => false

-- L4DEL: title: Conjoin node relations under wires and project exposed boundary ports
-- L4DEL: intuition: Preserves the count of full internal witness assignments even when two interior solutions collapse to the same projected boundary row.
/-- Static finite relation composition preserving full witness multiplicity. -/
def composePorts {n : Nat} (nodes : List PortRelation) (wires : List (Wire n))
    (exposed : List (Endpoint n)) : CompositionOutcome :=
  let allFull := rowProducts (nodes.map (·.rows))
  let compatible := allFull.filter fun chosen =>
    wires.all fun w =>
      match lookupEndpoint? chosen w.left, lookupEndpoint? chosen w.right with
      | some a, some b => a == b
      | _, _ => false
  let projected := (compatible.filterMap fun chosen =>
    let vals := exposed.filterMap (lookupEndpoint? chosen)
    if vals.length == exposed.length then some vals else none).eraseDups
  let count := compatible.length
  {
    visibleRows := projected
    compatibleAssignments := count
    status := if count == 0 then .unsat else .sat
  }

-- L4DEL: title: Kernel verification of hidden-branch multiplicity and UNSAT refusal
-- L4DEL: intuition: Checks directly that projecting an interior branch retains count 2 across 1 visible boundary row and that mismatched negation loops report unsat cleanly.
/-- Multiplicity-preserving SAT projection vs conflicting UNSAT composition. -/
theorem hyperchemistry_witness_multiplicity_and_unsat_verified :
    let bitDom : List String := ["0", "1"]
    let splitter : PortRelation := {
      ports := [{ name := "x", domain := bitDom }, { name := "branch", domain := bitDom }]
      rows := [["1", "0"], ["1", "1"]]
    }
    let joiner : PortRelation := {
      ports := [{ name := "branch", domain := bitDom }, { name := "y", domain := bitDom }]
      rows := [["0", "1"], ["1", "1"]]
    }
    let inverter : PortRelation := {
      ports := [{ name := "in", domain := bitDom }, { name := "out", domain := bitDom }]
      rows := [["0", "1"], ["1", "0"]]
    }
    let nodesSat : List PortRelation := [splitter, joiner]
    let wiresSat : List (Wire 2) := [{ left := ⟨0, 1⟩, right := ⟨1, 0⟩ }]
    let exposedSat : List (Endpoint 2) := [⟨0, 0⟩, ⟨1, 1⟩]
    let outSat := composePorts nodesSat wiresSat exposedSat
    let nodesUnsat : List PortRelation := [inverter, inverter]
    let wiresUnsat : List (Wire 2) := [
      { left := ⟨0, 1⟩, right := ⟨1, 0⟩ },
      { left := ⟨1, 1⟩, right := ⟨0, 0⟩ }
    ]
    let exposedUnsat : List (Endpoint 2) := [⟨0, 0⟩]
    -- Even-cycle self-negation with 2 inverters IS SAT (0->1->0), whereas 1-inverter loop is UNSAT:
    let selfLoop : List (Wire 1) := [{ left := ⟨0, 0⟩, right := ⟨0, 1⟩ }]
    let outUnsat := composePorts [inverter] selfLoop [⟨0, 0⟩]
    splitter.wellShaped &&
    joiner.wellShaped &&
    wiresDomainCompatible nodesSat wiresSat exposedSat &&
    outSat.status == .sat &&
    outSat.compatibleAssignments == 2 &&
    outSat.visibleRows == [["1", "1"]] &&
    wiresDomainCompatible [inverter] selfLoop [⟨0, 0⟩] &&
    wiresDomainCompatible nodesUnsat wiresUnsat exposedUnsat &&
    outUnsat.status == .unsat &&
    outUnsat.compatibleAssignments == 0 := by
  decide

end Hyperfields.Fields.Hyperchemistry
