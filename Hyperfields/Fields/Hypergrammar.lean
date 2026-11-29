import Hyperfields.Registry

/-!
# Hypergrammar

[FRAME] Definitional space of structural positions (`P1`), domain signatures
(`P2`), partial role folds (`P4`), orbit-period residues, associative warrant
combination, and universal-ground/substrate absence checks from
`TimeLordRaps/hypergrammar` (`src/hypergrammar/{space,family}.py`, 18 passing
tests).

Governing design invariant (`DEFINITIONAL_SPACE.md` §0): `hypergrammar`
holds **positions, never occupants**. It measures how sealed foundational
theories (`hypermath`, `hyperlogic`, `hyperethics`) align across seven shared
roles (`carrier`, `claim sort`, `constant`, `operation`, `relation 1..3`) and
where orbit periods diverge (`2` vs `3`), proving that along derived folds no
universal terminal ground or universal initial substrate exists across the
measured family.
-/

namespace Hyperfields.Fields.Hypergrammar

-- L4DEL: title: Hypergrammar explainer entry
-- L4DEL: intuition: This declaration exposes the checked ecosystem record for Hypergrammar on its own stable explainer page.
-- L4DEL: see: Hyperfields.hypergrammar
/-- The canonical Hypergrammar record used by the unified portal. -/
def entry : Hyperfields.Entry := Hyperfields.hypergrammar

-- L4DEL: title: Structural discipline yielded by a definitional position
-- L4DEL: intuition: Keeps carrier-valued positions, claim-valued relations, and sort positions apart so folds never blur syntax levels.
/-- What kind of entity fills a named hole in a foundation signature. -/
inductive Discipline where
  | carrier
  | claim
  | sort
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Correspondence warrant strength between signatures
-- L4DEL: intuition: Orders weak borrowed-form analogies below dimensional bridges and full derivations, so only derivations license theorem transport.
/-- Strength of a fold (`BORROWED_FORM < DIMENSIONAL < DERIVED`). -/
inductive Warrant where
  | borrowedForm
  | dimensional
  | derived
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Numeric strength rank of a warrant
-- L4DEL: intuition: Encodes the strict ordering `borrowedForm (1) < dimensional (2) < derived (3)` for monotone warrant comparison.
/-- Integer rank for `Warrant` (`1`, `2`, `3`). -/
def Warrant.rank : Warrant → Nat
  | .borrowedForm => 1
  | .dimensional => 2
  | .derived => 3

-- L4DEL: title: Compare two warrants numerically
-- L4DEL: intuition: Returns the weaker of two present warrants cleanly without mutating either endpoint.
/-- Minimum of two warrants under `Warrant.rank`. -/
def Warrant.minWarrant (a b : Warrant) : Warrant :=
  if a.rank <= b.rank then a else b

-- L4DEL: title: Unfilled structural position in the definitional space
-- L4DEL: intuition: Names a role (`carrier`, `operation`, etc.), its arity, and its discipline without binding any domain constant to fill it.
/-- P1: A named structural hole with declared arity and discipline. -/
structure Position where
  role : String
  arity : Nat
  discipline : Discipline
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Orbit constraint tying an operation period to a relation
-- L4DEL: intuition: Records how many applications of `operation` are required before `relation` closes back onto its argument.
/-- `relation(operation^period(x), x)` constraint declared inside a signature. -/
structure Orbit where
  operation : Position
  relation : Position
  period : Nat
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Domain signature mapping positions to domain terms
-- L4DEL: intuition: Bundles a foundation's local terminology for shared positions together with its own orbit-period constraints.
/-- P2: A domain's declared naming over positions and orbit constraints. -/
structure Signature where
  domain : String
  names : List (Position × String)
  constraints : List Orbit := []
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Extract unique declared positions of a signature
-- L4DEL: intuition: Lists the position keys bound by a domain signature for membership checking during fold validation.
/-- List of `Position`s named by `sig`. -/
def Signature.positions (sig : Signature) : List Position :=
  sig.names.map (·.1)

-- L4DEL: title: Validate signature distinctness and orbit constraint scope
-- L4DEL: intuition: Ensures no position is named twice and every orbit period constraint refers only to positions declared in that signature.
/-- Well-shapedness check matching `Signature.__post_init__`. -/
def Signature.wellShaped (sig : Signature) : Bool :=
  let held := sig.positions
  !sig.domain.isEmpty &&
  held.eraseDups.length == held.length &&
  sig.constraints.all fun orb =>
    held.contains orb.operation &&
    held.contains orb.relation &&
    orb.period >= 1

-- L4DEL: title: Look up the local domain identifier for a position
-- L4DEL: intuition: Returns the exact string a foundation assigns to a given structural role, or none if absent.
/-- Domain name attached to `pos` in `sig`, if any. -/
def Signature.nameOf? (sig : Signature) (pos : Position) : Option String :=
  match sig.names.find? (·.1 == pos) with
  | some (_, localName) => some localName
  | none => none

-- L4DEL: title: Orbit constraint lost across a signature fold
-- L4DEL: intuition: Pairs an orbit constraint from the source signature with the differing (or absent) orbit on the target signature.
/-- Record of an orbit period or image mismatch produced when computing fold residue. -/
structure Lost where
  sourceOrbit : Orbit
  targetOrbit : Option Orbit
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Full structural residue of a cross-domain fold
-- L4DEL: intuition: Captures unmapped source positions, unreached target positions, and lost orbit constraints rather than discarding incompatibilities.
/-- P4 residue documenting everything a fold does not carry cleanly. -/
structure Residue where
  unmapped : List Position
  unreached : List Position
  lost : List Lost
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Check whether a fold residue is completely empty
-- L4DEL: intuition: True only when all positions match surjectively and every orbit period survives intact.
/-- True iff no positions are unmapped/unreached and no orbit constraint is lost. -/
def Residue.isEmpty (r : Residue) : Bool :=
  r.unmapped.isEmpty && r.unreached.isEmpty && r.lost.isEmpty

-- L4DEL: title: Partial structural correspondence between two signatures
-- L4DEL: intuition: Associates compatible positions between source and target domains under an explicit correspondence warrant.
/-- P4: Partial map of positions from `source` to `target` carrying a `Warrant`. -/
structure Fold where
  source : Signature
  target : Signature
  pairs : List (Position × Position)
  warrant : Warrant
  deriving Repr, BEq, DecidableEq

-- L4DEL: title: Construct a fold aligning identical positions present in both signatures
-- L4DEL: intuition: Pairs each source position that also appears in the target signature with itself under the declared warrant.
/-- Canonical role-aligned fold matching `Fold.by_role`. -/
def Fold.byRole (src dst : Signature) (w : Warrant) : Fold :=
  let shared := src.positions.filter (fun p => dst.positions.contains p)
  { source := src, target := dst, pairs := shared.map (fun p => (p, p)), warrant := w }

-- L4DEL: title: Validate fold source uniqueness and signature boundaries
-- L4DEL: intuition: Rejects folds mapping any source position twice or pointing outside their declared domain signatures.
/-- Check injectivity of source keys and endpoint containment inside `source`/`target`. -/
def Fold.wellShaped (f : Fold) : Bool :=
  let srcs := f.pairs.map (·.1)
  f.source.wellShaped &&
  f.target.wellShaped &&
  srcs.eraseDups.length == srcs.length &&
  f.pairs.all fun (s, t) => f.source.positions.contains s && f.target.positions.contains t

-- L4DEL: title: Compute the structural residue left behind by a fold
-- L4DEL: intuition: Finds unmapped source roles, unreached target roles, and orbit constraints whose period fails to match on the mapped target positions.
/-- Compute exact `Residue` for `f` matching `Fold.residue` in Python. -/
def Fold.residue (f : Fold) : Residue :=
  let findImg : Position → Option Position := fun s =>
    match f.pairs.find? (·.1 == s) with
    | some (_, t) => some t
    | none => none
  let mappedSources := f.pairs.map (·.1)
  let reachedTargets := f.pairs.map (·.2)
  let unmapped := f.source.positions.filter (fun p => !mappedSources.contains p)
  let unreached := f.target.positions.filter (fun p => !reachedTargets.contains p)
  let lost := f.source.constraints.filterMap fun orb =>
    match findImg orb.operation, findImg orb.relation with
    | some opT, some relT =>
        let there := f.target.constraints.filter (fun o =>
          o.operation == opT && o.relation == relT)
        if there.any (fun o => o.period == orb.period) then
          none
        else
          some { sourceOrbit := orb, targetOrbit := there.head? }
    | _, _ => some { sourceOrbit := orb, targetOrbit := none }
  { unmapped := unmapped, unreached := unreached, lost := lost }

-- L4DEL: title: Combine two correspondence warrants sequentially
-- L4DEL: intuition: Takes the weaker warrant along a path and drops to none when composing two weak borrowed-form analogies, matching `space.combine`.
/-- Sequential associative warrant combinator matching `hypergrammar.space.combine`. -/
def combineWarrant (a b : Option Warrant) : Option Warrant :=
  match a, b with
  | none, _ => none
  | _, none => none
  | some .borrowedForm, some .borrowedForm => none
  | some wa, some wb => some (Warrant.minWarrant wa wb)

-- L4DEL: title: Compute warrant along a non-empty contiguous fold chain
-- L4DEL: intuition: Verifies consecutive folds share matching domain endpoints and combines their step warrants sequentially.
/-- Net `Warrant` of a contiguous non-empty sequence of `Fold`s, or `none`. -/
def pathWarrant? : List Fold → Option (Option Warrant)
  | [] => none
  | f :: rest =>
      let rec go (prev : Fold) (acc : Option Warrant) : List Fold → Option (Option Warrant)
        | [] => some acc
        | nxt :: rem =>
            if prev.target.domain == nxt.source.domain then
              go nxt (combineWarrant acc (some nxt.warrant)) rem
            else
              none
      go f (some f.warrant) rest

-- L4DEL: title: Search whether one domain reaches another at a minimum warrant
-- L4DEL: intuition: Walks simple acyclic fold paths up to `maxDepth` steps and checks whether the accumulated path warrant clears the required floor.
/-- Bounded acyclic path reachability matching `hypergrammar.space.reaches`. -/
def reachesWithDepth (maxDepth : Nat) (folds : List Fold)
    (source target : String) (minimum : Warrant) : Bool :=
  let rec walk (fuel : Nat) (here : String) (seen : List String)
      (acc : Option Warrant) : Bool :=
    match fuel with
    | 0 => false
    | k + 1 =>
        folds.any fun f =>
          if f.source.domain != here || seen.contains f.target.domain then
            false
          else
            let nextAcc := match acc with
              | none => some f.warrant
              | some _ => combineWarrant acc (some f.warrant)
            match nextAcc with
            | none => false
            | some w =>
                if w.rank < minimum.rank then false
                else if f.target.domain == target then true
                else walk k f.target.domain (f.target.domain :: seen) nextAcc
  walk maxDepth source [source] none

-- L4DEL: title: Find terminal domains reachable from every other domain
-- L4DEL: intuition: Identifies candidate universal grounds that every other signature folds into at the required warrant floor.
/-- Domains that every distinct domain reaches at `minimum` warrant. -/
def terminalDomains (signatures : List Signature) (folds : List Fold)
    (minimum : Warrant := .derived) : List String :=
  let domains := signatures.map (·.domain)
  let depth := domains.length + 1
  domains.filter fun d =>
    domains.all (fun other => other == d || reachesWithDepth depth folds other d minimum)

-- L4DEL: title: Find initial domains reaching every other domain
-- L4DEL: intuition: Identifies candidate universal substrates folding into all other signatures at the required warrant floor.
/-- Domains that reach every distinct domain at `minimum` warrant. -/
def initialDomains (signatures : List Signature) (folds : List Fold)
    (minimum : Warrant := .derived) : List String :=
  let domains := signatures.map (·.domain)
  let depth := domains.length + 1
  domains.filter fun d =>
    domains.all (fun other => other == d || reachesWithDepth depth folds d other minimum)

-- L4DEL: title: Verify absence of any universal terminal ground
-- L4DEL: intuition: Passes when no domain acts as a universal sink along qualifying folds (`no_terminal` test in §7).
/-- Section 7 test 1: true iff `terminalDomains` is empty. -/
def noTerminal (signatures : List Signature) (folds : List Fold)
    (minimum : Warrant := .derived) : Bool :=
  (terminalDomains signatures folds minimum).isEmpty

-- L4DEL: title: Verify absence of any universal initial substrate
-- L4DEL: intuition: Passes when no domain acts as a universal source along qualifying folds (`no_initial` test in §7).
/-- Section 7 test 2: true iff `initialDomains` is empty. -/
def noInitial (signatures : List Signature) (folds : List Fold)
    (minimum : Warrant := .derived) : Bool :=
  (initialDomains signatures folds minimum).isEmpty

-- L4DEL: title: Seven shared definitional positions measured across foundations
-- L4DEL: intuition: Canonical list `(carrier, claim sort, constant, operation, relation 1, relation 2, relation 3)` from `family.py`.
/-- Canonical carrier position (`P1`). -/
def posCarrier : Position := { role := "carrier", arity := 0, discipline := .carrier }

-- L4DEL: title: Shared claim-sort position
-- L4DEL: intuition: Names the object-language claim sort (`Prop`, `Claim`, `Norm`) reified across sealed foundations.
/-- Canonical claim-sort position. -/
def posClaimSort : Position := { role := "claim sort", arity := 0, discipline := .sort }

-- L4DEL: title: Shared distinguished constant position
-- L4DEL: intuition: Names the irreducible base sign (`ground`, `closure`, `archetype`) of each L0 foundation.
/-- Canonical constant position. -/
def posConstant : Position := { role := "constant", arity := 0, discipline := .carrier }

-- L4DEL: title: Shared primitive unary operation position
-- L4DEL: intuition: Names the single-step generative action (`apply`, `turn`, `create`) advancing elements within a foundation.
/-- Canonical operation position. -/
def posOperation : Position := { role := "operation", arity := 1, discipline := .carrier }

-- L4DEL: title: First binary relation position across L0 foundations
-- L4DEL: intuition: Corresponds to distinction/advancement (`struct-distinct`, `log-advances`, `norm-other`).
/-- Canonical first binary relation position. -/
def posRelation1 : Position := { role := "relation 1", arity := 2, discipline := .claim }

-- L4DEL: title: Second binary relation position across L0 foundations
-- L4DEL: intuition: Corresponds to continuation/derivation/inhabitation (`struct-continues`, `log-derives`, `norm-inhabits`).
/-- Canonical second binary relation position. -/
def posRelation2 : Position := { role := "relation 2", arity := 2, discipline := .claim }

-- L4DEL: title: Third binary relation position across L0 foundations
-- L4DEL: intuition: Corresponds to periodic orbit/return closure (`struct-orbits`, `log-returns`, `norm-returns`).
/-- Canonical third binary relation position. -/
def posRelation3 : Position := { role := "relation 3", arity := 2, discipline := .claim }

-- L4DEL: title: Measured Hypermath signature in family.py
-- L4DEL: intuition: Maps the seven positions to Hypermath's L0 terms with orbit return period 2 (`ax-box`).
/-- Measured `HYPERMATH` signature with orbit period `2`. -/
def hypermathSig : Signature := {
  domain := "hypermath"
  names := [
    (posCarrier, "Form"), (posClaimSort, "Prop"), (posConstant, "ground"),
    (posOperation, "apply"), (posRelation1, "struct-distinct"),
    (posRelation2, "struct-continues"), (posRelation3, "struct-orbits")
  ]
  constraints := [{ operation := posOperation, relation := posRelation3, period := 2 }]
}

-- L4DEL: title: Measured Hyperlogic signature in family.py
-- L4DEL: intuition: Maps the seven positions to Hyperlogic's L0 terms with orbit return period 3 (`ax-triangle`).
/-- Measured `HYPERLOGIC` signature with orbit period `3`. -/
def hyperlogicSig : Signature := {
  domain := "hyperlogic"
  names := [
    (posCarrier, "Sign"), (posClaimSort, "Claim"), (posConstant, "closure"),
    (posOperation, "turn"), (posRelation1, "log-advances"),
    (posRelation2, "log-derives"), (posRelation3, "log-returns")
  ]
  constraints := [{ operation := posOperation, relation := posRelation3, period := 3 }]
}

-- L4DEL: title: Measured Hyperethics signature in family.py
-- L4DEL: intuition: Maps the seven positions to Hyperethics's L0 creation terms with orbit return period 2 (`ax-return`).
/-- Measured `HYPERETHICS` signature with orbit period `2`. -/
def hyperethicsSig : Signature := {
  domain := "hyperethics"
  names := [
    (posCarrier, "Realm"), (posClaimSort, "Norm"), (posConstant, "archetype"),
    (posOperation, "create"), (posRelation1, "norm-other"),
    (posRelation2, "norm-inhabits"), (posRelation3, "norm-returns")
  ]
  constraints := [{ operation := posOperation, relation := posRelation3, period := 2 }]
}

-- L4DEL: title: Measured signatures across the three foundational .hm domains
-- L4DEL: intuition: Bundles Hypermath, Hyperlogic, and Hyperethics signatures for terminal/initial ground checks.
/-- Canonical `SIGNATURES` triple from `hypergrammar/family.py`. -/
def familySignatures : List Signature := [hypermathSig, hyperlogicSig, hyperethicsSig]

-- L4DEL: title: Stated BORROWED_FORM folds between Hypermath and Hyperlogic
-- L4DEL: intuition: Records the sole measured correspondences without inventing an unmeasured fold into Hyperethics.
/-- Canonical `FOLDS` pair `(hypermath ↔ hyperlogic)` at `.borrowedForm`. -/
def familyFolds : List Fold := [
  Fold.byRole hypermathSig hyperlogicSig .borrowedForm,
  Fold.byRole hyperlogicSig hypermathSig .borrowedForm
]

-- L4DEL: title: Theorem confirming associative warrant composition and missing universal ground
-- L4DEL: intuition: Proves by kernel computation that folding Hypermath to Hyperlogic loses only the 2-vs-3 orbit period, warrant composition is associative over all 64 triples, and no terminal or initial universal domain exists.
/-- Core `hypergrammar.space` & `family` invariants checked by `decide`. -/
theorem definitional_space_folds_and_no_ground_verified :
    (Fold.byRole hypermathSig hyperlogicSig .borrowedForm).residue = {
      unmapped := []
      unreached := []
      lost := [{
        sourceOrbit := { operation := posOperation, relation := posRelation3, period := 2 }
        targetOrbit := some { operation := posOperation, relation := posRelation3, period := 3 }
      }]
    } ∧
    (Fold.byRole hypermathSig hyperethicsSig .borrowedForm).residue.isEmpty = true ∧
    (let ws : List (Option Warrant) := [none, some .borrowedForm, some .dimensional, some .derived]
     ws.all fun a => ws.all fun b => ws.all fun c =>
       combineWarrant (combineWarrant a b) c == combineWarrant a (combineWarrant b c)) ∧
    noTerminal familySignatures familyFolds .derived = true ∧
    noInitial familySignatures familyFolds .derived = true ∧
    noTerminal familySignatures familyFolds .borrowedForm = true ∧
    noInitial familySignatures familyFolds .borrowedForm = true := by
  decide

end Hyperfields.Fields.Hypergrammar
