"""Cross-field bridges and code-AST hypergraphs, as typed records.

Hyperstratum's ``integration-registry.json`` declares three bridges between
fields. Each one is a *declaration of intent*, not a proven correspondence,
and each carries an explicit ``OPEN`` status.

This module reads those declarations from ``bridges.json``, which the Lean
``Hyperfields.Bridges`` module emits. Besides the three legacy pairwise
bridges, that document carries field-owned code-AST graphs and genuine
multi-source/multi-target hyperedges. The Lean record is the source of truth,
and the Python record reads it rather than restating it.

The refusal semantics that ``hyperstratum.integration`` enforces are
preserved here too:

* A bridge whose target is classified ``FORM`` cannot be certified by a
  declaration checker. Attaching it requires independent derivation
  elsewhere.
* A bridge cannot self-certify. Its status is ``OPEN`` or ``UNKNOWN`` and
  nothing here promotes it.

The point of encoding this is that a bridge which silently became ``FORM``
would be a false claim about a correspondence between two fields. A bridge
that quietly became closed would be a false claim of proof. Both are worse
than a bridge that stays open, so the type keeps them apart and the loader
refuses to invent either.
"""

from __future__ import annotations

import enum
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Final

#: The Lean-rendered bridge record, relative to the package directory.
BRIDGES_RELPATH: Final[str] = "bridges.json"

#: The repository root when the package is used from a source checkout.
_REPO_ROOT: Final[Path] = Path(__file__).resolve().parent.parent.parent

#: The schema this module understands.
SCHEMA: Final[str] = "hyperfields-hypergraph-0.2"


class BridgeStatus(str, enum.Enum):
    """The declared status of a bridge.

    ``OPEN`` means the correspondence is declared but not established.
    ``UNKNOWN`` means the declaration itself is not yet settled. There is no
    member for a closed or certified bridge, because a declaration checker
    cannot certify one: a correspondence that has been proved needs an
    independent derivation, not a status flip.
    """

    OPEN = "OPEN"
    UNKNOWN = "UNKNOWN"


class BridgeRelation(str, enum.Enum):
    """The role a bridge claims to play."""

    INTERPRETATION = "interpretation"
    TRANSPORT = "transport"
    APPLICATION = "application"
    REPRESENTATION = "representation"


class FieldClass(str, enum.Enum):
    """The classification of a bridge endpoint.

    ``FORM`` is a native, closed account. ``FRAME`` is a declared but
    incomplete account. ``OPEN`` is a declared account whose own status is
    unsettled. ``HYPER`` is a candidate that may be embedded at several
    levels.
    """

    FORM = "FORM"
    FRAME = "FRAME"
    OPEN = "OPEN"
    HYPER = "HYPER"


class AstNodeKind(str, enum.Enum):
    """The structural role of a selectable node in a field-owned code AST."""

    MODULE = "module"
    INDUCTIVE = "inductive"
    STRUCTURE = "structure"
    OPERATION = "operation"
    RELATION = "relation"
    THEOREM = "theorem"
    ENTRY = "entry"


class Hyperorder(str, enum.Enum):
    """How a hyperedge orders its source and target selections."""

    DIRECTED = "directed"
    COEMERGENT = "coemergent"


class BridgeError(RuntimeError):
    """Raised when a bridge declaration is missing, unreadable, or invalid."""


@dataclass(frozen=True, slots=True)
class Mapping:
    """One named correspondence between a source and a target concept."""

    source: str
    target: str
    meaning: str

    def __post_init__(self) -> None:
        for label, value in (
            ("source", self.source),
            ("target", self.target),
            ("meaning", self.meaning),
        ):
            if not isinstance(value, str) or not value.strip():
                raise BridgeError(f"a mapping needs a nonempty {label}")


@dataclass(frozen=True, slots=True)
class Bridge:
    """One declared cross-field correspondence.

    Every bridge in the current registry is ``OPEN``. The status is part of
    the record rather than an inference, so a reader can see at a glance that
    no correspondence has been established.
    """

    source: str
    target: str
    relation: BridgeRelation
    source_class: FieldClass
    target_class: FieldClass
    status: BridgeStatus
    mappings: tuple[Mapping, ...]
    preserves: tuple[str, ...]
    excludes: tuple[str, ...]
    obligations: tuple[str, ...]

    def __post_init__(self) -> None:
        if not self.source or not self.target:
            raise BridgeError("a bridge needs two endpoints")
        if self.source == self.target:
            raise BridgeError("a cross-field bridge needs two fields")
        if self.target_class is FieldClass.FORM:
            raise BridgeError(
                "this declaration checker cannot certify target FORM; "
                "attach independent derivation elsewhere"
            )
        if not self.mappings:
            raise BridgeError("a bridge needs at least one mapping")
        for label, statements in (
            ("preserves", self.preserves),
            ("excludes", self.excludes),
            ("obligations", self.obligations),
        ):
            if not statements:
                raise BridgeError(f"a bridge needs explicit nonempty {label}")
            for statement in statements:
                if not isinstance(statement, str) or not statement.strip():
                    raise BridgeError(f"a bridge's {label} must be nonempty statements")

    @property
    def is_open(self) -> bool:
        """Whether this bridge is still an open declaration."""
        return self.status is BridgeStatus.OPEN


@dataclass(frozen=True, slots=True)
class AstNode:
    """One typed declaration node in a field-owned code AST."""

    id: str
    kind: AstNodeKind

    def __post_init__(self) -> None:
        if not isinstance(self.id, str) or not self.id.strip():
            raise BridgeError("an AST node needs a nonempty id")


@dataclass(frozen=True, slots=True)
class AstArc:
    """One labelled internal arc in a field-owned code AST."""

    source: str
    target: str
    relation: str

    def __post_init__(self) -> None:
        for label, value in (
            ("source", self.source),
            ("target", self.target),
            ("relation", self.relation),
        ):
            if not isinstance(value, str) or not value.strip():
                raise BridgeError(f"an AST arc needs a nonempty {label}")


@dataclass(frozen=True, slots=True)
class FieldAstGraph:
    """The selectable code-AST fragment owned by one hyperfield."""

    field: str
    module: str
    nodes: tuple[AstNode, ...]
    arcs: tuple[AstArc, ...]

    def __post_init__(self) -> None:
        if not isinstance(self.field, str) or not self.field.strip():
            raise BridgeError("a field AST needs a nonempty owner")
        if not isinstance(self.module, str) or not self.module.strip():
            raise BridgeError(f"field AST {self.field!r} needs a module coordinate")
        if not self.nodes:
            raise BridgeError(f"field AST {self.field!r} needs at least one node")
        node_ids = tuple(node.id for node in self.nodes)
        if len(node_ids) != len(set(node_ids)):
            raise BridgeError(f"field AST {self.field!r} has duplicate node ids")
        owned = set(node_ids)
        for arc in self.arcs:
            if arc.source not in owned or arc.target not in owned:
                raise BridgeError(
                    f"field AST {self.field!r} has an arc outside its owned nodes"
                )

    def has_node(self, node_id: str) -> bool:
        """Whether this graph owns ``node_id``."""
        return any(node.id == node_id for node in self.nodes)


@dataclass(frozen=True, slots=True)
class AstSelection:
    """An exact node selection from one field-owned AST graph."""

    field: str
    nodes: tuple[str, ...]
    role: str
    classification: FieldClass

    def __post_init__(self) -> None:
        if not isinstance(self.field, str) or not self.field.strip():
            raise BridgeError("an AST selection needs a field owner")
        if not self.nodes:
            raise BridgeError(f"AST selection {self.field!r} needs at least one node")
        if any(not isinstance(node, str) or not node.strip() for node in self.nodes):
            raise BridgeError(f"AST selection {self.field!r} has an empty node id")
        if len(self.nodes) != len(set(self.nodes)):
            raise BridgeError(f"AST selection {self.field!r} repeats a node id")
        if not isinstance(self.role, str) or not self.role.strip():
            raise BridgeError(f"AST selection {self.field!r} needs a role")


@dataclass(frozen=True, slots=True)
class Hyperedge:
    """A multi-source/multi-target relation over owned AST selections."""

    id: str
    sources: tuple[AstSelection, ...]
    targets: tuple[AstSelection, ...]
    relation: BridgeRelation
    order: Hyperorder
    status: BridgeStatus
    mappings: tuple[Mapping, ...]
    preserves: tuple[str, ...]
    excludes: tuple[str, ...]
    obligations: tuple[str, ...]

    def __post_init__(self) -> None:
        if not isinstance(self.id, str) or not self.id.strip():
            raise BridgeError("a hyperedge needs a nonempty id")
        if not self.sources or not self.targets:
            raise BridgeError(f"hyperedge {self.id!r} needs sources and targets")
        if any(target.classification is FieldClass.FORM for target in self.targets):
            raise BridgeError(
                f"hyperedge {self.id!r} cannot certify a target classified FORM"
            )
        if not self.mappings:
            raise BridgeError(f"hyperedge {self.id!r} needs at least one mapping")
        for label, statements in (
            ("preserves", self.preserves),
            ("excludes", self.excludes),
            ("obligations", self.obligations),
        ):
            if not statements:
                raise BridgeError(f"hyperedge {self.id!r} needs nonempty {label}")
            if any(
                not isinstance(statement, str) or not statement.strip()
                for statement in statements
            ):
                raise BridgeError(f"hyperedge {self.id!r} has an empty {label} entry")

    @property
    def is_open(self) -> bool:
        """Whether this hyperedge remains an open declaration."""
        return self.status is BridgeStatus.OPEN


@dataclass(frozen=True, slots=True)
class Hypergraph:
    """Field-owned code ASTs together with the hyperedges selecting them."""

    graphs: tuple[FieldAstGraph, ...]
    hyperedges: tuple[Hyperedge, ...]

    def __post_init__(self) -> None:
        if not self.graphs:
            raise BridgeError("a code hypergraph needs at least one field AST")
        by_field = {graph.field: graph for graph in self.graphs}
        if len(by_field) != len(self.graphs):
            raise BridgeError("a code hypergraph may have only one AST graph per field")
        edge_ids = tuple(edge.id for edge in self.hyperedges)
        if len(edge_ids) != len(set(edge_ids)):
            raise BridgeError("a code hypergraph has duplicate hyperedge ids")
        for edge in self.hyperedges:
            for selection in (*edge.sources, *edge.targets):
                graph = by_field.get(selection.field)
                if graph is None:
                    raise BridgeError(
                        f"hyperedge {edge.id!r} selects unknown field {selection.field!r}"
                    )
                missing = [node for node in selection.nodes if not graph.has_node(node)]
                if missing:
                    raise BridgeError(
                        f"hyperedge {edge.id!r} selects nodes not owned by "
                        f"{selection.field!r}: {missing}"
                    )

    def graph_for(self, field: str) -> FieldAstGraph:
        """Return the field-owned AST graph for ``field``."""
        for graph in self.graphs:
            if graph.field == field:
                return graph
        raise KeyError(f"no code AST graph is declared for {field!r}")


def _texts(value: Any, label: str, slug: str) -> tuple[str, ...]:
    """Return a nonempty list of statements, or raise."""
    if not isinstance(value, list) or not value:
        raise BridgeError(f"bridge {slug!r} needs explicit nonempty {label}")
    for statement in value:
        if not isinstance(statement, str) or not statement.strip():
            raise BridgeError(f"bridge {slug!r} has an empty statement in {label}")
    return tuple(value)


def _parse_bridge(raw: dict[str, Any]) -> Bridge:
    """Turn one registry record into a :class:`Bridge`."""
    source = str(raw.get("source", ""))
    target = str(raw.get("target", ""))
    slug = f"{source}->{target}"
    try:
        relation = BridgeRelation(raw["relation"])
        source_class = FieldClass(raw["source_class"])
        target_class = FieldClass(raw["target_class"])
        status = BridgeStatus(raw["status"])
    except KeyError as exc:
        raise BridgeError(f"bridge {slug!r} lacks the field {exc.args[0]!r}") from exc
    except ValueError as exc:
        raise BridgeError(f"bridge {slug!r} has an unknown value: {exc}") from exc

    raw_mappings = raw.get("mappings")
    if not isinstance(raw_mappings, list) or not raw_mappings:
        raise BridgeError(f"bridge {slug!r} needs at least one mapping")
    mappings = tuple(
        Mapping(
            source=str(item["source"]),
            target=str(item["target"]),
            meaning=str(item["meaning"]),
        )
        for item in raw_mappings
    )

    return Bridge(
        source=source,
        target=target,
        relation=relation,
        source_class=source_class,
        target_class=target_class,
        status=status,
        mappings=mappings,
        preserves=_texts(raw.get("preserves"), "preserves", slug),
        excludes=_texts(raw.get("excludes"), "excludes", slug),
        obligations=_texts(raw.get("obligations"), "obligations", slug),
    )


def _parse_ast_node(raw: dict[str, Any], field: str) -> AstNode:
    """Parse one typed AST node."""
    try:
        return AstNode(id=str(raw["id"]), kind=AstNodeKind(raw["kind"]))
    except KeyError as exc:
        raise BridgeError(
            f"field AST {field!r} has a node without {exc.args[0]!r}"
        ) from exc
    except ValueError as exc:
        raise BridgeError(f"field AST {field!r} has an unknown node kind: {exc}") from exc


def _parse_ast_arc(raw: dict[str, Any], field: str) -> AstArc:
    """Parse one internal AST arc."""
    try:
        return AstArc(
            source=str(raw["source"]),
            target=str(raw["target"]),
            relation=str(raw["relation"]),
        )
    except KeyError as exc:
        raise BridgeError(
            f"field AST {field!r} has an arc without {exc.args[0]!r}"
        ) from exc


def _parse_ast_graph(raw: dict[str, Any]) -> FieldAstGraph:
    """Parse one field-owned code-AST graph."""
    field = str(raw.get("field", ""))
    raw_nodes = raw.get("nodes")
    raw_arcs = raw.get("arcs")
    if not isinstance(raw_nodes, list):
        raise BridgeError(f"field AST {field!r} needs a 'nodes' list")
    if not isinstance(raw_arcs, list):
        raise BridgeError(f"field AST {field!r} needs an 'arcs' list")
    if any(not isinstance(node, dict) for node in raw_nodes):
        raise BridgeError(f"field AST {field!r} has a non-object node")
    if any(not isinstance(arc, dict) for arc in raw_arcs):
        raise BridgeError(f"field AST {field!r} has a non-object arc")
    return FieldAstGraph(
        field=field,
        module=str(raw.get("module", "")),
        nodes=tuple(_parse_ast_node(node, field) for node in raw_nodes),
        arcs=tuple(_parse_ast_arc(arc, field) for arc in raw_arcs),
    )


def _parse_selection(raw: dict[str, Any], edge_id: str) -> AstSelection:
    """Parse one exact AST selection."""
    field = str(raw.get("field", ""))
    raw_nodes = raw.get("nodes")
    if not isinstance(raw_nodes, list):
        raise BridgeError(
            f"hyperedge {edge_id!r} selection {field!r} needs a 'nodes' list"
        )
    try:
        classification = FieldClass(raw["classification"])
    except KeyError as exc:
        raise BridgeError(
            f"hyperedge {edge_id!r} selection lacks {exc.args[0]!r}"
        ) from exc
    except ValueError as exc:
        raise BridgeError(
            f"hyperedge {edge_id!r} selection has an unknown classification: {exc}"
        ) from exc
    return AstSelection(
        field=field,
        nodes=tuple(str(node) for node in raw_nodes),
        role=str(raw.get("role", "")),
        classification=classification,
    )


def _parse_hyperedge(raw: dict[str, Any]) -> Hyperedge:
    """Parse one multi-source/multi-target hyperedge."""
    edge_id = str(raw.get("id", ""))
    raw_sources = raw.get("sources")
    raw_targets = raw.get("targets")
    raw_mappings = raw.get("mappings")
    if not isinstance(raw_sources, list) or not raw_sources:
        raise BridgeError(f"hyperedge {edge_id!r} needs a nonempty 'sources' list")
    if not isinstance(raw_targets, list) or not raw_targets:
        raise BridgeError(f"hyperedge {edge_id!r} needs a nonempty 'targets' list")
    if not isinstance(raw_mappings, list) or not raw_mappings:
        raise BridgeError(f"hyperedge {edge_id!r} needs a nonempty 'mappings' list")
    if any(not isinstance(item, dict) for item in (*raw_sources, *raw_targets)):
        raise BridgeError(f"hyperedge {edge_id!r} has a non-object selection")
    if any(not isinstance(item, dict) for item in raw_mappings):
        raise BridgeError(f"hyperedge {edge_id!r} has a non-object mapping")
    try:
        relation = BridgeRelation(raw["relation"])
        order = Hyperorder(raw["order"])
        status = BridgeStatus(raw["status"])
        mappings = tuple(
            Mapping(
                source=str(item["source"]),
                target=str(item["target"]),
                meaning=str(item["meaning"]),
            )
            for item in raw_mappings
        )
    except KeyError as exc:
        raise BridgeError(
            f"hyperedge {edge_id!r} lacks the field {exc.args[0]!r}"
        ) from exc
    except ValueError as exc:
        raise BridgeError(f"hyperedge {edge_id!r} has an unknown value: {exc}") from exc
    return Hyperedge(
        id=edge_id,
        sources=tuple(_parse_selection(item, edge_id) for item in raw_sources),
        targets=tuple(_parse_selection(item, edge_id) for item in raw_targets),
        relation=relation,
        order=order,
        status=status,
        mappings=mappings,
        preserves=_texts(raw.get("preserves"), "preserves", edge_id),
        excludes=_texts(raw.get("excludes"), "excludes", edge_id),
        obligations=_texts(raw.get("obligations"), "obligations", edge_id),
    )


def _load_document(path: Path | None = None) -> dict[str, Any]:
    """Load and validate the common Lean-rendered bridge document envelope."""
    registry_path = default_bridges_path() if path is None else Path(path)
    try:
        raw_text = registry_path.read_text(encoding="utf-8")
    except OSError as exc:
        raise BridgeError(
            f"the integration registry at {registry_path} is unreadable: {exc}"
        ) from exc
    try:
        document = json.loads(raw_text)
    except json.JSONDecodeError as exc:
        raise BridgeError(
            f"the integration registry at {registry_path} is not valid JSON: {exc}"
        ) from exc
    if not isinstance(document, dict):
        raise BridgeError("the integration registry must be a JSON object")
    schema = document.get("schema")
    if schema != SCHEMA:
        raise BridgeError(
            f"the integration registry has schema {schema!r}, expected {SCHEMA!r}"
        )
    if document.get("classification") != "FRAME":
        raise BridgeError("the integration registry is infrastructure, not native FORM")
    return document


def default_bridges_path() -> Path:
    """Return the path of the Lean-rendered bridge record."""
    return Path(__file__).resolve().parent / BRIDGES_RELPATH


def load_bridges(path: Path | None = None) -> tuple[Bridge, ...]:
    """Load the declared bridges from the Lean-rendered bridge record.

    Parameters
    ----------
    path
        The record to read. Defaults to the packaged ``bridges.json``.

    Returns
    -------
    tuple[Bridge, ...]
        Every declared bridge, in the order the record lists them.

    Raises
    ------
    BridgeError
        If the record is missing, unreadable, of an unknown schema, or
        carries a bridge that violates the declaration contract.
    """
    document = _load_document(path)
    raw_bridges = document.get("bridges")
    if not isinstance(raw_bridges, list):
        raise BridgeError("the integration registry must carry a 'bridges' list")
    if any(not isinstance(raw, dict) for raw in raw_bridges):
        raise BridgeError("the integration registry has a non-object bridge")
    return tuple(_parse_bridge(raw) for raw in raw_bridges)


def load_hypergraph(path: Path | None = None) -> Hypergraph:
    """Load the field AST graphs and AST-selecting hyperedges emitted by Lean."""
    document = _load_document(path)
    raw_graphs = document.get("ast_graphs")
    raw_hyperedges = document.get("hyperedges")
    if not isinstance(raw_graphs, list):
        raise BridgeError("the integration registry must carry an 'ast_graphs' list")
    if not isinstance(raw_hyperedges, list):
        raise BridgeError("the integration registry must carry a 'hyperedges' list")
    if any(not isinstance(raw, dict) for raw in raw_graphs):
        raise BridgeError("the integration registry has a non-object AST graph")
    if any(not isinstance(raw, dict) for raw in raw_hyperedges):
        raise BridgeError("the integration registry has a non-object hyperedge")
    return Hypergraph(
        graphs=tuple(_parse_ast_graph(raw) for raw in raw_graphs),
        hyperedges=tuple(_parse_hyperedge(raw) for raw in raw_hyperedges),
    )


def bridges(path: Path | None = None) -> tuple[Bridge, ...]:
    """Return every declared bridge."""
    return load_bridges(path)


def hypergraph(path: Path | None = None) -> Hypergraph:
    """Return the complete field-owned code-AST hypergraph."""
    return load_hypergraph(path)


def hyperedges(path: Path | None = None) -> tuple[Hyperedge, ...]:
    """Return every AST-selecting hyperedge."""
    return load_hypergraph(path).hyperedges


def field_ast_graph(field: str, path: Path | None = None) -> FieldAstGraph:
    """Return the code-AST graph owned by ``field``."""
    return load_hypergraph(path).graph_for(field)


def bridge_by_endpoints(
    source: str, target: str, path: Path | None = None
) -> Bridge:
    """Return the bridge declared between two fields.

    Raises
    ------
    KeyError
        If no bridge joins those endpoints.
    """
    for bridge in load_bridges(path):
        if bridge.source == source and bridge.target == target:
            return bridge
    raise KeyError(f"no bridge is declared between {source!r} and {target!r}")
