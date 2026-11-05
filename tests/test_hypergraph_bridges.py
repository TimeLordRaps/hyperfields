"""Contract tests for code-AST graphs and AST-selecting hyperedges."""

from __future__ import annotations

import json
import re
import subprocess
from pathlib import Path

import pytest

from hyperfields.bridges import (
    AstNodeKind,
    AstSelection,
    BridgeError,
    BridgeStatus,
    FieldClass,
    Hyperorder,
    default_bridges_path,
    field_ast_graph,
    hyperedges,
    hypergraph,
    load_hypergraph,
)

REPO_ROOT = Path(__file__).resolve().parent.parent


def edge_by_id(edge_id: str):
    """Return one declared hyperedge by its stable identifier."""
    return next(edge for edge in hyperedges() if edge.id == edge_id)


class TestFieldAstGraphs:
    """Every selected endpoint is grounded in its field's exposed code graph."""

    def test_graph_owners_are_unique(self) -> None:
        graph = hypergraph()
        owners = [field_graph.field for field_graph in graph.graphs]
        assert len(owners) == len(set(owners))

    def test_every_selection_names_owned_nodes(self) -> None:
        graph = hypergraph()
        for edge in graph.hyperedges:
            for selection in (*edge.sources, *edge.targets):
                owner = graph.graph_for(selection.field)
                assert all(owner.has_node(node) for node in selection.nodes)

    def test_every_nonmodule_node_is_a_current_lean_declaration(self) -> None:
        declaration = re.compile(
            r"^(?:abbrev|def|inductive|structure|theorem)\s+([A-Za-z0-9_.]+)\b",
            re.MULTILINE,
        )
        for graph in hypergraph().graphs:
            module_name = graph.module.rsplit(".", 1)[-1]
            source = REPO_ROOT / "Hyperfields" / "Fields" / f"{module_name}.lean"
            declared = set(declaration.findall(source.read_text(encoding="utf-8")))
            selected = {
                node.id for node in graph.nodes if node.kind is not AstNodeKind.MODULE
            }
            assert selected <= declared

    def test_portal_only_fields_are_not_invented(self) -> None:
        for field in (
            "hyperlogic",
            "hypermath",
            "hyperemergence",
            "hyperreality",
            "hyperprobability",
        ):
            graph = field_ast_graph(field)
            declarations = [
                node for node in graph.nodes if node.kind is not AstNodeKind.MODULE
            ]
            assert [(node.id, node.kind) for node in declarations] == [
                ("entry", AstNodeKind.ENTRY)
            ]

    def test_substantive_fields_preserve_internal_ast_relations(self) -> None:
        for field in (
            "hypergeometry",
            "hypertopology",
            "hyperstructure",
            "hypermechanics",
            "hyperdynamics",
            "hyperorganization",
        ):
            graph = field_ast_graph(field)
            containment_arcs = len(graph.nodes) - 1
            assert len(graph.arcs) > containment_arcs

        organization = field_ast_graph("hyperorganization")
        assert next(node for node in organization.nodes if node.id == "Phase").kind is (
            AstNodeKind.INDUCTIVE
        )
        assert any(
            arc.source == "authorityHeight"
            and arc.target == "Phase"
            and arc.relation == "returns"
            for arc in organization.arcs
        )

    def test_unknown_selected_node_is_refused(self, tmp_path: Path) -> None:
        document = json.loads(default_bridges_path().read_text(encoding="utf-8"))
        document["hyperedges"][0]["sources"][0]["nodes"].append("not-a-node")
        malformed = tmp_path / "unknown-node.json"
        malformed.write_text(json.dumps(document), encoding="utf-8")
        with pytest.raises(BridgeError, match="not owned"):
            load_hypergraph(malformed)

    def test_duplicate_selected_node_is_refused(self) -> None:
        with pytest.raises(BridgeError, match="repeats"):
            AstSelection(
                field="hyperlogic",
                nodes=("entry", "entry"),
                role="duplicated",
                classification=FieldClass.FRAME,
            )


class TestDeclaredHyperedges:
    """The three requested relations preserve their exact hypergraph semantics."""

    def test_all_hyperedges_remain_open(self) -> None:
        assert hyperedges()
        assert all(edge.status is BridgeStatus.OPEN for edge in hyperedges())

    def test_all_eight_named_hyperbridge_fields_participate(self) -> None:
        participants = {
            selection.field
            for edge in hyperedges()
            for selection in (*edge.sources, *edge.targets)
        }
        assert {
            "hypermechanics",
            "hyperdynamics",
            "hyperstructure",
            "hypertopology",
            "hyperorganization",
            "hyperemergence",
            "hyperprobability",
            "hypergeometry",
        } <= participants

    def test_semantic_registers_are_exact(self) -> None:
        edge = edge_by_id("semantic-registers")
        assert edge.order is Hyperorder.DIRECTED
        assert [selection.field for selection in edge.sources] == ["hyperlogic"]
        assert [selection.field for selection in edge.targets] == ["hypermath"]
        assert [(mapping.source, mapping.target) for mapping in edge.mappings] == [
            ("shape", "substance"),
            ("matter", "syntax"),
            ("reading", "semantics"),
        ]

    def test_emergence_organization_is_many_to_many(self) -> None:
        edge = edge_by_id("emergence-organization")
        assert edge.order is Hyperorder.COEMERGENT
        assert [selection.field for selection in edge.sources] == [
            "hypergeometry",
            "hypertopology",
            "hyperstructure",
            "hypermechanics",
            "hyperdynamics",
        ]
        assert [selection.field for selection in edge.targets] == [
            "hyperemergence",
            "hyperorganization",
        ]
        assert len(edge.sources) == 5
        assert len(edge.targets) == 2

    def test_hyperprobability_is_after_hyperreality(self) -> None:
        edge = edge_by_id("reality-probability")
        assert edge.order is Hyperorder.DIRECTED
        assert [selection.field for selection in edge.sources] == ["hyperreality"]
        assert [selection.field for selection in edge.targets] == [
            "hyperprobability"
        ]


class TestLeanHypergraphAgreement:
    """Python must consume exactly the graphs and hyperedges Lean renders."""

    @pytest.fixture(scope="class")
    def rendered(self) -> dict:
        result = subprocess.run(
            ["lake", "exe", "hyperfields-manifest", "--bridges"],
            cwd=REPO_ROOT,
            capture_output=True,
            text=True,
            check=False,
        )
        if result.returncode != 0:
            pytest.skip("the Lean bridge emitter is not available in this environment")
        return json.loads(result.stdout)

    def test_graphs_agree(self, rendered: dict) -> None:
        document = json.loads(default_bridges_path().read_text(encoding="utf-8"))
        assert document["ast_graphs"] == rendered["ast_graphs"]

    def test_hyperedges_agree(self, rendered: dict) -> None:
        document = json.loads(default_bridges_path().read_text(encoding="utf-8"))
        assert document["hyperedges"] == rendered["hyperedges"]
