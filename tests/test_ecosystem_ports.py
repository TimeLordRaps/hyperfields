"""Differential Lean 4 <-> Python parity tests across sibling ecosystem ports."""

from __future__ import annotations

import importlib.util
from pathlib import Path

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
SCRIPT_PATH = REPO_ROOT / "scripts" / "check_ecosystem_ports.py"


def _load_checker():
    spec = importlib.util.spec_from_file_location("check_ecosystem_ports", SCRIPT_PATH)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_missing_sibling_root_fails_closed(tmp_path: Path) -> None:
    checker = _load_checker()
    with pytest.raises(FileNotFoundError, match="missing sibling repositories"):
        checker.resolve_source_root(tmp_path)


def test_ecosystem_ports_match_live_lean_vectors() -> None:
    checker = _load_checker()
    try:
        source_root = checker.resolve_source_root()
    except FileNotFoundError as exc:
        pytest.skip(f"OPTIONAL_DEPENDENCY_ABSENT: {exc}")
    vectors = checker.load_lean_ecosystem_vectors(REPO_ROOT)
    # 20 standard sibling layout modules + meta_morphoscripted_origination + architecture
    assert len(vectors) == 22
    failures = checker.run_parity_checks(source_root=source_root, verbose=False)
    assert failures == []
