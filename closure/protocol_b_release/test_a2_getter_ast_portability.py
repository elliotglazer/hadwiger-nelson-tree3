#!/usr/bin/env python3
"""CPython-portable regression tests for the A2 16-getter AST pin in
verify_protocol_c_release_gate.py (canonical_ast_dump + verify_a2_extractor_getter_ast).

Run from repository root (zero bytecode, zero network):
    PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_b_release/test_a2_getter_ast_portability.py -v
Or with an explicit repository root:
    PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_b_release/test_a2_getter_ast_portability.py --repo-root . -v
"""

from __future__ import annotations

import ast
import copy
import hashlib
import os
import re
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_protocol_c_release_gate as gate

EXPECTED_PIN_SHA256 = (
    "789a553871ab46b0c0f5b2a961d392f5e17fe75bdeedfca5d64db0e982fbf10f"
)
EXPECTED_MUTATED_SHA256 = (
    "53516c82bd7506dba97c9013e47884c3a0d74b9ece14684e355e6de6c15da993"
)

_CLI_REPO_ROOT: Path | None = None


def _resolve_neon_tracks_dir() -> Path:
    candidates: list[Path] = []
    if _CLI_REPO_ROOT is not None:
        candidates.append(_CLI_REPO_ROOT / "neon_tracks")
    env_root = os.environ.get("PROTOCOL_C_REPO_ROOT")
    if env_root:
        candidates.append(Path(env_root) / "neon_tracks")
    for base in (HERE, Path.cwd().resolve()):
        for ancestor in (base, *base.parents):
            candidates.append(ancestor / "neon_tracks")
    for cand in candidates:
        if (cand / "a2_nat_bi_extractor.py").is_file():
            return cand
    raise FileNotFoundError(
        "Could not locate neon_tracks/a2_nat_bi_extractor.py; pass --repo-root <repo> "
        "or set PROTOCOL_C_REPO_ROOT."
    )


class TestA2GetterAstPortability(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.neon_tracks_dir = _resolve_neon_tracks_dir()
        cls.extractor_path = cls.neon_tracks_dir / "a2_nat_bi_extractor.py"
        cls.extractor_source = cls.extractor_path.read_text(encoding="utf-8")

    def test_01_real_extractor_reproduces_pinned_digest(self) -> None:
        """canonical_ast_dump reproduces the exact 16-getter SHA-256 pin on a2_nat_bi_extractor.py."""
        res = gate.verify_a2_extractor_getter_ast(self.neon_tracks_dir)
        self.assertTrue(res["checked"])
        self.assertTrue(res["passed"])
        self.assertEqual(res["getter_count"], 16)
        self.assertEqual(res["expected_getter_count"], 16)
        self.assertEqual(res["actual_sha256"], EXPECTED_PIN_SHA256)
        self.assertEqual(res["expected_sha256"], EXPECTED_PIN_SHA256)
        self.assertTrue(res["mutated_rejected"])
        self.assertEqual(res["mutated_sha256"], EXPECTED_MUTATED_SHA256)

    def test_02_single_integer_operand_mutation_changes_digest_and_fails(self) -> None:
        """Mutating a single integer operand inside the 16 getters yields 53516c82... and FAILS the pin."""
        tree = ast.parse(self.extractor_source)
        getter_nodes = [
            node
            for node in tree.body
            if isinstance(node, ast.FunctionDef)
            and node.name.startswith(("h0_", "h1_", "h2_"))
        ]
        self.assertEqual(len(getter_nodes), 16)

        mutated_nodes = copy.deepcopy(getter_nodes)
        mutated_first_int = False
        target_lineno = None
        target_col = None
        target_end_col = None
        target_val = None
        for root in mutated_nodes:
            for sub in ast.walk(root):
                if isinstance(sub, ast.Constant) and type(sub.value) is int:
                    target_lineno = sub.lineno
                    target_col = sub.col_offset
                    target_end_col = sub.end_col_offset
                    target_val = sub.value
                    sub.value += 1
                    mutated_first_int = True
                    break
            if mutated_first_int:
                break

        self.assertTrue(mutated_first_int)
        mutated_digest = hashlib.sha256(
            "\n".join(gate.canonical_ast_dump(n) for n in mutated_nodes).encode("utf-8")
        ).hexdigest()
        self.assertEqual(mutated_digest, EXPECTED_MUTATED_SHA256)
        self.assertNotEqual(mutated_digest, EXPECTED_PIN_SHA256)

        # Also verify an on-disk mutated source file fails verify_a2_extractor_getter_ast.
        self.assertIsNotNone(target_lineno)
        self.assertIsNotNone(target_col)
        self.assertIsNotNone(target_end_col)
        lines = self.extractor_source.splitlines(keepends=True)
        idx = target_lineno - 1  # type: ignore[operator]
        line = lines[idx]
        lines[idx] = (
            line[:target_col]
            + str(target_val + 1)  # type: ignore[operator]
            + line[target_end_col:]
        )
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            (tmp_dir / "a2_nat_bi_extractor.py").write_text(
                "".join(lines), encoding="utf-8"
            )
            res = gate.verify_a2_extractor_getter_ast(tmp_dir)
            self.assertTrue(res["checked"])
            self.assertEqual(res["getter_count"], 16)
            self.assertEqual(res["actual_sha256"], EXPECTED_MUTATED_SHA256)
            self.assertFalse(res["passed"])

    def test_03_empty_list_type_params_portability_across_cpython(self) -> None:
        """Adding or removing an empty list attribute like CPython 3.12 type_params=[] does not change canonical_ast_dump."""

        class SyntheticFuncWithoutTypeParams(ast.AST):
            _fields = ("name", "args", "body", "decorator_list", "returns")
            returns = None

        class SyntheticFuncWithEmptyTypeParams(ast.AST):
            _fields = (
                "name",
                "args",
                "body",
                "decorator_list",
                "returns",
                "type_params",
            )
            returns = None

        # Force identical AST class name so serialized node header matches FunctionDef.
        SyntheticFuncWithoutTypeParams.__name__ = "FunctionDef"
        SyntheticFuncWithEmptyTypeParams.__name__ = "FunctionDef"

        parsed_fn = ast.parse("def h0_sample(x):\n    return x + 1\n").body[0]
        self.assertIsInstance(parsed_fn, ast.FunctionDef)
        assert isinstance(parsed_fn, ast.FunctionDef)

        without_tp = SyntheticFuncWithoutTypeParams(
            name=parsed_fn.name,
            args=parsed_fn.args,
            body=parsed_fn.body,
            decorator_list=[],
            returns=None,
        )
        with_empty_tp = SyntheticFuncWithEmptyTypeParams(
            name=parsed_fn.name,
            args=parsed_fn.args,
            body=parsed_fn.body,
            decorator_list=[],
            returns=None,
            type_params=[],
        )
        dumped_real = gate.canonical_ast_dump(parsed_fn)
        dumped_without = gate.canonical_ast_dump(without_tp)
        dumped_with_empty = gate.canonical_ast_dump(with_empty_tp)

        self.assertEqual(dumped_without, dumped_with_empty)
        self.assertEqual(dumped_real, dumped_without)
        self.assertNotIn("type_params=", dumped_real)
        self.assertNotIn("decorator_list=", dumped_real)

        # Conversely, a non-empty type_params list MUST be preserved by canonical_ast_dump.
        with_nonempty_tp = SyntheticFuncWithEmptyTypeParams(
            name=parsed_fn.name,
            args=parsed_fn.args,
            body=parsed_fn.body,
            decorator_list=[],
            returns=None,
            type_params=[ast.Constant(value="T")],
        )
        dumped_nonempty = gate.canonical_ast_dump(with_nonempty_tp)
        self.assertIn("type_params=", dumped_nonempty)
        self.assertNotEqual(dumped_nonempty, dumped_without)

    def test_04_getter_name_mutation_drops_count_to_15_and_fails(self) -> None:
        """Renaming one h0_* getter to x0_* drops getter_count from 16 to 15 and FAILS."""
        mutated_src, count = re.subn(
            r"(?m)^def h0_", "def x0_", self.extractor_source, count=1
        )
        self.assertEqual(count, 1)
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            (tmp_dir / "a2_nat_bi_extractor.py").write_text(
                mutated_src, encoding="utf-8"
            )
            res = gate.verify_a2_extractor_getter_ast(tmp_dir)
            self.assertTrue(res["checked"])
            self.assertEqual(res["getter_count"], 15)
            self.assertNotEqual(res["actual_sha256"], EXPECTED_PIN_SHA256)
            self.assertFalse(res["passed"])

    def test_05_comment_and_whitespace_edits_preserve_ast_pin(self) -> None:
        """Non-semantic comment/whitespace edits outside AST semantics preserve 789a5538..."""
        commented_src = "# benign formatting check\n\n" + self.extractor_source + "\n# eof\n"
        with tempfile.TemporaryDirectory() as tmp:
            tmp_dir = Path(tmp)
            (tmp_dir / "a2_nat_bi_extractor.py").write_text(
                commented_src, encoding="utf-8"
            )
            res = gate.verify_a2_extractor_getter_ast(tmp_dir)
            self.assertTrue(res["checked"])
            self.assertTrue(res["passed"])
            self.assertEqual(res["getter_count"], 16)
            self.assertEqual(res["actual_sha256"], EXPECTED_PIN_SHA256)

    def test_06_missing_extractor_fails_closed(self) -> None:
        """Missing a2_nat_bi_extractor.py fails closed with checked=True, passed=False, error set."""
        with tempfile.TemporaryDirectory() as tmp:
            res = gate.verify_a2_extractor_getter_ast(Path(tmp))
            self.assertTrue(res["checked"])
            self.assertFalse(res["passed"])
            self.assertIn("Missing", res.get("error", ""))


def _parse_custom_args(argv: list[str]) -> list[str]:
    global _CLI_REPO_ROOT
    remaining: list[str] = [argv[0]]
    i = 1
    while i < len(argv):
        if argv[i] == "--repo-root" and i + 1 < len(argv):
            _CLI_REPO_ROOT = Path(argv[i + 1]).resolve()
            i += 2
        elif argv[i].startswith("--repo-root="):
            _CLI_REPO_ROOT = Path(argv[i].split("=", 1)[1]).resolve()
            i += 1
        else:
            remaining.append(argv[i])
            i += 1
    return remaining


if __name__ == "__main__":
    unittest.main(argv=_parse_custom_args(sys.argv))
