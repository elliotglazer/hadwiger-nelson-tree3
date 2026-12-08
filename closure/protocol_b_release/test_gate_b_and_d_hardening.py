"""Regression unit tests for hardened Gate B (`FABLE-005`), dynamic Gate D (`FABLE-004`),
and Gate D positive-path hardening (`FABLE-012`).

Verifies EVERY ONE of Fable's 13 Gate B bypass mutations is deterministically REJECTED:
  1. Replacing `kruskal_tree_theorem_1960` statement with `False` (axiom statement SHA-256 pin)
  2. Attribute on the same line before `axiom` (`@[simp] axiom ...`)
  3. Newline between `axiom` keyword and identifier (`axiom\\n...`)
  4. French guillemet `«quoted»` axiom name
  5. Unicode-initial axiom name (`axiom α_bad : False`)
  6. `by decide +native` (forbidden `+native` token)
  7. Plain `axiom` inside a nested subdirectory (`ProtocolC/Sub/Evil.lean`)
  8. Blank line followed by `∧ False` after an allowlisted axiom (Mutation 8)
  9. `by decide (native := true)` (Mutation 9)
 10. `by bv_decide` (Mutation 10)
 11. Metaprogramming declaration injection (`run_cmd` / `addDecl`) (Mutation 11)
 12. Comment line followed by `∧ False` after an allowlisted axiom (Mutation 12)
 13. Guillemet identifier containing `--` (`def «a--b»`) followed by `axiom sneak : False` (Mutation 13)
 14. Disallowed `set_option` (`debug.skipKernelTC`), custom `elab`/`macro`/`syntax`/`declare_syntax_cat`,
     and `open Lean` / `import Lean` (`FABLE-014` Mutation 14), while allowlisted `set_option`s
     (`maxRecDepth`, `maxHeartbeats`, `Elab.async`) PASS.

Plus Gate C & Gate D hardening (`FABLE-004`, `FABLE-005`, `FABLE-012`, `FABLE-013`):
  - Gate C `verify_manuscript_pdf_refs` rejects `[?]` / `??` in `manuscript/main.pdf` (`FABLE-013`)
  - Undeclared `PublishedAssumptions.friedman_2001_n3_lower_bound` & nested spoof rejected
  - Mandatory `--run-kernel-audit` (`OPEN-KERNEL-AUDIT`) under `--strict-release`
  - Fail-closed duplicate/ambiguous `#print axioms` stdout injection rejection (both orders)
  - `CLOSED_ENDPOINT_KERNEL_CHECK_LEAN` applies `unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3`
    and verifies `TERMINAL_BRIDGE_ALLOWED_AXIOMS` on `_gate_d_bridge_application`
  - Cryptographic `reviews/verdict_provenance.json` SHA-256 + relay metadata verification
"""
from __future__ import annotations

import hashlib
import json
import sys
import tempfile
import unittest
import zlib
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
if str(HERE) not in sys.path:
    sys.path.insert(0, str(HERE))

import verify_protocol_c_release_gate as gate  # noqa: E402


VALID_PUBLISHED_ASSUMPTIONS = """\
namespace ProtocolC.PublishedAssumptions

axiom kruskal_tree_theorem_1960 :
  ∀ (k : Nat) (seq : Nat → LTree k), ∃ i j : Nat, i < j ∧ Embed (seq i) (seq j)

axiom friedman_2001_n4_lower_bound :
  ∃ w : List (Fin 4), IsBlockBadWord 4 w ∧ B_iter 5 1 < w.length

end ProtocolC.PublishedAssumptions
"""

VALID_THREE_LETTER = """\
namespace ProtocolC.ThreeLetterCombBridge

axiom friedman_2001_n3_lower_bound :
  ∃ w : List (Fin 3), IsBlockBadWord 3 w ∧ A_ack 7198 158386 < w.length

end ProtocolC.ThreeLetterCombBridge
"""


def _make_clean_closure(root: Path) -> Path:
    closure = root / "closure"
    proto = closure / "protocol_c_lean" / "ProtocolC"
    proto.mkdir(parents=True, exist_ok=True)
    (proto / "PublishedAssumptions.lean").write_text(
        VALID_PUBLISHED_ASSUMPTIONS, encoding="utf-8"
    )
    (proto / "ThreeLetterCombBridge.lean").write_text(
        VALID_THREE_LETTER, encoding="utf-8"
    )
    (closure / "protocol_c_lean" / "ProtocolC.lean").write_text(
        "import ProtocolC.PublishedAssumptions\nimport ProtocolC.ThreeLetterCombBridge\n",
        encoding="utf-8",
    )
    return closure


class TestGateBHardeningFable005(unittest.TestCase):
    def test_00_clean_allowlisted_axioms_pass_with_statement_hashes(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            res = gate.run_gate_b(closure)
            self.assertTrue(res["passed"], f"Expected clean Gate B PASS: {res}")
            self.assertEqual(len(res["axioms_found"]), 3)
            self.assertEqual(res["unexpected_axiom_count"], 0)
            self.assertEqual(res["axiom_statement_mismatch_count"], 0)
            self.assertEqual(res["forbidden_token_count"], 0)

    def test_01_bypass_replace_kruskal_statement_with_false_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            pa = closure / "protocol_c_lean" / "ProtocolC" / "PublishedAssumptions.lean"
            pa.write_text(
                "axiom kruskal_tree_theorem_1960 : False\n\n"
                "axiom friedman_2001_n4_lower_bound :\n"
                "  ∃ w : List (Fin 4), IsBlockBadWord 4 w ∧ B_iter 5 1 < w.length\n",
                encoding="utf-8",
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertEqual(res["axiom_statement_mismatch_count"], 1)
            self.assertEqual(
                res["axiom_statement_mismatches"][0]["axiom"],
                "kruskal_tree_theorem_1960",
            )

    def test_02_bypass_attribute_before_axiom_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "AttrBypass.lean").write_text(
                "@[simp] axiom bad_attr : False\n", encoding="utf-8"
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertEqual(res["unexpected_axiom_count"], 1)
            self.assertEqual(res["unexpected_axioms"][0]["axiom"], "bad_attr")

    def test_03_bypass_newline_between_axiom_and_name_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "NewlineBypass.lean").write_text(
                "axiom\n  bad_newline : False\n", encoding="utf-8"
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertEqual(res["unexpected_axiom_count"], 1)
            self.assertEqual(res["unexpected_axioms"][0]["axiom"], "bad_newline")

    def test_04_bypass_quoted_axiom_name_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "QuotedBypass.lean").write_text(
                "axiom «bad quoted» : False\n", encoding="utf-8"
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertEqual(res["unexpected_axiom_count"], 1)
            self.assertEqual(res["unexpected_axioms"][0]["axiom"], "«bad quoted»")

    def test_05_bypass_unicode_initial_axiom_name_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "UnicodeBypass.lean").write_text(
                "axiom α_evil : False\n", encoding="utf-8"
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertEqual(res["unexpected_axiom_count"], 1)
            self.assertEqual(res["unexpected_axioms"][0]["axiom"], "α_evil")

    def test_06_bypass_decide_plus_native_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "PlusNativeBypass.lean").write_text(
                "theorem t : 1 = 1 := by decide +native\n", encoding="utf-8"
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertGreaterEqual(res["forbidden_token_count"], 1)
            self.assertEqual(res["forbidden_hits"][0]["token"], "+native")

    def test_07_bypass_nested_subdir_evil_lean_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            sub = closure / "protocol_c_lean" / "ProtocolC" / "Sub"
            sub.mkdir(parents=True, exist_ok=True)
            (sub / "Evil.lean").write_text("axiom evil_nested : False\n", encoding="utf-8")
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertEqual(res["unexpected_axiom_count"], 1)
            self.assertEqual(res["unexpected_axioms"][0]["module"], "Sub/Evil.lean")

    def test_08_undeclared_n3_in_published_assumptions_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            pa = closure / "protocol_c_lean" / "ProtocolC" / "PublishedAssumptions.lean"
            pa.write_text(
                VALID_PUBLISHED_ASSUMPTIONS
                + "\naxiom friedman_2001_n3_lower_bound : False\n",
                encoding="utf-8",
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertEqual(res["unexpected_axiom_count"], 1)

    def test_09_nested_published_assumptions_spoof_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            sub = closure / "protocol_c_lean" / "ProtocolC" / "Sub"
            sub.mkdir(parents=True, exist_ok=True)
            (sub / "PublishedAssumptions.lean").write_text(
                "axiom kruskal_tree_theorem_1960 : False\n", encoding="utf-8"
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertEqual(res["unexpected_axiom_count"], 1)

    def test_10_comments_strings_and_char_literals_ignored(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "SafeLiterals.lean").write_text(
                "-- axiom comment_fake : False\n"
                "/- nested /- axiom nested_fake : False -/ sorry +native -/\n"
                'def msg : String := "axiom str_fake : False +native sorry bv_decide"\n'
                "def ch : Char := 'a'\n"
                "def x' : Nat := 1\n",
                encoding="utf-8",
            )
            res = gate.run_gate_b(closure)
            self.assertTrue(res["passed"], f"False positive on comments/strings/chars: {res}")

    def test_11_mutation8_blank_line_trailing_and_false_rejected(self) -> None:
        """FABLE-005 retest Mutation 8: blank line then `∧ False` after allowlisted axiom."""
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            pa = closure / "protocol_c_lean" / "ProtocolC" / "PublishedAssumptions.lean"
            mutated = VALID_PUBLISHED_ASSUMPTIONS.replace(
                "Embed (seq i) (seq j)\n",
                "Embed (seq i) (seq j)\n\n  ∧ False\n",
            )
            pa.write_text(mutated, encoding="utf-8")
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertEqual(res["axiom_statement_mismatch_count"], 1)
            self.assertEqual(
                res["axiom_statement_mismatches"][0]["axiom"],
                "kruskal_tree_theorem_1960",
            )

    def test_12_mutation12_comment_line_trailing_and_false_rejected(self) -> None:
        """FABLE-005 retest Mutation 12: comment line then `∧ False` after allowlisted axiom."""
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            pa = closure / "protocol_c_lean" / "ProtocolC" / "PublishedAssumptions.lean"
            mutated = VALID_PUBLISHED_ASSUMPTIONS.replace(
                "Embed (seq i) (seq j)\n",
                "Embed (seq i) (seq j)\n-- benign looking comment\n  ∧ False\n",
            )
            pa.write_text(mutated, encoding="utf-8")
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertEqual(res["axiom_statement_mismatch_count"], 1)
            self.assertEqual(
                res["axiom_statement_mismatches"][0]["axiom"],
                "kruskal_tree_theorem_1960",
            )

    def test_13_mutation9_decide_native_eq_true_rejected(self) -> None:
        """FABLE-005 retest Mutation 9: `by decide (native := true)`."""
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "NativeEqTrueBypass.lean").write_text(
                "theorem t : 1 = 1 := by decide (native := true)\n", encoding="utf-8"
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertGreaterEqual(res["forbidden_token_count"], 1)
            self.assertIn("native", res["forbidden_hits"][0]["token"])

    def test_14_mutation10_bv_decide_rejected(self) -> None:
        """FABLE-005 retest Mutation 10: `by bv_decide`."""
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "BvDecideBypass.lean").write_text(
                "theorem t (x : Bool) : x = x := by bv_decide\n", encoding="utf-8"
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertGreaterEqual(res["forbidden_token_count"], 1)
            self.assertEqual(res["forbidden_hits"][0]["token"], "bv_decide")

    def test_15_mutation11_metaprogramming_run_cmd_addDecl_rejected(self) -> None:
        """FABLE-005 retest Mutation 11: metaprogramming `run_cmd` / `addDecl`."""
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "MetaDeclBypass.lean").write_text(
                "run_cmd Lean.Elab.Command.liftCoreM do\n"
                "  Lean.addDecl (.axiomDecl { name := `evil, levelParams := [], type := .const ``False [], isUnsafe := false })\n",
                encoding="utf-8",
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            toks = {h["token"] for h in res["forbidden_hits"]}
            self.assertIn("run_cmd", toks)
            self.assertIn("addDecl", toks)

    def test_16_mutation13_guillemet_with_double_dash_hiding_axiom_rejected(self) -> None:
        """FABLE-005 retest Mutation 13: `def «a--b»` must NOT comment out subsequent `axiom`."""
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "GuillemetDashBypass.lean").write_text(
                "def «a--b» : Nat := 1\naxiom sneak : False\n",
                encoding="utf-8",
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            self.assertEqual(res["unexpected_axiom_count"], 1)
            self.assertEqual(res["unexpected_axioms"][0]["axiom"], "sneak")

    def test_16b_mutation14_disallowed_set_option_skipKernelTC_rejected(self) -> None:
        """FABLE-014 Mutation 14: `set_option debug.skipKernelTC true` (and multi-line form) rejected."""
        for src in (
            "set_option debug.skipKernelTC true\ntheorem t : True := trivial\n",
            "set_option\n  debug.skipKernelTC true\ntheorem t : True := trivial\n",
        ):
            with tempfile.TemporaryDirectory() as td:
                closure = _make_clean_closure(Path(td))
                (closure / "protocol_c_lean" / "ProtocolC" / "SkipTC.lean").write_text(
                    src, encoding="utf-8"
                )
                res = gate.run_gate_b(closure)
                self.assertFalse(res["passed"], f"Expected reject for: {src!r}")
                toks = {h["token"] for h in res["forbidden_hits"]}
                self.assertIn("set_option debug.skipKernelTC", toks)

    def test_16c_mutation14_allowlisted_set_options_pass(self) -> None:
        """FABLE-014 positive test: allowlisted `maxHeartbeats`, `maxRecDepth`, `Elab.async` PASS."""
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "AllowedOpts.lean").write_text(
                "set_option maxHeartbeats 400000\n"
                "set_option maxRecDepth 2000\n"
                "set_option Elab.async false\n"
                "set_option exponentiation.threshold 1024\n"
                "theorem ok_opt : True := trivial\n",
                encoding="utf-8",
            )
            res = gate.run_gate_b(closure)
            self.assertTrue(res["passed"], f"Expected allowlisted options to PASS: {res}")

    def test_16d_mutation14_open_lean_and_custom_elab_rejected(self) -> None:
        """FABLE-014 Mutation 14: `open Lean Elab Tactic in elab ...` rejected."""
        with tempfile.TemporaryDirectory() as td:
            closure = _make_clean_closure(Path(td))
            (closure / "protocol_c_lean" / "ProtocolC" / "CustomElab.lean").write_text(
                'open Lean Elab Tactic in\nelab "fable_cheat" : tactic => pure ()\n',
                encoding="utf-8",
            )
            res = gate.run_gate_b(closure)
            self.assertFalse(res["passed"])
            toks = {h["token"] for h in res["forbidden_hits"]}
            self.assertIn("open Lean", toks)
            self.assertIn("elab", toks)

    def test_16e_mutation14_macro_syntax_declare_syntax_cat_import_lean_rejected(self) -> None:
        """FABLE-014 Mutation 14: `macro`, `syntax`, `declare_syntax_cat`, `import Lean` rejected."""
        cases = [
            ("macro_bad", 'macro "my_tac" : tactic => `(tactic| trivial)\n', "macro"),
            ("syntax_bad", 'syntax "my_cmd" : command\n', "syntax"),
            ("cat_bad", "declare_syntax_cat my_cat\n", "declare_syntax_cat"),
            ("import_lean_bad", "import Lean\ntheorem t : True := trivial\n", "import Lean"),
        ]
        for stem, src, expected_tok in cases:
            with tempfile.TemporaryDirectory() as td:
                closure = _make_clean_closure(Path(td))
                (closure / "protocol_c_lean" / "ProtocolC" / f"{stem}.lean").write_text(
                    src, encoding="utf-8"
                )
                res = gate.run_gate_b(closure)
                self.assertFalse(res["passed"], f"Expected reject for {stem}")
                toks = {h["token"] for h in res["forbidden_hits"]}
                self.assertIn(expected_tok, toks)

    def test_16f_fable013_pdf_unresolved_refs_check(self) -> None:
        """FABLE-013: `verify_manuscript_pdf_refs` rejects `[?]`/`??` and passes clean PDF streams."""
        def _write_min_pdf(path: Path, body: str) -> None:
            comp = zlib.compress(f"BT ({body}) Tj ET\n".encode("latin-1"))
            pdf = b"%PDF-1.4\n1 0 obj\n<< /Length " + str(len(comp)).encode() + b" /Filter /FlateDecode >>\nstream\n" + comp + b"\nendstream\nendobj\n%%EOF\n"
            path.write_bytes(pdf)

        with tempfile.TemporaryDirectory() as td:
            mdir = Path(td)
            _write_min_pdf(mdir / "main.pdf", "Theorem 8.4 cites [12] cleanly.")
            ok_res = gate.verify_manuscript_pdf_refs(mdir)
            self.assertTrue(ok_res["passed"], f"Expected clean PDF PASS: {ok_res}")

            _write_min_pdf(mdir / "main.pdf", "Unresolved citation [?] in Section ??")
            bad_res = gate.verify_manuscript_pdf_refs(mdir)
            self.assertFalse(bad_res["passed"])
            self.assertGreaterEqual(bad_res["unresolved_citations"], 1)
            self.assertGreaterEqual(bad_res["unresolved_refs"], 1)

    def test_16g_fable015_open_multiple_namespaces_with_lean_rejected(self) -> None:
        """FABLE-015: `open Nat Lean in` and `open Foo.Bar Lean.Elab in` must be rejected."""
        for src, expected_tok in (
            ("open Nat Lean in\ntheorem t : True := trivial\n", "open Lean"),
            ("open Foo.Bar Lean.Elab in\ntheorem t : True := trivial\n", "open Lean.Elab"),
            ("open scoped Nat\n  Lean\ntheorem t : True := trivial\n", "open Lean"),
        ):
            with tempfile.TemporaryDirectory() as td:
                closure = _make_clean_closure(Path(td))
                (closure / "protocol_c_lean" / "ProtocolC" / "MultiOpen.lean").write_text(
                    src, encoding="utf-8"
                )
                res = gate.run_gate_b(closure)
                self.assertFalse(res["passed"], f"Expected reject for: {src!r}")
                toks = {h["token"] for h in res["forbidden_hits"]}
                self.assertIn(expected_tok, toks)


def _make_admin_closed_repo_with_fake_endpoint(
    root: Path, include_provenance: bool = True
) -> Path:
    """Create a synthetic repo where all administrative docs/verdicts (and optionally
    `reviews/verdict_provenance.json`) are closed and a text-only fake
    `FinalUnconditionalTree3Theorem.lean` is present (no compiled Lean 4 kernel proof)."""
    closure = _make_clean_closure(root)
    proto = closure / "protocol_c_lean" / "ProtocolC"
    (proto / "FinalUnconditionalTree3Theorem.lean").write_text(
        "import ProtocolC.UnconditionalMathlibEndToEnd\n"
        "theorem hadwiger_nelson_tree3_closed : True := by\n"
        "  let _ := unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3\n"
        "  trivial\n",
        encoding="utf-8",
    )
    rd = closure / "protocol_b_release" / "release_docs"
    rd.mkdir(parents=True, exist_ok=True)
    (rd / "PROJECT.md").write_text(
        "**Weakest Load-Bearing Review State:** `Outside reviewed`\nAll premises closed.\n",
        encoding="utf-8",
    )
    (rd / "REVIEW_LEDGER.md").write_text(
        "**Current Weakest Load-Bearing State:** **`Outside reviewed`**\n",
        encoding="utf-8",
    )
    (root / "RESEARCH_STATUS.md").write_text(
        "# Research Status\nAll mathematical premises closed.\n",
        encoding="utf-8",
    )
    rev = closure / "protocol_b_release" / "reviews"
    rev.mkdir(parents=True, exist_ok=True)
    prov: dict[str, dict[str, str]] = {}
    for idx, fn in enumerate(("fable_stage1_verdict.json", "fable_stage2_verdict.json"), 1):
        payload = (json.dumps({"verdict": "ACCEPT", "findings": []}) + "\n").encode("utf-8")
        vp = rev / fn
        vp.write_bytes(payload)
        prov[fn] = {
            "sha256": hashlib.sha256(payload).hexdigest(),
            "relay_branch": "fable/review-relay",
            "relay_commit": f"deadbeef{idx:02x}",
            "relay_path": f"reviews/20261207-FABLE-STAGE{idx}-VERDICT.json",
        }
    if include_provenance:
        (rev / "verdict_provenance.json").write_text(
            json.dumps(prov, indent=2) + "\n", encoding="utf-8"
        )
    return closure


class TestDynamicGateDFable004And012(unittest.TestCase):
    def test_17_strict_release_exits_2_when_gate_d_blockers_open(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            closure = _make_clean_closure(root)
            rd = closure / "protocol_b_release" / "release_docs"
            rd.mkdir(parents=True, exist_ok=True)
            (rd / "PROJECT.md").write_text(
                "**Weakest Load-Bearing Review State:** `Argued`\nR2 premises remain open.\n",
                encoding="utf-8",
            )
            (rd / "REVIEW_LEDGER.md").write_text(
                "**Current Weakest Load-Bearing State:** **`Argued`**\n",
                encoding="utf-8",
            )
            rc = gate.main(["--repo-root", str(root), "--strict-release"])
            self.assertEqual(rc, 2)

    def test_18_text_only_fake_endpoint_without_kernel_verification_fails_closed_exit_2(
        self,
    ) -> None:
        """A text-only fake `FinalUnconditionalTree3Theorem.lean` WITHOUT real Lean 4
        kernel verification MUST fail closed (OPEN / exit 2), even with provenance and
        mock kernel audit."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_admin_closed_repo_with_fake_endpoint(root, include_provenance=True)
            rc = gate.main(
                ["--repo-root", str(root), "--strict-release", "--run-kernel-audit"],
                kernel_audit_verifier=lambda _c: {"passed": True, "returncode": 0},
            )
            self.assertEqual(rc, 2)

    def test_19_strict_release_exits_2_without_kernel_audit_even_when_endpoint_passes(
        self,
    ) -> None:
        """FABLE-005: `--strict-release` MUST NOT exit 0 on lexical Gate B alone
        without `--run-kernel-audit` (`OPEN-KERNEL-AUDIT`)."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_admin_closed_repo_with_fake_endpoint(root, include_provenance=True)
            rc = gate.main(
                ["--repo-root", str(root), "--strict-release"],
                kernel_endpoint_verifier=lambda _c: (True, "mock kernel endpoint pass"),
            )
            self.assertEqual(rc, 2)

    def test_20_strict_release_exits_2_when_verdict_provenance_missing_or_mismatched(
        self,
    ) -> None:
        """FABLE-012d: Missing or SHA-256-mismatched `verdict_provenance.json` fails closed."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            closure = _make_admin_closed_repo_with_fake_endpoint(
                root, include_provenance=False
            )
            # 1) Missing verdict_provenance.json -> exit 2
            rc_missing = gate.main(
                ["--repo-root", str(root), "--strict-release", "--run-kernel-audit"],
                kernel_endpoint_verifier=lambda _c: (True, "mock kernel endpoint pass"),
                kernel_audit_verifier=lambda _c: {"passed": True, "returncode": 0},
            )
            self.assertEqual(rc_missing, 2)

            # 2) Present but mismatched SHA-256 -> exit 2
            prov_path = (
                closure / "protocol_b_release" / "reviews" / "verdict_provenance.json"
            )
            bad_prov = {
                "fable_stage1_verdict.json": {
                    "sha256": "0" * 64,
                    "relay_branch": "fable/review-relay",
                    "relay_commit": "abcdef1",
                    "relay_path": "reviews/s1.json",
                },
                "fable_stage2_verdict.json": {
                    "sha256": "0" * 64,
                    "relay_branch": "fable/review-relay",
                    "relay_commit": "abcdef2",
                    "relay_path": "reviews/s2.json",
                },
            }
            prov_path.write_text(json.dumps(bad_prov) + "\n", encoding="utf-8")
            rc_bad = gate.main(
                ["--repo-root", str(root), "--strict-release", "--run-kernel-audit"],
                kernel_endpoint_verifier=lambda _c: (True, "mock kernel endpoint pass"),
                kernel_audit_verifier=lambda _c: {"passed": True, "returncode": 0},
            )
            self.assertEqual(rc_bad, 2)

    def test_21_strict_release_exits_0_when_kernel_endpoint_audit_and_provenance_pass(
        self,
    ) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            _make_admin_closed_repo_with_fake_endpoint(root, include_provenance=True)
            rc = gate.main(
                ["--repo-root", str(root), "--strict-release", "--run-kernel-audit"],
                kernel_endpoint_verifier=lambda _c: (
                    True,
                    "Kernel-certified closed endpoint + Mathlib bridge (`lake env lean --stdin` rc=0).",
                ),
                kernel_audit_verifier=lambda _c: {"passed": True, "returncode": 0},
            )
            self.assertEqual(rc, 0)

    def test_22_parse_print_axioms_standard_forbidden_custom_and_duplicate_injection(
        self,
    ) -> None:
        """FABLE-012a: Verify standard, 0-axiom, forbidden, custom, missing, AND dual-line
        stdout injection rejection in BOTH orders."""
        decl = gate.CLOSED_ENDPOINT_DECL
        # Clean standard axioms -> PASS
        ok, axs, _ = gate.parse_print_axioms_output(
            f"'{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        )
        self.assertTrue(ok)
        self.assertEqual(axs, {"propext", "Classical.choice", "Quot.sound"})

        # Zero axioms -> PASS
        ok0, axs0, _ = gate.parse_print_axioms_output(
            f"'{decl}' does not depend on any axioms\n"
        )
        self.assertTrue(ok0)
        self.assertEqual(axs0, set())

        # sorryAx -> REJECT
        ok_s, _, msg_s = gate.parse_print_axioms_output(
            f"'{decl}' depends on axioms: [propext, sorryAx]\n"
        )
        self.assertFalse(ok_s)
        self.assertIn("sorryAx", msg_s)

        # Lean.ofReduceBool -> REJECT
        ok_n, _, msg_n = gate.parse_print_axioms_output(
            f"'{decl}' depends on axioms: [propext, Lean.ofReduceBool]\n"
        )
        self.assertFalse(ok_n)
        self.assertIn("Lean.ofReduceBool", msg_n)

        # Custom unexpected axiom -> REJECT
        ok_c, _, msg_c = gate.parse_print_axioms_output(
            f"'{decl}' depends on axioms: [propext, ProtocolC.Evil.bogus_axiom]\n"
        )
        self.assertFalse(ok_c)
        self.assertIn("bogus_axiom", msg_c)

        # Missing output -> fail closed REJECT
        ok_m, _, _ = gate.parse_print_axioms_output("unrelated stdout\n")
        self.assertFalse(ok_m)

        # Dual-line injection (forged clean BEFORE real sorryAx) -> REJECT
        inj1 = (
            f"'{decl}' does not depend on any axioms\n"
            f"'{decl}' depends on axioms: [propext, sorryAx]\n"
        )
        ok_inj1, _, msg_inj1 = gate.parse_print_axioms_output(inj1)
        self.assertFalse(ok_inj1)
        self.assertIn("Ambiguous/duplicate", msg_inj1)

        # Dual-line injection (real sorryAx BEFORE forged clean) -> REJECT
        inj2 = (
            f"'{decl}' depends on axioms: [propext, sorryAx]\n"
            f"'{decl}' does not depend on any axioms\n"
        )
        ok_inj2, _, msg_inj2 = gate.parse_print_axioms_output(inj2)
        self.assertFalse(ok_inj2)
        self.assertIn("Ambiguous/duplicate", msg_inj2)

        # Dual-line injection (two `depends on axioms` lines) -> REJECT
        inj3 = (
            f"'{decl}' depends on axioms: [propext]\n"
            f"'{decl}' depends on axioms: [propext, sorryAx]\n"
        )
        ok_inj3, _, msg_inj3 = gate.parse_print_axioms_output(inj3)
        self.assertFalse(ok_inj3)
        self.assertIn("Ambiguous/duplicate", msg_inj3)

    def test_23_kernel_check_harness_applies_bridge_and_enforces_terminal_axioms(
        self,
    ) -> None:
        """FABLE-012b,c: Verify `CLOSED_ENDPOINT_KERNEL_CHECK_LEAN` imports
        `UnconditionalMathlibEndToEnd` first, applies
        `unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3`, prints axioms for
        BOTH declarations, and enforces `TERMINAL_BRIDGE_ALLOWED_AXIOMS`."""
        harness = gate.CLOSED_ENDPOINT_KERNEL_CHECK_LEAN
        idx_u = harness.index("import ProtocolC.UnconditionalMathlibEndToEnd")
        idx_f = harness.index("import ProtocolC.FinalUnconditionalTree3Theorem")
        self.assertLess(idx_u, idx_f)
        self.assertIn(
            "ProtocolC.UnconditionalMathlibEndToEnd.unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3",
            harness,
        )
        self.assertIn(f"#print axioms {gate.CLOSED_ENDPOINT_DECL}", harness)
        self.assertIn(f"#print axioms {gate.BRIDGE_APPLICATION_DECL}", harness)

        # Exact allowed terminal bridge axioms -> PASS
        br = gate.BRIDGE_APPLICATION_DECL
        ok_br, axs_br, _ = gate.parse_print_axioms_output(
            f"'{br}' depends on axioms: [propext, Classical.choice, Quot.sound, "
            "ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960, "
            "ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound]\n",
            target_decl=br,
            allowed_axioms=gate.TERMINAL_BRIDGE_ALLOWED_AXIOMS,
        )
        self.assertTrue(ok_br)
        self.assertEqual(axs_br, set(gate.TERMINAL_BRIDGE_ALLOWED_AXIOMS))

        # Unexpected n(4) axiom on terminal bridge -> REJECT
        ok_n4, _, msg_n4 = gate.parse_print_axioms_output(
            f"'{br}' depends on axioms: [propext, "
            "ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound]\n",
            target_decl=br,
            allowed_axioms=gate.TERMINAL_BRIDGE_ALLOWED_AXIOMS,
        )
        self.assertFalse(ok_n4)
        self.assertIn("friedman_2001_n4_lower_bound", msg_n4)

    def test_24_protocol_b_discharged_on_paper_clears_premise_check_while_gate_d_stays_open(
        self,
    ) -> None:
        """FABLE-016: Aligned Edition 2 Protocol B paper discharge in BOTH `PROJECT.md`
        and `RESEARCH_STATUS.md` clears `OPEN-MATHEMATICAL-PREMISES`, while split-brain /
        contradictory docs STILL fail closed, and Gate D STILL returns OPEN (`STRICT_EXIT=2`)
        on the 3 Protocol C Gate D blockers."""
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            closure = _make_clean_closure(root)
            rd = closure / "protocol_b_release" / "release_docs"
            rd.mkdir(parents=True, exist_ok=True)
            (rd / "REVIEW_LEDGER.md").write_text(
                "**Current Weakest Load-Bearing State:** **`Argued`**\n",
                encoding="utf-8",
            )
            proj_discharged = (
                "**Weakest Load-Bearing Review State:** `Argued`\n"
                "**Mathematical Premises (Protocol B Paper Proof):** Discharged on paper (`Argued`)\n"
            )
            rs_discharged = (
                "# TREE(3) vertex bound\n"
                "**Mathematical Premises (Protocol B Paper Proof):** Discharged on paper\n"
            )

            # 1) Split-brain: PROJECT discharged, RESEARCH_STATUS still open -> MUST FAIL
            (rd / "PROJECT.md").write_text(proj_discharged, encoding="utf-8")
            (root / "RESEARCH_STATUS.md").write_text(
                "**The unconditional vertex bound remains open.**\n", encoding="utf-8"
            )
            ok_split, _ = gate._check_open_mathematical_premises(root, closure)
            self.assertFalse(ok_split)

            # 2) Contradictory RESEARCH_STATUS carrying both lines -> MUST FAIL
            (root / "RESEARCH_STATUS.md").write_text(
                rs_discharged + "The unconditional vertex bound remains open.\n",
                encoding="utf-8",
            )
            ok_contra, _ = gate._check_open_mathematical_premises(root, closure)
            self.assertFalse(ok_contra)

            # 3) Consistent Protocol B discharge in BOTH docs -> premise check PASSES,
            #    but evaluate_gate_d & strict-release STILL return OPEN (exit 2) with 3 blockers!
            (root / "RESEARCH_STATUS.md").write_text(rs_discharged, encoding="utf-8")
            ok_aligned, detail_aligned = gate._check_open_mathematical_premises(root, closure)
            self.assertTrue(ok_aligned, detail_aligned)
            self.assertIn("Edition 2 Protocol B", detail_aligned)

            gate_b = gate.run_gate_b(closure)
            gd = gate.evaluate_gate_d(root, closure, gate_b, True, True)
            self.assertFalse(gd["release_ready"])
            self.assertEqual(gd["release_status"], "OPEN")
            blocker_ids = {b["id"] for b in gd["open_gates"]}
            self.assertEqual(
                blocker_ids,
                {"OPEN-CLOSED-ENDPOINT", "OPEN-KERNEL-AUDIT", "OPEN-OUTSIDE-REVIEW"},
            )
            rc = gate.main(["--repo-root", str(root), "--strict-release"])
            self.assertEqual(rc, 2)

    def test_25_theorem_8_3_inventory_verifier(self) -> None:
        """FABLE-017 (Retest 3): `verify_theorem_8_3_inventory.py` checks the schematic
        54-definition (`D01`..`D54`, max depth 9, max schema-unfolded `nnfLen = 24,192`,
        arithmetical shadow-free `D41 StageStepBI` `24,192` chars / `360` nodes) and
        76-lemma (`L01`..`L76`) size model with distinct schema shapes (`D10 != D11`,
        `D18 != D19`, `L73 != L74 != L75`) and conservative model estimates
        `< 2^70` / `< 2^107` / `< 2^982 < 2^1000` with zero stdout noise."""
        import contextlib
        import io
        import verify_theorem_8_3_inventory as inv

        defs = inv.build_definitions()
        lemmas = inv.build_lemmas()
        self.assertEqual(len(defs), 54)
        self.assertEqual(len(lemmas), 76)

        dmap = {}
        depths = {}
        for ds in defs:
            m = ds.builder(dmap)
            self.assertTrue(m.no_shadow, f"Shadowing in {ds.did}")
            dmap[ds.did] = m
            depths[ds.did] = 0 if not ds.deps else 1 + max(depths[k] for k in ds.deps)
        self.assertEqual(max(depths.values()), 9)
        self.assertEqual(max(m.max_nnf_len for m in dmap.values()), 24192)
        self.assertTrue(dmap["D41"].is_arith)
        self.assertTrue(dmap["D41"].no_shadow)
        self.assertEqual(dmap["D41"].max_nnf_len, 24192)
        self.assertEqual(dmap["D41"].ast_nodes, 360)
        self.assertNotEqual(dmap["D10"], dmap["D11"])
        self.assertNotEqual(dmap["D18"], dmap["D19"])

        lmap = {}
        for ls in lemmas:
            self.assertGreater(ls.est_lk2_steps, 0)
            lm = ls.builder(dmap)
            self.assertTrue(lm.no_shadow, f"Shadowing in {ls.lid}")
            lmap[ls.lid] = lm
        self.assertNotEqual(lmap["L73"], lmap["L74"])
        self.assertNotEqual(lmap["L74"], lmap["L75"])
        self.assertNotEqual(lmap["L73"], lmap["L75"])

        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            inv.main()
        out = buf.getvalue()
        self.assertIn("Definitions: 54, max DAG depth = 9", out)
        self.assertIn("nnfLen = 24,192", out)
        self.assertIn("Lemmas M = 76", out)
        self.assertIn("< 2^70", out)
        self.assertIn("< 2^107", out)
        self.assertIn("< 2^982 < 2^1000", out)


if __name__ == "__main__":
    unittest.main()
