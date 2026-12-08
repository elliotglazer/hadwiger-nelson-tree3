"""Edition 2 Protocol B & C Automated Release-Gate Auditor (`PB-GATE-01` .. `PB-GATE-22`).

Standalone, strictly read-only, repo-portable deterministic release-gate verifier
covering `closure/` by default (backward-compatible CI invocation) and optionally
ALL THREE Neon-owned trees (`closure/`, `neon_tracks/`, `manuscript/`) via
`--full-neon-trees`.

Deterministic Gates Verified:
  - Gate A (Path Hygiene & Zero __pycache__):
      * Gate A1 (Hard Gate — Workstation / User-Home / URI / Cache Hygiene):
        Scans all text artifacts (.py, .md, .lean, .json, .yml, .yaml, .txt, .bib,
        .toml, .tex) across the audited tree(s) for workstation/user-home/URI/agent-dir
        leaks and verifies zero `__pycache__` directories or `.pyc` files.
      * Gate A2 (Internal Staging/Mirror/Macro Name Hygiene):
        Audits legacy references to internal staging/mirror/relay/macro directory names
        across the audited tree(s) (reported transparently; enforced as hard fail under
        default / `--strict-release`).
  - Gate B (Hardened Lean 4 Static Axiom, Statement-Hash, Forbidden-Token & Trust-Boundary Gate):
      Recursively scans every `.lean` file under `closure/protocol_c_lean/ProtocolC/`
      (plus root `ProtocolC.lean`) using a comment-, string-, and char-literal-stripping
      Lean 4 lexer (supporting nested `/- ... -/`, `-- ...`, `"..."`, `'...'`, `«...»`),
      verifying zero non-comment `sorry`, `admit`, `native_decide`, `+native` (e.g.
      `by decide +native`), `unsafe`, `implemented_by`, `extern`, `Lean.ofReduceBool`,
      or `Lean.trustCompiler`; detecting EVERY `axiom` keyword token anywhere in Lean code
      (including attributed `@[simp] axiom`, newline-separated `axiom\nname`, `«quoted»`,
      and Unicode-initial identifiers); enforcing the exact 3-axiom allowlist AND exact
      SHA-256 hashes of all 3 normalized axiom statements (`FABLE-005`); and optionally
      invoking `verify_lean_suite.py` via `--run-kernel-audit`.
  - Gate C (JSON Integrity, Zero UTF-8 BOM, Manifest & Extractor AST Integrity):
      * Validates zero UTF-8 BOMs across all `.json`, `.py`, `.md`, `.tex`, `.lean`
        files in the audited tree(s).
      * Validates every `.json` file for strict UTF-8 (no BOM) and RFC 8259 syntax.
      * Computes deterministic SHA-256 digests for every `.lean` module under `ProtocolC/`.
      * Under `--full-neon-trees`, additionally verifies:
          (1) `21/21` exact `bytes` and `sha256` match against `manuscript/RELEASE_MANIFEST.json`;
          (2) exact `neon_tracks/a2_nat_bi_extractor.py` 16-getter (`h0_*`/`h1_*`/`h2_*`)
              AST SHA-256 `789a553871ab46b0c0f5b2a961d392f5e17fe75bdeedfca5d64db0e982fbf10f`.
  - Gate D (Dynamic Repository-State Release-Readiness Gate, `FABLE-004`):
      Dynamically inspects repository state — (1) closed parameterless `exists_u_I_form`
      endpoint instantiating `UnconditionalMathlibEndToEnd`, (2) open mathematical premises
      in `RESEARCH_STATUS.md` / `PROJECT.md`, and (3) Stage 1 & Stage 2 outside-review
      `ACCEPT` verdicts + `Outside reviewed` state in `REVIEW_LEDGER.md` — returning exit
      code `0` under `--strict-release` iff all dynamic Gate D blockers are closed, else `2`.

Exit Codes:
  - 0: In `--audit-only` mode, all hard deterministic gates (A1, B, C) PASSED.
       In default mode, all deterministic gates (A1, A2, B, C) PASSED.
       In `--strict-release` mode, all deterministic gates (A1, A2, B, C) PASSED AND
       dynamic Gate D detected ZERO open release blockers.
  - 1: One or more enforced deterministic gates FAILED.
  - 2: All deterministic gates PASSED, but `--strict-release` was requested while one or
       more dynamic Gate D release blockers remain OPEN.
"""
from __future__ import annotations

import argparse
import ast
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import zlib
from pathlib import Path
from typing import Any, Callable

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent

TEXT_SUFFIXES = {
    ".py",
    ".md",
    ".lean",
    ".json",
    ".yml",
    ".yaml",
    ".txt",
    ".bib",
    ".toml",
    ".tex",
}
BOM_CHECK_SUFFIXES = {".json", ".py", ".md", ".tex", ".lean"}
SKIP_DIRS = {".lake", ".git", "node_modules"}

EXPECTED_A2_GETTER_AST_SHA256 = (
    "789a553871ab46b0c0f5b2a961d392f5e17fe75bdeedfca5d64db0e982fbf10f"
)
EXPECTED_A2_GETTER_COUNT = 16

# Build leak patterns via concatenation so this auditor contains zero literal leak tokens.
# Labels are abstract categories so generated Markdown/JSON snapshots also contain zero leak tokens.
HARD_LEAK_PATTERNS = [
    ("file_uri", "file:" + "///"),
    ("win_user_path", r"[A-Za-z]:\\" + "Users" + r"\\"),
    ("win_user_path_fwd", r"[A-Za-z]:/" + "Users" + "/"),
    ("unix_user_path", "/" + "Users" + "/"),
    ("agent_state_dir", r"\." + "gem" + "ini" + r"\b"),
    ("codex_state_dir", r"\." + "cod" + "ex[/\\\\]"),
    ("project_workspace_dir", "chat" + "gpt-pro" + "jects"),
    ("private_project_id", "g-p-" + "[0-9a-f]{12,}"),
    ("unix_home_path", "/" + "home" + "/[A-Za-z0-9._-]+"),
    ("conv_uuid_ref", "7918" + "9d16"),
    ("agent8_uuid_ref", "13f7" + "418f"),
]
INTERNAL_CLONE_PATTERNS = [
    ("internal_mirror_ref", "transfer" + "_mirror"),
    ("internal_staging_ref", "hadwiger" + "_push"),
    ("internal_relay_ref", "hadwiger" + "-relay"),
    ("internal_upstream_mirror_ref", "origin" + "_mirror"),
]

HARD_LEAK_RE = re.compile(
    "|".join(f"(?P<{name}>{pat})" for name, pat in HARD_LEAK_PATTERNS),
    re.IGNORECASE,
)
INTERNAL_CLONE_RE = re.compile(
    "|".join(f"(?P<{name}>{pat})" for name, pat in INTERNAL_CLONE_PATTERNS),
    re.IGNORECASE,
)

# Forbidden non-comment Lean 4 tokens (matched after stripping comments, strings, and char literals).
# Includes `+native` (`by decide +native`), `native := true` (`by decide (native := true)`),
# `bv_decide`, metaprogramming declaration-injection commands, and custom elaborator/macro/syntax
# commands (`elab`, `macro`, `macro_rules`, `syntax`, `declare_syntax_cat`) per FABLE-005 & FABLE-014.
FORBIDDEN_LEAN_RE = re.compile(
    r"(?:"
    r"\b(?P<word>sorry|admit|native_decide|bv_decide|unsafe|implemented_by|extern"
    r"|Lean\.ofReduceBool|Lean\.trustCompiler|ofReduceBool|trustCompiler"
    r"|addDecl|run_cmd|run_meta|elab|elab_rules|macro|macro_rules|syntax|declare_syntax_cat"
    r"|initialize|builtin_initialize)\b"
    r"|(?<![A-Za-z0-9_])(?P<plus_native>\+\s*native)\b"
    r"|\b(?P<native_eq_true>native\s*:=\s*true)\b"
    r")"
)

# Strict Lean 4 `set_option` allowlist (`FABLE-014`): resource/elaborator-budget thresholds
# ONLY (`maxRecDepth`, `maxHeartbeats`, `Elab.async`, `exponentiation.threshold` — needed for
# `2^988` in `R2JoinedCenterAndFiniteLineReceiverRW.lean:217`). Any `set_option` outside this
# set (e.g. `set_option debug.skipKernelTC true`) deterministically fails Gate B.
ALLOWED_LEAN_OPTIONS: frozenset[str] = frozenset(
    {"maxRecDepth", "maxHeartbeats", "Elab.async", "exponentiation.threshold"}
)

THEOREM_DECL_RE = re.compile(
    r"(?:^|\n)[ \t]*(?:(?:private|protected)\s+)?(?:theorem|lemma)[ \t]+([A-Za-z_][A-Za-z0-9_']*)"
)
IMPORT_MATHLIB_RE = re.compile(r"(?:^|\n)[ \t]*import[ \t]+Mathlib\b")
IMPORT_PROTOC_RE = re.compile(r"(?:^|\n)[ \t]*import[ \t]+ProtocolC\.([A-Za-z_][A-Za-z0-9_'.]*)")

# Top-level Lean 4 declaration boundary markers for bounding extracted `axiom` statements.
_TOPLEVEL_BOUNDARY_RE = re.compile(
    r"^(?:(?:private|protected|noncomputable|unsafe|partial|local|scoped)\s+)*"
    r"(?:axiom|theorem|lemma|def|abbrev|opaque|inductive|coinductive|structure|class|instance|"
    r"namespace|section|end|open|variable|universe|set_option|attribute|import|export|"
    r"example|deriving|mutual|macro|macro_rules|syntax|elab|elab_rules|"
    r"infix|infixl|infixr|prefix|postfix|notation|run_cmd|run_meta|"
    r"initialize|builtin_initialize|declare_syntax_cat|@\[|#)\b"
)

# Strict Protocol C Clause 3 published-theorem allowlist (`FABLE-005` hardened):
# Keyed by exact relative path under `ProtocolC/` (NOT bare basename!) and containing
# ONLY the 3 genuinely declared peer-reviewed published axioms.
ALLOWED_AXIOMS: dict[str, set[str]] = {
    "PublishedAssumptions.lean": {
        "kruskal_tree_theorem_1960",
        "friedman_2001_n4_lower_bound",
    },
    "ThreeLetterCombBridge.lean": {
        "friedman_2001_n3_lower_bound",
    },
}

# Exact SHA-256 digests of the whitespace-normalized Lean 4 statements of the 3 allowlisted
# published axioms (`FABLE-005`). Replacing any statement (e.g. with `False`) fails Gate B.
ALLOWED_AXIOM_STATEMENT_SHA256: dict[tuple[str, str], str] = {
    (
        "PublishedAssumptions.lean",
        "kruskal_tree_theorem_1960",
    ): "b6ceff22f0cd17bc01895fe5bf0e236ff83cef41370513644549df454323a2f9",
    (
        "PublishedAssumptions.lean",
        "friedman_2001_n4_lower_bound",
    ): "36c421de1fc57d5b5c783e93f7fe52ce962211c91a6d68083f64537e333a5ca0",
    (
        "ThreeLetterCombBridge.lean",
        "friedman_2001_n3_lower_bound",
    ): "372bd274a48593fc605c84de439d1864b266f9b9089b411af19b182d9990b5ae",
}


def _is_lean_ident_start(ch: str) -> bool:
    return ch == "_" or ch.isalpha()


def _is_lean_ident_cont(ch: str) -> bool:
    return ch in "_'" or ch.isalnum()


def strip_lean_comments_and_strings(src: str) -> str:
    """Remove Lean 4 line comments (`--`), nested block comments (`/- ... -/`),
    double-quoted string literals (`"..."`), and char literals (`'a'`, `'\\n'`, etc.)
    while preserving line breaks, identifier primes (`x'`), and French guillemet-quoted
    identifiers (`«...»`, which may legally contain `--` or `/-`)."""
    out: list[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    in_line_comment = False
    in_string = False
    in_guillemet = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if in_guillemet:
            out.append(ch)
            if ch == "»":
                in_guillemet = False
            i += 1
            continue

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append("\n")
                i += 2
            elif ch == '"':
                in_string = False
                out.append('"')
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue

        if ch == "«":
            in_guillemet = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == '"':
            in_string = True
            out.append('"')
            i += 1
        elif ch == "'":
            # Lean 4 character literal ONLY when not immediately preceded by an ident char or `»`.
            prev = out[-1] if out else ""
            if not (prev and (_is_lean_ident_cont(prev) or prev == "»")):
                # Try matching `'\\.'`, `'\\xHH'`, `'\\uHHHH'`, or `'c'` (single line).
                j = i + 1
                if j < n and src[j] == "\\" and j + 1 < n:
                    j += 2
                    while j < n and src[j] not in ("'", "\n") and (j - i) <= 8:
                        j += 1
                    if j < n and src[j] == "'":
                        out.append("''")
                        i = j + 1
                        continue
                elif j < n and src[j] not in ("'", "\n", "\\") and j + 1 < n and src[j + 1] == "'":
                    out.append("''")
                    i = j + 2
                    continue
            out.append(ch)
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def lex_lean_tokens(stripped: str) -> list[tuple[str, str, int, int, int]]:
    """Lex comment/string/char-stripped Lean 4 source into
    `(kind, text, lineno, start_idx, end_idx)` tuples.

    Supports French guillemet-quoted identifiers (`«...»`), Unicode identifiers,
    dotted identifiers, and punctuation.
    """
    tokens: list[tuple[str, str, int, int, int]] = []
    i = 0
    n = len(stripped)
    lineno = 1

    while i < n:
        ch = stripped[i]
        if ch == "\n":
            lineno += 1
            i += 1
            continue
        if ch.isspace():
            i += 1
            continue
        if ch == "«":
            start = i
            start_line = lineno
            j = i + 1
            while j < n and stripped[j] != "»":
                if stripped[j] == "\n":
                    lineno += 1
                j += 1
            if j < n and stripped[j] == "»":
                j += 1
            tokens.append(("QUOTED_IDENT", stripped[start:j], start_line, start, j))
            i = j
            continue
        if _is_lean_ident_start(ch):
            start = i
            j = i + 1
            while j < n and _is_lean_ident_cont(stripped[j]):
                j += 1
            tokens.append(("IDENT", stripped[start:j], lineno, start, j))
            i = j
            continue
        tokens.append(("SYM", ch, lineno, i, i + 1))
        i += 1

    return tokens


def _extract_statement_slice(stripped: str, ax_start: int) -> str:
    """Extract normalized statement text starting at `axiom` up to the next column-0
    top-level Lean 4 declaration/command boundary (skipping blank/comment-only lines
    so trailing continuations such as `\\n\\n  ∧ False` cannot evade the SHA-256 pin)."""
    tail = stripped[ax_start:]
    lines = tail.splitlines()
    collected: list[str] = []
    for idx, line in enumerate(lines):
        if idx > 0:
            if not line.strip():
                continue
            # Column-0 top-level boundary (new decl/attribute/section/command)
            if not line[0].isspace() and _TOPLEVEL_BOUNDARY_RE.match(line):
                break
        collected.append(line)
    return " ".join(" ".join(collected).split())


def extract_lean_axioms(stripped: str) -> list[dict[str, Any]]:
    """Detect EVERY `axiom` keyword token anywhere in stripped Lean 4 code
    (regardless of preceding `@[...]` attributes, indentation, newline before name,
    `«quoted»` identifiers, or Unicode-initial identifiers) and compute the SHA-256
    of its whitespace-normalized statement."""
    tokens = lex_lean_tokens(stripped)
    found: list[dict[str, Any]] = []
    for idx, (kind, text, lineno, start, _end) in enumerate(tokens):
        if kind == "IDENT" and text == "axiom":
            # Read full (possibly dotted or guillemet-quoted) identifier immediately following `axiom`.
            name_parts: list[str] = []
            j = idx + 1
            if j < len(tokens) and tokens[j][0] in ("IDENT", "QUOTED_IDENT"):
                name_parts.append(tokens[j][1])
                j += 1
                while (
                    j + 1 < len(tokens)
                    and tokens[j][0] == "SYM"
                    and tokens[j][1] == "."
                    and tokens[j + 1][0] in ("IDENT", "QUOTED_IDENT")
                ):
                    name_parts.append("." + tokens[j + 1][1])
                    j += 2
            ax_name = "".join(name_parts) if name_parts else "<unnamed_axiom>"
            norm_stmt = _extract_statement_slice(stripped, start)
            stmt_sha = hashlib.sha256(norm_stmt.encode("utf-8")).hexdigest()
            found.append(
                {
                    "axiom": ax_name,
                    "line": lineno,
                    "statement_sha256": stmt_sha,
                    "normalized_statement": norm_stmt,
                }
            )
    return found


def _read_dotted_ident(tokens: list[tuple[str, str, int, int, int]], start_idx: int) -> tuple[str, int]:
    """Read a possibly dotted or guillemet-quoted identifier starting at `start_idx`."""
    parts: list[str] = []
    j = start_idx
    if j < len(tokens) and tokens[j][0] in ("IDENT", "QUOTED_IDENT"):
        parts.append(tokens[j][1])
        j += 1
        while (
            j + 1 < len(tokens)
            and tokens[j][0] == "SYM"
            and tokens[j][1] == "."
            and tokens[j + 1][0] in ("IDENT", "QUOTED_IDENT")
        ):
            parts.append("." + tokens[j + 1][1])
            j += 2
    return "".join(parts), j


_OPEN_STOP_KEYWORDS: frozenset[str] = frozenset(
    {
        "in",
        "axiom",
        "theorem",
        "lemma",
        "def",
        "abbrev",
        "opaque",
        "inductive",
        "coinductive",
        "structure",
        "class",
        "instance",
        "namespace",
        "section",
        "end",
        "open",
        "variable",
        "universe",
        "set_option",
        "attribute",
        "import",
        "export",
        "example",
        "deriving",
        "mutual",
        "private",
        "protected",
        "noncomputable",
        "partial",
        "local",
    }
)


def extract_disallowed_lean_constructs(stripped: str) -> list[dict[str, Any]]:
    """Token-level check (`FABLE-014`, `FABLE-015`) on comment/string-stripped Lean 4 code for:
      1. `set_option <opt>` where `<opt>` is NOT in `ALLOWED_LEAN_OPTIONS`
         (`maxRecDepth`, `maxHeartbeats`, `Elab.async`, `exponentiation.threshold`);
      2. `open [scoped] <id1> <id2> ... [in]` inspecting EVERY identifier in the `open`
         list (catching `open Lean`, `open Nat Lean in`, `open Foo.Bar Lean.Elab in`, etc.);
      3. `import Lean[.*]` (including multi-line forms).
    """
    tokens = lex_lean_tokens(stripped)
    hits: list[dict[str, Any]] = []
    n = len(tokens)
    for idx, (kind, text, lineno, _start, _end) in enumerate(tokens):
        if kind != "IDENT":
            continue
        if text == "set_option":
            opt_name, _ = _read_dotted_ident(tokens, idx + 1)
            norm_opt = opt_name.replace("«", "").replace("»", "") if opt_name else "<unnamed_option>"
            if norm_opt not in ALLOWED_LEAN_OPTIONS:
                hits.append({"line": lineno, "token": f"set_option {norm_opt}"})
        elif text == "open":
            j = idx + 1
            if j < n and tokens[j][0] == "IDENT" and tokens[j][1] == "scoped":
                j += 1
            while j < n:
                tkind, ttext, tline, _ts, _te = tokens[j]
                if tkind == "IDENT" and ttext in _OPEN_STOP_KEYWORDS:
                    break
                if tkind in ("IDENT", "QUOTED_IDENT"):
                    # Stop if a new line starts a different top-level command (non-open)
                    if ttext == "hiding" or ttext == "renaming":
                        break
                    mod_name, next_j = _read_dotted_ident(tokens, j)
                    norm_mod = mod_name.replace("«", "").replace("»", "")
                    if norm_mod == "Lean" or norm_mod.startswith("Lean."):
                        hits.append({"line": tline, "token": f"open {norm_mod}"})
                    j = next_j
                    continue
                if tkind == "SYM" and ttext in ("(", ")", ","):
                    # Stop at parenthesized name-selection clauses or end of open list
                    break
                break
        elif text == "import":
            mod_name, _ = _read_dotted_ident(tokens, idx + 1)
            norm_mod = mod_name.replace("«", "").replace("»", "")
            if norm_mod == "Lean" or norm_mod.startswith("Lean."):
                hits.append({"line": lineno, "token": f"import {norm_mod}"})
    return hits


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def resolve_repo_root(cli_root: str | None) -> Path:
    if cli_root:
        root = Path(cli_root).resolve()
        if not root.is_dir():
            raise FileNotFoundError(f"--repo-root does not exist: {root}")
        return root
    cand = HERE.parent.parent
    if (cand / "closure").is_dir():
        return cand
    if (HERE.parent / "protocol_c_lean").is_dir():
        return HERE.parent
    return cand


def locate_closure_dir(repo_root: Path) -> Path:
    if (repo_root / "closure").is_dir():
        return (repo_root / "closure").resolve()
    if (repo_root / "protocol_c_lean").is_dir():
        return repo_root.resolve()
    raise FileNotFoundError(
        f"Could not locate closure/ under repo root {repo_root.name}; pass --repo-root <repo>."
    )


def resolve_audit_trees(repo_root: Path, closure_dir: Path, full_neon_trees: bool) -> list[tuple[str, Path]]:
    trees: list[tuple[str, Path]] = [("closure", closure_dir)]
    if full_neon_trees:
        for name in ("neon_tracks", "manuscript"):
            cand = (repo_root / name).resolve()
            if not cand.is_dir():
                raise FileNotFoundError(
                    f"--full-neon-trees requires {name}/ under repo root {repo_root.name}"
                )
            trees.append((name, cand))
    return trees


def walk_tree_files(
    trees: list[tuple[str, Path]],
) -> tuple[list[tuple[str, Path]], list[str]]:
    """Walk all audited trees skipping build/VCS dirs; also report any __pycache__/.pyc artifacts."""
    files: list[tuple[str, Path]] = []
    cache_artifacts: list[str] = []
    for tree_name, tree_dir in trees:
        for root, dirs, filenames in os.walk(tree_dir):
            root_path = Path(root)
            kept_dirs: list[str] = []
            for d in sorted(dirs):
                if d in SKIP_DIRS:
                    continue
                if d == "__pycache__":
                    rel = (root_path / d).relative_to(tree_dir).as_posix()
                    cache_artifacts.append(f"{tree_name}/{rel}")
                    continue
                kept_dirs.append(d)
            dirs[:] = kept_dirs
            for fn in sorted(filenames):
                fp = root_path / fn
                rel = f"{tree_name}/{fp.relative_to(tree_dir).as_posix()}"
                if fp.suffix.lower() == ".pyc":
                    cache_artifacts.append(rel)
                    continue
                files.append((rel, fp))
    return files, cache_artifacts


def run_gate_a(
    trees: list[tuple[str, Path]],
    all_files: list[tuple[str, Path]],
    cache_artifacts: list[str],
) -> dict[str, Any]:
    text_files_scanned = 0
    per_tree_text_files: dict[str, int] = {name: 0 for name, _ in trees}
    hard_leaks: list[dict[str, Any]] = []
    internal_refs: list[dict[str, Any]] = []
    internal_ref_files: dict[str, int] = {}

    for rel, fp in all_files:
        if fp.suffix.lower() not in TEXT_SUFFIXES:
            continue
        text_files_scanned += 1
        tree_name = rel.split("/", 1)[0]
        per_tree_text_files[tree_name] = per_tree_text_files.get(tree_name, 0) + 1
        try:
            text = fp.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            text = fp.read_text(encoding="utf-8", errors="replace")
        for lineno, line in enumerate(text.splitlines(), 1):
            for m in HARD_LEAK_RE.finditer(line):
                hard_leaks.append(
                    {
                        "file": rel,
                        "line": lineno,
                        "kind": m.lastgroup or "hard_leak",
                    }
                )
            for m in INTERNAL_CLONE_RE.finditer(line):
                internal_refs.append(
                    {
                        "file": rel,
                        "line": lineno,
                        "kind": m.lastgroup or "internal_clone_ref",
                    }
                )
                internal_ref_files[rel] = internal_ref_files.get(rel, 0) + 1

    hard_passed = (len(hard_leaks) == 0) and (len(cache_artifacts) == 0)
    internal_passed = len(internal_refs) == 0
    return {
        "gate": "Gate A (Path Hygiene & Zero __pycache__)",
        "audited_trees": [name for name, _ in trees],
        "per_tree_text_files": per_tree_text_files,
        "passed": hard_passed and internal_passed,
        "hard_passed": hard_passed,
        "internal_clone_passed": internal_passed,
        "text_files_scanned": text_files_scanned,
        "hard_leak_count": len(hard_leaks),
        "hard_leaks": hard_leaks[:50],
        "internal_clone_ref_count": len(internal_refs),
        "internal_clone_ref_files": [
            {"file": k, "count": v} for k, v in sorted(internal_ref_files.items())
        ],
        "pycache_or_pyc_count": len(cache_artifacts),
        "pycache_or_pyc": cache_artifacts[:50],
    }


def run_gate_b(
    closure_dir: Path,
    run_kernel_audit: bool = False,
    kernel_audit_verifier: Callable[[Path], dict[str, Any]] | None = None,
) -> dict[str, Any]:
    proto_dir = closure_dir / "protocol_c_lean" / "ProtocolC"
    if not proto_dir.is_dir():
        return {
            "gate": "Gate B (Lean 4 Static Axiom, Statement-Hash & Forbidden-Token Gate)",
            "passed": False,
            "error": "Missing closure/protocol_c_lean/ProtocolC directory",
        }

    # Recursive scan (`FABLE-005`) with cross-platform deterministic POSIX-string sort (`FABLE-003`).
    lean_files = sorted(
        proto_dir.rglob("*.lean"),
        key=lambda p: p.relative_to(proto_dir).as_posix(),
    )
    root_lean = closure_dir / "protocol_c_lean" / "ProtocolC.lean"
    lean_files_with_root = lean_files + ([root_lean] if root_lean.is_file() else [])

    forbidden_hits: list[dict[str, Any]] = []
    axioms_found: list[dict[str, Any]] = []
    unexpected_axioms: list[dict[str, Any]] = []
    axiom_statement_mismatches: list[dict[str, Any]] = []
    modules: list[dict[str, Any]] = []

    direct_mathlib: dict[str, bool] = {}
    local_imports: dict[str, set[str]] = {}

    for fp in lean_files_with_root:
        rel = f"closure/{fp.relative_to(closure_dir).as_posix()}"
        is_root = fp == root_lean
        rel_under_protoc = "ProtocolC.lean" if is_root else fp.relative_to(proto_dir).as_posix()
        mod_key = (
            "ProtocolC"
            if is_root
            else ".".join(fp.relative_to(proto_dir).with_suffix("").parts)
        )
        raw = fp.read_text(encoding="utf-8")
        stripped = strip_lean_comments_and_strings(raw)

        for lineno, line in enumerate(stripped.splitlines(), 1):
            for m in FORBIDDEN_LEAN_RE.finditer(line):
                tok = (
                    m.group("word")
                    or m.group("plus_native")
                    or m.group("native_eq_true")
                    or m.group(0)
                )
                forbidden_hits.append(
                    {
                        "file": rel,
                        "line": lineno,
                        "token": tok,
                    }
                )

        for dhit in extract_disallowed_lean_constructs(stripped):
            forbidden_hits.append(
                {
                    "file": rel,
                    "line": dhit["line"],
                    "token": dhit["token"],
                }
            )

        file_axioms: list[str] = []
        for ax in extract_lean_axioms(stripped):
            ax_name = ax["axiom"]
            stmt_sha = ax["statement_sha256"]
            file_axioms.append(ax_name)
            allowed = ALLOWED_AXIOMS.get(rel_under_protoc, set())
            expected_stmt_sha = ALLOWED_AXIOM_STATEMENT_SHA256.get((rel_under_protoc, ax_name))
            stmt_ok = (expected_stmt_sha is not None) and (stmt_sha == expected_stmt_sha)
            rec = {
                "file": rel,
                "module": rel_under_protoc,
                "axiom": ax_name,
                "line": ax["line"],
                "statement_sha256": stmt_sha,
                "expected_statement_sha256": expected_stmt_sha,
                "statement_hash_match": stmt_ok,
            }
            axioms_found.append(rec)
            if ax_name not in allowed:
                unexpected_axioms.append(rec)
            elif not stmt_ok:
                axiom_statement_mismatches.append(rec)

        direct_mathlib[mod_key] = bool(IMPORT_MATHLIB_RE.search(stripped))
        local_imports[mod_key] = set(IMPORT_PROTOC_RE.findall(stripped))
        thms = len(THEOREM_DECL_RE.findall(stripped))
        modules.append(
            {
                "file": rel,
                "module": rel_under_protoc,
                "mod_key": mod_key,
                "lines": len(raw.splitlines()),
                "bytes": fp.stat().st_size,
                "sha256": sha256_file(fp),
                "theorems": thms,
                "direct_mathlib": direct_mathlib[mod_key],
                "axioms": file_axioms,
            }
        )

    transitive_mathlib: dict[str, bool] = dict(direct_mathlib)
    changed = True
    while changed:
        changed = False
        for mk, deps in local_imports.items():
            if not transitive_mathlib.get(mk, False):
                if any(transitive_mathlib.get(d, False) for d in deps):
                    transitive_mathlib[mk] = True
                    changed = True

    for m in modules:
        mk = m.pop("mod_key")
        is_direct = m.pop("direct_mathlib")
        is_trans = transitive_mathlib.get(mk, False)
        if is_direct:
            m["trust_boundary"] = "B (Lean 4 + Mathlib)"
        elif is_trans:
            m["trust_boundary"] = "B (Transitive Mathlib)"
        else:
            m["trust_boundary"] = "A (Pure Init)"

    kernel_audit: dict[str, Any] = {"requested": bool(run_kernel_audit), "passed": True}
    if run_kernel_audit:
        if kernel_audit_verifier is not None:
            kernel_audit = dict(kernel_audit_verifier(closure_dir))
            kernel_audit["requested"] = True
        else:
            vls_script = closure_dir / "protocol_c_lean" / "verify_lean_suite.py"
            if not vls_script.is_file():
                kernel_audit = {
                    "requested": True,
                    "passed": False,
                    "error": "Missing closure/protocol_c_lean/verify_lean_suite.py",
                }
            else:
                env = dict(os.environ)
                env["PYTHONDONTWRITEBYTECODE"] = "1"
                proc = subprocess.run(
                    [sys.executable, "-B", str(vls_script), "--verify-all", "--allow-legacy-n4"],
                    cwd=str(closure_dir.parent),
                    env=env,
                    capture_output=True,
                    text=True,
                    check=False,
                )
                kernel_audit = {
                    "requested": True,
                    "passed": proc.returncode == 0,
                    "returncode": proc.returncode,
                    "stdout_tail": proc.stdout[-1200:] if proc.stdout else "",
                    "stderr_tail": proc.stderr[-800:] if proc.stderr else "",
                }

    tb_a = sum(1 for m in modules if m["trust_boundary"].startswith("A"))
    tb_b = sum(1 for m in modules if m["trust_boundary"].startswith("B"))
    passed = (
        (len(forbidden_hits) == 0)
        and (len(unexpected_axioms) == 0)
        and (len(axiom_statement_mismatches) == 0)
        and (len(lean_files) > 0)
        and bool(kernel_audit["passed"])
    )
    return {
        "gate": "Gate B (Lean 4 Static Axiom, Statement-Hash & Forbidden-Token Gate)",
        "passed": passed,
        "lean_files_scanned": len(lean_files_with_root),
        "protocolc_subdir_modules": len(lean_files),
        "trust_boundary_a_count": tb_a,
        "trust_boundary_b_count": tb_b,
        "total_lines": sum(m["lines"] for m in modules),
        "total_theorems": sum(m["theorems"] for m in modules),
        "forbidden_token_count": len(forbidden_hits),
        "forbidden_hits": forbidden_hits[:50],
        "axioms_found": axioms_found,
        "unexpected_axiom_count": len(unexpected_axioms),
        "unexpected_axioms": unexpected_axioms,
        "axiom_statement_mismatch_count": len(axiom_statement_mismatches),
        "axiom_statement_mismatches": axiom_statement_mismatches,
        "kernel_audit": kernel_audit,
        "modules": modules,
    }


def verify_manuscript_manifest(manuscript_dir: Path) -> dict[str, Any]:
    manifest_path = manuscript_dir / "RELEASE_MANIFEST.json"
    if not manifest_path.is_file():
        return {
            "checked": True,
            "passed": False,
            "error": "Missing manuscript/RELEASE_MANIFEST.json",
            "expected_files": 0,
            "verified_files": 0,
            "mismatches": [],
        }
    raw = manifest_path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        return {
            "checked": True,
            "passed": False,
            "error": "manuscript/RELEASE_MANIFEST.json contains UTF-8 BOM",
            "expected_files": 0,
            "verified_files": 0,
            "mismatches": [],
        }
    try:
        data = json.loads(raw.decode("utf-8"))
    except Exception as exc:  # noqa: BLE001
        return {
            "checked": True,
            "passed": False,
            "error": f"Invalid JSON in manuscript/RELEASE_MANIFEST.json: {exc}",
            "expected_files": 0,
            "verified_files": 0,
            "mismatches": [],
        }
    entries = data.get("files", [])
    mismatches: list[dict[str, Any]] = []
    verified = 0
    for entry in entries:
        rel_full = str(entry.get("path", ""))
        rel = rel_full[len("manuscript/"):] if rel_full.startswith("manuscript/") else rel_full
        fp = manuscript_dir / rel
        if not fp.is_file():
            mismatches.append({"path": rel_full, "reason": "missing_file"})
            continue
        actual_bytes = fp.stat().st_size
        actual_sha = sha256_file(fp)
        if actual_bytes != entry.get("bytes") or actual_sha != entry.get("sha256"):
            mismatches.append(
                {
                    "path": rel_full,
                    "expected_bytes": entry.get("bytes"),
                    "actual_bytes": actual_bytes,
                    "expected_sha256": entry.get("sha256"),
                    "actual_sha256": actual_sha,
                }
            )
        else:
            verified += 1
    passed = (len(entries) > 0) and (len(mismatches) == 0)
    return {
        "checked": True,
        "passed": passed,
        "expected_files": len(entries),
        "verified_files": verified,
        "mismatches": mismatches,
        "manifest_sha256": hashlib.sha256(raw).hexdigest(),
    }


def canonical_ast_dump(node: Any) -> str:
    """Version-portable canonical AST serialization independent of empty list fields
    (e.g., CPython 3.12+ `type_params=[]` on FunctionDef) and optional default-None fields."""
    if isinstance(node, ast.AST):
        fields: list[str] = []
        for field, value in ast.iter_fields(node):
            if isinstance(value, list) and not value:
                continue
            if value is None and getattr(type(node), field, ...) is None:
                continue
            fields.append(f"{field}={canonical_ast_dump(value)}")
        return f"{type(node).__name__}({', '.join(fields)})"
    if isinstance(node, list):
        return "[" + ", ".join(canonical_ast_dump(item) for item in node) + "]"
    return repr(node)


def verify_a2_extractor_getter_ast(neon_tracks_dir: Path) -> dict[str, Any]:
    ext_path = neon_tracks_dir / "a2_nat_bi_extractor.py"
    if not ext_path.is_file():
        return {
            "checked": True,
            "passed": False,
            "error": "Missing neon_tracks/a2_nat_bi_extractor.py",
        }
    try:
        src = ext_path.read_text(encoding="utf-8")
        tree = ast.parse(src, filename=ext_path.name)
    except Exception as exc:  # noqa: BLE001
        return {
            "checked": True,
            "passed": False,
            "error": f"Failed to parse neon_tracks/a2_nat_bi_extractor.py: {exc}",
        }
    getter_nodes = [
        node
        for node in tree.body
        if isinstance(node, ast.FunctionDef)
        and node.name.startswith(("h0_", "h1_", "h2_"))
    ]
    dumped = "\n".join(canonical_ast_dump(n) for n in getter_nodes)
    digest = hashlib.sha256(dumped.encode("utf-8")).hexdigest()
    # Self-test: mutating a single integer operand inside the getters MUST change the digest.
    import copy

    mutated_nodes = copy.deepcopy(getter_nodes)
    mutated_digest = ""
    mutated_rejected = False
    for root in mutated_nodes:
        for sub in ast.walk(root):
            if isinstance(sub, ast.Constant) and type(sub.value) is int:
                sub.value += 1
                mutated_digest = hashlib.sha256(
                    "\n".join(canonical_ast_dump(n) for n in mutated_nodes).encode(
                        "utf-8"
                    )
                ).hexdigest()
                mutated_rejected = mutated_digest != EXPECTED_A2_GETTER_AST_SHA256
                break
        if mutated_digest:
            break
    passed = (
        (len(getter_nodes) == EXPECTED_A2_GETTER_COUNT)
        and (digest == EXPECTED_A2_GETTER_AST_SHA256)
        and mutated_rejected
    )
    return {
        "checked": True,
        "passed": passed,
        "getter_count": len(getter_nodes),
        "expected_getter_count": EXPECTED_A2_GETTER_COUNT,
        "actual_sha256": digest,
        "expected_sha256": EXPECTED_A2_GETTER_AST_SHA256,
        "mutated_rejected": mutated_rejected,
        "mutated_sha256": mutated_digest,
        "ast_serializer": "canonical_ast_dump(omit_empty_lists_and_default_none)",
    }


def verify_manuscript_pdf_refs(manuscript_dir: Path) -> dict[str, Any]:
    """Verify `manuscript/main.pdf` contains ZERO unresolved LaTeX citations (`[?]`, `[?,`)
    and ZERO unresolved cross-references (`??`) (`FABLE-013`).

    Uses `pdftotext` when available on PATH and falls back to pure-Python zlib PDF stream
    text-literal extraction so the check works deterministically on Windows and Linux.
    """
    pdf_path = manuscript_dir / "main.pdf"
    if not pdf_path.is_file():
        return {
            "checked": True,
            "passed": False,
            "error": "Missing manuscript/main.pdf",
            "unresolved_citations": -1,
            "unresolved_refs": -1,
        }
    extractor = "zlib_stream_scan"
    extracted_text = ""
    pdftotext = shutil.which("pdftotext")
    if pdftotext:
        try:
            proc = subprocess.run(
                [pdftotext, str(pdf_path), "-"],
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=30,
                check=False,
            )
            if proc.returncode == 0 and proc.stdout:
                extractor = "pdftotext"
                extracted_text = proc.stdout
        except Exception:  # noqa: BLE001
            pass

    if not extracted_text:
        pdf_bytes = pdf_path.read_bytes()
        chunks: list[str] = []
        for sm in re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", pdf_bytes, re.DOTALL):
            try:
                dec = zlib.decompress(sm.group(1)).decode("latin-1", errors="ignore")
                chunks.append(dec)
            except Exception:  # noqa: BLE001
                pass
        stream_text = "\n".join(chunks)
        literals = re.findall(r"\(([^()\\]*(?:\\.[^()\\]*)*)\)", stream_text)
        extracted_text = " ".join(literals)

    unresolved_cites = len(re.findall(r"\[\?(?:,|\])", extracted_text))
    unresolved_refs = extracted_text.count("??")
    passed = (unresolved_cites == 0) and (unresolved_refs == 0)
    return {
        "checked": True,
        "passed": passed,
        "extractor": extractor,
        "unresolved_citations": unresolved_cites,
        "unresolved_refs": unresolved_refs,
    }


def run_gate_c(
    trees: list[tuple[str, Path]],
    all_files: list[tuple[str, Path]],
    gate_b: dict[str, Any],
    full_neon_trees: bool,
) -> dict[str, Any]:
    tree_map = dict(trees)
    bom_checked_count = 0
    bom_errors: list[str] = []
    json_files_scanned = 0
    parse_errors: list[dict[str, str]] = []

    for rel, fp in all_files:
        suf = fp.suffix.lower()
        if suf in BOM_CHECK_SUFFIXES:
            bom_checked_count += 1
            raw = fp.read_bytes()
            if raw.startswith(b"\xef\xbb\xbf"):
                bom_errors.append(rel)
                if suf == ".json":
                    json_files_scanned += 1
                continue
            if suf == ".json":
                json_files_scanned += 1
                try:
                    json.loads(raw.decode("utf-8"))
                except Exception as exc:  # noqa: BLE001
                    parse_errors.append({"file": rel, "error": str(exc)})

    manifest_check: dict[str, Any] = {"checked": False, "passed": True}
    pdf_ref_check: dict[str, Any] = {"checked": False, "passed": True}
    extractor_ast_check: dict[str, Any] = {"checked": False, "passed": True}
    if full_neon_trees:
        manifest_check = verify_manuscript_manifest(tree_map["manuscript"])
        pdf_ref_check = verify_manuscript_pdf_refs(tree_map["manuscript"])
        extractor_ast_check = verify_a2_extractor_getter_ast(tree_map["neon_tracks"])

    passed = (
        (len(bom_errors) == 0)
        and (len(parse_errors) == 0)
        and bool(manifest_check["passed"])
        and bool(pdf_ref_check["passed"])
        and bool(extractor_ast_check["passed"])
    )
    return {
        "gate": "Gate C (JSON, UTF-8 No-BOM, Manifest, PDF Refs & Extractor AST Integrity)",
        "passed": passed,
        "bom_checked_files": bom_checked_count,
        "bom_error_count": len(bom_errors),
        "bom_errors": bom_errors[:50],
        "json_files_scanned": json_files_scanned,
        "parse_error_count": len(parse_errors),
        "parse_errors": parse_errors[:50],
        "lean_sha256_count": len(gate_b.get("modules", [])),
        "manuscript_manifest_check": manifest_check,
        "manuscript_pdf_ref_check": pdf_ref_check,
        "a2_extractor_ast_check": extractor_ast_check,
    }


CLOSED_ENDPOINT_DECL = (
    "ProtocolC.FinalUnconditionalTree3Theorem.closed_exists_u_I_rwProof"
)
BRIDGE_APPLICATION_DECL = "_gate_d_bridge_application"
CLOSED_ENDPOINT_ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {"propext", "Classical.choice", "Quot.sound"}
)
TERMINAL_BRIDGE_ALLOWED_AXIOMS: frozenset[str] = frozenset(
    {
        "propext",
        "Classical.choice",
        "Quot.sound",
        "ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960",
        "ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound",
    }
)
FORBIDDEN_KERNEL_AXIOMS: frozenset[str] = frozenset(
    {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}
)

CLOSED_ENDPOINT_KERNEL_CHECK_LEAN = """\
import ProtocolC.UnconditionalMathlibEndToEnd
import ProtocolC.FinalUnconditionalTree3Theorem

theorem _gate_d_bridge_application :
    6 ≤ ProtocolC.StandardMathlibStatement.euclideanUnitDistGraph.chromaticNumber ∧
    ProtocolC.StandardMathlibStatement.euclideanUnitDistGraph.chromaticNumber ≤ 7 ∧
    ∃ u : Nat,
      u < ProtocolC.PublishedAssumptions.TREE3 ∧
      2 ^ (2 ^ u) < ProtocolC.PublishedAssumptions.TREE3 ∧
      ProtocolC.TargetCalculus.I_sat_arith u := by
  rcases (ProtocolC.FinalUnconditionalTree3Theorem.closed_exists_u_I_rwProof :
      ∃ p : ProtocolC.TargetCalculus.RWProof
              [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos],
        ProtocolC.TargetCalculus.checkDomain p ∧
        ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000)
    with ⟨p, hDom, hLen⟩
  rcases ProtocolC.UnconditionalMathlibEndToEnd.unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3
      p hDom hLen
    with ⟨_, _, hge6, hle7, u, hu_lt, h22_lt, hu_sat, _⟩
  exact ⟨hge6, hle7, u, hu_lt, h22_lt, hu_sat⟩

#print axioms ProtocolC.FinalUnconditionalTree3Theorem.closed_exists_u_I_rwProof
#print axioms _gate_d_bridge_application
"""


def parse_print_axioms_output(
    stdout: str,
    target_decl: str = CLOSED_ENDPOINT_DECL,
    allowed_axioms: frozenset[str] = CLOSED_ENDPOINT_ALLOWED_AXIOMS,
) -> tuple[bool, set[str], str]:
    """Strictly parse Lean 4 `#print axioms` output for `target_decl` and verify
    that EXACTLY ONE axiom-report line exists (fail-closed against stdout injection
    via `IO.println`) and that every reported axiom is within `allowed_axioms` with
    zero forbidden axioms."""
    no_ax_re = re.compile(
        rf"'{re.escape(target_decl)}'\s+does not depend on any axioms\b"
    )
    dep_re = re.compile(
        rf"'{re.escape(target_decl)}'\s+depends on axioms:\s*\[([^\]]*)\]",
        re.DOTALL,
    )
    no_ax_matches = list(no_ax_re.finditer(stdout))
    dep_matches = list(dep_re.finditer(stdout))
    total_matches = len(no_ax_matches) + len(dep_matches)

    if total_matches == 0:
        return (
            False,
            set(),
            f"Missing `#print axioms` kernel output for `{target_decl}`.",
        )
    if total_matches > 1:
        return (
            False,
            set(),
            f"Ambiguous/duplicate `#print axioms` output for `{target_decl}` "
            f"(found {total_matches} matches; fail-closed against stdout injection).",
        )

    if len(no_ax_matches) == 1:
        return True, set(), f"`{target_decl}` uses 0 axioms (kernel-verified)."

    m = dep_matches[0]
    raw_items = [item.strip() for item in m.group(1).split(",") if item.strip()]
    axioms = set(raw_items)
    forbidden = sorted(axioms & FORBIDDEN_KERNEL_AXIOMS)
    if forbidden:
        return (
            False,
            axioms,
            f"Forbidden kernel axiom(s) on `{target_decl}`: {forbidden}.",
        )
    unexpected = sorted(axioms - set(allowed_axioms))
    if unexpected:
        return (
            False,
            axioms,
            f"Unexpected kernel axiom(s) on `{target_decl}`: {unexpected}.",
        )
    return (
        True,
        axioms,
        f"`{target_decl}` kernel-verified with allowed axioms {sorted(axioms)}.",
    )


def verify_closed_endpoint_in_kernel(closure_dir: Path) -> tuple[bool, str]:
    """Run a real Lean 4 kernel type-check + `#print axioms` verification against
    `ProtocolC/FinalUnconditionalTree3Theorem.lean` AND its explicit composition
    through `UnconditionalMathlibEndToEnd.unconditional_rwProof_to_hadwiger_nelson_ge_six_and_tree3`
    via `lake env lean --stdin`.

    Strictly fails closed whenever the file, Lean/Lake toolchain, type-check,
    or `#print axioms` allowlist check on EITHER declaration fails.
    Never passes on text inspection alone.
    """
    lean_root = closure_dir / "protocol_c_lean"
    cand = lean_root / "ProtocolC" / "FinalUnconditionalTree3Theorem.lean"
    if not cand.is_file():
        return (
            False,
            "No closed `ProtocolC/FinalUnconditionalTree3Theorem.lean` exists yet.",
        )
    if not (lean_root / "lakefile.toml").is_file() and not (lean_root / "lakefile.lean").is_file():
        return (
            False,
            "Fail-closed: `closure/protocol_c_lean` has no Lake project manifest (`lakefile.toml`/`lakefile.lean`) for Lean 4 kernel type-checking.",
        )
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--stdin"],
            input=CLOSED_ENDPOINT_KERNEL_CHECK_LEAN,
            cwd=str(lean_root),
            capture_output=True,
            text=True,
            timeout=180,
            check=False,
        )
    except FileNotFoundError:
        return (
            False,
            "Fail-closed: `lake` executable not found on PATH; cannot kernel-verify `ProtocolC/FinalUnconditionalTree3Theorem.lean`.",
        )
    except subprocess.TimeoutExpired:
        return (
            False,
            "Fail-closed: Lean 4 kernel verification timed out for `ProtocolC/FinalUnconditionalTree3Theorem.lean`.",
        )
    except Exception as exc:  # noqa: BLE001
        return (
            False,
            f"Fail-closed: Lean 4 kernel verification errored ({exc}).",
        )

    if proc.returncode != 0:
        err_tail = ((proc.stderr or "") + "\n" + (proc.stdout or "")).strip()[-400:]
        return (
            False,
            f"Fail-closed: Lean 4 kernel type-check failed (rc={proc.returncode}): {err_tail}",
        )

    ok_ep, _ep_axioms, msg_ep = parse_print_axioms_output(
        proc.stdout,
        target_decl=CLOSED_ENDPOINT_DECL,
        allowed_axioms=CLOSED_ENDPOINT_ALLOWED_AXIOMS,
    )
    if not ok_ep:
        return False, f"Fail-closed: {msg_ep}"

    ok_br, _br_axioms, msg_br = parse_print_axioms_output(
        proc.stdout,
        target_decl=BRIDGE_APPLICATION_DECL,
        allowed_axioms=TERMINAL_BRIDGE_ALLOWED_AXIOMS,
    )
    if not ok_br:
        return False, f"Fail-closed: {msg_br}"

    return (
        True,
        f"Kernel-certified closed endpoint + Mathlib bridge (`lake env lean --stdin` rc=0): "
        f"{msg_ep} {msg_br}",
    )


def _check_closed_endpoint_artifact(
    closure_dir: Path,
    gate_b: dict[str, Any],
    kernel_endpoint_verifier: Callable[[Path], tuple[bool, str]] | None = None,
) -> tuple[bool, str]:
    """Verify whether `ProtocolC/FinalUnconditionalTree3Theorem.lean` exists,
    passed Gate B, AND passes live Lean 4 kernel type-checking + `#print axioms`
    verification. Never passes on text/regex inspection alone."""
    proto_dir = closure_dir / "protocol_c_lean" / "ProtocolC"
    cand = proto_dir / "FinalUnconditionalTree3Theorem.lean"
    if not cand.is_file():
        return (
            False,
            "No closed `ProtocolC/FinalUnconditionalTree3Theorem.lean` instantiating "
            "`UnconditionalMathlibEndToEnd` with a concrete `exists_u_I_form` proof exists yet.",
        )
    if not gate_b.get("passed", False):
        return (
            False,
            "`ProtocolC/FinalUnconditionalTree3Theorem.lean` exists, but Gate B did not pass.",
        )
    verifier = kernel_endpoint_verifier or verify_closed_endpoint_in_kernel
    return verifier(closure_dir)


_HEX64_RE = re.compile(r"^[0-9a-f]{64}$")
_HEX_COMMIT_RE = re.compile(r"^[0-9a-f]{7,40}$")


def _check_outside_review_verdicts(closure_dir: Path) -> tuple[bool, str]:
    """Check `closure/protocol_b_release/reviews/fable_stage{1,2}_verdict.json`,
    their cryptographic relay provenance manifest `reviews/verdict_provenance.json`
    (`FABLE-012`), and `REVIEW_LEDGER.md` weakest load-bearing state."""
    pbr = closure_dir / "protocol_b_release"
    reviews_dir = pbr / "reviews"
    missing_or_reject: list[str] = []

    prov_path = reviews_dir / "verdict_provenance.json"
    prov_entries: dict[str, Any] | None = None
    if not prov_path.is_file():
        missing_or_reject.append("verdict_provenance.json missing")
    else:
        try:
            raw_prov = json.loads(prov_path.read_text(encoding="utf-8"))
            if isinstance(raw_prov, dict):
                prov_entries = raw_prov
            else:
                missing_or_reject.append("verdict_provenance.json must be a JSON object")
        except Exception as exc:  # noqa: BLE001
            missing_or_reject.append(f"verdict_provenance.json invalid JSON ({exc})")

    for stage in ("fable_stage1_verdict.json", "fable_stage2_verdict.json"):
        vp = reviews_dir / stage
        if not vp.is_file():
            missing_or_reject.append(f"{stage} missing")
            continue
        try:
            data = json.loads(vp.read_text(encoding="utf-8"))
        except Exception as exc:  # noqa: BLE001
            missing_or_reject.append(f"{stage} invalid JSON ({exc})")
            continue
        verdict = str(data.get("verdict", "")).upper()
        findings = data.get("findings", [])
        blocking = [
            f for f in findings
            if isinstance(f, dict) and str(f.get("severity", "")).upper() == "BLOCKING"
        ]
        if verdict != "ACCEPT" or blocking:
            missing_or_reject.append(
                f"{stage} verdict={verdict or 'NONE'} (blocking={len(blocking)})"
            )
        if prov_entries is not None:
            entry = prov_entries.get(stage)
            if not isinstance(entry, dict):
                missing_or_reject.append(f"{stage} missing provenance entry in verdict_provenance.json")
            else:
                exp_sha = str(entry.get("sha256", "")).strip().lower()
                branch = str(entry.get("relay_branch", "")).strip()
                commit = str(entry.get("relay_commit", "")).strip().lower()
                rpath = str(entry.get("relay_path", "")).strip()
                actual_sha = sha256_file(vp)
                if not _HEX64_RE.match(exp_sha) or exp_sha != actual_sha:
                    missing_or_reject.append(
                        f"{stage} provenance sha256 mismatch (actual={actual_sha[:16]}...)"
                    )
                if not branch or not _HEX_COMMIT_RE.match(commit) or not rpath:
                    missing_or_reject.append(
                        f"{stage} incomplete relay provenance (requires relay_branch, hex relay_commit >= 7, relay_path)"
                    )

    ledger = pbr / "release_docs" / "REVIEW_LEDGER.md"
    if ledger.is_file():
        ltxt = ledger.read_text(encoding="utf-8")
        m = re.search(r"Current Weakest Load-Bearing State:\*\*\s*\*\*`([^`]+)`\*\*", ltxt)
        if not m or m.group(1).strip() != "Outside reviewed":
            state_val = m.group(1).strip() if m else "unknown"
            missing_or_reject.append(f"REVIEW_LEDGER.md weakest state is `{state_val}` (not `Outside reviewed`)")
    else:
        missing_or_reject.append("REVIEW_LEDGER.md missing")

    if not missing_or_reject:
        return (
            True,
            "Stage 1 & Stage 2 outside-review verdicts are `ACCEPT` (0 blocking), "
            "cryptographically bound via `verdict_provenance.json`, and weakest state is `Outside reviewed`.",
        )
    return False, "; ".join(missing_or_reject) + "."


_PROTOCOL_B_PAPER_DISCHARGED_RE = re.compile(
    r"\*\*Mathematical Premises \(Protocol B Paper Proof\):\*\*\s*Discharged on paper\b"
)
_OPEN_MATH_PREMISE_CONTRADICTION_RE = re.compile(
    r"The unconditional(?: TREE\(3\))? vertex bound remains open"
    r"|(?:R2|E11-05)\s+premises\s+remain(?:s)?\s+open"
    r"|The length of the complete derivation has not been established",
    re.IGNORECASE,
)


def _check_open_mathematical_premises(repo_root: Path, closure_dir: Path) -> tuple[bool, str]:
    """Inspect `RESEARCH_STATUS.md` and `PROJECT.md` for declared open mathematical premises.

    Supports both:
      1. Edition 2 Protocol B paper discharge: when BOTH `PROJECT.md` and `RESEARCH_STATUS.md`
         explicitly declare `**Mathematical Premises (Protocol B Paper Proof):** Discharged on paper`
         with zero open-premise contradictions, this premise check clears (while Gate D still
         enforces `OPEN-CLOSED-ENDPOINT`, `OPEN-KERNEL-AUDIT`, and `OPEN-OUTSIDE-REVIEW`).
      2. Legacy/unaligned status docs: flags any open `R2` / `E11-05` mathematical premises
         or unaligned `Argued` declaration without Protocol B paper discharge.
    """
    proj = closure_dir / "protocol_b_release" / "release_docs" / "PROJECT.md"
    rs = repo_root / "RESEARCH_STATUS.md"
    ptxt = proj.read_text(encoding="utf-8") if proj.is_file() else None
    rtxt = rs.read_text(encoding="utf-8") if rs.is_file() else None

    if (
        ptxt is not None
        and rtxt is not None
        and _PROTOCOL_B_PAPER_DISCHARGED_RE.search(ptxt)
        and _PROTOCOL_B_PAPER_DISCHARGED_RE.search(rtxt)
        and not _OPEN_MATH_PREMISE_CONTRADICTION_RE.search(ptxt)
        and not _OPEN_MATH_PREMISE_CONTRADICTION_RE.search(rtxt)
    ):
        return (
            True,
            "Mathematical premises (R2 / E11-05) are declared discharged on paper under Edition 2 "
            "Protocol B (outside-review status tracked by OPEN-OUTSIDE-REVIEW; Protocol C Gate D "
            "closed Lean term tracked by OPEN-CLOSED-ENDPOINT).",
        )

    open_sources: list[str] = []
    if ptxt is not None:
        if (
            re.search(r"Weakest Load-Bearing Review State:\*\*\s*`Argued`", ptxt)
            or re.search(r"remain(?:s)?\s+open", ptxt, re.IGNORECASE)
            or _OPEN_MATH_PREMISE_CONTRADICTION_RE.search(ptxt)
        ):
            open_sources.append(
                "`PROJECT.md` still declares open mathematical premises (R2 / E11-05 / external boundary pins)"
            )
    if rtxt is not None:
        if re.search(
            r"\b(?:OPEN|remains open|remain open|not yet closed)\b", rtxt, re.IGNORECASE
        ) or _OPEN_MATH_PREMISE_CONTRADICTION_RE.search(rtxt):
            open_sources.append("`RESEARCH_STATUS.md` still records open R2 / E11-05 premises")
    if not open_sources:
        return True, "No open mathematical premises declared in `PROJECT.md` or `RESEARCH_STATUS.md`."
    return False, "; ".join(open_sources) + "."


def evaluate_gate_d(
    repo_root: Path,
    closure_dir: Path,
    gate_b: dict[str, Any],
    all_det_passed: bool,
    hard_passed: bool,
    kernel_endpoint_verifier: Callable[[Path], tuple[bool, str]] | None = None,
) -> dict[str, Any]:
    """Dynamically compute Gate D release readiness from actual repository state (`FABLE-004`).

    Strictly separates kernel certification (live Lean 4 type-checking + `#print axioms`
    on `FinalUnconditionalTree3Theorem.lean`) from administrative governance checks
    (`PROJECT.md`/`RESEARCH_STATUS.md` premises & Fable Stage 1/2 outside-review verdicts).
    """
    open_gates: list[dict[str, str]] = []

    ep_ok, ep_detail = _check_closed_endpoint_artifact(
        closure_dir,
        gate_b,
        kernel_endpoint_verifier=kernel_endpoint_verifier,
    )
    if not ep_ok:
        open_gates.append(
            {
                "id": "OPEN-CLOSED-ENDPOINT",
                "area": "Closed `exists_u_I_form` Proof Artifact (`rwLen <= tower 1000`)",
                "status": "OPEN",
                "detail": ep_detail,
            }
        )

    ka = gate_b.get("kernel_audit", {})
    ka_ok = bool(ka.get("requested")) and bool(ka.get("passed"))
    if ka_ok:
        ka_detail = "Full Lean 4 kernel axiom audit (`--run-kernel-audit`) executed and passed."
    elif ka.get("requested"):
        ka_detail = (
            "Full Lean 4 kernel axiom audit (`--run-kernel-audit`) ran and FAILED "
            f"(rc={ka.get('returncode', 'err')})."
        )
    else:
        ka_detail = (
            "Full Lean 4 kernel axiom audit was not executed (`--run-kernel-audit` omitted); "
            "lexical Gate B alone cannot certify `--strict-release` exit 0 (`FABLE-005`)."
        )
    if not ka_ok:
        open_gates.append(
            {
                "id": "OPEN-KERNEL-AUDIT",
                "area": "Full Lean 4 Kernel Axiom Audit (`--run-kernel-audit`)",
                "status": "OPEN",
                "detail": ka_detail,
            }
        )

    prem_ok, prem_detail = _check_open_mathematical_premises(repo_root, closure_dir)
    if not prem_ok:
        open_gates.append(
            {
                "id": "OPEN-MATHEMATICAL-PREMISES",
                "area": "Open `R2` / `E11-05` Mathematical Premises & External Boundary Pins",
                "status": "OPEN",
                "detail": prem_detail,
            }
        )

    rev_ok, rev_detail = _check_outside_review_verdicts(closure_dir)
    if not rev_ok:
        open_gates.append(
            {
                "id": "OPEN-OUTSIDE-REVIEW",
                "area": "Independent Outside Review (Fable Stage 1 & Stage 2) & `Outside reviewed` State",
                "status": "OPEN",
                "detail": rev_detail,
            }
        )

    release_ready = bool(all_det_passed and len(open_gates) == 0)
    return {
        "gate": "Gate D (Dynamic Release-Readiness Gate)",
        "deterministic_status": "GREEN" if all_det_passed else ("HARD-GREEN" if hard_passed else "RED"),
        "release_status": "READY" if release_ready else "OPEN",
        "release_ready": release_ready,
        "open_gate_count": len(open_gates),
        "open_gates": open_gates,
        "checks": {
            "closed_endpoint_artifact": {"passed": ep_ok, "detail": ep_detail},
            "kernel_axiom_audit_passed": {"passed": ka_ok, "detail": ka_detail},
            "mathematical_premises_closed": {"passed": prem_ok, "detail": prem_detail},
            "outside_review_accepted": {"passed": rev_ok, "detail": rev_detail},
        },
    }


def render_markdown(report: dict[str, Any]) -> str:
    ga = report["gate_a"]
    gb = report["gate_b"]
    gc = report["gate_c"]
    gd = report["gate_d"]
    hard_pass = report["hard_deterministic_gates_passed"]
    all_det_pass = report["deterministic_gates_passed"]
    trees_label = ", ".join(f"`{t}/`" for t in ga["audited_trees"])

    lines: list[str] = []
    lines.append("# Edition 2 Protocol B & C Release-Gate Audit Snapshot (`PB-GATE-25`)")
    lines.append("")
    lines.append(
        f"> **Honest Release-Readiness Summary:** Audited trees: {trees_label}. "
        "All deterministic static, workstation-path, internal-staging-ref, `__pycache__`, "
        "UTF-8 no-BOM, JSON, manifest, extractor-AST, and hardened Lean 4 forbidden-token/axiom-hash gates "
        f"(**Gates A1, A2, B, and C**) are **{'GREEN (PASS)' if all_det_pass else ('HARD-GREEN / A2-ADVISORY' if hard_pass else 'RED (FAIL)')}**. "
        + (
            "All dynamic Gate D release criteria are **READY (0 open blockers)**."
            if gd["release_ready"]
            else f"Dynamic Gate D detects **`{gd['open_gate_count']}` open release blocker(s)** (closed `exists_u_I_form` proof, open R2/E11-05 premises, and/or Stage 1/2 outside review)."
        )
    )
    lines.append("")
    lines.append("## 1. Deterministic Gate Scorecard")
    lines.append("")
    lines.append("| Gate | Status | Verified Metrics |")
    lines.append("|---|---|---|")
    per_tree_str = ", ".join(
        f"`{k}/`={v}" for k, v in ga["per_tree_text_files"].items()
    )
    lines.append(
        f"| **Gate A1** — Zero Workstation/URI Path Leaks & Zero `__pycache__` | "
        f"**{'PASS' if ga['hard_passed'] else 'FAIL'}** | "
        f"`{ga['text_files_scanned']}` text files scanned ({per_tree_str}); "
        f"`{ga['hard_leak_count']}` workstation/URI/agent-dir leaks; "
        f"`{ga['pycache_or_pyc_count']}` `__pycache__`/`.pyc` artifacts |"
    )
    lines.append(
        f"| **Gate A2** — Zero Internal Staging/Mirror/Macro Name Refs | "
        f"**{'PASS' if ga['internal_clone_passed'] else 'ADVISORY (OPEN)'}** | "
        f"`{ga['internal_clone_ref_count']}` legacy internal staging/mirror/macro refs across "
        f"`{len(ga['internal_clone_ref_files'])}` files |"
    )
    lines.append(
        f"| **Gate B** — Hardened Lean 4 Axiom, Statement-Hash & Forbidden-Token Gate | "
        f"**{'PASS' if gb['passed'] else 'FAIL'}** | "
        f"`{gb['lean_files_scanned']}` Lean files (`{gb['total_lines']:,}` lines, `{gb['total_theorems']:,}` theorem/lemma decls; "
        f"TB-A pure `Init`: `{gb['trust_boundary_a_count']}`, TB-B Mathlib: `{gb['trust_boundary_b_count']}`); "
        f"`{gb['forbidden_token_count']}` forbidden tokens (incl. `+native`); `{len(gb['axioms_found'])}` allowlisted published axioms "
        f"(`{gb['unexpected_axiom_count']}` unexpected, `{gb['axiom_statement_mismatch_count']}` statement-hash mismatches) |"
    )
    gc_extras: list[str] = []
    if gc["manuscript_manifest_check"]["checked"]:
        mc = gc["manuscript_manifest_check"]
        gc_extras.append(
            f"`manuscript/RELEASE_MANIFEST.json`: `{mc['verified_files']}/{mc['expected_files']}` exact bytes+SHA-256"
        )
    if gc.get("manuscript_pdf_ref_check", {}).get("checked"):
        pc = gc["manuscript_pdf_ref_check"]
        gc_extras.append(
            f"`manuscript/main.pdf` refs: `{pc['unresolved_citations']}` `[?]`, `{pc['unresolved_refs']}` `??` "
            f"({'PASS' if pc['passed'] else 'FAIL'}, via `{pc.get('extractor', '')}`)"
        )
    if gc["a2_extractor_ast_check"]["checked"]:
        ec = gc["a2_extractor_ast_check"]
        gc_extras.append(
            f"`a2_nat_bi_extractor.py` `{ec.get('getter_count', 0)}`-getter AST SHA-256 `{ec.get('actual_sha256', '')[:16]}...` "
            f"({'MATCH' if ec['passed'] else 'MISMATCH'})"
        )
    gc_extra_str = ("; " + "; ".join(gc_extras)) if gc_extras else ""
    lines.append(
        f"| **Gate C** — JSON, UTF-8 No-BOM, Manifest & Extractor AST Integrity | "
        f"**{'PASS' if gc['passed'] else 'FAIL'}** | "
        f"`{gc['bom_checked_files']}` source/doc/JSON files checked (`{gc['bom_error_count']}` UTF-8 BOMs); "
        f"`{gc['json_files_scanned']}` JSON files valid (`{gc['parse_error_count']}` parse errors); "
        f"`{gc['lean_sha256_count']}` Lean SHA-256 digests recorded{gc_extra_str} |"
    )
    gd_status_str = (
        "READY (0 blockers)"
        if gd["release_ready"]
        else f"OPEN ({gd['open_gate_count']} blockers)"
    )
    lines.append(
        f"| **Gate D** — Dynamic Public Release Readiness | "
        f"**{gd_status_str}** | "
        f"Deterministic gates **{'GREEN' if all_det_pass else ('HARD-GREEN' if hard_pass else 'RED')}**; "
        f"dynamically evaluated from repository state |"
    )
    lines.append("")

    if ga["hard_leaks"]:
        lines.append("### Gate A1 Hard Leak Findings")
        lines.append("")
        for item in ga["hard_leaks"]:
            lines.append(f"- `{item['file']}:{item['line']}` (`{item['kind']}`)")
        lines.append("")

    if ga["internal_clone_ref_files"]:
        lines.append("### Gate A2 Legacy Internal Staging/Mirror References")
        lines.append("")
        lines.append("| File | Reference Count |")
        lines.append("|---|---:|")
        for item in ga["internal_clone_ref_files"]:
            lines.append(f"| `{item['file']}` | {item['count']} |")
        lines.append("")

    if gb.get("forbidden_hits"):
        lines.append("### Gate B Forbidden Lean Tokens")
        lines.append("")
        for item in gb["forbidden_hits"]:
            lines.append(f"- `{item['file']}:{item['line']}`: `{item['token']}`")
        lines.append("")

    if gb.get("axiom_statement_mismatches"):
        lines.append("### Gate B Axiom Statement SHA-256 Mismatches")
        lines.append("")
        for item in gb["axiom_statement_mismatches"]:
            lines.append(
                f"- `{item['file']}:{item['line']}` `{item['axiom']}`: "
                f"actual=`{item['statement_sha256'][:16]}...` expected=`{(item['expected_statement_sha256'] or '')[:16]}...`"
            )
        lines.append("")

    if gc.get("bom_errors"):
        lines.append("### Gate C UTF-8 BOM Findings (Strip BOM Before Release)")
        lines.append("")
        for item in gc["bom_errors"]:
            lines.append(f"- `{item}`")
        lines.append("")

    lines.append("## 2. Complete Protocol C `axiom` Declaration & Statement-Hash Audit (Gate B)")
    lines.append("")
    lines.append(
        "Every non-comment `axiom` keyword across `closure/protocol_c_lean/ProtocolC/**/*.lean` "
        "(and `ProtocolC.lean`): zero FOM #271–#273 axioms, zero unpublished-notes axioms, "
        "zero project-specific axioms, and exact SHA-256 statement-hash verification (`FABLE-005`)."
    )
    lines.append("")
    lines.append("| File | Axiom Identifier | Statement SHA-256 (16-hex) | Allowlist & Statement-Hash Status |")
    lines.append("|---|---|---|---|")
    for ax in gb["axioms_found"]:
        ok_name = ax["axiom"] in ALLOWED_AXIOMS.get(ax["module"], set())
        ok_hash = bool(ax.get("statement_hash_match", False))
        status_str = (
            "ALLOWLISTED + STATEMENT HASH MATCH"
            if (ok_name and ok_hash)
            else ("STATEMENT HASH MISMATCH (FAIL)" if ok_name else "UNEXPECTED (FAIL)")
        )
        lines.append(
            f"| `{ax['file']}` | `{ax['axiom']}` | `{ax['statement_sha256'][:16]}` | **{status_str}** |"
        )
    lines.append("")

    lines.append("## 3. Deterministic SHA-256 Inventory of `closure/protocol_c_lean/` Modules (Gate C)")
    lines.append("")
    lines.append("| Module | Trust Boundary | Lines | Bytes | Thms | Axioms | SHA-256 (16-hex) |")
    lines.append("|---|---|---:|---:|---:|---:|---|")
    for m in gb["modules"]:
        lines.append(
            f"| `{m['file']}` | {m['trust_boundary']} | {m['lines']:,} | {m['bytes']:,} | "
            f"{m['theorems']} | {len(m['axioms'])} | `{m['sha256'][:16]}` |"
        )
    lines.append("")

    lines.append("## 4. Gate D — Dynamic Release-Readiness Checklist (GREEN vs. OPEN)")
    lines.append("")
    lines.append("### 4.1 Deterministic Static & Formal Gates")
    lines.append("")
    lines.append(
        f"- [{'x' if ga['hard_passed'] else ' '}] **Gate A1:** `{ga['hard_leak_count']}` workstation/URI/agent-dir "
        f"leaks and `{ga['pycache_or_pyc_count']}` `__pycache__`/`.pyc` artifacts across `{ga['text_files_scanned']}` text files ({trees_label})."
    )
    lines.append(
        f"- [{'x' if ga['internal_clone_passed'] else ' '}] **Gate A2:** "
        f"`{ga['internal_clone_ref_count']}` legacy internal staging/mirror/macro refs across "
        f"`{len(ga['internal_clone_ref_files'])}` files."
    )
    lines.append(
        f"- [{'x' if gb['passed'] else ' '}] **Gate B:** `{gb['forbidden_token_count']}` forbidden Lean tokens "
        f"(`sorry`/`admit`/`native_decide`/`+native`/`native := true`/`bv_decide`/`unsafe`/`implemented_by`/`extern`/`ofReduceBool`/`trustCompiler`/`addDecl`/`run_cmd`/`run_meta`/`elab_rules`/`initialize`/`builtin_initialize`); "
        f"`{len(gb['axioms_found'])}` allowlisted peer-reviewed published axioms (`{gb['unexpected_axiom_count']}` unexpected, "
        f"`{gb['axiom_statement_mismatch_count']}` statement-hash mismatches)."
    )
    lines.append(
        f"- [{'x' if gc['passed'] else ' '}] **Gate C:** `{gc['bom_error_count']}` UTF-8 BOMs across "
        f"`{gc['bom_checked_files']}` files; `{gc['json_files_scanned']}/{gc['json_files_scanned']}` strict JSON files valid; "
        f"`{gc['lean_sha256_count']}` Lean SHA-256 digests recorded"
        + (f"{gc_extra_str}." if gc_extra_str else ".")
    )
    lines.append("")
    lines.append("### 4.2 Dynamic Gate D Release Blockers")
    lines.append("")
    if gd["open_gates"]:
        lines.append("| Gate ID | Area | Status | Dynamically Detected Scope |")
        lines.append("|---|---|---|---|")
        for item in gd["open_gates"]:
            lines.append(f"| **`{item['id']}`** | {item['area']} | **{item['status']}** | {item['detail']} |")
    else:
        lines.append("- [x] **ZERO open Gate D blockers detected.**")
    lines.append("")
    lines.append("## 5. Reproducible Commands")
    lines.append("")
    lines.append("```sh")
    lines.append("# Default closure-only audit (backward-compatible):")
    lines.append("PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_b_release/verify_protocol_c_release_gate.py --repo-root . --audit-only")
    lines.append("")
    lines.append("# Full 3-tree Neon audit (closure/ + neon_tracks/ + manuscript/, manifest + A2 16-getter AST):")
    lines.append("PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_b_release/verify_protocol_c_release_gate.py --repo-root . --audit-only --full-neon-trees")
    lines.append("")
    lines.append("# Strict pre-release mode (dynamically exits 0 iff Gate D has 0 open blockers, else 2):")
    lines.append("PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_b_release/verify_protocol_c_release_gate.py --repo-root . --full-neon-trees --strict-release")
    lines.append("```")
    lines.append("")
    return "\n".join(lines)


def main(
    argv: list[str] | None = None,
    kernel_endpoint_verifier: Callable[[Path], tuple[bool, str]] | None = None,
    kernel_audit_verifier: Callable[[Path], dict[str, Any]] | None = None,
) -> int:
    parser = argparse.ArgumentParser(
        description="Edition 2 Protocol B & C Automated Release-Gate Auditor (read-only)."
    )
    parser.add_argument(
        "--repo-root",
        default=None,
        help="Repository root containing closure/ (defaults to ../../.. relative to this script).",
    )
    parser.add_argument(
        "--full-neon-trees",
        action="store_true",
        help="Audit ALL THREE Neon-owned trees (closure/, neon_tracks/, manuscript/), manifest digests, and A2 16-getter AST pin.",
    )
    parser.add_argument(
        "--audit-only",
        action="store_true",
        help="Exit 0 when hard deterministic Gates A1, B, and C pass (reporting Gate A2 & Gate D honestly).",
    )
    parser.add_argument(
        "--strict-release",
        action="store_true",
        help="Enforce Gate A2 as hard-fail (exit 1) and exit 2 iff dynamic Gate D detects open blockers (0 when ready).",
    )
    parser.add_argument(
        "--run-kernel-audit",
        action="store_true",
        help="Additionally invoke `verify_lean_suite.py --verify-all --allow-legacy-n4` inside Gate B.",
    )
    parser.add_argument(
        "--json-out",
        default=None,
        help="Optional path to write full machine-readable JSON audit report (UTF-8 no BOM).",
    )
    parser.add_argument(
        "--markdown-out",
        default=None,
        help="Optional path to write Markdown gate snapshot (UTF-8 no BOM).",
    )
    args = parser.parse_args(argv)

    repo_root = resolve_repo_root(args.repo_root)
    closure_dir = locate_closure_dir(repo_root)
    trees = resolve_audit_trees(repo_root, closure_dir, args.full_neon_trees)
    all_files, cache_artifacts = walk_tree_files(trees)

    gate_a = run_gate_a(trees, all_files, cache_artifacts)
    gate_b = run_gate_b(
        closure_dir,
        run_kernel_audit=bool(args.run_kernel_audit),
        kernel_audit_verifier=kernel_audit_verifier,
    )
    gate_c = run_gate_c(trees, all_files, gate_b, args.full_neon_trees)
    hard_passed = bool(gate_a["hard_passed"] and gate_b["passed"] and gate_c["passed"])
    all_det_passed = bool(gate_a["passed"] and gate_b["passed"] and gate_c["passed"])
    gate_d = evaluate_gate_d(
        repo_root,
        closure_dir,
        gate_b,
        all_det_passed,
        hard_passed,
        kernel_endpoint_verifier=kernel_endpoint_verifier,
    )

    report: dict[str, Any] = {
        "schema_version": "protocol_c_release_gate_v3",
        "full_neon_trees": bool(args.full_neon_trees),
        "hard_deterministic_gates_passed": hard_passed,
        "deterministic_gates_passed": all_det_passed,
        "full_release_ready": bool(gate_d["release_ready"]),
        "gate_a": gate_a,
        "gate_b": gate_b,
        "gate_c": gate_c,
        "gate_d": gate_d,
    }

    md_text = render_markdown(report)

    if args.json_out:
        out_p = Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if args.markdown_out:
        out_p = Path(args.markdown_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(md_text, encoding="utf-8")

    print(
        f"Gate A1 (Workstation/URI Leaks & __pycache__): {'PASS' if gate_a['hard_passed'] else 'FAIL'} "
        f"(trees={gate_a['audited_trees']}, files={gate_a['text_files_scanned']}, "
        f"hard_leaks={gate_a['hard_leak_count']}, cache={gate_a['pycache_or_pyc_count']})"
    )
    print(
        f"Gate A2 (Internal Staging/Mirror/Macro Refs): {'PASS' if gate_a['internal_clone_passed'] else 'ADVISORY'} "
        f"(refs={gate_a['internal_clone_ref_count']}, files={len(gate_a['internal_clone_ref_files'])})"
    )
    print(
        f"Gate B (Lean Axioms, Statement-Hash & Tokens): {'PASS' if gate_b['passed'] else 'FAIL'} "
        f"(lean_files={gate_b['lean_files_scanned']}, lines={gate_b['total_lines']}, "
        f"thms={gate_b['total_theorems']}, TB-A={gate_b['trust_boundary_a_count']}, "
        f"TB-B={gate_b['trust_boundary_b_count']}, forbidden={gate_b['forbidden_token_count']}, "
        f"axioms={len(gate_b['axioms_found'])}, unexpected_axioms={gate_b['unexpected_axiom_count']}, "
        f"stmt_hash_mismatch={gate_b['axiom_statement_mismatch_count']})"
    )
    gc_msg = (
        f"Gate C (JSON, BOM, Manifest & AST): {'PASS' if gate_c['passed'] else 'FAIL'} "
        f"(bom_checked={gate_c['bom_checked_files']}, bom={gate_c['bom_error_count']}, "
        f"json_files={gate_c['json_files_scanned']}, parse_err={gate_c['parse_error_count']}, "
        f"lean_digests={gate_c['lean_sha256_count']}"
    )
    if gate_c["manuscript_manifest_check"]["checked"]:
        mc = gate_c["manuscript_manifest_check"]
        gc_msg += f", manifest={mc['verified_files']}/{mc['expected_files']}"
    if gate_c.get("manuscript_pdf_ref_check", {}).get("checked"):
        pc = gate_c["manuscript_pdf_ref_check"]
        gc_msg += (
            f", pdf_refs={'OK' if pc['passed'] else 'FAIL'}"
            f"({pc['unresolved_citations']}[?],{pc['unresolved_refs']}??)"
        )
    if gate_c["a2_extractor_ast_check"]["checked"]:
        ec = gate_c["a2_extractor_ast_check"]
        gc_msg += (
            f", a2_16getter_ast={'MATCH' if ec['passed'] else 'FAIL'}"
            f"({ec.get('actual_sha256', '')[:8]})"
        )
    gc_msg += ")"
    print(gc_msg)
    print(
        f"Gate D (Dynamic Release Readiness): {gate_d['release_status']} "
        f"({gate_d['open_gate_count']} dynamically detected blocker(s))"
    )

    if not hard_passed:
        return 1
    if args.audit_only:
        return 0
    if not gate_a["internal_clone_passed"]:
        return 1
    if args.strict_release:
        return 0 if gate_d["open_gate_count"] == 0 else 2
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
