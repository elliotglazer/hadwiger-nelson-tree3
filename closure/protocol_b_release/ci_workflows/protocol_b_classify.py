"""Protocol B (Edition 2) Deterministic Change Classifier (`PB-GATE-05`).

Classifies a Pull Request change scope strictly from untrusted file-list and/or
unified-diff data into one of the three Edition 2 Protocol B classes:

  1. `editorial`            — Strictly non-mathematical typos/navigation/docs outside
                              mathematical, Lean, checker, governance, and CI paths,
                              AND (when a diff is supplied) verified to contain zero
                              changes to theorems, bounds, constants, status claims,
                              or citations.
  2. `local_mathematical`   — Changes to manuscript sections, Lean proofs, Python
                              checkers, JSON receipts, or any uncertain/unknown file.
  3. `new_result_or_route`  — Changes to target statements, governance/assumption
                              registries, published-theorem axiom modules, release
                              manifests, CI workflows, or diffs introducing/modifying
                              Lean `axiom` declarations, `\\bibitem` entries, or
                              headline theorem/abstract statements.

Security & Conservatism Invariants (Edition 2 Protocol_B.md):
  - Reads changed-file lists and unified diffs strictly as UNTRUSTED DATA; NEVER
    imports, executes, or evaluates PR code.
  - Stricter class ALWAYS wins (`new_result_or_route` > `local_mathematical` > `editorial`).
  - Whenever uncertain (empty file list, unknown/binary extension, unparseable diff,
    or mathematical/status token inside an editorial doc diff), defaults conservatively
    to the stricter class (never `editorial`).

Usage:
  PYTHONDONTWRITEBYTECODE=1 python3 -B protocol_b_classify.py --files README.md
  PYTHONDONTWRITEBYTECODE=1 python3 -B protocol_b_classify.py --files-json pr_files.json --diff-file pr.diff
  PYTHONDONTWRITEBYTECODE=1 python3 -B protocol_b_classify.py --diff-file pr.diff --github-output "$GITHUB_OUTPUT"
"""
from __future__ import annotations

import argparse
import json
import re
import subprocess
import sys
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

CLASS_PRECEDENCE = {
    "editorial": 0,
    "local_mathematical": 1,
    "new_result_or_route": 2,
}

REQUIRED_GATE_BY_CLASS = {
    "editorial": "author_declaration_only",
    "local_mathematical": "cross_family_two_reviewer_unanimity",
    "new_result_or_route": "cross_family_two_reviewer_unanimity_plus_milestone_audit",
}

# Any path matching these markers escalates immediately to `new_result_or_route`.
STRICT_ROUTE_MARKERS = (
    "PROJECT.md",
    "RESEARCH_STATUS.md",
    "REVIEW_LEDGER.md",
    "PROTOCOL_C_ASSUMPTIONS.md",
    "PROTOCOL_B_C_GOVERNANCE_DRAFT.md",
    "PublishedAssumptions.lean",
    "MainTheorem.lean",
    "StandardMathlibStatement.lean",
    "PureIntegration.lean",
    "ThreeLetterCombBridge.lean",
    "FriedmanBridge.lean",
    "RELEASE_MANIFEST.json",
    ".github/workflows/",
    "ci_workflows/",
    "prompts/protocol_b_reviewer",
)

# Paths under these prefixes are always at least `local_mathematical`.
MATH_PREFIXES = (
    "manuscript/",
    "closure/",
    "neon_tracks/",
    "unit-distance-cutoff/",
)

# File extensions that are always at least `local_mathematical`.
MATH_SUFFIXES = (
    ".lean",
    ".py",
    ".tex",
    ".bib",
    ".json",
    ".toml",
    ".yml",
    ".yaml",
    ".sh",
    ".ps1",
    ".bat",
    ".cmd",
)

# Explicit safe editorial-only filenames/extensions (still checked against diff content).
EDITORIAL_SAFE_EXACT = {
    "README.md",
    "LICENSE",
    "LICENSE.md",
    "CHANGELOG.md",
    "CONTRIBUTING.md",
    "CITATION.cff",
    ".gitignore",
    ".gitattributes",
}
EDITORIAL_SAFE_SUFFIXES = (".md", ".txt")

# Diff line patterns on added/removed lines that escalate to `new_result_or_route`.
DIFF_ROUTE_ESCALATION_RES = [
    ("lean_axiom_decl", re.compile(r"^[+-][ \t]*(?:(?:private|protected|noncomputable|unsafe)\s+)*axiom\b")),
    ("bib_entry_edit", re.compile(r"^[+-].*\\bibitem\{")),
    ("abstract_edit", re.compile(r"^[+-].*\\begin\{abstract\}|^[+-].*\\end\{abstract\}")),
    ("headline_theorem_edit", re.compile(r"^[+-].*\bTheorem\s+8\.[45]\b|^[+-].*\\label\{thm:f[34]_")),
    ("trust_boundary_edit", re.compile(r"^[+-].*\bTrust Boundary\b|^[+-].*\bPA-0[12]\b")),
]

# Diff line patterns that forbid classifying an otherwise editorial doc as `editorial`.
DIFF_MATH_OR_STATUS_RES = [
    ("tree3_or_bound_edit", re.compile(r"^[+-].*(?:\bTREE\(3\)|\bATR_0\b|\bACA_0\b|\bPi\^1_2|\be_\{?\d+\}?|\b2\^\d+)")),
    ("protocol_status_edit", re.compile(r"^[+-].*(?:\bOutside reviewed\b|\bSame-family reviewed\b|\bUNCONDITIONAL\b|\bFORMALLY CLOSED\b|\bCLOSED\b)")),
    ("math_claim_edit", re.compile(r"^[+-].*(?:\\begin\{theorem\}|\\begin\{lemma\}|\*\*Theorem\s|\*\*Lemma\s|\\le\b|<=|>=)")),
]

DIFF_FILE_HEADER_RE = re.compile(r"^(?:\+\+\+ b/|diff --git a/\S+ b/)(.+)$")


def _escalate(current: str, candidate: str) -> str:
    if CLASS_PRECEDENCE[candidate] > CLASS_PRECEDENCE[current]:
        return candidate
    return current


def normalize_rel_path(path_str: str) -> str:
    cleaned = path_str.strip().replace("\\", "/")
    while cleaned.startswith("./"):
        cleaned = cleaned[2:]
    return cleaned


def extract_files_from_diff(diff_text: str) -> tuple[list[str], bool]:
    """Extract changed relative file paths from a unified diff (untrusted text).

    Returns (sorted_unique_files, parsed_cleanly).
    """
    files: set[str] = set()
    saw_header = False
    for raw_line in diff_text.splitlines():
        m = DIFF_FILE_HEADER_RE.match(raw_line)
        if m:
            saw_header = True
            cand = m.group(1).strip()
            if cand != "/dev/null":
                files.add(normalize_rel_path(cand))
    if diff_text.strip() and not saw_header:
        return [], False
    return sorted(files), True


def scan_diff_for_escalations(diff_text: str) -> list[tuple[str, str]]:
    """Scan added/removed unified-diff lines for mathematical or route-level edits."""
    hits: list[tuple[str, str]] = []
    for raw_line in diff_text.splitlines():
        if raw_line.startswith(("+++", "---", "@@")):
            continue
        if not raw_line.startswith(("+", "-")):
            continue
        for label, rx in DIFF_ROUTE_ESCALATION_RES:
            if rx.search(raw_line):
                hits.append(("new_result_or_route", f"diff:{label}"))
        for label, rx in DIFF_MATH_OR_STATUS_RES:
            if rx.search(raw_line):
                hits.append(("local_mathematical", f"diff:{label}"))
    return hits


def classify_change(
    files: list[str] | None = None,
    diff_text: str | None = None,
) -> dict[str, Any]:
    """Deterministically classify a PR into `editorial`, `local_mathematical`, or `new_result_or_route`."""
    reasons: list[str] = []
    normalized_files: list[str] = []
    seen: set[str] = set()

    if files:
        for fn in files:
            nf = normalize_rel_path(fn)
            if nf and nf not in seen:
                seen.add(nf)
                normalized_files.append(nf)

    diff_parsed_ok = True
    if diff_text is not None:
        diff_files, diff_parsed_ok = extract_files_from_diff(diff_text)
        for nf in diff_files:
            if nf and nf not in seen:
                seen.add(nf)
                normalized_files.append(nf)

    change_class = "editorial"

    if not diff_parsed_ok:
        change_class = _escalate(change_class, "local_mathematical")
        reasons.append("conservative_fallback:unparseable_or_non_unified_diff")

    if not normalized_files:
        change_class = _escalate(change_class, "local_mathematical")
        reasons.append("conservative_fallback:empty_file_list")

    for fn in normalized_files:
        lower_fn = fn.lower()
        if any(marker.lower() in lower_fn for marker in STRICT_ROUTE_MARKERS):
            change_class = _escalate(change_class, "new_result_or_route")
            reasons.append(f"route_marker:{fn}")
            continue
        if fn.startswith(MATH_PREFIXES):
            change_class = _escalate(change_class, "local_mathematical")
            reasons.append(f"math_prefix:{fn}")
            continue
        if lower_fn.endswith(MATH_SUFFIXES):
            change_class = _escalate(change_class, "local_mathematical")
            reasons.append(f"math_suffix:{fn}")
            continue
        if fn in EDITORIAL_SAFE_EXACT or lower_fn.endswith(EDITORIAL_SAFE_SUFFIXES):
            continue
        # Unknown or binary file extension: stricter class applies.
        change_class = _escalate(change_class, "local_mathematical")
        reasons.append(f"conservative_unknown_file:{fn}")

    if diff_text:
        for target_class, reason in scan_diff_for_escalations(diff_text):
            change_class = _escalate(change_class, target_class)
            if reason not in reasons:
                reasons.append(reason)

    if not reasons:
        reasons.append("verified_editorial_only")

    return {
        "schema_version": "protocol_b_classify_v1",
        "change_class": change_class,
        "required_review_gate": REQUIRED_GATE_BY_CLASS[change_class],
        "files_analyzed": normalized_files,
        "file_count": len(normalized_files),
        "reasons": reasons,
    }


def load_files_from_json(path: Path) -> list[str]:
    data = json.loads(path.read_text(encoding="utf-8"))
    if isinstance(data, list):
        out: list[str] = []
        for item in data:
            if isinstance(item, str):
                out.append(item)
            elif isinstance(item, dict) and "filename" in item:
                out.append(str(item["filename"]))
        return out
    raise ValueError("files-json must be a JSON list of filenames or GitHub PR file objects")


def load_git_range(repo_root: Path, git_range: str) -> tuple[list[str], str]:
    files_out = subprocess.check_output(
        ["git", "-C", str(repo_root), "diff", "--name-only", git_range],
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    diff_out = subprocess.check_output(
        ["git", "-C", str(repo_root), "diff", "--unified=3", git_range],
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    files = [line.strip() for line in files_out.splitlines() if line.strip()]
    return files, diff_out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Edition 2 Protocol B deterministic PR change classifier (untrusted-data safe)."
    )
    parser.add_argument(
        "--files",
        nargs="*",
        default=None,
        help="Explicit list of changed relative file paths.",
    )
    parser.add_argument(
        "--files-json",
        default=None,
        help="Path to JSON file containing filenames or GitHub pulls/<n>/files objects.",
    )
    parser.add_argument(
        "--diff-file",
        default=None,
        help="Optional path to untrusted unified PR diff text.",
    )
    parser.add_argument(
        "--git-range",
        default=None,
        help="Optional git diff range (e.g. origin/main...HEAD) read read-only.",
    )
    parser.add_argument(
        "--repo-root",
        default=".",
        help="Repository root used with --git-range.",
    )
    parser.add_argument(
        "--json-out",
        default=None,
        help="Optional path to write classification JSON output (UTF-8 no BOM).",
    )
    parser.add_argument(
        "--github-output",
        default=None,
        help="Optional GitHub Actions GITHUB_OUTPUT file to append change_class=...",
    )
    args = parser.parse_args(argv)

    files: list[str] = []
    diff_text: str | None = None

    if args.files:
        files.extend(args.files)
    if args.files_json:
        try:
            files.extend(load_files_from_json(Path(args.files_json)))
        except Exception:  # noqa: BLE001
            # Fail conservatively to local_mathematical if untrusted metadata cannot parse
            diff_text = "MALFORMED_FILES_JSON"
    if args.diff_file:
        diff_text = Path(args.diff_file).read_text(encoding="utf-8", errors="replace")
    if args.git_range:
        g_files, g_diff = load_git_range(Path(args.repo_root).resolve(), args.git_range)
        files.extend(g_files)
        diff_text = g_diff if diff_text is None else (diff_text + "\n" + g_diff)

    result = classify_change(files=files, diff_text=diff_text)
    payload = json.dumps(result, indent=2) + "\n"

    if args.json_out:
        out_p = Path(args.json_out)
        out_p.parent.mkdir(parents=True, exist_ok=True)
        out_p.write_text(payload, encoding="utf-8")

    if args.github_output:
        with Path(args.github_output).open("a", encoding="utf-8") as fh:
            fh.write(f"change_class={result['change_class']}\n")
            fh.write(f"required_review_gate={result['required_review_gate']}\n")

    print(payload, end="")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
