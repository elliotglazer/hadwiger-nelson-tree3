"""Fast repo-wide CI hygiene gate for all closure/ shards and Protocol C Lean modules.

Checks:
  1. Zero hardcoded local workstation paths across all text artifacts (.py, .lean, .md, .json, .toml).
  2. Zero `__pycache__` directories or `.pyc` files anywhere under `closure/`.
  3. Zero `sorry`, `admit`, `native_decide`, or `unsafe` tokens in non-comment Lean code
     across `closure/protocol_c_lean/ProtocolC/*.lean`.
  4. Strict UTF-8 (NO BOM, RFC 8259 compliant) JSON validity across all `.json` files under `closure/`.

Strictly read-only. Exits 0 on clean pass, 1 if any hygiene check fails.
"""
from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent

# Match hardcoded local workstation/URI paths without embedding raw user strings
HARDCODED_PATH_RE = re.compile(
    r"file:" + r"///|[A-Za-z]:\\Users\\|\." + "gemini" + r"\\|\." + "gemini" + r"/|" + r"\." + "gemini" + r"\b",
    re.IGNORECASE,
)
LEAN_FORBIDDEN_RE = re.compile(r"\b(sorry|admit|native_decide|unsafe)\b")
TEXT_SUFFIXES = {".py", ".lean", ".md", ".json", ".toml"}
SKIP_DIRS = {".lake", ".git", "node_modules"}


def find_closure_dir(cli_path: str | None) -> Path:
    if cli_path:
        p = Path(cli_path).resolve()
        if p.is_dir():
            return p
        raise FileNotFoundError(f"Specified --closure-dir does not exist: {p}")
    for base in [HERE, *HERE.parents]:
        for cand in (base / "closure",):
            if cand.is_dir() and (cand / "protocol_c_lean").is_dir():
                return cand.resolve()
    raise FileNotFoundError("Could not locate closure/ directory; pass --closure-dir <path>.")


def strip_lean_comments(src: str) -> str:
    """Remove Lean block comments `/- ... -/` (nested) and line comments `-- ...`."""
    out: list[str] = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j < 0:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            elif src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def audit_closure(closure_dir: Path) -> dict:
    path_leaks: list[dict] = []
    pycache_hits: list[str] = []
    lean_forbidden: list[dict] = []
    json_errors: list[dict] = []
    json_bom_files: list[str] = []

    counts = {
        "text_files_scanned": 0,
        "json_files_checked": 0,
        "lean_files_checked": 0,
    }

    for p in sorted(closure_dir.rglob("*")):
        rel_parts = p.relative_to(closure_dir).parts
        if any(part in SKIP_DIRS for part in rel_parts):
            continue
        if p.is_dir():
            if p.name == "__pycache__":
                pycache_hits.append(str(p.relative_to(closure_dir)).replace("\\", "/"))
            continue
        if p.suffix == ".pyc":
            pycache_hits.append(str(p.relative_to(closure_dir)).replace("\\", "/"))
            continue

        rel_str = str(p.relative_to(closure_dir)).replace("\\", "/")

        # 1. Strict JSON check (UTF-8 no BOM + json.loads)
        if p.suffix == ".json":
            counts["json_files_checked"] += 1
            raw = p.read_bytes()
            if raw.startswith(b"\xef\xbb\xbf"):
                json_bom_files.append(rel_str)
            try:
                json.loads(raw.decode("utf-8"))
            except Exception as exc:
                json_errors.append({"file": rel_str, "error": str(exc)})

        # 2. Hardcoded local path scan (skip huge > 5 MB generated head/price blobs for speed)
        if p.suffix in TEXT_SUFFIXES and p.stat().st_size <= 5_000_000:
            counts["text_files_scanned"] += 1
            txt = p.read_text(encoding="utf-8", errors="ignore")
            matches = HARDCODED_PATH_RE.findall(txt)
            if matches:
                path_leaks.append({
                    "file": rel_str,
                    "count": len(matches),
                    "tokens": sorted(set(matches)),
                })

        # 3. Lean forbidden token scan on protocol_c_lean/ProtocolC/*.lean
        if (
            p.suffix == ".lean"
            and len(rel_parts) >= 3
            and rel_parts[0] == "protocol_c_lean"
            and rel_parts[1] == "ProtocolC"
        ):
            counts["lean_files_checked"] += 1
            txt = p.read_text(encoding="utf-8")
            stripped = strip_lean_comments(txt)
            bad_lines = []
            for lineno, line in enumerate(stripped.splitlines(), 1):
                m = LEAN_FORBIDDEN_RE.findall(line)
                if m:
                    bad_lines.append({"line": lineno, "tokens": m})
            if bad_lines:
                lean_forbidden.append({"file": rel_str, "hits": bad_lines})

    passed = (
        not path_leaks
        and not pycache_hits
        and not lean_forbidden
        and not json_errors
        and not json_bom_files
    )
    return {
        "passed": passed,
        "counts": counts,
        "path_leaks": path_leaks,
        "pycache_hits": pycache_hits,
        "lean_forbidden": lean_forbidden,
        "json_errors": json_errors,
        "json_bom_files": json_bom_files,
    }


def main() -> None:
    ap = argparse.ArgumentParser(description="Repo-wide closure/ CI hygiene gate")
    ap.add_argument("--closure-dir", default=None, help="Path to closure/ directory")
    args = ap.parse_args()

    closure_dir = find_closure_dir(args.closure_dir)
    result = audit_closure(closure_dir)
    print(json.dumps(result, indent=2), flush=True)
    if not result["passed"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
