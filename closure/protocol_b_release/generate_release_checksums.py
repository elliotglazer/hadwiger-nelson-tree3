"""Deterministic SHA-256 Release Checksum Generator & Verifier (`PB-GATE-06`).

Pure Python stdlib tool generating and verifying canonical `sha256sum`-compatible
checksum manifests (`<64-hex-sha256>  <posix-relative-path>`) across all tracked
text, Lean, JSON, LaTeX, and PDF release artifacts in `closure/`, `neon_tracks/`,
and `manuscript/`.

Design Invariants:
  - Strictly read-only on repository source files (zero writes inside the repo
    unless the caller explicitly passes an `--output` path).
  - Canonical sorted POSIX relative paths (zero workstation paths, zero absolute
    paths, zero `__pycache__`, `.pyc`, `.lake`, or `.git` artifacts).
  - Strict UTF-8 without BOM output.
  - Verifies exact file-set parity (detects modified, missing, AND unexpected
    untracked extra files when `--strict-extra` is set).

Usage:
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_b_release/generate_release_checksums.py \
      --repo-root . --generate --output /tmp/RELEASE_SHA256SUMS.txt

  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_b_release/generate_release_checksums.py \
      --repo-root . --verify /tmp/RELEASE_SHA256SUMS.txt
"""
from __future__ import annotations

import argparse
import hashlib
import os
import re
import sys
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

DEFAULT_TREES = ("closure", "neon_tracks", "manuscript")
SKIP_DIRS = {".git", ".lake", "__pycache__", "node_modules"}
INCLUDED_SUFFIXES = {
    ".py",
    ".lean",
    ".json",
    ".md",
    ".tex",
    ".bib",
    ".pdf",
    ".yml",
    ".yaml",
    ".toml",
    ".txt",
}
INCLUDED_EXACT_NAMES = {
    ".gitattributes",
    "lean-toolchain",
    "LICENSE",
}

SHA256SUM_LINE_RE = re.compile(r"^([0-9a-f]{64})  (.+)$")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def collect_release_files(
    repo_root: Path,
    trees: tuple[str, ...] = DEFAULT_TREES,
    exclude_rel: set[str] | None = None,
) -> list[tuple[str, Path]]:
    """Collect canonical sorted (posix_rel_path, absolute_path) pairs across trees."""
    excluded = exclude_rel or set()
    collected: list[tuple[str, Path]] = []

    for tree_name in trees:
        tree_dir = (repo_root / tree_name).resolve()
        if not tree_dir.is_dir():
            raise FileNotFoundError(
                f"Required release tree '{tree_name}/' not found under repo root {repo_root.name}"
            )
        for root, dirs, filenames in os.walk(tree_dir):
            root_path = Path(root)
            dirs[:] = sorted(d for d in dirs if d not in SKIP_DIRS)
            for fn in sorted(filenames):
                fp = root_path / fn
                if fp.suffix.lower() == ".pyc":
                    continue
                if fp.suffix.lower() not in INCLUDED_SUFFIXES and fn not in INCLUDED_EXACT_NAMES:
                    continue
                rel = f"{tree_name}/{fp.relative_to(tree_dir).as_posix()}"
                if rel in excluded:
                    continue
                collected.append((rel, fp))

    collected.sort(key=lambda item: item[0])
    return collected


def generate_checksum_lines(
    repo_root: Path,
    trees: tuple[str, ...] = DEFAULT_TREES,
    exclude_rel: set[str] | None = None,
) -> list[str]:
    files = collect_release_files(repo_root, trees=trees, exclude_rel=exclude_rel)
    return [f"{sha256_file(fp)}  {rel}" for rel, fp in files]


def parse_checksum_manifest(text: str) -> dict[str, str]:
    entries: dict[str, str] = {}
    for lineno, raw_line in enumerate(text.splitlines(), 1):
        line = raw_line.strip()
        if not line or line.startswith("#"):
            continue
        m = SHA256SUM_LINE_RE.match(raw_line.rstrip("\r\n"))
        if not m:
            raise ValueError(f"Malformed sha256sum line {lineno}: {raw_line!r}")
        digest, rel = m.group(1), m.group(2)
        if rel in entries:
            raise ValueError(f"Duplicate path in checksum manifest at line {lineno}: {rel}")
        if rel.startswith("/") or "\\" in rel or ".." in rel.split("/"):
            raise ValueError(f"Non-canonical or unsafe relative path at line {lineno}: {rel}")
        entries[rel] = digest
    return entries


def verify_checksums(
    repo_root: Path,
    manifest_text: str,
    trees: tuple[str, ...] = DEFAULT_TREES,
    strict_extra: bool = False,
) -> dict[str, Any]:
    expected = parse_checksum_manifest(manifest_text)
    verified = 0
    missing: list[str] = []
    mismatched: list[dict[str, str]] = []

    for rel, exp_sha in sorted(expected.items()):
        fp = repo_root / Path(rel)
        if not fp.is_file():
            missing.append(rel)
            continue
        actual_sha = sha256_file(fp)
        if actual_sha != exp_sha:
            mismatched.append({"path": rel, "expected": exp_sha, "actual": actual_sha})
        else:
            verified += 1

    extra: list[str] = []
    if strict_extra:
        current = {rel for rel, _ in collect_release_files(repo_root, trees=trees)}
        extra = sorted(current - set(expected))

    passed = (len(expected) > 0) and (not missing) and (not mismatched) and (not extra)
    return {
        "passed": passed,
        "expected_count": len(expected),
        "verified_count": verified,
        "missing_count": len(missing),
        "missing": missing[:50],
        "mismatched_count": len(mismatched),
        "mismatched": mismatched[:50],
        "extra_count": len(extra),
        "extra": extra[:50],
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministic SHA-256 release checksum generator and verifier (read-only on repo)."
    )
    parser.add_argument(
        "--repo-root",
        required=True,
        help="Path to repository root containing closure/, neon_tracks/, and manuscript/.",
    )
    parser.add_argument(
        "--trees",
        nargs="+",
        default=list(DEFAULT_TREES),
        help="Subtrees to include (default: closure neon_tracks manuscript).",
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--generate",
        action="store_true",
        help="Generate canonical sorted sha256sum manifest.",
    )
    mode.add_argument(
        "--verify",
        metavar="MANIFEST_PATH",
        help="Verify repository files against an existing sha256sum manifest.",
    )
    parser.add_argument(
        "--output",
        default=None,
        help="Output path for --generate (defaults to stdout; written UTF-8 no BOM).",
    )
    parser.add_argument(
        "--strict-extra",
        action="store_true",
        help="With --verify, fail if any tracked artifact exists outside the manifest.",
    )
    args = parser.parse_args(argv)

    repo_root = Path(args.repo_root).resolve()
    trees = tuple(args.trees)

    if args.generate:
        exclude_rel: set[str] = set()
        if args.output:
            out_p = Path(args.output).resolve()
            try:
                exclude_rel.add(out_p.relative_to(repo_root).as_posix())
            except ValueError:
                pass
        lines = generate_checksum_lines(repo_root, trees=trees, exclude_rel=exclude_rel)
        payload = "\n".join(lines) + "\n"
        if args.output:
            out_p = Path(args.output)
            out_p.parent.mkdir(parents=True, exist_ok=True)
            out_p.write_text(payload, encoding="utf-8", newline="\n")
            print(
                f"GENERATED {len(lines)} SHA-256 entries across {list(trees)} "
                f"(manifest_sha256={hashlib.sha256(payload.encode('utf-8')).hexdigest()[:16]}...)"
            )
        else:
            sys.stdout.write(payload)
        return 0

    manifest_path = Path(args.verify)
    raw = manifest_path.read_bytes()
    if raw.startswith(b"\xef\xbb\xbf"):
        print("FAIL: Checksum manifest contains a UTF-8 BOM.", file=sys.stderr)
        return 1
    result = verify_checksums(
        repo_root,
        raw.decode("utf-8"),
        trees=trees,
        strict_extra=args.strict_extra,
    )
    print(
        f"VERIFY: {'PASS' if result['passed'] else 'FAIL'} "
        f"(verified={result['verified_count']}/{result['expected_count']}, "
        f"missing={result['missing_count']}, mismatched={result['mismatched_count']}, "
        f"extra={result['extra_count']})"
    )
    return 0 if result["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
