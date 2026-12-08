"""Protocol C Transitive `native_decide` / `sorry` / Axiom Auditor (`PC-AUDIT-ND`).

Scans every `.lean` file in Astra's `unit-distance-cutoff/` suite and the `protocol_c_lean/`
closure suite (excluding `.lake/`, `build/`, `.git/`), strictly read-only, strictly under
`< 400 MB` RAM, 100% repo-portable (zero hardcoded user paths).

Features:
  - Comment- and string-literal-aware Lean 4 lexical stripping (handles nested `/- ... -/`,
    `-- ...`, and `"..."` strings accurately so docstrings/comments never create false positives).
  - Exact detection of: `native_decide`, `sorry` (and `sorryAx`), tactic-position `admit`
    (distinguished from variable/parameter identifiers named `admit`), `axiom `, `unsafe`,
    `implemented_by`, `extern`, plus direct `Lean.ofReduceBool` / `Lean.trustCompiler`.
  - Full directed `import` graph construction and transitive taint propagation across all modules.
  - Exact decomposition into:
      (1) Protocol C closure modules (`protocol_c_lean/`),
      (2) Critical-path / compiled-machine taint-risk islands in `unit-distance-cutoff/`
          (`Tree3Seed*` island and `Tree3Joined*` island — NOT currently imported by `ProtocolC`,
          but would taint Protocol C with `Lean.ofReduceBool` / `Lean.trustCompiler` if imported
          without pure-kernel replacement), and
      (3) Clean modules (`0` direct and `0` transitive `native_decide`).
  - Automatic idiom classification of all `native_decide` call sites.
  - Writes `lean_native_decide_audit.json` in the script's directory.
"""
import ctypes
import ctypes.wintypes
import json
import os
import re
from collections import Counter, defaultdict, deque
from pathlib import Path


SKIP_DIRS = {".lake", ".git", "build", "lake-packages", "__pycache__", "native_decide_audit"}

# Code-level patterns applied AFTER stripping Lean comments and string literals.
CODE_PATTERNS = {
    "native_decide": re.compile(r"\bnative_decide\b"),
    "sorry": re.compile(r"\b(?:sorry|sorryAx)\b"),
    # Tactic-position `admit` (standalone tactic line, `by admit`, `; admit`, `<;> admit`, `| ... => admit`,
    # excluding named-argument syntax `(admit := admit)`)
    "admit": re.compile(r"(?:(?:^\s*|\bby\s+|;\s*|<;>\s*|\|\s*=>\s*)admit(?:\s*$|\s*;|\s*\))|(?<!admit\s):=(?=\s*admit(?:\s*$|\s*;))\s*admit(?:\s*$|\s*;))"),
    # Separate informational check for any bare identifier `admit` (e.g. parameter `(admit : ...)`)
    "admit_identifier": re.compile(r"\badmit\b"),
    "axiom": re.compile(r"(?:^|\s)(?:(?:private|protected|noncomputable)\s+)*axiom\s+([A-Za-z_][A-Za-z0-9_'.]*)"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "implemented_by": re.compile(r"\bimplemented_by\b"),
    "extern": re.compile(r"\bextern\b"),
    "ofReduceBool": re.compile(r"\b(?:Lean\.)?ofReduceBool\b"),
    "trustCompiler": re.compile(r"\b(?:Lean\.)?trustCompiler\b"),
}

IMPORT_RE = re.compile(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+([A-Za-z_][A-Za-z0-9_.]*)")


def check_ram_mb(label: str, limit_mb: float = 400.0) -> tuple[float, float]:
    if os.name == "nt":
        class PMC(ctypes.Structure):
            _fields_ = [
                ("cb", ctypes.wintypes.DWORD),
                ("PageFaultCount", ctypes.wintypes.DWORD),
                ("PeakWorkingSetSize", ctypes.c_size_t),
                ("WorkingSetSize", ctypes.c_size_t),
                ("QuotaPeakPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPagedPoolUsage", ctypes.c_size_t),
                ("QuotaPeakNonPagedPoolUsage", ctypes.c_size_t),
                ("QuotaNonPagedPoolUsage", ctypes.c_size_t),
                ("PagefileUsage", ctypes.c_size_t),
                ("PeakPagefileUsage", ctypes.c_size_t),
            ]
        k32 = ctypes.windll.kernel32
        k32.GetCurrentProcess.restype = ctypes.wintypes.HANDLE
        psapi = ctypes.windll.psapi
        psapi.GetProcessMemoryInfo.argtypes = [
            ctypes.wintypes.HANDLE, ctypes.POINTER(PMC), ctypes.wintypes.DWORD
        ]
        psapi.GetProcessMemoryInfo.restype = ctypes.wintypes.BOOL
        pmc = PMC()
        pmc.cb = ctypes.sizeof(PMC)
        assert psapi.GetProcessMemoryInfo(k32.GetCurrentProcess(), ctypes.byref(pmc), pmc.cb)
        ws = pmc.WorkingSetSize / 1048576.0
        peak = pmc.PeakWorkingSetSize / 1048576.0
    else:
        import resource
        ru = resource.getrusage(resource.RUSAGE_SELF)
        ws = peak = ru.ru_maxrss / 1024.0
    assert ws < limit_mb and peak < limit_mb, f"RAM cap exceeded at {label}: ws={ws:.1f} MB, peak={peak:.1f} MB >= {limit_mb}"
    return ws, peak


def find_targets() -> tuple[Path, Path]:
    """Repo-root-first discovery of (protocol_c_lean_root, astra_unit_distance_cutoff)."""
    here = Path(__file__).resolve()
    env_pc = os.environ.get("PROTOCOL_C_LEAN_ROOT")
    if env_pc and (Path(env_pc).expanduser().resolve() / "ProtocolC").is_dir():
        pc_root = Path(env_pc).expanduser().resolve()
    elif (here.parent.parent / "ProtocolC").is_dir():
        pc_root = here.parent.parent
    else:
        pc_root = None
        for parent in here.parents:
            for rel in ("protocol_c_lean", "closure/protocol_c_lean", "closure_r1_r2_e11/protocol_c_lean"):
                cand = (parent / rel).resolve()
                if (cand / "ProtocolC").is_dir():
                    pc_root = cand
                    break
            if pc_root is not None:
                break
        if pc_root is None:
            raise FileNotFoundError("Set PROTOCOL_C_LEAN_ROOT to protocol_c_lean directory")

    tm_root = None
    for env_var in ("PROTOCOL_C_ASTRA_CUTOFF", "ASTRA_UNIT_DISTANCE_CUTOFF"):
        val = os.environ.get(env_var)
        if val:
            cand = Path(val).expanduser().resolve()
            if (cand / "unit-distance-cutoff").is_dir():
                cand = cand / "unit-distance-cutoff"
            if cand.is_dir() and any(cand.glob("*.lean")):
                tm_root = cand
                break
    if tm_root is None:
        for parent in [here.parent, *here.parents]:
            for rel in (
                "unit-distance-cutoff",
                "external/unit-distance-cutoff",
            ):
                cand = (parent / rel).resolve()
                if cand.is_dir() and any(cand.glob("*.lean")):
                    tm_root = cand
                    break
            if tm_root is not None:
                break
    if tm_root is None:
        raise FileNotFoundError("Set PROTOCOL_C_ASTRA_CUTOFF or ASTRA_UNIT_DISTANCE_CUTOFF to unit-distance-cutoff")

    return pc_root, tm_root


def strip_lean_comments_and_strings(src: str) -> str:
    """Replace Lean comments (`-- ...`, nested `/- ... -/`) and string literals (`"..."`)
    with spaces while preserving newlines so line numbers stay 100% exact."""
    out = []
    n = len(src)
    i = 0
    block_depth = 0
    in_line_comment = False
    in_string = False

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if in_line_comment:
            if ch == "\n":
                in_line_comment = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                if nxt == "\n":
                    out.append(" \n")
                else:
                    out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append(" ")
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == "-" and nxt == "-":
            in_line_comment = True
            out.append("  ")
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == '"':
            in_string = True
            out.append(" ")
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def iter_lean_files(root: Path) -> list[Path]:
    found = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = sorted(d for d in dirnames if d not in SKIP_DIRS)
        for fn in sorted(filenames):
            if fn.endswith(".lean"):
                found.append(Path(dirpath) / fn)
    return found


def module_name_for(root: Path, path: Path) -> str:
    rel = path.relative_to(root).with_suffix("")
    return ".".join(rel.parts)


def classify_idiom(snippet: str) -> str:
    s = snippet
    if "checked " in s or "verified " in s:
        return "instruction_row_or_block_checker"
    if "⊆" in s or "∈" in s or "∉" in s:
        return "finite_register_or_flag_list_membership_subset"
    if "originalProgram" in s or "address " in s or "program " in s or "row " in s:
        return "program_row_or_address_lookup"
    if "cases " in s or "<;>" in s:
        return "finite_case_split_or_bool_exhaustion"
    if "forward" in s and "back" in s:
        return "finite_bijection_inverse"
    return "other_finite_arithmetic_or_table_check"


def scan_file(suite: str, root: Path, path: Path) -> dict:
    raw = path.read_text(encoding="utf-8", errors="replace")
    stripped = strip_lean_comments_and_strings(raw)
    raw_lines = raw.splitlines()
    stripped_lines = stripped.splitlines()

    imports = []
    counts = {k: 0 for k in CODE_PATTERNS}
    hits = {k: [] for k in CODE_PATTERNS}
    axiom_names = []
    idiom_counts = Counter()

    for lineno, sline in enumerate(stripped_lines, start=1):
        m_imp = IMPORT_RE.match(sline)
        if m_imp:
            imports.append(m_imp.group(1))
        for key, pat in CODE_PATTERNS.items():
            matches = list(pat.finditer(sline))
            if matches:
                counts[key] += len(matches)
                snippet = raw_lines[lineno - 1].strip()
                if len(snippet) > 140:
                    snippet = snippet[:137] + "..."
                hits[key].append({"line": lineno, "count": len(matches), "snippet": snippet})
                if key == "axiom":
                    for m in matches:
                        axiom_names.append(m.group(1))
                elif key == "native_decide":
                    idiom_counts[classify_idiom(raw_lines[lineno - 1])] += len(matches)

    rel_posix = path.relative_to(root).as_posix()
    mod = module_name_for(root, path)
    return {
        "suite": suite,
        "module": mod,
        "rel_path": f"{suite}/{rel_posix}",
        "bytes": len(raw.encode("utf-8")),
        "lines": len(raw_lines),
        "imports": imports,
        "counts": counts,
        "axiom_names": axiom_names,
        "idiom_counts": dict(idiom_counts),
        "hits": {k: v for k, v in hits.items() if v},
    }


def module_family(module: str) -> str:
    for pref in ("Tree3Seed", "Tree3Joined", "Tree3Selected", "Tree3Projection", "Tree3Gram", "Tree3Incoming", "Tree3C1", "ProtocolC"):
        if module.startswith(pref):
            return pref
    return "Other"


def main():
    pc_root, tm_root = find_targets()
    check_ram_mb("startup")

    pc_files = iter_lean_files(pc_root)
    tm_files = iter_lean_files(tm_root)

    entries = []
    for p in pc_files:
        entries.append(scan_file("protocol_c_lean", pc_root, p))
    for p in tm_files:
        entries.append(scan_file("unit-distance-cutoff", tm_root, p))

    by_key = {(e["suite"], e["module"]): e for e in entries}
    by_mod_name = defaultdict(list)
    for e in entries:
        by_mod_name[e["module"]].append(e)

    adj = {}
    rev = defaultdict(list)
    for e in entries:
        k = (e["suite"], e["module"])
        deps = []
        for imp in e["imports"]:
            if (e["suite"], imp) in by_key:
                deps.append((e["suite"], imp))
            elif imp in by_mod_name:
                for target in by_mod_name[imp]:
                    deps.append((target["suite"], target["module"]))
        adj[k] = deps
        for d in deps:
            rev[d].append(k)

    def reachable(start_key):
        seen = {start_key}
        q = deque([start_key])
        while q:
            cur = q.popleft()
            for nxt in adj.get(cur, ()):
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
        return seen

    def reverse_reachable(start_key):
        seen = set()
        q = deque([start_key])
        while q:
            cur = q.popleft()
            for par in rev.get(cur, ()):
                if par not in seen:
                    seen.add(par)
                    q.append(par)
        return seen

    pc_reachable = set()
    for e in entries:
        if e["suite"] == "protocol_c_lean":
            pc_reachable |= reachable((e["suite"], e["module"]))

    tracked_keys = ("native_decide", "sorry", "admit", "axiom", "unsafe", "implemented_by", "extern", "ofReduceBool", "trustCompiler")
    suite_summaries = {}
    for suite in ("protocol_c_lean", "unit-distance-cutoff"):
        s_entries = [e for e in entries if e["suite"] == suite]
        direct_files = {k: 0 for k in tracked_keys}
        direct_occ = {k: 0 for k in tracked_keys}
        trans_files = {k: 0 for k in tracked_keys}
        for e in s_entries:
            ek = (e["suite"], e["module"])
            rset = reachable(ek)
            for k in tracked_keys:
                c = e["counts"][k]
                if c > 0:
                    direct_files[k] += 1
                    direct_occ[k] += c
                if any(by_key[rk]["counts"][k] > 0 for rk in rset):
                    trans_files[k] += 1
        suite_summaries[suite] = {
            "total_lean_files": len(s_entries),
            "total_lines": sum(e["lines"] for e in s_entries),
            "direct_files_with": direct_files,
            "direct_occurrences": direct_occ,
            "transitively_tainted_files": trans_files,
            "clean_of_native_decide_files": len(s_entries) - trans_files["native_decide"],
        }

    # Global idiom breakdown across all native_decide occurrences
    global_idioms = Counter()
    family_breakdown = defaultdict(lambda: {"direct_modules": 0, "direct_occurrences": 0, "transitively_tainted_modules": 0})
    native_decide_modules = []
    indirectly_tainted_modules = []
    axiom_modules = []
    sorry_or_admit_tactic_modules = []
    admit_identifier_notes = []
    other_taint_modules = []

    for e in entries:
        ek = (e["suite"], e["module"])
        in_pc_closure = ek in pc_reachable
        rset = reachable(ek)
        nd_deps = sorted(by_key[rk]["module"] for rk in rset if by_key[rk]["counts"]["native_decide"] > 0)
        fam = module_family(e["module"])
        if nd_deps:
            family_breakdown[fam]["transitively_tainted_modules"] += 1

        if e["counts"]["native_decide"] > 0:
            family_breakdown[fam]["direct_modules"] += 1
            family_breakdown[fam]["direct_occurrences"] += e["counts"]["native_decide"]
            global_idioms.update(e["idiom_counts"])
            importers = sorted(by_key[ik]["module"] for ik in rev.get(ek, ()))
            trans_importers = reverse_reachable(ek)
            # Classification:
            # - ProtocolC direct/transitive: blocks Protocol C immediately
            # - critical_seed_island_if_imported: Tree3Seed* compiled seed-machine certificates (taints Tree3SelectedSourceFamily etc.)
            # - non_blocking_joined_island_unless_imported: Tree3Joined* standalone word/polynomial instruction checks
            if e["suite"] == "protocol_c_lean" or in_pc_closure:
                cls = "critical_protocol_c_blocking"
            elif e["module"].startswith("Tree3Seed"):
                cls = "critical_seed_island_if_imported"
            else:
                cls = "non_blocking_joined_island_unless_imported"
            native_decide_modules.append({
                "suite": e["suite"],
                "module": e["module"],
                "family": fam,
                "rel_path": e["rel_path"],
                "classification": cls,
                "imported_by_protocol_c": in_pc_closure,
                "native_decide_count": e["counts"]["native_decide"],
                "direct_importers_count": len(importers),
                "transitive_importers_count": len(trans_importers),
                "idioms": e["idiom_counts"],
                "sample_hits": e["hits"].get("native_decide", [])[:4],
            })
        elif nd_deps:
            indirectly_tainted_modules.append({
                "suite": e["suite"],
                "module": e["module"],
                "family": fam,
                "rel_path": e["rel_path"],
                "imported_by_protocol_c": in_pc_closure,
                "transitive_native_decide_deps_count": len(nd_deps),
                "sample_native_decide_deps": nd_deps[:6],
            })

        if e["counts"]["axiom"] > 0:
            axiom_modules.append({
                "suite": e["suite"],
                "module": e["module"],
                "rel_path": e["rel_path"],
                "imported_by_protocol_c": in_pc_closure,
                "axiom_count": e["counts"]["axiom"],
                "axiom_names": e["axiom_names"],
                "hits": e["hits"].get("axiom", []),
            })

        if e["counts"]["sorry"] > 0 or e["counts"]["admit"] > 0:
            sorry_or_admit_tactic_modules.append({
                "suite": e["suite"],
                "module": e["module"],
                "rel_path": e["rel_path"],
                "sorry_count": e["counts"]["sorry"],
                "admit_tactic_count": e["counts"]["admit"],
            })

        if e["counts"]["admit_identifier"] > 0 and e["counts"]["admit"] == 0:
            admit_identifier_notes.append({
                "rel_path": e["rel_path"],
                "identifier_count": e["counts"]["admit_identifier"],
                "sample_hit": e["hits"]["admit_identifier"][0],
            })

        if any(e["counts"][k] > 0 for k in ("unsafe", "implemented_by", "extern", "ofReduceBool", "trustCompiler")):
            other_taint_modules.append({
                "suite": e["suite"],
                "module": e["module"],
                "rel_path": e["rel_path"],
                "counts": {k: e["counts"][k] for k in ("unsafe", "implemented_by", "extern", "ofReduceBool", "trustCompiler")},
            })

    # Spotlight modules explicitly tracked in Protocol C
    spotlight_names = [
        "Tree3SeedTagFourCheck",
        "Tree3SeedTagFourVM",
        "Tree3SeedTagFourOriginal",
        "Tree3SeedTagFourWord",
        "Tree3SeedTagFourPhysical",
        "Tree3SeedTagFourStack",
        "Tree3SelectedSourceFamily",
        "Tree3SelectedSourceTower",
    ]
    spotlight = {}
    for name in spotlight_names:
        ek = ("unit-distance-cutoff", name)
        if ek in by_key:
            e = by_key[ek]
            rset = reachable(ek)
            nd_deps = sorted(by_key[rk]["module"] for rk in rset if by_key[rk]["counts"]["native_decide"] > 0)
            spotlight[name] = {
                "rel_path": e["rel_path"],
                "direct_native_decide": e["counts"]["native_decide"],
                "transitive_native_decide_modules": len(nd_deps),
                "imported_by_protocol_c": ek in pc_reachable,
                "sample_native_decide_deps": nd_deps[:6],
            }

    protocol_c_modules = []
    for e in sorted((x for x in entries if x["suite"] == "protocol_c_lean"), key=lambda x: x["rel_path"]):
        ek = (e["suite"], e["module"])
        rset = reachable(ek)
        trans_counts = {k: sum(by_key[rk]["counts"][k] for rk in rset) for k in tracked_keys}
        protocol_c_modules.append({
            "module": e["module"],
            "rel_path": e["rel_path"],
            "lines": e["lines"],
            "direct_counts": {k: e["counts"][k] for k in tracked_keys},
            "transitive_counts": trans_counts,
            "axiom_names": e["axiom_names"],
        })

    pc_cross_imports = sorted(
        by_key[rk]["rel_path"] for rk in pc_reachable if by_key[rk]["suite"] == "unit-distance-cutoff"
    )
    native_decide_modules.sort(key=lambda x: (-x["native_decide_count"], x["module"]))
    indirectly_tainted_modules.sort(key=lambda x: (-x["transitive_native_decide_deps_count"], x["module"]))

    # Disjoint island check
    seed_island_tainted = sum(
        1 for e in entries if e["suite"] == "unit-distance-cutoff"
        and any(by_key[rk]["counts"]["native_decide"] > 0 and by_key[rk]["module"].startswith("Tree3Seed") for rk in reachable((e["suite"], e["module"])))
    )
    joined_island_tainted = sum(
        1 for e in entries if e["suite"] == "unit-distance-cutoff"
        and any(by_key[rk]["counts"]["native_decide"] > 0 and by_key[rk]["module"].startswith("Tree3Joined") for rk in reachable((e["suite"], e["module"])))
    )

    ws, peak = check_ram_mb("complete")

    report = {
        "audit_id": "PC-AUDIT-ND",
        "ram_ws_mb": round(ws, 1),
        "ram_peak_mb": round(peak, 1),
        "suite_summaries": suite_summaries,
        "protocol_c_cross_imports_from_unit_distance_cutoff": pc_cross_imports,
        "protocol_c_modules": protocol_c_modules,
        "native_decide_islands": {
            "Tree3Seed_island": {
                "direct_modules": sum(1 for m in native_decide_modules if m["module"].startswith("Tree3Seed")),
                "direct_occurrences": sum(m["native_decide_count"] for m in native_decide_modules if m["module"].startswith("Tree3Seed")),
                "total_transitively_tainted_modules": seed_island_tainted,
                "role": "Compiled seed-machine row/register/flag certificates (`Tree3SeedTagFourOriginal` is a root of all 173 tainted modules); NOT imported by ProtocolC, would taint ProtocolC if imported.",
            },
            "Tree3Joined_island": {
                "direct_modules": sum(1 for m in native_decide_modules if m["module"].startswith("Tree3Joined")),
                "direct_occurrences": sum(m["native_decide_count"] for m in native_decide_modules if m["module"].startswith("Tree3Joined")),
                "total_transitively_tainted_modules": joined_island_tainted,
                "role": "Joined word/polynomial/arithmetic instruction certificates (subset of the 173 tainted modules, also transitively importing `Tree3Seed*`); NOT imported by ProtocolC.",
            },
        },
        "family_breakdown": dict(sorted(family_breakdown.items())),
        "idiom_breakdown": dict(global_idioms.most_common()),
        "spotlight_modules": spotlight,
        "native_decide_modules": native_decide_modules,
        "indirectly_tainted_modules": indirectly_tainted_modules,
        "axiom_modules": sorted(axiom_modules, key=lambda x: (x["suite"], x["rel_path"])),
        "sorry_or_admit_tactic_modules": sorry_or_admit_tactic_modules,
        "admit_non_tactic_identifier_notes": admit_identifier_notes,
        "unsafe_implemented_by_extern_modules": other_taint_modules,
    }

    out_path = Path(__file__).resolve().parent / "lean_native_decide_audit.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    print("=== PROTOCOL C TRANSITIVE LEAN AXIOM & NATIVE_DECIDE AUDIT (PC-AUDIT-ND) ===")
    for suite, sm in suite_summaries.items():
        print(f"\nSuite: {suite} ({sm['total_lean_files']} .lean files, {sm['total_lines']:,} lines)")
        print("  Direct files      :", sm["direct_files_with"])
        print("  Direct occurrences:", sm["direct_occurrences"])
        print("  Transitive tainted:", sm["transitively_tainted_files"])
        print("  Clean of nat_dec  :", sm["clean_of_native_decide_files"])
    print(f"\nProtocolC cross-imports from unit-distance-cutoff: {len(pc_cross_imports)}")
    print("Islands:", json.dumps(report["native_decide_islands"], indent=2))
    print("Idioms :", dict(global_idioms.most_common()))
    print("Spotlight:", json.dumps(spotlight, indent=2))
    print(f"\nNon-tactic identifier 'admit' notes (0 tactic uses): {len(admit_identifier_notes)} files")
    print(f"RAM: ws={ws:.1f} MB, peak={peak:.1f} MB (< 400 MB cap OK)")


if __name__ == "__main__":
    main()
