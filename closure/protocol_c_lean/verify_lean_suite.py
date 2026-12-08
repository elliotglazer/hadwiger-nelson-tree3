"""RAM-Safe Sequential Lean 4 Suite Verifier & Axiom Auditor (`PB-GATE-07`).

Standalone, repo-relative, `-j 1` sequential Lean 4 (`v4.30.0-rc2`) compiler and
`#print axioms` verifier designed for low-RAM (`< 450 MB`) referee workstations
and Protocol C CI pipelines.

Capabilities:
  1. Discovers all `ProtocolC/*.lean` modules under `--lean-root`, strips Lean
     line comments (`--`), nested block comments (`/- ... -/`), and string
     literals, and parses exact `import ProtocolC.*` & `import Mathlib*` edges.
  2. Partitions modules cleanly into:
       - Trust Boundary A (Pure `Init` transitive closure — zero Mathlib imports)
       - Trust Boundary B (`Mathlib`, direct or transitive)
  3. Computes a deterministic topological build order via Kahn's algorithm,
     asserting ZERO import cycles.
  4. Modes:
       - `--list-topo`: prints TB-A / TB-B summary and full topological order, exits 0.
       - `--verify-tb-a`: sequentially checks/compiles every Trust Boundary A module
         with `lean -j 1 -R .` and audits `Lean.collectAxioms` on exported theorems against
         the strict Protocol C published-theorem allowlist.
       - `--verify-tb-b`: sequentially audits every Trust Boundary B (`Mathlib`) module
         read-only from existing `.olean`s with `-j 1` (zero `lake build`).
       - `--verify-all`: sequentially verifies BOTH Trust Boundary A and Trust Boundary B
         modules with `-j 1` in topological order.
       - `--only Mod1,Mod2,...`: targeted verification of specific TB-A and/or TB-B
         module(s) (reusing fresh `.olean`s and auditing `Lean.collectAxioms`).

Strict Axiom Allowlist:
  - Standard kernel axioms: `propext`, `Classical.choice`, `Quot.sound`
  - Published peer-reviewed axioms ONLY:
      * `ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960` (Kruskal 1960)
      * `ProtocolC.PublishedAssumptions.friedman_2001_n3_lower_bound` (Friedman 2001 JCT-A)
      * `ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound` (Friedman 2001 JCT-A)
  - Optional `--allow-legacy-n4`: permits `ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound`
    for legacy high-rank `FriedmanBridge.lean` / `PureIntegration.lean` audits.
  - NEVER permitted: `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any
    unlisted custom axiom.

Usage:
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_c_lean/verify_lean_suite.py --list-topo
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_c_lean/verify_lean_suite.py --only Tree3Def,CutEliminationComplexity,LinearProgramDualityAndFarkas
  PYTHONDONTWRITEBYTECODE=1 python3 -B closure/protocol_c_lean/verify_lean_suite.py --verify-tb-a --allow-legacy-n4
"""
from __future__ import annotations

import argparse
import heapq
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent

STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PUBLISHED_N3_AXIOMS = {
    "ProtocolC.PublishedAssumptions.kruskal_tree_theorem_1960",
    "ProtocolC.PublishedAssumptions.friedman_2001_n3_lower_bound",
    "ProtocolC.ThreeLetterCombBridge.friedman_2001_n3_lower_bound",
}
LEGACY_N4_AXIOM = "ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound"
NEVER_ALLOWED_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}

IMPORT_MATHLIB_RE = re.compile(r"(?:^|\n)[ \t]*import[ \t]+Mathlib\b")
IMPORT_PROTOC_RE = re.compile(r"(?:^|\n)[ \t]*import[ \t]+ProtocolC\.([A-Za-z_][A-Za-z0-9_']*)")
NAMESPACE_RE = re.compile(r"^namespace[ \t]+([A-Za-z_][A-Za-z0-9_.']*)\b")
SECTION_RE = re.compile(r"^section(?:[ \t]+([A-Za-z_][A-Za-z0-9_.']*))?\b")
END_RE = re.compile(r"^end(?:[ \t]+([A-Za-z_][A-Za-z0-9_.']*))?\b")
PUBLIC_THM_RE = re.compile(
    r"^(?:(?:protected|noncomputable)\s+)*(?:theorem|lemma)[ \t]+([A-Za-z_][A-Za-z0-9_']*)\b"
)
PRINT_AXIOMS_RE = re.compile(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", re.S)
PRINT_NO_AXIOMS_RE = re.compile(r"'([^']+)'\s+does not depend on any axioms")


def strip_lean_comments_and_strings(src: str) -> str:
    """Strip `--` line comments, nested `/- ... -/` block comments, and string literals."""
    out: list[str] = []
    i = 0
    n = len(src)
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

        if ch == "-" and nxt == "-":
            in_line_comment = True
            i += 2
        elif ch == "/" and nxt == "-":
            block_depth = 1
            i += 2
        elif ch == '"':
            in_string = True
            out.append('"')
            i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def find_lean_executable(cli_lean_exe: str | None = None) -> Path:
    """Resolve `lean` portably without hardcoded workstation paths."""
    if cli_lean_exe:
        p = Path(cli_lean_exe).resolve()
        if p.is_file():
            return p
        raise FileNotFoundError(f"--lean-exe not found: {p}")

    env_exe = os.environ.get("LEAN_EXE", "").strip()
    if env_exe and Path(env_exe).is_file():
        return Path(env_exe).resolve()

    which_lean = shutil.which("lean")
    if which_lean:
        return Path(which_lean).resolve()

    exe_name = "lean.exe" if os.name == "nt" else "lean"
    elan_cand = (
        Path.home()
        / ".elan"
        / "toolchains"
        / "leanprover--lean4---v4.30.0-rc2"
        / "bin"
        / exe_name
    )
    if elan_cand.is_file():
        return elan_cand.resolve()

    raise FileNotFoundError(
        "Could not locate Lean 4 executable; add `lean` to PATH or set LEAN_EXE."
    )


def extract_public_theorems(stripped_src: str) -> list[str]:
    """Extract fully-qualified top-level public `theorem`/`lemma` names using namespace tracking."""
    stack: list[tuple[str, list[str]]] = []
    theorems: list[str] = []
    seen: set[str] = set()

    for raw_line in stripped_src.splitlines():
        if not raw_line.strip():
            continue
        # Only consider column-0 declarations for scope tracking and public theorem exports
        # (avoids indented local helper lemmas or `have`-like syntax).
        if raw_line[0] in (" ", "\t"):
            continue
        line = raw_line.strip()

        m_ns = NAMESPACE_RE.match(line)
        if m_ns:
            parts = [p for p in m_ns.group(1).split(".") if p]
            stack.append(("namespace", parts))
            continue

        m_sec = SECTION_RE.match(line)
        if m_sec:
            name = m_sec.group(1)
            stack.append(("section", [name] if name else []))
            continue

        m_end = END_RE.match(line)
        if m_end:
            end_name = m_end.group(1)
            if stack:
                if not end_name:
                    stack.pop()
                else:
                    end_parts = [p for p in end_name.split(".") if p]
                    # Pop matching entry from top
                    for idx in range(len(stack) - 1, -1, -1):
                        kind, parts = stack[idx]
                        if parts == end_parts or (len(end_parts) == 1 and parts and parts[-1] == end_parts[0]):
                            stack.pop(idx)
                            break
            continue

        if line.startswith("private "):
            continue

        m_thm = PUBLIC_THM_RE.match(line)
        if m_thm:
            tname = m_thm.group(1)
            prefix_parts: list[str] = []
            for kind, parts in stack:
                if kind == "namespace":
                    prefix_parts.extend(parts)
            fq = ".".join(prefix_parts + [tname]) if prefix_parts else tname
            if fq not in seen:
                seen.add(fq)
                theorems.append(fq)

    return theorems


def discover_modules(lean_root: Path) -> dict[str, dict[str, Any]]:
    """Discover all `ProtocolC/*.lean` modules, parse local imports, and partition TB-A vs TB-B."""
    proto_dir = lean_root / "ProtocolC"
    if not proto_dir.is_dir():
        raise FileNotFoundError(f"Missing ProtocolC/ directory under {lean_root.name}")

    modules: dict[str, dict[str, Any]] = {}
    for fp in sorted(proto_dir.glob("*.lean")):
        mod = fp.stem
        raw = fp.read_text(encoding="utf-8")
        stripped = strip_lean_comments_and_strings(raw)
        direct_mathlib = bool(IMPORT_MATHLIB_RE.search(stripped))
        local_imports = sorted(set(IMPORT_PROTOC_RE.findall(stripped)))
        pub_thms = extract_public_theorems(stripped)
        modules[mod] = {
            "module": mod,
            "rel_path": f"ProtocolC/{fp.name}",
            "path": fp,
            "lines": len(raw.splitlines()),
            "direct_mathlib": direct_mathlib,
            "local_imports": local_imports,
            "public_theorems": pub_thms,
        }

    # Filter local imports to discovered modules and record any dangling imports.
    for info in modules.values():
        dangling = [dep for dep in info["local_imports"] if dep not in modules]
        info["dangling_imports"] = dangling
        info["local_imports"] = [dep for dep in info["local_imports"] if dep in modules]

    # Transitive Mathlib reachability
    trans_mathlib = {m: info["direct_mathlib"] for m, info in modules.items()}
    changed = True
    while changed:
        changed = False
        for m, info in modules.items():
            if not trans_mathlib[m]:
                if any(trans_mathlib[dep] for dep in info["local_imports"]):
                    trans_mathlib[m] = True
                    changed = True

    for m, info in modules.items():
        info["transitive_mathlib"] = trans_mathlib[m]
        if info["direct_mathlib"]:
            info["trust_boundary"] = "B (Mathlib)"
        elif info["transitive_mathlib"]:
            info["trust_boundary"] = "B (Transitive Mathlib)"
        else:
            info["trust_boundary"] = "A (Pure Init)"

    return modules


def kahn_topological_sort(modules: dict[str, dict[str, Any]]) -> list[str]:
    """Deterministic Kahn's topological sort (lexicographic tie-breaking); asserts 0 cycles."""
    in_degree: dict[str, int] = {m: len(info["local_imports"]) for m, info in modules.items()}
    dependents: dict[str, list[str]] = {m: [] for m in modules}
    for m, info in modules.items():
        for dep in info["local_imports"]:
            dependents[dep].append(m)

    heap: list[str] = [m for m, deg in in_degree.items() if deg == 0]
    heapq.heapify(heap)
    order: list[str] = []

    while heap:
        cur = heapq.heappop(heap)
        order.append(cur)
        for nxt in sorted(dependents[cur]):
            in_degree[nxt] -= 1
            if in_degree[nxt] == 0:
                heapq.heappush(heap, nxt)

    if len(order) != len(modules):
        cyclic = sorted(set(modules) - set(order))
        raise RuntimeError(f"Import cycle detected in ProtocolC modules: {cyclic}")
    return order


def collect_dependency_closure(
    targets: list[str],
    modules: dict[str, dict[str, Any]],
    topo_order: list[str],
) -> list[str]:
    needed: set[str] = set()
    stack = list(targets)
    while stack:
        cur = stack.pop()
        if cur in needed:
            continue
        if cur not in modules:
            raise KeyError(f"Unknown ProtocolC module: {cur}")
        needed.add(cur)
        for dep in modules[cur]["local_imports"]:
            if dep not in needed:
                stack.append(dep)
    return [m for m in topo_order if m in needed]


def olean_path_for(lean_root: Path, mod: str) -> Path:
    return lean_root / ".lake" / "build" / "lib" / "lean" / "ProtocolC" / f"{mod}.olean"


def is_olean_fresh(lean_root: Path, mod: str, modules: dict[str, dict[str, Any]]) -> bool:
    ol = olean_path_for(lean_root, mod)
    if not ol.is_file():
        return False
    ol_mtime = ol.stat().st_mtime
    if modules[mod]["path"].stat().st_mtime > ol_mtime:
        return False
    for dep in modules[mod]["local_imports"]:
        dep_ol = olean_path_for(lean_root, dep)
        if not dep_ol.is_file() or dep_ol.stat().st_mtime > ol_mtime:
            return False
    return True


def compile_module_sequential(
    lean_exe: Path,
    lean_root: Path,
    mod: str,
) -> float:
    """Compile one TB-A module sequentially with `-j 1 -R .` and return elapsed seconds."""
    olean = olean_path_for(lean_root, mod)
    olean.parent.mkdir(parents=True, exist_ok=True)
    lean_lib = lean_root / ".lake" / "build" / "lib" / "lean"
    env = dict(os.environ)
    env["LEAN_PATH"] = str(lean_lib)

    t0 = time.monotonic()
    proc = subprocess.run(
        [str(lean_exe), "-j", "1", "-R", ".", "-o", str(olean), f"ProtocolC/{mod}.lean"],
        cwd=str(lean_root),
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    elapsed = time.monotonic() - t0
    if proc.returncode != 0:
        raise RuntimeError(
            f"Lean compilation failed for ProtocolC/{mod}.lean (rc={proc.returncode}):\n"
            + proc.stdout[-2000:]
        )
    return elapsed


def build_readonly_lean_path(lean_root: Path, include_mathlib: bool) -> str:
    """Resolve `LEAN_PATH` portably without spawning `lake build`."""
    libs = [str(lean_root / ".lake" / "build" / "lib" / "lean")]
    if include_mathlib:
        pkg_libs = sorted(
            str(p)
            for p in (lean_root / ".lake" / "packages").glob("*/.lake/build/lib/lean")
            if p.is_dir()
        )
        if pkg_libs:
            libs.extend(pkg_libs)
        else:
            lake_exe = shutil.which("lake")
            if lake_exe:
                proc = subprocess.run(
                    [lake_exe, "env", "printenv", "LEAN_PATH"],
                    cwd=str(lean_root),
                    stdout=subprocess.PIPE,
                    stderr=subprocess.DEVNULL,
                    text=True,
                )
                if proc.returncode == 0 and proc.stdout.strip():
                    for entry in proc.stdout.strip().split(os.pathsep):
                        if entry and entry not in libs:
                            libs.append(entry)
    return os.pathsep.join(libs)


def check_module_axioms(
    lean_exe: Path,
    lean_root: Path,
    mod: str,
    theorems: list[str],
    allowed_axioms: set[str],
    include_mathlib: bool = False,
) -> dict[str, Any]:
    """Audit EVERY kernel `thmInfo` (and any `axiomInfo`) in `ProtocolC.<mod>` using `Lean.collectAxioms`."""
    env = dict(os.environ)
    env["LEAN_PATH"] = build_readonly_lean_path(lean_root, include_mathlib=include_mathlib)

    probe_src = f"""import Lean
import ProtocolC.{mod}

open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let some idx := env.getModuleIdx? `ProtocolC.{mod}
    | throwError "module not found: ProtocolC.{mod}"
  let modData := env.header.moduleData[idx.toNat]!
  for name in modData.constNames do
    if let some ci := env.find? name then
      match ci with
      | .thmInfo _ =>
        if !name.isInternal && !isPrivateName name then
          let axs ← Lean.collectAxioms name
          let axList := axs.toList.map (·.toString)
          IO.println s!"THM|{{name}}|{{",".intercalate axList}}"
      | .axiomInfo _ =>
        IO.println s!"AX|{{name}}"
      | _ => pure ()
"""

    t0 = time.monotonic()
    with tempfile.TemporaryDirectory() as td:
        probe_file = Path(td) / f"axiom_probe_{mod}.lean"
        probe_file.write_text(probe_src, encoding="utf-8")
        proc = subprocess.run(
            [str(lean_exe), "-j", "1", "-R", ".", str(probe_file)],
            cwd=str(lean_root),
            env=env,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
        )
    elapsed = time.monotonic() - t0

    if proc.returncode != 0:
        raise RuntimeError(
            f"Lean.collectAxioms probe failed for ProtocolC.{mod} (rc={proc.returncode}):\n"
            + proc.stdout[-2000:]
        )

    union_axioms: set[str] = set()
    forbidden_hits: list[dict[str, Any]] = []
    unexpected_hits: list[dict[str, Any]] = []
    declared_axioms: list[str] = []
    kernel_thms_checked = 0

    for line in proc.stdout.splitlines():
        if line.startswith("AX|"):
            ax_name = line[3:].strip()
            declared_axioms.append(ax_name)
            if ax_name not in allowed_axioms:
                unexpected_hits.append({"axiom_decl": ax_name, "unexpected": [ax_name]})
        elif line.startswith("THM|"):
            parts = line.split("|", 2)
            if len(parts) != 3:
                continue
            thm_name = parts[1].strip()
            axs = {x.strip() for x in parts[2].split(",") if x.strip()}
            kernel_thms_checked += 1
            union_axioms.update(axs)
            bad = sorted(axs & NEVER_ALLOWED_AXIOMS)
            if bad:
                forbidden_hits.append({"theorem": thm_name, "forbidden": bad})
            extra = sorted(axs - allowed_axioms)
            if extra:
                unexpected_hits.append({"theorem": thm_name, "unexpected": extra})

    passed = (len(forbidden_hits) == 0) and (len(unexpected_hits) == 0) and (kernel_thms_checked > 0 or len(theorems) == 0)
    return {
        "module": mod,
        "theorems_checked": kernel_thms_checked,
        "source_public_theorems": len(theorems),
        "declared_axioms": declared_axioms,
        "axioms_used": sorted(union_axioms),
        "forbidden_hits": forbidden_hits,
        "unexpected_hits": unexpected_hits,
        "passed": passed,
        "elapsed_sec": round(elapsed, 3),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="RAM-safe sequential (-j 1) Lean 4 suite topological builder & axiom auditor."
    )
    parser.add_argument(
        "--lean-root",
        default=str(HERE),
        help="Path to closure/protocol_c_lean directory (defaults to script directory).",
    )
    parser.add_argument(
        "--lean-exe",
        default=None,
        help="Optional explicit path to lean binary (otherwise LEAN_EXE / PATH / elan).",
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument(
        "--list-topo",
        action="store_true",
        help="List Trust Boundary A/B counts and deterministic topological order, then exit 0.",
    )
    mode.add_argument(
        "--verify-tb-a",
        action="store_true",
        help="Sequentially verify all Trust Boundary A (pure Init) modules & Lean.collectAxioms.",
    )
    mode.add_argument(
        "--verify-tb-b",
        action="store_true",
        help="Sequentially audit all Trust Boundary B (Mathlib) modules read-only from pre-built .oleans.",
    )
    mode.add_argument(
        "--verify-all",
        action="store_true",
        help="Sequentially verify ALL Trust Boundary A + Trust Boundary B modules (-j 1).",
    )
    mode.add_argument(
        "--only",
        default=None,
        help="Comma-separated list of specific TB-A and/or TB-B ProtocolC module names to verify.",
    )
    parser.add_argument(
        "--rebuild",
        action="store_true",
        help="Force recompile of target modules even when fresh .olean files already exist.",
    )
    parser.add_argument(
        "--allow-legacy-n4",
        action="store_true",
        help="Permit legacy ProtocolC.PublishedAssumptions.friedman_2001_n4_lower_bound in axiom allowlist.",
    )
    parser.add_argument(
        "--json-out",
        default=None,
        help="Optional path to write structured JSON verification summary (UTF-8 no BOM).",
    )
    args = parser.parse_args(argv)

    lean_root = Path(args.lean_root).resolve()
    modules = discover_modules(lean_root)
    topo_order = kahn_topological_sort(modules)

    tb_a_mods = [m for m in topo_order if modules[m]["trust_boundary"].startswith("A")]
    tb_b_mods = [m for m in topo_order if modules[m]["trust_boundary"].startswith("B")]

    if args.list_topo:
        print(
            f"DISCOVERED {len(modules)} ProtocolC modules (cycles=0): "
            f"TB-A (Pure Init)={len(tb_a_mods)}, TB-B (Mathlib)={len(tb_b_mods)}"
        )
        for idx, m in enumerate(topo_order, 1):
            info = modules[m]
            deps = ",".join(info["local_imports"]) if info["local_imports"] else "-"
            ol_ok = "olean" if olean_path_for(lean_root, m).is_file() else "no-olean"
            print(
                f"  {idx:02d}. {m:<40s} [{info['trust_boundary']:<22s}] "
                f"lines={info['lines']:4d} pub_thms={len(info['public_theorems']):3d} "
                f"({ol_ok}) deps=[{deps}]"
            )
        if args.json_out:
            summary = {
                "schema_version": "verify_lean_suite_v1",
                "mode": "list_topo",
                "total_modules": len(modules),
                "tb_a_count": len(tb_a_mods),
                "tb_b_count": len(tb_b_mods),
                "import_cycles": 0,
                "topological_order": topo_order,
            }
            Path(args.json_out).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        return 0

    lean_exe = find_lean_executable(args.lean_exe)
    allowed = set(STANDARD_AXIOMS) | set(PUBLISHED_N3_AXIOMS)
    if args.allow_legacy_n4:
        allowed.add(LEGACY_N4_AXIOM)

    if args.verify_tb_a:
        targets = tb_a_mods
        tba_build_order = tb_a_mods
    elif args.verify_tb_b:
        targets = tb_b_mods
        tba_build_order = []
    elif args.verify_all:
        targets = topo_order
        tba_build_order = tb_a_mods
    else:
        targets = [x.strip() for x in args.only.split(",") if x.strip()]
        for t in targets:
            if t not in modules:
                print(f"FAIL: Unknown module in --only: {t}", file=sys.stderr)
                return 1
        tba_targets = [t for t in targets if modules[t]["trust_boundary"].startswith("A")]
        tba_build_order = (
            collect_dependency_closure(tba_targets, modules, topo_order) if tba_targets else []
        )

    compiled: list[dict[str, Any]] = []
    for m in tba_build_order:
        need_compile = (args.rebuild and m in targets) or (not is_olean_fresh(lean_root, m, modules))
        if need_compile:
            sec = compile_module_sequential(lean_exe, lean_root, m)
            compiled.append({"module": m, "action": "compiled", "elapsed_sec": round(sec, 3)})
            print(f"[BUILD -j 1] ProtocolC/{m}.lean -> OK ({sec:.2f}s)")
        else:
            compiled.append({"module": m, "action": "reused_fresh_olean", "elapsed_sec": 0.0})
            print(f"[OLEAN FRESH] ProtocolC/{m}.olean")

    for m in targets:
        if modules[m]["trust_boundary"].startswith("B"):
            if not olean_path_for(lean_root, m).is_file():
                print(
                    f"FAIL: Pre-built .olean missing for TB-B module ProtocolC.{m}; "
                    f"run `lake build ProtocolC.{m}` first (verify_lean_suite never spawns lake build).",
                    file=sys.stderr,
                )
                return 1
            compiled.append({"module": m, "action": "readonly_mathlib_olean", "elapsed_sec": 0.0})
            print(f"[OLEAN TB-B] ProtocolC/{m}.olean (read-only)")

    axiom_results: list[dict[str, Any]] = []
    all_passed = True
    for m in targets:
        thms = modules[m]["public_theorems"]
        is_tb_b = modules[m]["trust_boundary"].startswith("B")
        res = check_module_axioms(lean_exe, lean_root, m, thms, allowed, include_mathlib=is_tb_b)
        res["trust_boundary"] = modules[m]["trust_boundary"]
        axiom_results.append(res)
        status = "PASS" if res["passed"] else "FAIL"
        tb_tag = "TB-B" if is_tb_b else "TB-A"
        print(
            f"[AXIOMS {status} {tb_tag}] ProtocolC.{m}: {res['theorems_checked']} kernel theorems checked "
            f"({res['elapsed_sec']:.2f}s) | axioms={res['axioms_used']}"
        )
        if not res["passed"]:
            all_passed = False
            if res["forbidden_hits"]:
                print(f"  FORBIDDEN: {res['forbidden_hits'][:5]}", file=sys.stderr)
            if res["unexpected_hits"]:
                print(f"  UNEXPECTED: {res['unexpected_hits'][:5]}", file=sys.stderr)

    if args.json_out:
        mode_name = (
            "verify_tb_a"
            if args.verify_tb_a
            else ("verify_tb_b" if args.verify_tb_b else ("verify_all" if args.verify_all else "only"))
        )
        summary = {
            "schema_version": "verify_lean_suite_v2",
            "mode": mode_name,
            "targets": targets,
            "tba_build_order": tba_build_order,
            "compiled": compiled,
            "axiom_results": axiom_results,
            "all_passed": all_passed,
        }
        Path(args.json_out).write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")

    return 0 if all_passed else 1


if __name__ == "__main__":
    raise SystemExit(main())
