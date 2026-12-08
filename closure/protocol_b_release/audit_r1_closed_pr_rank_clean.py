"""Strictly repo-portable audit cleanly isolating closed R1 (B1-03) PR rank (87)
from unreferenced exploratory `tree3-r1-original-*` files (max_rank = 528).

Resolves PB-M2-M03 without hardcoding any machine-specific paths.
Reads upstream files strictly read-only and writes `r1_pr_rank_audit_clean.json`
(UTF-8 without BOM) beside this script.
"""
from __future__ import annotations

import ast
import hashlib
import json
import os
import sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.setrecursionlimit(30000)

HERE = Path(__file__).resolve().parent


def find_udc() -> Path:
    for env_key in ("HADWIGER_TRANSFER_CUTOFF", "ASTRA_UDC", "HADWIGER_UDC"):
        val = os.environ.get(env_key)
        if val:
            p = Path(val).resolve()
            if (p / "tree3-r1-closed-raw-g-to-a1-head.json").is_file():
                return p
    for base in [HERE, *HERE.parents]:
        for cand in (
            base / "unit-distance-cutoff",
            base / "hadwiger" / "unit-distance-cutoff",
        ):
            if (cand / "tree3-r1-closed-raw-g-to-a1-head.json").is_file():
                return cand.resolve()
    raise FileNotFoundError(
        "Could not locate unit-distance-cutoff containing "
        "tree3-r1-closed-raw-g-to-a1-head.json. "
        "Set HADWIGER_TRANSFER_CUTOFF or ASTRA_UDC."
    )


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            chunk = fh.read(1 << 20)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def pr_metrics_node(fn_node) -> tuple[int, int, int, int]:
    memo: dict[int, tuple[int, int, int]] = {}
    seen: set[int] = set()

    def go(f) -> tuple[int, int, int]:
        fid = id(f)
        if fid in memo:
            return memo[fid]
        seen.add(fid)
        if f.op in ("z", "s", "p"):
            res = (0, 0, 0)
        elif f.op == "c":
            kids = [go(c) for c in f.children]
            res = (
                1 + max(k[0] for k in kids),
                max(k[1] for k in kids),
                1 + max(k[2] for k in kids),
            )
        elif f.op == "r":
            kids = [go(c) for c in f.children]
            res = (
                2 + max(k[0] for k in kids),
                1 + max(k[1] for k in kids),
                max(k[2] for k in kids),
            )
        else:
            raise ValueError(f"Unknown PR op: {f.op}")
        memo[fid] = res
        return res

    r, dr, dc = go(fn_node)
    return r, dr, dc, len(seen)


def make_pr_str_evaluator():
    cache: dict[str, tuple[int, int, int, int]] = {}

    def eval_str(prog: str) -> tuple[int, int, int, int]:
        res = cache.get(prog)
        if res is not None:
            return res
        rows = prog.split(";")
        ranks: list[int] = []
        recs: list[int] = []
        comps: list[int] = []
        for row in rows:
            op = row[0]
            fields = row[1:].split(".")
            if op in ("z", "s", "p"):
                ranks.append(0)
                recs.append(0)
                comps.append(0)
            elif op == "c":
                refs = [int(x) for x in fields[1:]]
                ranks.append(1 + max(ranks[i] for i in refs))
                recs.append(max(recs[i] for i in refs))
                comps.append(1 + max(comps[i] for i in refs))
            elif op == "r":
                refs = [int(x) for x in fields[1:]]
                ranks.append(2 + max(ranks[i] for i in refs))
                recs.append(1 + max(recs[i] for i in refs))
                comps.append(max(comps[i] for i in refs))
            else:
                raise ValueError(f"Unknown PR op {op!r} in row {row!r}")
        res = (ranks[-1], recs[-1], comps[-1], len(rows))
        cache[prog] = res
        return res

    return eval_str, cache


def extract_ranks_dict_fast(path: Path) -> dict | None:
    sz = path.stat().st_size
    for tail_bytes in (65_536, 1_048_576, 16_000_000):
        with path.open("rb") as fh:
            if sz > tail_bytes:
                fh.seek(sz - tail_bytes)
            raw = fh.read()
        idx = raw.rfind(b'"ranks"')
        if idx >= 0:
            colon = raw.find(b":", idx)
            if colon < 0:
                return None
            tail = raw[colon + 1 :].strip()
            if tail.endswith(b"}"):
                tail = tail[:-1].strip()
            if tail == b"{}":
                return {}
            try:
                obj = json.loads(tail.decode("utf-8"))
                return obj if isinstance(obj, dict) else None
            except Exception:
                return None
        if sz <= tail_bytes:
            return None
    return None


def summarize_progs(label: str, progs: list[str], eval_str) -> dict:
    best = (-1, -1, -1, -1, "")
    for prog in progs:
        r, dr, dc, ops = eval_str(prog)
        if (r, ops) > (best[0], best[3]):
            best = (r, dr, dc, ops, prog[:80])
    return {
        "label": label,
        "count": len(progs),
        "max_rank": best[0],
        "max_rec_depth": best[1],
        "max_comp_depth": best[2],
        "max_ops": best[3],
        "witness_prefix": best[4],
    }


def extract_pr_strings_from_ranks(ranks: dict) -> list[str]:
    out: list[str] = []
    for k in ranks.keys():
        prog = k[2:] if k.startswith("g:") else k
        if prog and prog[0] in ("z", "s", "p", "c", "r") and (";" in prog or "." in prog):
            out.append(prog)
    return out


def local_imports(udc: Path, mod_name: str) -> set[str]:
    p = udc / f"{mod_name}.py"
    if not p.is_file():
        return set()
    tree = ast.parse(p.read_text(encoding="utf-8", errors="ignore"))
    out: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                name = alias.name.split(".")[0]
                if (udc / f"{name}.py").is_file():
                    out.add(name)
        elif isinstance(node, ast.ImportFrom) and node.module:
            name = node.module.split(".")[0]
            if (udc / f"{name}.py").is_file():
                out.add(name)
    return out


CLOSED_R1_ROOT_MODULES = [
    # Final cut & downstream (13 sources)
    "tree3_r1_audited_axis_endpoint",
    "tree3_r1_audited_axes_to_geometry",
    "tree3_r1_audited_axis_price",
    "tree3_raw_possible_oriented_axes",
    "tree3_raw_bernstein_oriented_packet",
    "tree3_raw_possible_positive_zero_bank",
    "tree3_raw_possible_preselected_crossings",
    "tree3_raw_possible_positive_crossing",
    "tree3_raw_possible_span_cases",
    "tree3_raw_prefix_r1_horner_retag",
    "tree3_raw_prefix_r1_horner_retag_inputs",
    "tree3_raw_prefix_r1_horner_retag_lookup",
    "tree3_raw_bernstein_collapsed_packet",
    # Archive geometric wrapper (6 sources)
    "tree3_raw_possible_geometric_price",
    "tree3_raw_prefix_before_mesh",
    "tree3_raw_prefix_crt_words",
    "tree3_pr_history_crt",
    "tree3_raw_possible_margin_reads",
    "tree3_raw_possible_premesh_axes",
    "tree3_raw_possible_premesh_site",
    # Upstream physical-axis proof (20 sources)
    "tree3_raw_possible_all_axes_price",
    "tree3_raw_possible_bracket_account",
    "tree3_raw_bernstein_binomial_ends",
    "tree3_raw_bernstein_global_basis",
    "tree3_raw_affine_physical_stages",
    "tree3_raw_affine_physical_join",
    "tree3_raw_affine_shared_readers",
    "tree3_raw_affine_final_price",
    "tree3_raw_possible_reader_common",
    "tree3_raw_possible_schedule_parts",
    "tree3_raw_possible_schedule_relabel",
    "tree3_raw_possible_schedule_source",
    "tree3_r1_audited_private_schedule_model",
    "tree3_raw_possible_true_bracket",
    "tree3_raw_possible_physical_readers",
    "tree3_raw_possible_original_polynomial",
    "tree3_raw_possible_shifted_site",
    "tree3_raw_bernstein_before_stage",
    "tree3_raw_bernstein_physical_tape",
]


def main() -> None:
    udc = find_udc()
    if str(udc) not in sys.path:
        sys.path.insert(0, str(udc))

    import pr_syntax
    from tree3_raw_prefix_deduction_formula import registry
    from tree3_raw_prefix_extended_registry import layout

    eval_str, cache = make_pr_str_evaluator()

    # 1. Verify pinned closed R1 output head & price JSONs
    head_path = udc / "tree3-r1-closed-raw-g-to-a1-head.json"
    price_path = udc / "tree3-r1-closed-raw-g-to-a1-price.json"
    head_sha = sha256_file(head_path)
    price_sha = sha256_file(price_path)
    assert head_sha == "7639fced319a454084f934d142addef40584c518c68c1ffdfd2719a94208ef2a", head_sha
    assert price_sha == "05d2b53c119c54c40767404a06ecd75c43885162531b3503f383cd3f9a7f3ac6", price_sha

    head_ranks = extract_ranks_dict_fast(head_path)
    assert head_ranks == {}, f"Expected empty ranks on closed R1 head, got {len(head_ranks or {})}"

    price_data = json.loads(price_path.read_text(encoding="utf-8"))
    assert price_data.get("open_proof_assumptions", -1) == 0

    # 2. Cross-check fast O(len) string evaluator against pr_syntax AST evaluator (25/25)
    _, core_order, _ = registry()
    for fn in core_order[:25]:
        s = pr_syntax.serialize(fn)
        assert eval_str(s) == pr_metrics_node(fn)

    # 3. Audit core registries (bare PR functions)
    _, horner_order = layout("horner")
    _, bern_order = layout("bernstein")
    bare_catalogues = [
        summarize_progs("G_raw core (235)", [pr_syntax.serialize(f) for f in core_order], eval_str),
        summarize_progs("layout('horner') (265)", [pr_syntax.serialize(f) for f in horner_order], eval_str),
        summarize_progs("layout('bernstein') bare PR functions (945)", [pr_syntax.serialize(f) for f in bern_order], eval_str),
    ]
    bare_pr_rank = max(c["max_rank"] for c in bare_catalogues)
    assert bare_pr_rank == 85, f"Expected bare PR rank 85, got {bare_pr_rank}"

    # 4. Compute exact static AST transitive import closure of closed R1 (20+13+6 sources)
    closure: set[str] = set()
    stack = [m for m in CLOSED_R1_ROOT_MODULES if (udc / f"{m}.py").is_file()]
    while stack:
        m = stack.pop()
        if m in closure:
            continue
        closure.add(m)
        for dep in local_imports(udc, m):
            if dep not in closure:
                stack.append(dep)

    orig_mod_hits = sorted(m for m in closure if m.startswith("tree3_r1_original"))
    orig_str_hits: list[str] = []
    for m in sorted(closure):
        txt = (udc / f"{m}.py").read_text(encoding="utf-8", errors="ignore")
        if "r1_original" in txt or "r1-original" in txt:
            orig_str_hits.append(m)
    assert not orig_mod_hits, f"Exploratory r1_original modules in closed R1 closure: {orig_mod_hits}"
    assert not orig_str_hits, f"Exploratory r1_original string refs in closed R1 closure: {orig_str_hits}"

    # 5. Scan ALL tree3-raw-*.json (reachable closed-R1 family) vs exploratory tree3-r1-original-*.json
    reachable_raw_stats: list[dict] = []
    audited_r1_stats: list[dict] = []
    exploratory_orig_stats: list[dict] = []

    all_jsons = sorted(set(udc.glob("tree3-raw-*.json")) | set(udc.glob("tree3-r1-*.json")))
    for p in all_jsons:
        ranks = extract_ranks_dict_fast(p)
        if not ranks:
            continue
        progs = extract_pr_strings_from_ranks(ranks)
        if not progs:
            continue
        row = summarize_progs(p.name, progs, eval_str)
        row["n_ranks"] = len(ranks)
        if p.name.startswith("tree3-r1-original-"):
            exploratory_orig_stats.append(row)
        elif p.name.startswith("tree3-raw-"):
            reachable_raw_stats.append(row)
        else:
            audited_r1_stats.append(row)

    reachable_rank_maps_max = max(
        [*(r["max_rank"] for r in reachable_raw_stats), *(r["max_rank"] for r in audited_r1_stats)],
        default=0,
    )
    audited_closed_r1_max = max(bare_pr_rank, reachable_rank_maps_max)
    assert audited_closed_r1_max == 87, f"Expected audited closed R1 max PR rank 87, got {audited_closed_r1_max}"

    exploratory_max = max((r["max_rank"] for r in exploratory_orig_stats), default=0)

    report = {
        "audit_id": "PB-M2-M03-CLEAN-R1-PR-RANK",
        "purpose": "Cleanly separate audited closed R1 (B1-03) PR rank (87) from unreferenced exploratory tree3-r1-original-* files (max_rank = 528)",
        "closed_r1_output_head": {
            "file": "tree3-r1-closed-raw-g-to-a1-head.json",
            "file_sha256": head_sha,
            "external_pr_ranks_count": 0,
            "price_file": "tree3-r1-closed-raw-g-to-a1-price.json",
            "price_file_sha256": price_sha,
            "open_proof_assumptions": price_data["open_proof_assumptions"],
            "sequent_nodes_le": price_data.get("sequent_nodes_le") or price_data.get("total_sequent_nodes_le"),
            "context": price_data.get("context"),
            "width": price_data.get("width"),
            "rw_lt_power": price_data.get("rw_lt_power"),
        },
        "closed_r1_reachable": {
            "audited_max_pr_rank": audited_closed_r1_max,
            "bare_pr_function_max_rank": bare_pr_rank,
            "graph_name_predicate_max_rank": reachable_rank_maps_max,
            "ast_cross_check_passed": "25/25",
            "transitive_closure_module_count": len(closure),
            "exploratory_r1_original_module_refs": 0,
            "exploratory_r1_original_string_refs": 0,
            "bare_catalogues": bare_catalogues,
            "reachable_tree3_raw_heads_with_ranks": len(reachable_raw_stats),
            "reachable_tree3_r1_non_original_heads_with_ranks": len(audited_r1_stats),
            "top_reachable_rank_maps": sorted(
                reachable_raw_stats + audited_r1_stats,
                key=lambda x: (x["max_rank"], x["count"]),
                reverse=True,
            )[:10],
        },
        "exploratory_directory_scan_excluded": {
            "referenced_by_closed_r1": False,
            "exclusion_proof": "0 modules and 0 string references in transitive import closure of all 20 upstream + 13 downstream + 6 archive closed-R1 root scripts",
            "file_prefix": "tree3-r1-original-*.json",
            "heads_with_ranks_count": len(exploratory_orig_stats),
            "max_rank_exploratory_only": exploratory_max,
            "note": "Do NOT report exploratory_max (528) as closed R1 PR rank; closed R1 audited max PR rank is 87.",
        },
        "unique_serialized_pr_programs_evaluated": len(cache),
    }

    out_path = HERE / "r1_pr_rank_audit_clean.json"
    out_path.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(
        f"[OK] Closed R1 audited PR rank = {audited_closed_r1_max} "
        f"(bare={bare_pr_rank}, graph_name={reachable_rank_maps_max}, "
        f"closure_modules={len(closure)}, orig_refs=0); "
        f"excluded exploratory tree3-r1-original-* ({len(exploratory_orig_stats)} heads, max_rank={exploratory_max}); "
        f"wrote {out_path.name}",
        flush=True,
    )


if __name__ == "__main__":
    main()
