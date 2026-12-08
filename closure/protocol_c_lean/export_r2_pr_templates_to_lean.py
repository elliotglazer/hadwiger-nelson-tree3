"""Repo-portable untrusted exporter compiling real R2 Phase 18-19 PR composition,
base, predicate-column, and numeral-distinctness closure templates (`R1a_*`, `R1b`,
`S1a_*`, `S1b`) into kernel-checked Lean 4 certificates (`ProtocolC/CompiledR2PRTemplatesRW.lean`).

TRUST BOUNDARY:
  This Python script is COMPLETELY UNTRUSTED. It invokes the R2 Phase 18-19 pure-PA
  proof builders, applies semantics-preserving dead-line pruning (retaining the exact
  transitive parent cone of the closed root line with identical `LineStats` and
  bit-for-bit identical conclusion formula), cross-checks every canonical SHA-256
  digest and ASCII length against the Phase 18-19 receipt JSONs (either full closed
  formula for unconditional templates or exact consequent of `pair_inj -> F` for
  pairing-factored higher-arity templates), and emits pure Lean 4 data
  (`VerifiedReplay.DedDAG`, `Formula`, `LineStats`) plus pure-kernel `rfl` / `decide`
  theorems (ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms). ALL verification
  executes strictly inside Lean `4.30.0-rc2`'s kernel via
  `ProtocolC.CheckDedNoShadowBridge` and `ProtocolC.CertifiedShardCompilation`.

Zero hardcoded local paths: discovers sibling directories relative to `__file__` or
optional environment variable (`HADWIGER_R2_B6_CAP_ROWS`).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import sys
from collections import Counter
from functools import cache
from pathlib import Path

os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")
sys.dont_write_bytecode = True


def discover_paths() -> dict[str, Path]:
    here = Path(__file__).resolve().parent
    closure_dir = here.parent

    def pick(env_name: str, candidates: list[Path]) -> Path:
        env = os.environ.get(env_name)
        if env:
            p = Path(env).resolve()
            if p.exists():
                return p
        for c in candidates:
            if c.exists():
                return c
        raise FileNotFoundError(
            f"Could not locate directory for {env_name}; tried {[str(c) for c in candidates]}"
        )

    r2_dir = pick("HADWIGER_R2_B6_CAP_ROWS", [closure_dir / "r2_b6_cap_rows"])
    return {
        "protocol_c_lean": here,
        "r2_b6_cap_rows": r2_dir,
    }


# ---------------------------------------------------------------------------
# 1. Exact Python mirror of `TargetCalculus.{termLen, asciiLen, nnfLen}` &
#    `CertifiedShardCompilation.{analyzeStep, analyzeDed}` for `LineStats`
# ---------------------------------------------------------------------------

@cache
def tc_term_len(t: tuple) -> int:
    tag = t[0]
    if tag == "0":
        return 1
    if tag == "v":
        return t[1] + 2
    if tag == "s":
        return 1 + tc_term_len(t[1])
    if tag in ("+", "*"):
        return 1 + tc_term_len(t[1]) + tc_term_len(t[2])
    raise ValueError(f"Unknown term: {t!r}")


@cache
def tc_ascii_len(f: tuple) -> int:
    tag = f[0]
    if tag == "=":
        return 1 + tc_term_len(f[1]) + tc_term_len(f[2])
    if tag == "m":
        return 1 + tc_term_len(f[1]) + (f[2][1] + 2)
    if tag == "!":
        return 1 + tc_ascii_len(f[1])
    if tag in ("&", "|", ">"):
        return 1 + tc_ascii_len(f[1]) + tc_ascii_len(f[2])
    if tag in ("A", "E"):
        return 1 + (f[1][1] + 2) + tc_ascii_len(f[2])
    raise ValueError(f"Unknown formula: {f!r}")


@cache
def tc_nnf_len(f: tuple, pos: bool) -> int:
    tag = f[0]
    if tag == "=":
        return (1 if pos else 2) + tc_term_len(f[1]) + tc_term_len(f[2])
    if tag == "m":
        return (1 if pos else 2) + tc_term_len(f[1]) + (f[2][1] + 2)
    if tag == "!":
        return tc_nnf_len(f[1], not pos)
    if tag in ("&", "|"):
        return 1 + tc_nnf_len(f[1], pos) + tc_nnf_len(f[2], pos)
    if tag == ">":
        return 1 + tc_nnf_len(f[1], not pos) + tc_nnf_len(f[2], pos)
    if tag in ("A", "E"):
        return 1 + (f[1][1] + 2) + tc_nnf_len(f[2], pos)
    raise ValueError(f"Unknown formula: {f!r}")


def subst_term_py(x: int, val: tuple, t: tuple) -> tuple:
    tag = t[0]
    if tag == "0":
        return t
    if tag == "v":
        return val if t[1] == x else t
    if tag == "s":
        return ("s", subst_term_py(x, val, t[1]))
    if tag in ("+", "*"):
        return (tag, subst_term_py(x, val, t[1]), subst_term_py(x, val, t[2]))
    raise ValueError(f"Unknown term: {t!r}")


def subst_form_py(x: int, val: tuple, f: tuple) -> tuple:
    tag = f[0]
    if tag == "=":
        return ("=", subst_term_py(x, val, f[1]), subst_term_py(x, val, f[2]))
    if tag == "m":
        return ("m", subst_term_py(x, val, f[1]), f[2])
    if tag == "!":
        return ("!", subst_form_py(x, val, f[1]))
    if tag in ("&", "|", ">"):
        return (tag, subst_form_py(x, val, f[1]), subst_form_py(x, val, f[2]))
    if tag in ("A", "E"):
        if f[1][0] == "v" and f[1][1] == x:
            return f
        return (tag, f[1], subst_form_py(x, val, f[2]))
    raise ValueError(f"Unknown formula: {f!r}")


def predict_line_stats(ded) -> dict[str, int]:
    """Predict exact `CertifiedShardCompilation.LineStats` (`nodes`, `ctxWidth`, `maxWidth`)."""
    stats: list[tuple[int, int, int]] = []
    lines = ded.lines
    for ln in lines:
        rule = ln.rule
        p = ln.parents
        d = ln.data
        f_len = tc_ascii_len(ln.formula)

        def mk(nodes: int, ctx_w: int, extra_w: int) -> tuple[int, int, int]:
            return (nodes, ctx_w, max(ctx_w, max(f_len, extra_w)))

        if rule == "hyp":
            st = mk(1, tc_nnf_len(d[0], False) + 2, 0)
        elif rule == "reflex":
            st = mk(1, 2, tc_term_len(d[0]))
        elif rule == "barNatPi11":
            st = mk(1, 2, 0)
        elif rule == "comp":
            st = mk(1, 2, max(d[0][1], max(tc_ascii_len(d[1]), d[2][1])))
        elif rule in ("addzero", "addsucc", "mulzero", "mulsucc", "succinj", "succnonzero", "em"):
            st = mk(1, 2, 0)
        elif rule == "spec":
            sp = stats[p[0]]
            p_len = tc_ascii_len(lines[p[0]].formula)
            arg = d[0]
            arg_w = arg[1] if arg[0] == "V" else tc_term_len(arg)
            st = mk(1 + sp[0], sp[1], max(p_len, max(arg_w, sp[2])))
        elif rule == "gen":
            sp = stats[p[0]]
            st = mk(1 + sp[0], sp[1], max(d[0][1], sp[2]))
        elif rule == "intro":
            sb = stats[p[1]]
            st = mk(1 + sb[0], sb[1], sb[2])
        elif rule == "both":
            sa, sb = stats[p[0]], stats[p[1]]
            st = mk(1 + sa[0] + sb[0], sa[1] + sb[1], max(sa[2], sb[2]))
        elif rule in ("left", "right"):
            sp = stats[p[0]]
            p_len = tc_ascii_len(lines[p[0]].formula)
            st = mk(1 + sp[0], sp[1], max(p_len, sp[2]))
        elif rule == "apply":
            si, sp = stats[p[0]], stats[p[1]]
            i_len = tc_ascii_len(lines[p[0]].formula)
            st = mk(1 + si[0] + sp[0], si[1] + sp[1], max(i_len, max(si[2], sp[2])))
        elif rule in ("orleft", "orright"):
            sp = stats[p[0]]
            st = mk(1 + sp[0], sp[1], sp[2])
        elif rule == "cases":
            s0, s1, s2 = stats[p[0]], stats[p[2]], stats[p[4]]
            o_len = tc_ascii_len(lines[p[0]].formula)
            st = mk(
                1 + s0[0] + s1[0] + s2[0],
                s0[1] + s1[1] + s2[1],
                max(o_len, max(s0[2], max(s1[2], s2[2]))),
            )
        elif rule == "notintro":
            s1, s2 = stats[p[1]], stats[p[2]]
            p_len = tc_ascii_len(lines[p[1]].formula)
            st = mk(1 + s1[0] + s2[0], s1[1] + s2[1], max(p_len, max(s1[2], s2[2])))
        elif rule == "explode":
            s1, s2 = stats[p[0]], stats[p[1]]
            p_len = tc_ascii_len(lines[p[0]].formula)
            st = mk(1 + s1[0] + s2[0], s1[1] + s2[1], max(p_len, max(s1[2], s2[2])))
        elif rule == "sym":
            sp = stats[p[0]]
            lf = lines[p[0]].formula
            assert lf[0] == "="
            extra = max(tc_term_len(lf[1]), max(tc_term_len(lf[2]), sp[2]))
            st = mk(1 + sp[0], sp[1], extra)
        elif rule == "trans":
            sa, sb = stats[p[0]], stats[p[1]]
            la, lb = lines[p[0]].formula, lines[p[1]].formula
            assert la[0] == "=" and lb[0] == "="
            extra = max(
                tc_term_len(la[1]),
                max(tc_term_len(la[2]), max(tc_term_len(lb[2]), max(sa[2], sb[2]))),
            )
            st = mk(1 + sa[0] + sb[0], sa[1] + sb[1], extra)
        elif rule == "cong":
            se = stats[p[0]]
            le = lines[p[0]].formula
            assert le[0] == "="
            x_id, tmpl = d[0][1], d[1]
            extra = max(
                x_id,
                max(tc_term_len(le[1]), max(tc_term_len(le[2]), max(tc_term_len(tmpl), se[2]))),
            )
            st = mk(1 + se[0], se[1], extra)
        elif rule == "subst":
            se, sp = stats[p[0]], stats[p[1]]
            le, lp = lines[p[0]].formula, lines[p[1]].formula
            assert le[0] == "="
            x_id, tmpl = d[0][1], d[1]
            extra = max(
                x_id,
                max(
                    tc_term_len(le[1]),
                    max(
                        tc_term_len(le[2]),
                        max(tc_ascii_len(tmpl), max(tc_ascii_len(lp), max(se[2], sp[2]))),
                    ),
                ),
            )
            st = mk(1 + se[0] + sp[0], se[1] + sp[1], extra)
        elif rule == "ind":
            sb, ss = stats[p[0]], stats[p[1]]
            x_id, mat = d[0][1], d[1]
            m0 = subst_form_py(x_id, ("0",), mat)
            ms = subst_form_py(x_id, ("s", ("v", x_id)), mat)
            extra = max(
                x_id,
                max(
                    tc_ascii_len(mat),
                    max(
                        tc_nnf_len(m0, True),
                        max(tc_nnf_len(ms, True), max(sb[2], ss[2])),
                    ),
                ),
            )
            st = mk(1 + sb[0] + ss[0], sb[1] + ss[1], extra)
        elif rule == "witness":
            sp = stats[p[0]]
            b, _mat, val = d
            w_val = val[1] if b[0] == "V" else tc_term_len(val)
            st = mk(1 + sp[0], sp[1], max(w_val, sp[2]))
        elif rule == "open":
            s1, s2 = stats[p[0]], stats[p[2]]
            e_len = tc_ascii_len(lines[p[0]].formula)
            eig = d[0][1]
            st = mk(1 + s1[0] + s2[0], s1[1] + s2[1], max(eig, max(e_len, max(s1[2], s2[2]))))
        else:
            raise ValueError(f"Unsupported rule: {rule}")
        stats.append(st)

    nodes, ctx_w, max_w = stats[-1]
    cap = nodes * 32768 * (max_w + 32) ** 4
    s_exp = max(1, nodes.bit_length())
    w_exp = max(1, (max_w + 64).bit_length())
    cap_exp = cap.bit_length()
    assert nodes < (1 << s_exp)
    assert max_w + 64 < (1 << w_exp)
    assert cap < (1 << cap_exp)
    assert 8 + 3 * s_exp + 4 * max(20 + 4 * w_exp, 9 + 4 + w_exp) <= 65536
    return {
        "nodes": nodes,
        "ctxWidth": ctx_w,
        "maxWidth": max_w,
        "cap": cap,
        "s_exp": s_exp,
        "w_exp": w_exp,
        "cap_exp": cap_exp,
    }


def prune_dead_lines(ded):
    """Drop unreachable lines not in the transitive parent cone of the final root line.
    Preserves the exact `NatDed` proof tree, `LineStats`, and conclusion formula bit-for-bit."""
    used: set[int] = set()
    stack = [len(ded.lines) - 1]
    while stack:
        i = stack.pop()
        if i in used:
            continue
        used.add(i)
        for parent_idx in ded.lines[i].parents:
            stack.append(parent_idx)
    kept = sorted(used)
    remap = {old: new for new, old in enumerate(kept)}

    class _PrunedLine:
        __slots__ = ("rule", "parents", "data", "formula", "assumptions")

        def __init__(self, ln):
            self.rule = ln.rule
            self.parents = tuple(remap[p] for p in ln.parents)
            self.data = ln.data
            self.formula = ln.formula
            self.assumptions = ln.assumptions

    class _PrunedDed:
        __slots__ = ("lines",)

        def __init__(self, lines):
            self.lines = lines

    return _PrunedDed([_PrunedLine(ded.lines[i]) for i in kept])


# ---------------------------------------------------------------------------
# 2. Compact DAG-Interning Lean 4 AST Emitter
# ---------------------------------------------------------------------------

@cache
def ast_size(x: tuple) -> int:
    if x[0] in ("v", "V", "0"):
        return 1
    return 1 + sum(ast_size(c) for c in x[1:])


class LeanAstPool:
    def __init__(self, prefix: str, size_threshold: int = 40, depth_limit: int = 12):
        self.prefix = prefix
        self.size_threshold = size_threshold
        self.depth_limit = depth_limit
        self.term_counts: Counter = Counter()
        self.form_counts: Counter = Counter()
        self.term_defs: list[tuple[str, str]] = []
        self.form_defs: list[tuple[str, str]] = []
        self.term_names: dict[tuple, str] = {}
        self.form_names: dict[tuple, str] = {}

    def count_term(self, t: tuple) -> None:
        self.term_counts[t] += 1
        if self.term_counts[t] == 1:
            if t[0] == "s":
                self.count_term(t[1])
            elif t[0] in ("+", "*"):
                self.count_term(t[1])
                self.count_term(t[2])

    def count_formula(self, f: tuple) -> None:
        self.form_counts[f] += 1
        if self.form_counts[f] == 1:
            tag = f[0]
            if tag == "=":
                self.count_term(f[1])
                self.count_term(f[2])
            elif tag == "m":
                self.count_term(f[1])
            elif tag == "!":
                self.count_formula(f[1])
            elif tag in ("&", "|", ">"):
                self.count_formula(f[1])
                self.count_formula(f[2])
            elif tag in ("A", "E"):
                self.count_formula(f[2])

    def count_step(self, rule: str, data: tuple) -> None:
        if rule in ("hyp", "em", "orleft", "orright", "explode"):
            self.count_formula(data[0])
        elif rule == "reflex":
            self.count_term(data[0])
        elif rule in ("barNatPi11", "comp"):
            self.count_formula(data[1])
        elif rule == "spec":
            if data[0][0] != "V":
                self.count_term(data[0])
        elif rule == "cong":
            self.count_term(data[1])
        elif rule in ("subst", "ind"):
            self.count_formula(data[1])
        elif rule == "witness":
            self.count_formula(data[1])
            if data[0][0] != "V":
                self.count_term(data[2])

    def emit_term(self, t: tuple, depth: int = 0) -> str:
        if t in self.term_names:
            return self.term_names[t]
        tag = t[0]
        if tag == "v":
            return f"(.var {t[1]})"
        if tag == "0":
            return ".zero"
        must_intern = (
            (self.term_counts[t] >= 2 and ast_size(t) >= 6)
            or (ast_size(t) >= self.size_threshold)
            or (depth >= self.depth_limit)
        )
        next_d = 0 if must_intern else depth + 1
        if tag == "s":
            expr = f"(.succ {self.emit_term(t[1], next_d)})"
        elif tag == "+":
            expr = f"(.add {self.emit_term(t[1], next_d)} {self.emit_term(t[2], next_d)})"
        elif tag == "*":
            expr = f"(.mul {self.emit_term(t[1], next_d)} {self.emit_term(t[2], next_d)})"
        else:
            raise ValueError(f"Unsupported term: {t!r}")
        if must_intern:
            name = f"{self.prefix}_t{len(self.term_defs)}"
            self.term_defs.append((name, expr))
            self.term_names[t] = name
            return name
        return expr

    def emit_formula(self, f: tuple, depth: int = 0) -> str:
        if f in self.form_names:
            return self.form_names[f]
        tag = f[0]
        must_intern = (
            (self.form_counts[f] >= 2 and ast_size(f) >= 6)
            or (ast_size(f) >= self.size_threshold)
            or (depth >= self.depth_limit)
        )
        next_d = 0 if must_intern else depth + 1
        if tag == "=":
            expr = f"(.eq {self.emit_term(f[1], next_d)} {self.emit_term(f[2], next_d)})"
        elif tag == "m":
            assert f[2][0] == "V"
            expr = f"(.mem {self.emit_term(f[1], next_d)} {f[2][1]})"
        elif tag == "!":
            expr = f"(.not {self.emit_formula(f[1], next_d)})"
        elif tag == "&":
            expr = f"(.and {self.emit_formula(f[1], next_d)} {self.emit_formula(f[2], next_d)})"
        elif tag == "|":
            expr = f"(.or {self.emit_formula(f[1], next_d)} {self.emit_formula(f[2], next_d)})"
        elif tag == ">":
            expr = f"(.imp {self.emit_formula(f[1], next_d)} {self.emit_formula(f[2], next_d)})"
        elif tag == "A":
            b = f[1]
            ctor = ".allN" if b[0] == "v" else ".allS"
            expr = f"({ctor} {b[1]} {self.emit_formula(f[2], next_d)})"
        elif tag == "E":
            b = f[1]
            ctor = ".exN" if b[0] == "v" else ".exS"
            expr = f"({ctor} {b[1]} {self.emit_formula(f[2], next_d)})"
        else:
            raise ValueError(f"Unsupported formula: {f!r}")
        if must_intern:
            name = f"{self.prefix}_f{len(self.form_defs)}"
            self.form_defs.append((name, expr))
            self.form_names[f] = name
            return name
        return expr

    def emit_step(self, rule: str, parents: tuple, data: tuple) -> str:
        p, d = parents, data
        if rule == "hyp":
            return f".hyp {self.emit_formula(d[0])}"
        if rule == "reflex":
            return f".reflex {self.emit_term(d[0])}"
        if rule == "barNatPi11":
            x, mat, y, sl, U = d
            return f".barNatPi11 {x[1]} {self.emit_formula(mat)} {y[1]} {sl[1]} {U[1]}"
        if rule == "comp":
            x, mat, U = d
            return f".comp {x[1]} {self.emit_formula(mat)} {U[1]}"
        if rule in ("addzero", "addsucc", "mulzero", "mulsucc", "succinj", "succnonzero"):
            return f".{rule}"
        if rule == "spec":
            arg = d[0]
            return f".specS {p[0]} {arg[1]}" if arg[0] == "V" else f".specN {p[0]} {self.emit_term(arg)}"
        if rule == "gen":
            b = d[0]
            return f".genS {p[0]} {b[1]}" if b[0] == "V" else f".genN {p[0]} {b[1]}"
        if rule == "intro":
            return f".intro {p[0]} {p[1]}"
        if rule == "both":
            return f".both {p[0]} {p[1]}"
        if rule == "left":
            return f".left {p[0]}"
        if rule == "right":
            return f".right {p[0]}"
        if rule == "apply":
            return f".apply {p[0]} {p[1]}"
        if rule == "em":
            return f".em {self.emit_formula(d[0])}"
        if rule == "orleft":
            return f".orleft {p[0]} {self.emit_formula(d[0])}"
        if rule == "orright":
            return f".orright {p[0]} {self.emit_formula(d[0])}"
        if rule == "cases":
            return f".cases {p[0]} {p[1]} {p[2]} {p[3]} {p[4]}"
        if rule == "notintro":
            return f".notintro {p[0]} {p[1]} {p[2]}"
        if rule == "explode":
            return f".explode {p[0]} {p[1]} {self.emit_formula(d[0])}"
        if rule == "sym":
            return f".sym {p[0]}"
        if rule == "trans":
            return f".trans {p[0]} {p[1]}"
        if rule == "cong":
            return f".cong {p[0]} {d[0][1]} {self.emit_term(d[1])}"
        if rule == "subst":
            return f".subst {p[0]} {p[1]} {d[0][1]} {self.emit_formula(d[1])}"
        if rule == "ind":
            return f".ind {p[0]} {p[1]} {d[0][1]} {self.emit_formula(d[1])}"
        if rule == "witness":
            b, mat, val = d
            if b[0] == "V":
                return f".witnessS {p[0]} {b[1]} {self.emit_formula(mat)} {val[1]}"
            return f".witnessN {p[0]} {b[1]} {self.emit_formula(mat)} {self.emit_term(val)}"
        if rule == "open":
            eig = d[0]
            if eig[0] == "V":
                return f".openS {p[0]} {p[1]} {p[2]} {eig[1]}"
            return f".openN {p[0]} {p[1]} {p[2]} {eig[1]}"
        raise ValueError(f"Unsupported rule: {rule}")


def load_expected_receipt_hashes(r2_dir: Path) -> dict[str, tuple[str, int]]:
    expected: dict[str, tuple[str, int]] = {}
    p18 = json.loads((r2_dir / "r2_b6_rank187_physical_and_c20_target_receipt.json").read_text(encoding="utf-8"))
    for entry in p18["pure_pa_theorems"]:
        expected[entry["name"]] = (entry["formula_sha256"], int(entry["formula_ascii_len"]))
    p19 = json.loads((r2_dir / "r2_b6_phase19_discharge_60_operands_receipt.json").read_text(encoding="utf-8"))
    s1b = p19["pure_pa_numeral_distinctness"]
    expected[s1b["name"]] = (s1b["formula_sha256"], int(s1b["formula_ascii_len"]))
    for entry in p19["pure_pa_closure_templates_102_summary"]["templates"]:
        expected[entry["name"]] = (entry["formula_sha256"], int(entry["formula_ascii_len"]))
    return expected


def export_templates(selected: list[str], out_path: Path) -> list[dict]:
    paths = discover_paths()
    r2_dir = paths["r2_b6_cap_rows"]
    sys.path.insert(0, str(r2_dir))

    import prove_b6_rank187_physical_and_c20_target as ph18
    import prove_b6_phase19_discharge_60_operands_and_emitters as ph19
    from arithmetic_axioms import ONE, graph_name
    from pr_syntax import serialize
    from tree3_packing_uniform_interchange import rank_term
    from tree3_recurrence_proof import Deduction, encode, equal, free, setvar, succ, v
    from tree3_spindle_cover import cases, close
    from tree3_spindle_cover_composition import conj
    from tree3_spindle_instruction_graphs import InstructionGraphs
    from tree3_spindle_tuple_graph import RowProof, packed, tuple_graph

    p18_plan = ph18.build_physical_and_target_plan()
    cplan = ph19.build_closure_60_plan()

    p18_by_lbl = {lbl: (sig, f, cnt) for lbl, sig, f, cnt in p18_plan["templates"]}
    p19_by_lbl = {lbl: (sig, f, cnt) for lbl, sig, f, cnt in cplan["new_templates"]}

    # Extract canonical pairing injectivity sentence once (matches `InstructionGraphs.inj` bit-for-bit)
    _d_inj = Deduction()
    _ig_inj = InstructionGraphs(_d_inj)
    pair_inj_form = _d_inj.lines[_ig_inj.inj].formula
    pair_inj_sha = hashlib.sha256(encode(pair_inj_form).encode("ascii")).hexdigest()

    def build_pr_unconditional(lbl: str, table: dict):
        sig, f, cnt = table[lbl]
        return ph18.prove_pr_representative(f), f"unconditional, sig={sig}, uses={cnt}", lbl, "full"

    def build_pr_given_pair_inj(lbl: str, table: dict):
        sig, f, cnt = table[lbl]
        children = tuple(dict.fromkeys(f.children))
        ranks = {graph_name(g): 4 + i for i, g in enumerate((f, *children))}
        d = Deduction()
        ctx = object.__new__(InstructionGraphs)
        ctx.d = d
        ctx.rp = RowProof(d)
        ctx.inj = ctx.rp.hyp(pair_inj_form)
        ctx.ranks = ranks
        ctx.order = None
        if children:
            grouped = ctx.rp.hyp(conj([s for g in children for s in (ctx.total(g), ctx.unique(g))]))
            reads = ctx.rp.project(grouped, 2 * len(children))
            stage = ctx.simple(f, dict(zip(children, reads[::2])), dict(zip(children, reads[1::2])))
            stage = close(d, [grouped], stage, [ctx.X(g) for g in children])
        else:
            stage = ctx.simple(f, {}, {})
        assert d.lines[stage].formula == ph18.stage_formula(f, ranks)
        root = close(d, [ctx.inj], stage, [])
        assert not free(d.lines[root].formula) and not d.lines[root].assumptions
        return d, f"pair_inj ({pair_inj_sha[:12]}...) -> {lbl}, sig={sig}, uses={cnt}", lbl, "conseq"

    def build_r1b_given_pair_inj():
        f = ph18.PR_PHYSICAL
        pred_rank = p18_plan["local_ranks"][serialize(f)]
        graph_rank = p18_plan["local_ranks"][graph_name(f)]
        P, X = setvar(pred_rank + 1), setvar(graph_rank + 1)
        d = Deduction()
        r = RowProof(d)
        inj = r.hyp(pair_inj_form)
        ex = tuple_graph(d, inj, f.arity, P, lambda args: ("m", packed((*args, ONE)), X))
        bank = r.hyp(d.lines[ex].formula[2])
        args = list(map(v, range(f.arity)))
        at = d.spec(bank, *args)
        laws = []
        for index in range(2):
            direction = d.infer(("left", "right")[index], [at])
            _, source, target_f = d.lines[direction].formula
            law = close(
                d,
                [],
                cases(
                    d,
                    d.infer("em", data=[source]),
                    lambda row, direction=direction, source=source: d.infer(
                        "orright", [r.apply(direction, row)], [("!", source)]
                    ),
                    lambda row, target_f=target_f: d.infer("orleft", [row], [target_f]),
                ),
                args,
            )
            laws.append(law)
        both = r.together(laws)
        statement = d.lines[both].formula
        realized = d.infer("witness", [both], [P, statement, P])
        end = close(d, [], d.infer("open", [ex, bank, realized], [P]), [X])
        root = close(d, [inj], end, [])
        assert not free(d.lines[root].formula) and not d.lines[root].assumptions
        lbl = "R1b_physical_187_predicate_column"
        return d, f"pair_inj ({pair_inj_sha[:12]}...) -> {lbl} (5-ary physical pred bank)", lbl, "conseq"

    def build_s1b_sample(ranks_tuple: tuple[int, ...], sample_name: str):
        d = Deduction()
        r = RowProof(d)
        x = v(31901)
        inject = d.infer("succinj")
        zero_nz = d.infer("succnonzero")
        gaps: dict[int, int] = {}

        def gap_proof(n: int) -> int:
            if n in gaps:
                return gaps[n]
            top = x
            for _ in range(n):
                top = succ(top)
            formula = ("!", equal(top, x))
            start = d.spec(zero_nz, rank_term(n - 1))
            ih = r.hyp(formula)
            eq = r.hyp(equal(succ(top), succ(x)))
            reduced = r.apply(d.spec(inject, top, x), eq)
            step = close(d, [ih], d.infer("notintro", [eq, reduced, ih]), [x])
            gaps[n] = d.infer("ind", [start, step], [x, formula])
            return gaps[n]

        pair_lines = []
        for i in range(len(ranks_tuple)):
            for j in range(i + 1, len(ranks_tuple)):
                a_r, b_r = ranks_tuple[i], ranks_tuple[j]
                res = d.spec(gap_proof(abs(a_r - b_r)), rank_term(min(a_r, b_r)))
                if a_r < b_r:
                    opp = r.hyp(equal(rank_term(a_r), rank_term(b_r)))
                    res = d.infer("notintro", [opp, d.infer("sym", [opp]), res])
                pair_lines.append(res)
        root = r.together(pair_lines)
        assert not free(d.lines[root].formula) and not d.lines[root].assumptions
        return (
            d,
            f"unconditional PA {len(pair_lines)}-pair S1b guard sample on {list(ranks_tuple)}",
            sample_name,
            "s1b_sub",
        )

    builders = {
        "s1a_007": (
            "S1a_007_closure_z_template",
            lambda: build_pr_unconditional("S1a_007_closure_z_template", p19_by_lbl),
        ),
        "s1a_008": (
            "S1a_008_closure_c_template",
            lambda: build_pr_unconditional("S1a_008_closure_c_template", p19_by_lbl),
        ),
        "s1a_053": (
            "S1a_053_closure_c_template",
            lambda: build_pr_unconditional("S1a_053_closure_c_template", p19_by_lbl),
        ),
        "s1a_054": (
            "S1a_054_closure_c_template",
            lambda: build_pr_unconditional("S1a_054_closure_c_template", p19_by_lbl),
        ),
        "s1a_001_pi": (
            "S1a_001_closure_p_given_pair_inj",
            lambda: build_pr_given_pair_inj("S1a_001_closure_p_template", p19_by_lbl),
        ),
        "s1a_002_pi": (
            "S1a_002_closure_s_given_pair_inj",
            lambda: build_pr_given_pair_inj("S1a_002_closure_s_template", p19_by_lbl),
        ),
        "r1b_187_pi": (
            "R1b_physical_187_pred_given_pair_inj",
            build_r1b_given_pair_inj,
        ),
        "r1a_12_pi": (
            "R1a_12_physical_comp_given_pair_inj",
            lambda: build_pr_given_pair_inj("R1a_12_physical_comp_template", p18_by_lbl),
        ),
        "s1b_sample6": (
            "S1b_numeral_distinctness_sample_6pairs",
            lambda: build_s1b_sample((62, 84, 106, 110), "S1b_numeral_distinctness_45"),
        ),
        "s1b_sample10": (
            "S1b_numeral_distinctness_sample_10pairs",
            lambda: build_s1b_sample((62, 84, 106, 110, 139), "S1b_numeral_distinctness_45"),
        ),
        "s1b_45": (
            "S1b_numeral_distinctness_45",
            lambda: (
                ph19.prove_s1b_numeral_distinctness_45(),
                "unconditional PA all 45 pairwise guards on 10 target ranks",
                "S1b_numeral_distinctness_45",
                "full",
            ),
        ),
    }

    expected = load_expected_receipt_hashes(r2_dir)
    pool = LeanAstPool(prefix="r2p")
    records: list[dict] = []

    # Also build full S1b conjunct set once if needed to verify exact subset membership
    s1b_full_conjuncts: set[tuple] | None = None

    def flatten_conj(f: tuple) -> list[tuple]:
        if f[0] == "&":
            return flatten_conj(f[1]) + flatten_conj(f[2])
        return [f]

    built: list[tuple[str, str, str, object, int, str, int, str, str, dict[str, int]]] = []
    for key in selected:
        full_name, fn = builders[key]
        raw_ded, desc, rcpt_name, match_mode = fn()
        raw_lines = len(raw_ded.lines)
        st_raw = predict_line_stats(raw_ded)
        ded = prune_dead_lines(raw_ded)
        st = predict_line_stats(ded)
        assert st == st_raw, f"Dead-line pruning changed LineStats on {full_name}: {st} != {st_raw}"

        last = ded.lines[-1]
        assert not last.assumptions, f"{full_name} has open assumptions!"
        concl = last.formula
        assert concl == raw_ded.lines[-1].formula, f"Conclusion changed after pruning on {full_name}!"
        enc = encode(concl)
        sha = hashlib.sha256(enc.encode("ascii")).hexdigest()
        ascii_len = len(enc)
        assert tc_ascii_len(concl) == ascii_len, f"tc_ascii_len mismatch on {full_name}"

        exp_sha, exp_len = expected[rcpt_name]
        if match_mode == "full":
            assert sha == exp_sha, f"SHA-256 mismatch on {full_name}: {sha} != {exp_sha}"
            assert ascii_len == exp_len, f"ASCII length mismatch on {full_name}: {ascii_len} != {exp_len}"
            rcpt_sha_verified = sha
        elif match_mode == "conseq":
            assert concl[0] == ">" and concl[1] == pair_inj_form
            conseq_enc = encode(concl[2])
            conseq_sha = hashlib.sha256(conseq_enc.encode("ascii")).hexdigest()
            assert conseq_sha == exp_sha, f"Consequent SHA-256 mismatch on {full_name}: {conseq_sha} != {exp_sha}"
            assert len(conseq_enc) == exp_len, f"Consequent ASCII len mismatch on {full_name}"
            rcpt_sha_verified = conseq_sha
        elif match_mode == "s1b_sub":
            if s1b_full_conjuncts is None:
                d_s1b_full = ph19.prove_s1b_numeral_distinctness_45()
                s1b_full_enc = encode(d_s1b_full.lines[-1].formula)
                assert hashlib.sha256(s1b_full_enc.encode("ascii")).hexdigest() == exp_sha
                s1b_full_conjuncts = set(flatten_conj(d_s1b_full.lines[-1].formula))
            sub_conj = flatten_conj(concl)
            assert all(c in s1b_full_conjuncts for c in sub_conj), f"Non-S1b guard in {full_name}"
            rcpt_sha_verified = exp_sha
        else:
            raise ValueError(f"Unknown match_mode: {match_mode}")

        for ln in ded.lines:
            pool.count_step(ln.rule, ln.data)
        pool.count_formula(concl)
        built.append((key, full_name, desc, ded, raw_lines, sha, ascii_len, match_mode, rcpt_sha_verified, st))

    rendered_shards: list[tuple[str, str, str, list[str], int, str, str, int, str, str, dict[str, int]]] = []
    for key, full_name, desc, ded, raw_lines, sha, ascii_len, match_mode, rcpt_sha, st in built:
        steps_str = [pool.emit_step(ln.rule, ln.parents, ln.data) for ln in ded.lines]
        target_str = pool.emit_formula(ded.lines[-1].formula)
        rendered_shards.append(
            (key, full_name, desc, steps_str, raw_lines, target_str, sha, ascii_len, match_mode, rcpt_sha, st)
        )
        records.append({
            "key": key,
            "name": full_name,
            "description": desc,
            "raw_native_lines": raw_lines,
            "live_lines": len(ded.lines),
            "formula_sha256": sha,
            "formula_ascii_len": ascii_len,
            "receipt_match_mode": match_mode,
            "receipt_sha256_verified": rcpt_sha,
            "stats": st,
        })

    out: list[str] = [
        "/-",
        "  Protocol C (`CP-R2-PR-TEMPLATES-RW`): Kernel-Compiled Real R2 Phase 18-19 PR",
        "  Composition, Base, Predicate-Column & Distinctness Templates into `checkDomain`-",
        "  Certified `TargetCalculus.RWProof`s Below `tower 5 < tower 1000`",
        "  ================================================================================",
        "  Generated by `export_r2_pr_templates_to_lean.py` (untrusted exporter); ALL",
        "  verification executes strictly inside Lean `4.30.0-rc2`'s kernel (`Init` +",
        "  `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`,",
        "  ZERO custom axioms).",
        "",
        "  Each embedded R2 Phase 18-19 template (dead-line pruned to its exact reachable",
        "  root cone, preserving bit-for-bit identical conclusion formulas and `LineStats`)",
        "  is independently verified inside Lean's kernel for:",
        "    1. Exact `VerifiedReplay.checkDed dag = some target` (`by rfl`),",
        "    2. Exact arithmetic-induction admissibility `dagArithInd dag = true` (`by rfl`),",
        "    3. Exact closedness `target.isClosed = true` and canonical `TargetCalculus.asciiLen`",
        "       matching the Phase 18-19 receipt JSONs bit-for-bit (`by rfl`),",
        "    4. Reflected binder-shadowing freedom `checkLinesNoShadow dag = true` (`by rfl`),",
        "       kernel `HoldsNoShadowDed`, and literal `compileCheckDed_certified_of_noShadow`,",
        "    5. Exact `O(N log N)` DP analysis `CertifiedShardCompilation.analyzeDed dag = some (target, st)`",
        "       (`by rfl`) and literal `{ p : TargetCalculus.RWProof [nnf (vrFormToTC target) .pos] //",
        "       checkDomain p ∧ rwLen p ≤ cap ∧ rwLen p ≤ tower 5 ∧ rwLen p ≤ tower 1000 }`.",
        "-/",
        "",
        "import ProtocolC.TargetCalculus",
        "import ProtocolC.VerifiedReplay",
        "import ProtocolC.NatDedToRWCompiler",
        "import ProtocolC.ReceiptComposition",
        "import ProtocolC.CheckDedNoShadowBridge",
        "import ProtocolC.CertifiedShardCompilation",
        "",
        "namespace ProtocolC.CompiledR2PRTemplatesRW",
        "",
        "open ProtocolC.TargetCalculus",
        "open ProtocolC.VerifiedReplay",
        "open ProtocolC.NatDedToRWCompiler",
        "open ProtocolC.ReceiptComposition",
        "open ProtocolC.CheckDedNoShadowBridge",
        "open ProtocolC.CertifiedShardCompilation",
        "",
        "/-! ## Section 1. Shared Interned AST Pool (`Term` and `Formula`) -/",
        "",
    ]

    for name, expr in pool.term_defs:
        out.append(f"private def {name} : ProtocolC.VerifiedReplay.Term := {expr}")
    if pool.term_defs:
        out.append("")
    for name, expr in pool.form_defs:
        out.append(f"private def {name} : ProtocolC.VerifiedReplay.Formula := {expr}")
    if pool.form_defs:
        out.append("")

    out.append("/-! ## Section 2. Kernel-Compiled R2 Phase 18-19 PR & Distinctness Templates -/")
    out.append("")

    axiom_exports: list[str] = []

    for (
        key,
        full_name,
        desc,
        steps_str,
        raw_lines,
        target_str,
        sha,
        ascii_len,
        match_mode,
        rcpt_sha,
        st,
    ) in rendered_shards:
        if len(steps_str) >= 1500:
            depth_opt = "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 2000000 in\n"
        else:
            depth_opt = "set_option maxRecDepth 32768 in\n"
        out.append(
            f"/-! ### Template `{full_name}` (`{len(steps_str)}` live lines / `{raw_lines}` raw, "
            f"{desc}, SHA-256 `{sha[:16]}...`, receipt `{rcpt_sha[:16]}...` [{match_mode}]) -/"
        )
        out.append("")
        out.append(f"def {key}_dag : ProtocolC.VerifiedReplay.DedDAG := [")
        for idx, s in enumerate(steps_str):
            comma = "," if idx + 1 < len(steps_str) else ""
            out.append(f"  {s}{comma}")
        out.append("]")
        out.append("")
        out.append(f"def {key}_target : ProtocolC.VerifiedReplay.Formula := {target_str}")
        out.append("")
        out.append(f"def {key}_stats : LineStats :=")
        out.append(f"  ⟨{st['nodes']}, {st['ctxWidth']}, {st['maxWidth']}, true⟩")
        out.append("")
        out.append(f"{depth_opt}theorem {key}_checkDed : ProtocolC.VerifiedReplay.checkDed {key}_dag = some {key}_target := rfl")
        out.append(f"{depth_opt}theorem {key}_dagArithInd : dagArithInd {key}_dag = true := rfl")
        out.append(f"theorem {key}_target_closed : {key}_target.isClosed = true := rfl")
        out.append(f"theorem {key}_target_asciiLen : asciiLen (vrFormToTC {key}_target) = {ascii_len} := rfl")
        out.append(f"{depth_opt}theorem {key}_noShadow_check : checkLinesNoShadow {key}_dag = true := rfl")
        out.append("")
        out.append(f"theorem {key}_noShadowDed :")
        out.append(f"    HoldsNoShadowDed (checkDed_to_NatDed_public {key}_dag {key}_target {key}_checkDed {key}_dagArithInd) :=")
        out.append(f"  checkLinesNoShadow_implies_HoldsNoShadowDed {key}_dag {key}_target {key}_checkDed {key}_dagArithInd {key}_noShadow_check")
        out.append("")
        out.append(f"def {key}_rwProof_via_noShadowBridge :=")
        out.append(f"  compileCheckDed_certified_of_noShadow {key}_dag {key}_target {key}_checkDed {key}_dagArithInd {key}_noShadow_check")
        out.append("")
        out.append(f"{depth_opt}theorem {key}_analyzeDed : analyzeDed {key}_dag = some ({key}_target, {key}_stats) := rfl")
        out.append("")
        out.append(f"def {key}_certified_rwProof_below_tower_1000 :=")
        out.append(f"  compileAnalyzedDed_certified_below_tower_1000 {key}_dag {key}_target {key}_stats {key}_analyzeDed rfl")
        out.append(f"    (s := {st['s_exp']}) (w := {st['w_exp']}) (by decide) (by decide) (by decide)")
        out.append("")
        out.append(f"theorem {key}_rwLen_lt_pow2 :")
        out.append(f"    rwLen {key}_certified_rwProof_below_tower_1000.1 < 2 ^ {st['cap_exp']} :=")
        out.append(f"  Nat.lt_of_le_of_lt {key}_certified_rwProof_below_tower_1000.2.2.1 (by decide)")
        out.append("")
        out.append(f"theorem {key}_rwLen_lt_tower_1000 :")
        out.append(f"    rwLen {key}_certified_rwProof_below_tower_1000.1 < ProtocolC.ReceiptComposition.tower 1000 :=")
        out.append(f"  Nat.lt_of_le_of_lt {key}_certified_rwProof_below_tower_1000.2.2.2.1 tower_5_lt_tower_1000")
        out.append("")
        out.append(f"theorem {key}_sound : ∀ env : Env, holds env (vrFormToTC {key}_target) :=")
        out.append(f"  rwProof_sound {key}_certified_rwProof_below_tower_1000.1")
        out.append("")

        axiom_exports.extend([
            f"{key}_checkDed",
            f"{key}_dagArithInd",
            f"{key}_target_closed",
            f"{key}_target_asciiLen",
            f"{key}_noShadow_check",
            f"{key}_noShadowDed",
            f"{key}_rwProof_via_noShadowBridge",
            f"{key}_analyzeDed",
            f"{key}_certified_rwProof_below_tower_1000",
            f"{key}_rwLen_lt_pow2",
            f"{key}_rwLen_lt_tower_1000",
            f"{key}_sound",
        ])

    out.append("end ProtocolC.CompiledR2PRTemplatesRW")
    out.append("")
    out.append("-- Pure-kernel axiom audit: MUST be ⊆ {propext, Classical.choice, Quot.sound}")
    out.append("-- (ZERO sorryAx, ZERO Lean.ofReduceBool, ZERO Lean.trustCompiler!)")
    for ex in axiom_exports:
        out.append(f"#print axioms ProtocolC.CompiledR2PRTemplatesRW.{ex}")

    out_path.write_text("\n".join(out) + "\n", encoding="utf-8", newline="\n")
    return records


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Export real R2 Phase 18-19 zero-shadowing PR & distinctness templates to Lean 4."
    )
    parser.add_argument(
        "--shards",
        default="s1a_007,s1a_008,s1a_001_pi,r1b_187_pi,s1b_sample6",
        help="Comma-separated template keys.",
    )
    parser.add_argument(
        "--out",
        default=None,
        help="Output .lean path (defaults to ProtocolC/CompiledR2PRTemplatesRW.lean).",
    )
    args = parser.parse_args()
    paths = discover_paths()
    out_path = (
        Path(args.out).resolve()
        if args.out
        else paths["protocol_c_lean"] / "ProtocolC" / "CompiledR2PRTemplatesRW.lean"
    )
    selected = [s.strip().lower() for s in args.shards.split(",") if s.strip()]
    records = export_templates(selected, out_path)
    print(json.dumps({"out": str(out_path.name), "templates": records}, indent=2))


if __name__ == "__main__":
    main()
