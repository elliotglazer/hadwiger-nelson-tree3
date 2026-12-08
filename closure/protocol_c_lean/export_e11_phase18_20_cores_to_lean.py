"""Reproducible untrusted exporter for `ProtocolC/CompiledE11Phase18To20CoresRW.lean`.

TRUST BOUNDARY:
  This Python script is COMPLETELY UNTRUSTED. It extracts real closed pure counted-PA
  E11 Phase 18-20 proof cores (`P18-1`, `P19-1`, `P20-1`) from `../e11_spindle_cut/`,
  decomposes their shared root lemmas into a clean zero-shadowing acyclic `CutDAG`
  preserving every conclusion formula BIT-FOR-BIT against the Phase 18-20 receipt JSON
  SHA-256 digests and canonical ASCII lengths, and emits pure Lean 4 (`Init` +
  `ProtocolC.{TargetCalculus, VerifiedReplay, NatDedToRWCompiler, ReceiptComposition,
  CheckDedNoShadowBridge, CertifiedShardCompilation}` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

  ALL proof checking, arithmetic-induction verification, reflected binder-shadowing
  verification (`CheckDedNoShadowBridge`), `O(N log N)` DP analysis (`analyzeDedFast`
  with strict `PTree` updates and `O(1)` cached `vrAsciiLen`, proved equal to
  `CertifiedShardCompilation.analyzeDed`), multi-node `CutDAG` certification
  (`compileCutDAG_certified_below_tower_1000`), `checkDomain` preservation, exact
  literal `TargetCalculus.rwLen < tower 5 < tower 1000` bounding, and soundness
  execute LIVE inside Lean `4.30.0-rc2`'s kernel.

Usage:
  PYTHONDONTWRITEBYTECODE=1 python -B export_e11_phase18_20_cores_to_lean.py

Directory discovery (zero hardcoded local paths):
  - `HADWIGER_E11_SPINDLE_CUT` (optional; defaults to `../e11_spindle_cut`)
  - `HADWIGER_UNIT_DISTANCE_CUTOFF` (optional; auto-discovers sibling `unit-distance-cutoff`)
"""

from __future__ import annotations

import argparse
import json
import os
import sys
from collections import Counter
from functools import cache
from pathlib import Path

os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")
sys.dont_write_bytecode = True


def discover_paths() -> dict[str, Path]:
    here = Path(__file__).resolve().parent   # .../protocol_c_lean
    closure_dir = here.parent                # .../closure_r1_r2_e11

    def pick_e11() -> Path:
        env = os.environ.get("HADWIGER_E11_SPINDLE_CUT")
        if env:
            p = Path(env).resolve()
            if p.exists():
                return p
        c = closure_dir / "e11_spindle_cut"
        if c.exists():
            return c
        raise FileNotFoundError(
            "Could not locate e11_spindle_cut; set HADWIGER_E11_SPINDLE_CUT or place it in ../e11_spindle_cut."
        )

    def pick_cutoff() -> Path:
        env = os.environ.get("HADWIGER_UNIT_DISTANCE_CUTOFF")
        if env:
            p = Path(env).resolve()
            if (p / "tree3_r1_audited_axis_hash.py").is_file():
                return p
        candidates: list[Path] = [
            closure_dir.parent / "unit-distance-cutoff",
            closure_dir / "unit-distance-cutoff",
        ]
        if closure_dir.parent.is_dir():
            for child in sorted(closure_dir.parent.iterdir()):
                if child.is_dir():
                    cand = child / "unit-distance-cutoff"
                    if cand not in candidates:
                        candidates.append(cand)
        for c in candidates:
            if (c / "tree3_r1_audited_axis_hash.py").is_file():
                return c
        raise FileNotFoundError(
            "Could not locate unit-distance-cutoff with tree3_r1_audited_axis_hash.py; set HADWIGER_UNIT_DISTANCE_CUTOFF."
        )

    return {
        "protocol_c_lean": here,
        "e11_dir": pick_e11(),
        "cutoff_dir": pick_cutoff(),
    }


# ---------------------------------------------------------------------------
# 1. Exact Python Mirror of TargetCalculus Lengths & CertifiedShardCompilation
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


def check_no_shadow(f: tuple, ns: frozenset[int] = frozenset(), ss: frozenset[int] = frozenset()) -> bool:
    tag = f[0]
    if tag in ("=", "m"):
        return True
    if tag == "!":
        return check_no_shadow(f[1], ns, ss)
    if tag in ("&", "|", ">"):
        return check_no_shadow(f[1], ns, ss) and check_no_shadow(f[2], ns, ss)
    if tag in ("A", "E"):
        b = f[1]
        if b[0] == "v":
            if b[1] in ns:
                return False
            return check_no_shadow(f[2], ns | {b[1]}, ss)
        if b[1] in ss:
            return False
        return check_no_shadow(f[2], ns, ss | {b[1]})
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


def imp_chain_py(ps: list[tuple], target: tuple) -> tuple:
    out = target
    for p in reversed(ps):
        out = (">", p, out)
    return out


def cut_mp_overhead(a: tuple, b: tuple) -> int:
    return 32 * (tc_nnf_len(a, True) + tc_nnf_len(b, True) + 4) ** 2


def cut_chain_overhead(ps: list[tuple], target: tuple) -> int:
    total = 0
    for idx, a in enumerate(ps):
        total += cut_mp_overhead(a, imp_chain_py(ps[idx + 1 :], target))
    return total


def predict_line_stats(ded) -> dict[str, int]:
    """Exact mirror of `CertifiedShardCompilation.analyzeStep` / `analyzeDed`."""
    stats: list[tuple[int, int, int, bool]] = []
    all_ns = True
    lines = ded.lines
    for ln in lines:
        rule, p, d = ln.rule, ln.parents, ln.data
        f_len = tc_ascii_len(ln.formula)
        extra_ns = check_no_shadow(d[1]) if rule == "subst" else True
        ns_next = all_ns and check_no_shadow(ln.formula) and extra_ns

        def mk(nodes: int, ctx_w: int, extra_w: int) -> tuple[int, int, int, bool]:
            return (nodes, ctx_w, max(ctx_w, max(f_len, extra_w)), ns_next)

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
            st = mk(1 + s0[0] + s1[0] + s2[0], s0[1] + s1[1] + s2[1], max(o_len, max(s0[2], max(s1[2], s2[2]))))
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
            st = mk(1 + sp[0], sp[1], max(tc_term_len(lf[1]), max(tc_term_len(lf[2]), sp[2])))
        elif rule == "trans":
            sa, sb = stats[p[0]], stats[p[1]]
            la, lb = lines[p[0]].formula, lines[p[1]].formula
            extra = max(tc_term_len(la[1]), max(tc_term_len(la[2]), max(tc_term_len(lb[2]), max(sa[2], sb[2]))))
            st = mk(1 + sa[0] + sb[0], sa[1] + sb[1], extra)
        elif rule == "cong":
            se = stats[p[0]]
            le = lines[p[0]].formula
            x_id, tmpl = d[0][1], d[1]
            extra = max(x_id, max(tc_term_len(le[1]), max(tc_term_len(le[2]), max(tc_term_len(tmpl), se[2]))))
            st = mk(1 + se[0], se[1], extra)
        elif rule == "subst":
            se, sp = stats[p[0]], stats[p[1]]
            le, lp = lines[p[0]].formula, lines[p[1]].formula
            x_id, tmpl = d[0][1], d[1]
            extra = max(
                x_id,
                max(
                    tc_term_len(le[1]),
                    max(tc_term_len(le[2]), max(tc_ascii_len(tmpl), max(tc_ascii_len(lp), max(se[2], sp[2])))),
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
                max(tc_ascii_len(mat), max(tc_nnf_len(m0, True), max(tc_nnf_len(ms, True), max(sb[2], ss[2])))),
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
        all_ns = st[3]

    nodes, ctx_w, max_w, no_shad = stats[-1]
    assert no_shad is True, "Node failed zero-shadowing check!"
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


# ---------------------------------------------------------------------------
# 2. Compact DAG-Interned Lean 4 AST Pool (Emitted-Weight Metric, Low Def Count)
# ---------------------------------------------------------------------------

class LeanAstPool:
    """Interns sub-ASTs based on *emitted* expression weight (already-interned children
    count as weight 1), avoiding spurious top-level `private def` bloat on single-use
    wrappers around large unary numerals."""

    def __init__(
        self,
        prefix: str = "e1820",
        weight_threshold: int = 48,
        min_reuse_weight: int = 8,
        depth_limit: int = 12,
        succ_chunk: int = 24,
    ):
        self.prefix = prefix
        self.weight_threshold = weight_threshold
        self.min_reuse_weight = min_reuse_weight
        self.depth_limit = depth_limit
        self.succ_chunk = succ_chunk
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
        elif rule in ("barNatPi11", "comp", "subst", "ind"):
            self.count_formula(data[1])
        elif rule == "spec":
            if data[0][0] != "V":
                self.count_term(data[0])
        elif rule == "cong":
            self.count_term(data[1])
        elif rule == "witness":
            self.count_formula(data[1])
            if data[0][0] != "V":
                self.count_term(data[2])

    def _emit_term_w(self, t: tuple, depth: int = 0) -> tuple[str, int]:
        if t in self.term_names:
            return self.term_names[t], 1
        tag = t[0]
        if tag == "v":
            return f"(.var {t[1]})", 1
        if tag == "0":
            return ".zero", 1
        if tag == "s":
            chain: list[tuple] = []
            cur = t
            while cur[0] == "s" and cur not in self.term_names:
                chain.append(cur)
                cur = cur[1]
            acc, acc_w = self._emit_term_w(cur, depth + 1)
            chunk = 0
            for idx_c, node in enumerate(reversed(chain)):
                acc = f"(.succ {acc})"
                acc_w += 1
                chunk += 1
                is_last = idx_c + 1 == len(chain)
                if chunk >= self.succ_chunk or (
                    is_last and self.term_counts[node] >= 2 and acc_w >= self.min_reuse_weight
                ):
                    name = f"{self.prefix}_t{len(self.term_defs)}"
                    self.term_defs.append((name, acc))
                    self.term_names[node] = name
                    acc, acc_w, chunk = name, 1, 0
            return acc, acc_w
        if tag in ("+", "*"):
            ctor = ".add" if tag == "+" else ".mul"
            s1, w1 = self._emit_term_w(t[1], depth + 1)
            s2, w2 = self._emit_term_w(t[2], depth + 1)
            expr = f"({ctor} {s1} {s2})"
            w = 1 + w1 + w2
        else:
            raise ValueError(f"Unsupported term: {t!r}")
        if (
            (self.term_counts[t] >= 2 and w >= self.min_reuse_weight)
            or w >= self.weight_threshold
            or depth >= self.depth_limit
        ):
            name = f"{self.prefix}_t{len(self.term_defs)}"
            self.term_defs.append((name, expr))
            self.term_names[t] = name
            return name, 1
        return expr, w

    def _emit_form_w(self, f: tuple, depth: int = 0) -> tuple[str, int]:
        if f in self.form_names:
            return self.form_names[f], 1
        tag = f[0]
        if tag == "=":
            s1, w1 = self._emit_term_w(f[1], depth + 1)
            s2, w2 = self._emit_term_w(f[2], depth + 1)
            expr, w = f"(.eq {s1} {s2})", 1 + w1 + w2
        elif tag == "m":
            assert f[2][0] == "V"
            s1, w1 = self._emit_term_w(f[1], depth + 1)
            expr, w = f"(.mem {s1} {f[2][1]})", 1 + w1
        elif tag == "!":
            s1, w1 = self._emit_form_w(f[1], depth + 1)
            expr, w = f"(.not {s1})", 1 + w1
        elif tag in ("&", "|", ">"):
            ctor = {"&": ".and", "|": ".or", ">": ".imp"}[tag]
            s1, w1 = self._emit_form_w(f[1], depth + 1)
            s2, w2 = self._emit_form_w(f[2], depth + 1)
            expr, w = f"({ctor} {s1} {s2})", 1 + w1 + w2
        elif tag in ("A", "E"):
            b = f[1]
            ctor = (".allN" if b[0] == "v" else ".allS") if tag == "A" else (".exN" if b[0] == "v" else ".exS")
            s1, w1 = self._emit_form_w(f[2], depth + 1)
            expr, w = f"({ctor} {b[1]} {s1})", 1 + w1
        else:
            raise ValueError(f"Unsupported formula: {f!r}")
        if (
            (self.form_counts[f] >= 2 and w >= self.min_reuse_weight)
            or w >= self.weight_threshold
            or depth >= self.depth_limit
        ):
            name = f"{self.prefix}_f{len(self.form_defs)}"
            self.form_defs.append((name, expr))
            self.form_names[f] = name
            return name, 1
        return expr, w

    def emit_term(self, t: tuple) -> str:
        return self._emit_term_w(t, 0)[0]

    def emit_formula(self, f: tuple) -> str:
        return self._emit_form_w(f, 0)[0]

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


# ---------------------------------------------------------------------------
# 3. Shared Modular Pure-PA CutDAG Construction for Exact P18-1, P19-1, P20-1
# ---------------------------------------------------------------------------

def _make_disj_helpers(d, r):
    def resolve_disj(or_line, pos_line):
        f_or = d.lines[or_line].formula
        assert f_or[0] == "|" and f_or[1] == ("!", d.lines[pos_line].formula)
        b_f = f_or[2]
        h_na = r.hyp(f_or[1])
        exp_b = d.infer("explode", [pos_line, h_na], [b_f])
        h_b = r.hyp(b_f)
        return d.infer("cases", [or_line, h_na, exp_b, h_b, h_b])

    def resolve_nested_2(or_line, p1, p2):
        f_or = d.lines[or_line].formula
        lhs, c_f = f_or[1], f_or[2]
        h_lhs = r.hyp(lhs)
        h_na = r.hyp(lhs[1])
        exp_1 = d.infer("explode", [p1, h_na], [c_f])
        h_nb = r.hyp(lhs[2])
        exp_2 = d.infer("explode", [p2, h_nb], [c_f])
        from_lhs = d.infer("cases", [h_lhs, h_na, exp_1, h_nb, exp_2])
        h_c = r.hyp(c_f)
        return d.infer("cases", [or_line, h_lhs, from_lhs, h_c, h_c])

    def resolve_nested_3(or_line, p1, p2, p3):
        f_or = d.lines[or_line].formula
        lhs, d_f = f_or[1], f_or[2]
        h_lhs = r.hyp(lhs)
        h_na = r.hyp(lhs[1])
        exp_1 = d.infer("explode", [p1, h_na], [d_f])
        h_bc = r.hyp(lhs[2])
        h_nb = r.hyp(lhs[2][1])
        exp_2 = d.infer("explode", [p2, h_nb], [d_f])
        h_nc = r.hyp(lhs[2][2])
        exp_3 = d.infer("explode", [p3, h_nc], [d_f])
        from_bc = d.infer("cases", [h_bc, h_nb, exp_2, h_nc, exp_3])
        from_lhs = d.infer("cases", [h_lhs, h_na, exp_1, h_bc, from_bc])
        h_d = r.hyp(d_f)
        return d.infer("cases", [or_line, h_lhs, from_lhs, h_d, h_d])

    def disj_of_hyp(h_a, rest_line):
        a_f = d.lines[h_a].formula
        r_f = d.lines[rest_line].formula
        em_a = d.infer("em", [], [a_f])
        h_na = r.hyp(("!", a_f))
        l_res = d.infer("orright", [rest_line], [("!", a_f)])
        r_res = d.infer("orleft", [h_na], [r_f])
        return d.infer("cases", [em_a, h_a, l_res, h_na, r_res])

    return resolve_disj, resolve_nested_2, resolve_nested_3, disj_of_hyp


def _build_conj_join_ded(Deduction, RowProof, prem_formulas: list[tuple], tree_spec):
    d = Deduction()
    r = RowProof(d)
    hyps = [r.hyp(f) for f in prem_formulas]

    def build(spec) -> int:
        if isinstance(spec, int):
            return hyps[spec]
        return d.infer("both", [build(spec[0]), build(spec[1])])

    body = build(tree_spec)
    target = d.lines[body].formula
    cur = body
    for h in reversed(hyps):
        cur = d.infer("intro", [h, cur])
    assert d.lines[cur].formula == imp_chain_py(prem_formulas, target)
    assert not d.lines[cur].assumptions
    return target, d


def build_shared_phase18_to_20_nodes(paths: dict[str, Path]) -> dict:
    cutoff = paths["cutoff_dir"]
    e11_dir = paths["e11_dir"]
    os.environ.setdefault("HADWIGER_UNIT_DISTANCE_CUTOFF", str(cutoff))
    for p in (cutoff, e11_dir):
        if str(p) not in sys.path:
            sys.path.insert(0, str(p))

    import prove_e11_phase18_weighted_mean_consumer_and_ground_discrepancy_join as p18
    import prove_e11_phase19_tent_queries_and_universal_discrepancy_join as p19
    import prove_e11_phase20_nine_factor_nonzero_and_integer_word_chart_join as p20
    from tree3_packing_gram import reachable
    from tree3_r1_audited_axis_hash import digest
    from tree3_recurrence_proof import (
        Deduction,
        ZERO,
        add,
        arrow as imp,
        encode,
        equal,
        exists,
        forall,
        free,
        setvar,
        succ,
        v,
    )
    from tree3_spindle_area import numeral as unary_num
    from tree3_spindle_cover import close
    from tree3_spindle_cover_composition import conj
    from tree3_spindle_natural_polynomial import ONE, mul
    from tree3_spindle_tuple_graph import RowProof

    r18 = json.loads((e11_dir / "e11_phase18_weighted_mean_consumer_and_ground_discrepancy_receipt.json").read_text(encoding="utf-8"))
    r19 = json.loads((e11_dir / "e11_phase19_tent_queries_and_universal_discrepancy_receipt.json").read_text(encoding="utf-8"))
    r20 = json.loads((e11_dir / "e11_phase20_nine_factor_nonzero_and_integer_word_chart_receipt.json").read_text(encoding="utf-8"))

    exp18 = r18["pure_pa_core_p18_1"]
    exp19 = r19["pure_pa_core_p19_1"]
    exp20 = r20["pure_pa_core_p20_1"]

    d18_ref = p18.build_p18_1_core()
    d19_ref = p19.build_p19_1_core()
    d20_ref = p20.build_p20_1_core()

    f18_ref = d18_ref.lines[-1].formula
    f19_ref = d19_ref.lines[-1].formula
    f20_ref = d20_ref.lines[-1].formula

    assert digest(f18_ref) == exp18["sha256"] and len(d18_ref.lines) == exp18["native_lines"]
    assert digest(f19_ref) == exp19["sha256"] and len(d19_ref.lines) == exp19["native_lines"]
    assert digest(f20_ref) == exp20["sha256"] and len(d20_ref.lines) == exp20["native_lines"]

    def collect_leaves(ded) -> list[int]:
        out: list[int] = []

        def rec(idx: int) -> None:
            row = ded.lines[idx]
            if row.rule == "both":
                rec(row.parents[0])
                rec(row.parents[1])
            else:
                out.append(idx)

        rec(len(ded.lines) - 1)
        return out

    leaves18 = collect_leaves(d18_ref)
    leaves19 = collect_leaves(d19_ref)
    leaves20 = collect_leaves(d20_ref)
    assert len(leaves18) == 15 and len(leaves19) == 17 and len(leaves20) == 19
    for i in range(15):
        assert d18_ref.lines[leaves18[i]].formula == d19_ref.lines[leaves19[i]].formula
        assert d18_ref.lines[leaves18[i]].formula == d20_ref.lines[leaves20[i]].formula
    for i in range(15, 17):
        assert d19_ref.lines[leaves19[i]].formula == d20_ref.lines[leaves20[i]].formula

    nodes: dict[str, dict] = {}

    def add_node(key: str, label: str, prem_keys: list[str], target: tuple, ded) -> None:
        assert key not in nodes
        assert not ded.lines[-1].assumptions, f"{key} has open assumptions"
        assert not free(target), f"{key} target has free vars"
        prem_fs = [nodes[pk]["target"] for pk in prem_keys]
        expected_concl = imp_chain_py(prem_fs, target)
        assert ded.lines[-1].formula == expected_concl, f"{key} conclusion != impChain(prems, target)"
        assert check_no_shadow(target), f"{key} target shadows binders"
        st = predict_line_stats(ded)
        nodes[key] = {
            "key": key,
            "label": label,
            "prem_keys": list(prem_keys),
            "target": target,
            "concl": expected_concl,
            "ded": ded,
            "stats": st,
            "sha": digest(target),
            "ascii_len": tc_ascii_len(target),
            "nnf_pos": tc_nnf_len(target, True),
            "nnf_neg": tc_nnf_len(target, False),
        }

    V_bank = setvar(0)
    cl_map = p20._bank_clauses_map_45(V_bank)
    slot_a = v(80690)
    n2, n3 = unary_num(2), unary_num(3)
    G67_G157_IDS = [4, 6, 9, 13, 14, 15, 16, 17, 18, 19, 20]

    # --- A. Verbatim Leaf Nodes 0..14 from P18-1 (0 premises, zero bloat!) ---
    for i in range(11):
        sub = reachable(d18_ref, [leaves18[i]])[0]
        add_node(f"e11_pre{i}", f"E11_Precond_{i}", [], sub.lines[-1].formula, sub)

    sub_obs1 = reachable(d18_ref, [leaves18[11]])[0]
    add_node("e11_obs1", "E11_OBS1_V12_Functionality", [], sub_obs1.lines[-1].formula, sub_obs1)

    sub_r30 = reachable(d18_ref, [leaves18[12]])[0]
    add_node("e11_rank30", "E11_Rank30_Cap_Nonzero_6cl", [], sub_r30.lines[-1].formula, sub_r30)

    sub_uf = reachable(d18_ref, [leaves18[13]])[0]
    add_node("e11_underflow", "E11_Ground_Underflow_4_2_15cl", [], sub_uf.lines[-1].formula, sub_uf)

    sub_sym = reachable(d18_ref, [leaves18[14]])[0]
    add_node("e11_symbolic", "E11_Symbolic_Cap_21cl", [], sub_sym.lines[-1].formula, sub_sym)

    # --- B. Shared Bank-Arithmetic Helper Cut Node: `e11_g67_g157` ---
    d_gg = Deduction()
    r_gg = RowProof(d_gg)
    res1, res2, res3, _ = _make_disj_helpers(d_gg, r_gg)
    az_g, as_g, mz_g, ms_g = [d_gg.infer(k) for k in ("addzero", "addsucc", "mulzero", "mulsucc")]
    sym_g = lambda e: d_gg.infer("sym", [e])
    hgg = {idx: r_gg.hyp(cl_map[idx]) for idx in G67_G157_IDS}
    x67, y67, x157, y157 = map(v, range(80607, 80611))
    mat_g67 = p20._g(67, [x67, y67], add(x67, y67), V_bank)
    base_g67 = d_gg.infer(
        "subst",
        [sym_g(d_gg.spec(az_g, x67)), res1(d_gg.spec(hgg[13], x67, x67), d_gg.spec(hgg[4], x67))],
        [slot_a, p20._g(67, [x67, ZERO], slot_a, V_bank)],
    )
    ih_g67 = r_gg.hyp(mat_g67)
    g71_step = res2(
        d_gg.spec(hgg[14], x67, y67, add(x67, y67), add(x67, y67), succ(add(x67, y67))),
        d_gg.spec(hgg[6], x67, y67, add(x67, y67)),
        d_gg.spec(hgg[9], add(x67, y67)),
    )
    g67_sy = d_gg.infer(
        "subst",
        [
            sym_g(d_gg.spec(as_g, x67, y67)),
            res2(d_gg.spec(hgg[15], x67, y67, add(x67, y67), succ(add(x67, y67))), ih_g67, g71_step),
        ],
        [slot_a, p20._g(67, [x67, succ(y67)], slot_a, V_bank)],
    )
    lem_G67 = d_gg.infer(
        "gen",
        [d_gg.infer("ind", [base_g67, d_gg.infer("gen", [d_gg.infer("intro", [ih_g67, g67_sy])], [y67])], [y67, mat_g67])],
        [x67],
    )
    mat_g157 = p20._g(157, [x157, y157], mul(x157, y157), V_bank)
    base_g157 = d_gg.infer(
        "subst",
        [sym_g(d_gg.spec(mz_g, x157)), res1(d_gg.spec(hgg[17], x157, ZERO), d_gg.spec(hgg[16], x157))],
        [slot_a, p20._g(157, [x157, ZERO], slot_a, V_bank)],
    )
    ih_g157 = r_gg.hyp(mat_g157)
    g62_step = res3(
        d_gg.spec(hgg[19], x157, y157, mul(x157, y157), mul(x157, y157), x157, add(mul(x157, y157), x157)),
        d_gg.spec(hgg[6], x157, y157, mul(x157, y157)),
        d_gg.spec(hgg[18], x157, y157, mul(x157, y157)),
        d_gg.spec(lem_G67, mul(x157, y157), x157),
    )
    g157_sy = d_gg.infer(
        "subst",
        [
            sym_g(d_gg.spec(ms_g, x157, y157)),
            res2(d_gg.spec(hgg[20], x157, y157, mul(x157, y157), add(mul(x157, y157), x157)), ih_g157, g62_step),
        ],
        [slot_a, p20._g(157, [x157, succ(y157)], slot_a, V_bank)],
    )
    lem_G157 = d_gg.infer(
        "gen",
        [d_gg.infer("ind", [base_g157, d_gg.infer("gen", [d_gg.infer("intro", [ih_g157, g157_sy])], [y157])], [y157, mat_g157])],
        [x157],
    )
    gg_closed = close(d_gg, [hgg[idx] for idx in G67_G157_IDS], d_gg.infer("both", [lem_G67, lem_G157]), [V_bank])
    d_gg = reachable(d_gg, [gg_closed])[0]
    add_node("e11_g67_g157", "E11_Bank_G67_G157_Ind", [], d_gg.lines[-1].formula, d_gg)

    # --- C. Phase 19 Helper `p19_u_helpers` + Exact `p19_universal` (consuming `[e11_g67_g157, p19_u_helpers]`) ---
    U_HLP_IDS = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 21, 22]
    d_uh = Deduction()
    r_uh = RowProof(d_uh)
    res1, res2, _, _ = _make_disj_helpers(d_uh, r_uh)
    az_u, as_u = d_uh.infer("addzero"), d_uh.infer("addsucc")
    sym_u = lambda e: d_uh.infer("sym", [e])
    huh = {idx: r_uh.hyp(cl_map[idx]) for idx in U_HLP_IDS}

    q_i, h_i = v(80601), v(80602)
    mat_asl = equal(add(succ(q_i), h_i), succ(add(q_i, h_i)))
    base_asl = d_uh.trans(d_uh.spec(az_u, succ(q_i)), sym_u(d_uh.infer("cong", [d_uh.spec(az_u, q_i)], [slot_a, succ(slot_a)])))
    ih_asl = r_uh.hyp(mat_asl)
    step_asl_body = d_uh.trans(
        d_uh.spec(as_u, succ(q_i), h_i),
        d_uh.trans(
            d_uh.infer("cong", [ih_asl], [slot_a, succ(slot_a)]),
            sym_u(d_uh.infer("cong", [d_uh.spec(as_u, q_i, h_i)], [slot_a, succ(slot_a)])),
        ),
    )
    lem_asl = d_uh.infer(
        "gen",
        [d_uh.infer("ind", [base_asl, d_uh.infer("gen", [d_uh.infer("intro", [ih_asl, step_asl_body])], [h_i])], [h_i, mat_asl])],
        [q_i],
    )

    q27 = v(80603)
    mat_g27 = p20._g(27, [succ(q27)], q27, V_bank)
    base_g27 = res2(d_uh.spec(huh[3], ZERO, ZERO, ZERO), res1(d_uh.spec(huh[1], ZERO), huh[0]), d_uh.spec(huh[2], ZERO, ZERO))
    ih_g27 = r_uh.hyp(mat_g27)
    step_g27 = res2(d_uh.spec(huh[3], succ(q27), q27, succ(q27)), ih_g27, d_uh.spec(huh[2], succ(q27), q27))
    lem_G27 = d_uh.infer("ind", [base_g27, d_uh.infer("gen", [d_uh.infer("intro", [ih_g27, step_g27])], [q27])], [q27, mat_g27])

    q50 = v(80604)
    mat_g50 = p20._g(50, [succ(q50)], ZERO, V_bank)
    g16_1_u = res2(d_uh.spec(huh[10], ZERO, ONE), huh[0], d_uh.spec(huh[9], ZERO))
    base_g50 = res2(d_uh.spec(huh[22], ZERO, ONE, ZERO), res1(d_uh.spec(huh[11], ONE), g16_1_u), d_uh.spec(huh[21], ZERO, ONE))
    ih_g50 = r_uh.hyp(mat_g50)
    step_g50 = res2(d_uh.spec(huh[22], succ(q50), ZERO, ZERO), ih_g50, d_uh.spec(huh[21], succ(q50), ZERO))
    lem_G50 = d_uh.infer("ind", [base_g50, d_uh.infer("gen", [d_uh.infer("intro", [ih_g50, step_g50])], [q50])], [q50, mat_g50])

    h63, q63 = v(80605), v(80606)
    mat_g63 = forall(q63, p20._g(63, [add(q63, h63), h63], q63, V_bank))
    base_g63 = d_uh.infer(
        "gen",
        [d_uh.infer("subst", [sym_u(d_uh.spec(az_u, q63)), res1(d_uh.spec(huh[5], q63, q63), d_uh.spec(huh[4], q63))], [slot_a, p20._g(63, [slot_a, ZERO], q63, V_bank)])],
        [q63],
    )
    ih_g63 = r_uh.hyp(mat_g63)
    eq_sqh_qsh = d_uh.trans(d_uh.spec(lem_asl, q63, h63), sym_u(d_uh.spec(as_u, q63, h63)))
    g63_qsh_h = d_uh.infer("subst", [eq_sqh_qsh, d_uh.spec(ih_g63, succ(q63))], [slot_a, p20._g(63, [slot_a, h63], succ(q63), V_bank)])
    g70_step = res2(d_uh.spec(huh[7], add(q63, succ(h63)), h63, succ(q63), succ(q63), q63), d_uh.spec(huh[6], add(q63, succ(h63)), h63, succ(q63)), d_uh.spec(lem_G27, q63))
    g63_qsh_sh = res2(d_uh.spec(huh[8], add(q63, succ(h63)), h63, succ(q63), q63), g63_qsh_h, g70_step)
    lem_G63 = d_uh.infer("ind", [base_g63, d_uh.infer("gen", [d_uh.infer("intro", [ih_g63, d_uh.infer("gen", [g63_qsh_sh], [q63])])], [h63])], [h63, mat_g63])

    uh_closed = close(d_uh, [huh[idx] for idx in U_HLP_IDS], d_uh.infer("both", [lem_G50, lem_G63]), [V_bank])
    d_uh = reachable(d_uh, [uh_closed])[0]
    add_node("p19_u_helpers", "E11_P19_Bank_G50_G63_Ind", [], d_uh.lines[-1].formula, d_uh)

    d_u37 = Deduction()
    r_u37 = RowProof(d_u37)
    res1, res2, res3, disj_of_hyp = _make_disj_helpers(d_u37, r_u37)
    az_37, as_37, snz_37 = d_u37.infer("addzero"), d_u37.infer("addsucc"), d_u37.infer("succnonzero")
    h_gg_u = r_u37.hyp(nodes["e11_g67_g157"]["target"])
    h_uh_u = r_u37.hyp(nodes["p19_u_helpers"]["target"])
    h37 = {idx: r_u37.hyp(cl_map[idx]) for idx in p20.UNIVERSAL_37_IDS}

    gg_u = r_u37.apply(d_u37.spec(h_gg_u, V_bank), *[h37[idx] for idx in G67_G157_IDS])
    lem_G67_37 = d_u37.infer("left", [gg_u])
    lem_G157_37 = d_u37.infer("right", [gg_u])
    uh_u = r_u37.apply(d_u37.spec(h_uh_u, V_bank), *[h37[idx] for idx in U_HLP_IDS])
    lem_G50_37 = d_u37.infer("left", [uh_u])
    lem_G63_37 = d_u37.infer("right", [uh_u])

    uv = list(map(v, range(24920, 24928)))
    us = uv[0:5]
    ua, um, uc = uv[5], uv[6], uv[7]
    ut = v(313)
    dd_sq, smc = mul(us[3], us[3]), succ(mul(um, uc))
    hu_p549 = r_u37.hyp(p20._p549(us, V_bank))
    hu_g504 = r_u37.hyp(p20._g(504, us, ua, V_bank))
    hu_g99 = r_u37.hyp(p20._g(99, [n2, succ(us[0])], um, V_bank))
    hu_g546 = r_u37.hyp(p20._g(546, us, uc, V_bank))
    hu_eq = r_u37.hyp(equal(add(succ(ut), dd_sq), smc))

    def g67_plus_one(t_expr):
        eq_t = d_u37.trans(d_u37.spec(as_37, t_expr, ZERO), d_u37.infer("cong", [d_u37.spec(az_37, t_expr)], [slot_a, succ(slot_a)]))
        return d_u37.infer("subst", [eq_t, d_u37.spec(lem_G67_37, t_expr, ONE)], [slot_a, p20._g(67, [t_expr, ONE], slot_a, V_bank)])

    u_g191 = res2(d_u37.spec(h37[246], *us, ZERO, ONE), d_u37.spec(h37[245], *us), d_u37.spec(h37[9], ZERO))
    u_g190 = res2(d_u37.spec(h37[471], *us, ONE, n2), u_g191, d_u37.spec(h37[9], ONE))
    u_g424 = res3(d_u37.spec(h37[579], *us, us[0], ONE, succ(us[0])), d_u37.spec(h37[242], *us), u_g191, g67_plus_one(us[0]))
    u_g442 = res3(d_u37.spec(h37[694], *us, n2, succ(us[0]), um), u_g190, u_g424, hu_g99)
    u_g444 = res3(d_u37.spec(h37[700], *us, um, uc, mul(um, uc)), u_g442, hu_g546, d_u37.spec(lem_G157_37, um, uc))
    u_g443 = res3(d_u37.spec(h37[701], *us, mul(um, uc), ONE, smc), u_g444, u_g191, g67_plus_one(mul(um, uc)))
    u_g85 = d_u37.spec(h37[244], *us)
    u_g492 = res3(d_u37.spec(h37[702], *us, us[3], us[3], dd_sq), u_g85, u_g85, d_u37.spec(lem_G157_37, us[3], us[3]))
    u_g63 = d_u37.infer("subst", [hu_eq, d_u37.spec(d_u37.spec(lem_G63_37, dd_sq), succ(ut))], [slot_a, p20._g(63, [slot_a, dd_sq], succ(ut), V_bank)])
    u_g30 = res2(d_u37.spec(h37[12], smc, dd_sq, succ(ut), ZERO), u_g63, d_u37.spec(lem_G50_37, ut))
    u_g157_0 = res1(d_u37.spec(h37[17], ua, ZERO), d_u37.spec(h37[16], ua))
    u_g418 = res3(d_u37.spec(h37[703], *us, smc, dd_sq, ZERO), u_g443, u_g492, u_g30)
    u_g503_0 = res3(d_u37.spec(h37[592], *us, ua, ZERO, ZERO), hu_g504, u_g418, u_g157_0)
    u_g503_1 = res1(d_u37.spec(h37[704], *us), hu_p549)
    u_eq10 = res2(d_u37.spec(h37[705], *us, ONE, ZERO), u_g503_1, u_g503_0)
    not_hu_eq = d_u37.infer("notintro", [hu_eq, u_eq10, d_u37.spec(snz_37, ZERO)])
    uni_body = close(
        d_u37, [],
        disj_of_hyp(hu_p549, disj_of_hyp(hu_g504, disj_of_hyp(hu_g99, disj_of_hyp(hu_g546, d_u37.infer("gen", [not_hu_eq], [ut]))))),
        uv,
    )
    lem_u37 = close(d_u37, [h37[idx] for idx in p20.UNIVERSAL_37_IDS], uni_body, [V_bank])
    f_u37_tgt = d_u37.lines[lem_u37].formula
    assert f_u37_tgt == d19_ref.lines[leaves19[15]].formula, "p19_universal mismatch!"
    u37_concl = d_u37.infer("intro", [h_gg_u, d_u37.infer("intro", [h_uh_u, lem_u37])])
    d_u37 = reachable(d_u37, [u37_concl])[0]
    add_node("p19_universal", "E11_P19_Universal_Discrepancy_37cl", ["e11_g67_g157", "p19_u_helpers"], f_u37_tgt, d_u37)

    sub_tc = reachable(d19_ref, [leaves19[16]])[0]
    add_node("p19_tent_cube", "E11_P19_Tent_And_Cube_Mismatch_Arith", [], sub_tc.lines[-1].formula, sub_tc)

    # --- D. Phase 20 Modular Cut Nodes ---
    d_m1 = Deduction()
    r_m1 = RowProof(d_m1)
    az_m, as_m, mz_m, ms_m, sinj_m, snz_m = [
        d_m1.infer(k) for k in ("addzero", "addsucc", "mulzero", "mulsucc", "succinj", "succnonzero")
    ]
    sym_m = lambda e: d_m1.infer("sym", [e])
    refl_m = lambda t: d_m1.infer("reflex", data=[t])

    y_mz = v(80700)
    mat_mzl = equal(mul(ZERO, y_mz), ZERO)
    ih_mzl = r_m1.hyp(mat_mzl)
    step_mzl = d_m1.trans(d_m1.spec(ms_m, ZERO, y_mz), d_m1.trans(d_m1.spec(az_m, mul(ZERO, y_mz)), ih_mzl))
    lem_mzl = d_m1.infer("ind", [d_m1.spec(mz_m, ZERO), d_m1.infer("gen", [d_m1.infer("intro", [ih_mzl, step_mzl])], [y_mz])], [y_mz, mat_mzl])

    u_az, v_az = v(80701), v(80702)
    mat_aez = forall(u_az, imp(equal(add(u_az, v_az), ZERO), conj([equal(u_az, ZERO), equal(v_az, ZERO)])))
    h_u0 = r_m1.hyp(equal(add(u_az, ZERO), ZERO))
    eq_u0 = d_m1.trans(sym_m(d_m1.spec(az_m, u_az)), h_u0)
    base_aez = d_m1.infer("gen", [d_m1.infer("intro", [h_u0, d_m1.infer("both", [eq_u0, refl_m(ZERO)])])], [u_az])
    ih_aez = r_m1.hyp(mat_aez)
    h_usv = r_m1.hyp(equal(add(u_az, succ(v_az)), ZERO))
    eq_s_0 = d_m1.trans(sym_m(d_m1.spec(as_m, u_az, v_az)), h_usv)
    exp_aez = d_m1.infer("explode", [eq_s_0, d_m1.spec(snz_m, add(u_az, v_az))], [conj([equal(u_az, ZERO), equal(succ(v_az), ZERO)])])
    step_aez = d_m1.infer("gen", [d_m1.infer("intro", [ih_aez, d_m1.infer("gen", [d_m1.infer("intro", [h_usv, exp_aez])], [u_az])])], [v_az])
    lem_aez = d_m1.infer("ind", [base_aez, step_aez], [v_az, mat_aez])

    x_sm, y_sm = v(80703), v(80704)
    mat_smz = forall(x_sm, imp(equal(mul(succ(x_sm), y_sm), ZERO), equal(y_sm, ZERO)))
    h_sm0 = r_m1.hyp(equal(mul(succ(x_sm), ZERO), ZERO))
    base_smz = d_m1.infer("gen", [d_m1.infer("intro", [h_sm0, refl_m(ZERO)])], [x_sm])
    ih_smz = r_m1.hyp(mat_smz)
    h_sms = r_m1.hyp(equal(mul(succ(x_sm), succ(y_sm)), ZERO))
    eq_sms = d_m1.trans(sym_m(d_m1.spec(as_m, mul(succ(x_sm), y_sm), x_sm)), d_m1.trans(sym_m(d_m1.spec(ms_m, succ(x_sm), y_sm)), h_sms))
    exp_smz = d_m1.infer("explode", [eq_sms, d_m1.spec(snz_m, add(mul(succ(x_sm), y_sm), x_sm))], [equal(succ(y_sm), ZERO)])
    step_smz = d_m1.infer("gen", [d_m1.infer("intro", [ih_smz, d_m1.infer("gen", [d_m1.infer("intro", [h_sms, exp_smz])], [x_sm])])], [y_sm])
    lem_smz = d_m1.infer("ind", [base_smz, step_smz], [y_sm, mat_smz])

    a_m, b_m = v(80705), v(80706)
    mat_me1 = forall(a_m, imp(equal(mul(a_m, b_m), ONE), conj([equal(a_m, ONE), equal(b_m, ONE)])))
    h_m_b0 = r_m1.hyp(equal(mul(a_m, ZERO), ONE))
    eq_10_b0 = d_m1.trans(sym_m(h_m_b0), d_m1.spec(mz_m, a_m))
    base_me1 = d_m1.infer("gen", [d_m1.infer("intro", [h_m_b0, d_m1.infer("explode", [eq_10_b0, d_m1.spec(snz_m, ZERO)], [conj([equal(a_m, ONE), equal(ZERO, ONE)])])])], [a_m])
    ih_me1_b = r_m1.hyp(mat_me1)
    mat_me1_a = imp(equal(mul(a_m, succ(b_m)), ONE), conj([equal(a_m, ONE), equal(succ(b_m), ONE)]))
    h_m_a0 = r_m1.hyp(equal(mul(ZERO, succ(b_m)), ONE))
    eq_10_a0 = d_m1.trans(sym_m(h_m_a0), d_m1.spec(lem_mzl, succ(b_m)))
    base_me1_a = d_m1.infer("intro", [h_m_a0, d_m1.infer("explode", [eq_10_a0, d_m1.spec(snz_m, ZERO)], [conj([equal(ZERO, ONE), equal(succ(b_m), ONE)])])])
    ih_me1_a = r_m1.hyp(mat_me1_a)
    h_m_ss = r_m1.hyp(equal(mul(succ(a_m), succ(b_m)), ONE))
    eq_ss_1 = d_m1.trans(sym_m(d_m1.spec(as_m, mul(succ(a_m), b_m), a_m)), d_m1.trans(sym_m(d_m1.spec(ms_m, succ(a_m), b_m)), h_m_ss))
    eq_sum_0 = r_m1.apply(d_m1.spec(sinj_m, add(mul(succ(a_m), b_m), a_m), ZERO), eq_ss_1)
    both_0 = r_m1.apply(d_m1.spec(lem_aez, a_m, mul(succ(a_m), b_m)), eq_sum_0)
    eq_prod_0, eq_a_0 = r_m1.project(both_0, 2)
    eq_sa_1 = d_m1.infer("cong", [eq_a_0], [slot_a, succ(slot_a)])
    eq_b_0 = r_m1.apply(d_m1.spec(lem_smz, b_m, a_m), eq_prod_0)
    eq_sb_1 = d_m1.infer("cong", [eq_b_0], [slot_a, succ(slot_a)])
    step_me1_a = d_m1.infer("gen", [d_m1.infer("intro", [ih_me1_a, d_m1.infer("intro", [h_m_ss, d_m1.infer("both", [eq_sa_1, eq_sb_1])])])], [a_m])
    inner_me1 = d_m1.infer("ind", [base_me1_a, step_me1_a], [a_m, mat_me1_a])
    lem_me1 = d_m1.infer("ind", [base_me1, d_m1.infer("gen", [d_m1.infer("intro", [ih_me1_b, inner_me1])], [b_m])], [b_m, mat_me1])
    d_m1 = reachable(d_m1, [lem_me1])[0]
    add_node("p20_mul_eq_one", "E11_P20_PA_Mul_Eq_One", [], d_m1.lines[-1].formula, d_m1)

    s9 = list(map(v, range(80740, 80745)))
    x9 = list(map(v, range(80745, 80754)))
    prods: list[tuple] = []
    cur_p_t = ONE
    for i in range(9):
        cur_p_t = mul(cur_p_t, x9[i])
        prods.append(cur_p_t)

    # Pure-PA zero-bank helper: `((((((((1*x0)*x1)*x2)*x3)*x4)*x5)*x6)*x7)*x8 = 1) -> (all xi = 1) ∧ (all xi ≠ 0)`
    d_p9 = Deduction()
    r_p9 = RowProof(d_p9)
    sym_p9 = lambda e: d_p9.infer("sym", [e])
    snz_p9 = d_p9.infer("succnonzero")
    h_me1_p9 = r_p9.hyp(nodes["p20_mul_eq_one"]["target"])
    x9_c = list(map(v, range(55, 64)))
    prods_c: list[tuple] = []
    cur_pc = ONE
    for i in range(9):
        cur_pc = mul(cur_pc, x9_c[i])
        prods_c.append(cur_pc)
    p8_term_c = prods_c[8]
    h_p8_eq_1_c = r_p9.hyp(equal(p8_term_c, ONE))
    eq_xi_1_p9 = [None] * 9
    eq_cur_1 = h_p8_eq_1_c
    for i in range(8, -1, -1):
        lhs_p = ONE if i == 0 else prods_c[i - 1]
        pair_1 = r_p9.apply(d_p9.spec(h_me1_p9, x9_c[i], lhs_p), eq_cur_1)
        eq_cur_1, eq_xi_1_p9[i] = r_p9.project(pair_1, 2)
    neq_xi_0_p9 = []
    for i in range(9):
        h_xi0 = r_p9.hyp(equal(x9_c[i], ZERO))
        eq_10_i = d_p9.trans(sym_p9(eq_xi_1_p9[i]), h_xi0)
        neq_xi_0_p9.append(d_p9.infer("notintro", [h_xi0, eq_10_i, d_p9.spec(snz_p9, ZERO)]))
    p9_out = d_p9.infer("both", [r_p9.together(eq_xi_1_p9), r_p9.together(neq_xi_0_p9)])
    lem_p9_closed = close(d_p9, [h_p8_eq_1_c], p9_out, [*x9_c])
    f_p9_tgt = d_p9.lines[lem_p9_closed].formula
    p9_concl = d_p9.infer("intro", [h_me1_p9, lem_p9_closed])
    d_p9 = reachable(d_p9, [p9_concl])[0]
    add_node("p20_prod9_eq_one", "E11_P20_PA_Prod9_Eq_One", ["p20_mul_eq_one"], f_p9_tgt, d_p9)

    # Compact internal cut node `p20_nine_p8` using small bound variable IDs 50..63 (slashes asciiLen ~10x!)
    s9_c = list(map(v, range(50, 55)))
    d_p8 = Deduction()
    r_p8 = RowProof(d_p8)
    res1, res2, res3, _ = _make_disj_helpers(d_p8, r_p8)
    sym_p8 = lambda e: d_p8.infer("sym", [e])
    h_gg_p8 = r_p8.hyp(nodes["e11_g67_g157"]["target"])
    h24_p8 = {idx: r_p8.hyp(cl_map[idx]) for idx in p20.NINE_FACTOR_24_IDS}
    lem_G157_p8 = d_p8.infer("right", [r_p8.apply(d_p8.spec(h_gg_p8, V_bank), *[h24_p8[idx] for idx in G67_G157_IDS])])
    h9_p549_p8 = r_p8.hyp(p20._p549(s9_c, V_bank))
    h9_facs_p8 = [r_p8.hyp(p20._g(rk, s9_c, x9_c[i], V_bank)) for i, rk in enumerate(p20.NINE_FACTOR_RANKS)]
    cur_g = res2(d_p8.spec(h24_p8[246], *s9_c, ZERO, ONE), d_p8.spec(h24_p8[245], *s9_c), d_p8.spec(h24_p8[9], ZERO))
    cur_p = ONE
    for i, (cl_id, _pr, _fr, _or) in enumerate(p20.NINE_FACTOR_CHAIN_SPECS):
        nxt_p = prods_c[i]
        cur_g = res3(d_p8.spec(h24_p8[cl_id], *s9_c, cur_p, x9_c[i], nxt_p), cur_g, h9_facs_p8[i], d_p8.spec(lem_G157_p8, cur_p, x9_c[i]))
        cur_p = nxt_p
    g503_p8 = res3(d_p8.spec(h24_p8[592], *s9_c, cur_p, x9_c[8], p8_term_c), cur_g, h9_facs_p8[8], d_p8.spec(lem_G157_p8, cur_p, x9_c[8]))
    g503_1_9 = res1(d_p8.spec(h24_p8[704], *s9_c), h9_p549_p8)
    eq_p8_1_line = sym_p8(res2(d_p8.spec(h24_p8[705], *s9_c, ONE, p8_term_c), g503_1_9, g503_p8))
    p8_body = close(d_p8, [h9_p549_p8, *h9_facs_p8], eq_p8_1_line, [*s9_c, *x9_c])
    lem_p8_closed = close(d_p8, [h24_p8[idx] for idx in p20.NINE_FACTOR_24_IDS], p8_body, [V_bank])
    f_p8_tgt = d_p8.lines[lem_p8_closed].formula
    p8_concl = d_p8.infer("intro", [h_gg_p8, lem_p8_closed])
    d_p8 = reachable(d_p8, [p8_concl])[0]
    add_node("p20_nine_p8", "E11_P20_Nine_Product_Eq_One", ["e11_g67_g157"], f_p8_tgt, d_p8)

    # Exact `p20_nine_factor` (consuming `[p20_nine_p8, p20_prod9_eq_one]` — tight `< 2^157` bound!)
    d_n9 = Deduction()
    r_n9 = RowProof(d_n9)
    h_p8_n9 = r_n9.hyp(nodes["p20_nine_p8"]["target"])
    h_p9_n9 = r_n9.hyp(nodes["p20_prod9_eq_one"]["target"])
    h24_n9 = {idx: r_n9.hyp(cl_map[idx]) for idx in p20.NINE_FACTOR_24_IDS}
    h9_p549_n9 = r_n9.hyp(p20._p549(s9, V_bank))
    h9_facs_n9 = [r_n9.hyp(p20._g(rk, s9, x9[i], V_bank)) for i, rk in enumerate(p20.NINE_FACTOR_RANKS)]
    p8_inst_bank = r_n9.apply(d_n9.spec(h_p8_n9, V_bank), *[h24_n9[idx] for idx in p20.NINE_FACTOR_24_IDS])
    eq_p8_1_n9 = r_n9.apply(d_n9.spec(p8_inst_bank, *s9, *x9), h9_p549_n9, *h9_facs_n9)
    p9_inst = r_n9.apply(d_n9.spec(h_p9_n9, *x9), eq_p8_1_n9)
    conj_eq_1 = d_n9.infer("left", [p9_inst])
    conj_neq_0 = d_n9.infer("right", [p9_inst])
    eq_xi_1 = list(r_n9.project(conj_eq_1, 9))
    unit_reads_9 = [
        d_n9.infer("subst", [eq_xi_1[i], h9_facs_n9[i]], [slot_a, p20._g(rk, s9, slot_a, V_bank)])
        for i, rk in enumerate(p20.NINE_FACTOR_RANKS)
    ]
    nine_out = r_n9.together([eq_p8_1_n9, conj_eq_1, conj_neq_0, r_n9.together(unit_reads_9)])
    nine_body = close(d_n9, [h9_p549_n9, *h9_facs_n9], nine_out, [*s9, *x9])
    lem_n9_closed = close(d_n9, [h24_n9[idx] for idx in p20.NINE_FACTOR_24_IDS], nine_body, [V_bank])
    f_n9_tgt = d_n9.lines[lem_n9_closed].formula
    assert f_n9_tgt == d20_ref.lines[leaves20[17]].formula, "p20_nine_factor mismatch!"
    n9_concl = d_n9.infer("intro", [h_p8_n9, d_n9.infer("intro", [h_p9_n9, lem_n9_closed])])
    d_n9 = reachable(d_n9, [n9_concl])[0]
    add_node("p20_nine_factor", "E11_P20_Nine_Factor_Unit_Nonzero_24cl", ["p20_nine_p8", "p20_prod9_eq_one"], f_n9_tgt, d_n9)

    # Compact binary-doubling pure-PA proof of `16 * 8 = 128` (~85 lines, < 1s in Lean!)
    n14, n16, n18 = unary_num(14), unary_num(16), unary_num(18)
    dm = Deduction()
    rm = RowProof(dm)
    az_m, as_m, mz_m, ms_m = dm.infer("addzero"), dm.infer("addsucc"), dm.infer("mulzero"), dm.infer("mulsucc")
    sym_m = lambda e: dm.infer("sym", [e])

    xm = v(80780)
    mat_azl = equal(add(ZERO, xm), xm)
    ih_azl = rm.hyp(mat_azl)
    step_azl = dm.trans(dm.spec(as_m, ZERO, xm), dm.infer("cong", [ih_azl], [slot_a, succ(slot_a)]))
    lem_azl = dm.infer("ind", [dm.spec(az_m, ZERO), dm.infer("gen", [dm.infer("intro", [ih_azl, step_azl])], [xm])], [xm, mat_azl])

    xa, ya, za = v(80781), v(80782), v(80783)
    mat_aa = equal(add(add(xa, ya), za), add(xa, add(ya, za)))
    base_aa = dm.trans(
        dm.spec(az_m, add(xa, ya)),
        sym_m(dm.infer("cong", [dm.spec(az_m, ya)], [slot_a, add(xa, slot_a)])),
    )
    ih_aa = rm.hyp(mat_aa)
    step_aa = dm.trans(
        dm.spec(as_m, add(xa, ya), za),
        dm.trans(
            dm.infer("cong", [ih_aa], [slot_a, succ(slot_a)]),
            dm.trans(
                sym_m(dm.spec(as_m, xa, add(ya, za))),
                sym_m(dm.infer("cong", [dm.spec(as_m, ya, za)], [slot_a, add(xa, slot_a)])),
            ),
        ),
    )
    lem_aa = dm.infer(
        "gen",
        [dm.infer("gen", [dm.infer("ind", [base_aa, dm.infer("gen", [dm.infer("intro", [ih_aa, step_aa])], [za])], [za, mat_aa])], [ya])],
        [xa],
    )

    def succ_k(t, k):
        for _ in range(k):
            t = succ(t)
        return t

    x1 = v(80784)
    lem_add1 = dm.infer(
        "gen",
        [dm.trans(dm.spec(as_m, x1, ZERO), dm.infer("cong", [dm.spec(az_m, x1)], [slot_a, succ(slot_a)]))],
        [x1],
    )

    def double_add_lem(lem_k, k: int, xv):
        nk = unary_num(k)
        eq_kk = dm.spec(lem_k, nk)
        e1 = dm.infer("cong", [sym_m(eq_kk)], [slot_a, add(xv, slot_a)])
        e2 = sym_m(dm.spec(lem_aa, xv, nk, nk))
        e3 = dm.infer("cong", [dm.spec(lem_k, xv)], [slot_a, add(slot_a, nk)])
        e4 = dm.spec(lem_k, succ_k(xv, k))
        return dm.infer("gen", [dm.trans(e1, dm.trans(e2, dm.trans(e3, e4)))], [xv])

    lem_add2 = double_add_lem(lem_add1, 1, v(80785))
    lem_add4 = double_add_lem(lem_add2, 2, v(80786))
    lem_add8 = double_add_lem(lem_add4, 4, v(80787))
    lem_add16 = double_add_lem(lem_add8, 8, v(80788))

    eq_cur = dm.trans(
        dm.spec(ms_m, n16, ZERO),
        dm.trans(dm.infer("cong", [dm.spec(mz_m, n16)], [slot_a, add(slot_a, n16)]), dm.spec(lem_azl, n16)),
    )
    for j in range(1, 8):
        e_ms = dm.spec(ms_m, n16, unary_num(j))
        e_lhs = dm.infer("cong", [eq_cur], [slot_a, add(slot_a, n16)])
        e_rhs = dm.spec(lem_add16, unary_num(16 * j))
        eq_cur = dm.trans(e_ms, dm.trans(e_lhs, e_rhs))
    assert dm.lines[eq_cur].formula == equal(mul(n16, unary_num(8)), unary_num(128))
    dm = reachable(dm, [eq_cur])[0]
    add_node("p20_mul16_8", "E11_P20_Mul_16_8_Eq_128", [], dm.lines[-1].formula, dm)

    d_rc = Deduction()
    r_rc = RowProof(d_rc)
    refl_rc = lambda t: d_rc.infer("reflex", data=[t])
    mz_rc, ms_rc = d_rc.infer("mulzero"), d_rc.infer("mulsucc")
    h_16_8 = r_rc.hyp(nodes["p20_mul16_8"]["target"])
    p_r, s_r, kex_r, gm_r, dcur_r, lo_r, hi_r = map(v, range(80760, 80767))
    wr_1, wr_2, wr_3, wr_4 = map(v, range(80770, 80774))
    k_sched = add(add(add(p_r, n2), add(mul(n3, s_r), n14)), kex_r)
    pf_k_sched = r_rc.witness_many(exists(wr_1, equal(add(add(add(p_r, n2), add(mul(n3, s_r), n14)), wr_1), k_sched)), [kex_r], refl_rc(k_sched))
    g_ray = add(n2, gm_r)
    pf_g_ray = r_rc.witness_many(exists(wr_2, equal(add(n2, wr_2), g_ray)), [gm_r], refl_rc(g_ray))
    eq_dbl = d_rc.trans(
        d_rc.spec(ms_rc, dcur_r, ONE),
        d_rc.infer("cong", [d_rc.trans(d_rc.spec(ms_rc, dcur_r, ZERO), d_rc.infer("cong", [d_rc.spec(mz_rc, dcur_r)], [slot_a, add(slot_a, dcur_r)]))], [slot_a, add(slot_a, dcur_r)]),
    )
    pf_lo_le = r_rc.witness_many(exists(wr_3, equal(add(lo_r, wr_3), add(lo_r, hi_r))), [hi_r], refl_rc(add(lo_r, hi_r)))
    pf_rad_ge = r_rc.witness_many(exists(wr_4, equal(add(n18, wr_4), add(n18, kex_r))), [kex_r], refl_rc(add(n18, kex_r)))
    lem_rc_closed = close(
        d_rc, [],
        r_rc.together([pf_k_sched, pf_g_ray, h_16_8, eq_dbl, pf_lo_le, pf_rad_ge]),
        [p_r, s_r, kex_r, gm_r, dcur_r, lo_r, hi_r],
    )
    f_rc_tgt = d_rc.lines[lem_rc_closed].formula
    assert f_rc_tgt == d20_ref.lines[leaves20[18]].formula, "p20_ray_chart mismatch!"
    rc_concl = d_rc.infer("intro", [h_16_8, lem_rc_closed])
    d_rc = reachable(d_rc, [rc_concl])[0]
    add_node("p20_ray_chart", "E11_P20_Integer_Word_Ray_Chart_Arith", ["p20_mul16_8"], f_rc_tgt, d_rc)

    # --- E. Shared Symbolic Binary `conj2` Joins Matching EXACT Bit-for-Bit P18-1, P19-1, P20-1 ---
    conj2_cache: dict[tuple[str, str], str] = {}

    def intern_conj2(a_key: str, b_key: str, forced_key: str | None = None, forced_label: str | None = None) -> str:
        pair = (a_key, b_key)
        if forced_key is None and pair in conj2_cache:
            return conj2_cache[pair]
        key = forced_key if forced_key is not None else f"cj_{len(conj2_cache)}"
        label = forced_label if forced_label is not None else f"Conj2_{a_key}_and_{b_key}"
        a_f, b_f = nodes[a_key]["target"], nodes[b_key]["target"]
        tgt, ded = _build_conj_join_ded(Deduction, RowProof, [a_f, b_f], (0, 1))
        add_node(key, label, [a_key, b_key], tgt, ded)
        nodes[key]["is_conj2"] = True
        if forced_key is None:
            conj2_cache[pair] = key
        return key

    def build_together_conj2(leaf_keys: list[str], root_key: str, root_label: str) -> str:
        def rec(ks: list[str], is_root: bool) -> str:
            if len(ks) == 1:
                return ks[0]
            mid = len(ks) // 2
            lk = rec(ks[:mid], False)
            rk = rec(ks[mid:], False)
            if is_root:
                return intern_conj2(lk, rk, forced_key=root_key, forced_label=root_label)
            return intern_conj2(lk, rk)
        return rec(leaf_keys, True)

    leaves_18_keys = [f"e11_pre{i}" for i in range(11)] + ["e11_obs1", "e11_rank30", "e11_underflow", "e11_symbolic"]
    leaves_19_keys = leaves_18_keys + ["p19_universal", "p19_tent_cube"]
    leaves_20_keys = leaves_19_keys + ["p20_nine_factor", "p20_ray_chart"]

    build_together_conj2(leaves_18_keys, "p18_join", "P18_1_Exact_e08e17ee_Join")
    assert nodes["p18_join"]["target"] == f18_ref
    assert nodes["p18_join"]["sha"] == exp18["sha256"]
    assert nodes["p18_join"]["ascii_len"] == len(encode(f18_ref))

    build_together_conj2(leaves_19_keys, "p19_join", "P19_1_Exact_84345f82_Join")
    assert nodes["p19_join"]["target"] == f19_ref
    assert nodes["p19_join"]["sha"] == exp19["sha256"]
    assert nodes["p19_join"]["ascii_len"] == len(encode(f19_ref))

    build_together_conj2(leaves_20_keys, "p20_join", "P20_1_Exact_90cb7e6b_Join")
    assert nodes["p20_join"]["target"] == f20_ref
    assert nodes["p20_join"]["sha"] == exp20["sha256"]
    assert nodes["p20_join"]["ascii_len"] == len(encode(f20_ref))

    def topo_subset(root_key: str) -> list[str]:
        visited: set[str] = set()
        order: list[str] = []

        def dfs(k: str) -> None:
            if k in visited:
                return
            visited.add(k)
            for pk in nodes[k]["prem_keys"]:
                dfs(pk)
            order.append(k)

        dfs(root_key)
        return order

    def compute_cutdag_caps(order: list[str]) -> tuple[list[int], int]:
        key_to_idx = {k: i for i, k in enumerate(order)}
        cum_caps: list[int] = []
        for k in order:
            nd = nodes[k]
            prem_idxs = [key_to_idx[pk] for pk in nd["prem_keys"]]
            prem_fs = [nodes[pk]["target"] for pk in nd["prem_keys"]]
            ncap = nd["stats"]["cap"] + sum(cum_caps[j] for j in prem_idxs) + cut_chain_overhead(prem_fs, nd["target"])
            cum_caps.append(ncap)
        return cum_caps, cum_caps[-1]

    p18_order = topo_subset("p18_join")
    p19_order = topo_subset("p19_join")
    p20_order = topo_subset("p20_join")
    p18_caps, p18_total_cap = compute_cutdag_caps(p18_order)
    p19_caps, p19_total_cap = compute_cutdag_caps(p19_order)
    p20_caps, p20_total_cap = compute_cutdag_caps(p20_order)

    return {
        "nodes": nodes,
        "all_order": list(nodes.keys()),
        "cutdags": {
            "p18_1": {
                "title": "P18-1",
                "order": p18_order,
                "caps": p18_caps,
                "total_cap": p18_total_cap,
                "cap_exp": p18_total_cap.bit_length(),
                "sha256": exp18["sha256"],
                "orig_lines": exp18["native_lines"],
                "ascii_len": nodes["p18_join"]["ascii_len"],
                "target_key": "p18_join",
            },
            "p19_1": {
                "title": "P19-1",
                "order": p19_order,
                "caps": p19_caps,
                "total_cap": p19_total_cap,
                "cap_exp": p19_total_cap.bit_length(),
                "sha256": exp19["sha256"],
                "orig_lines": exp19["native_lines"],
                "ascii_len": nodes["p19_join"]["ascii_len"],
                "target_key": "p19_join",
            },
            "p20_1": {
                "title": "P20-1",
                "order": p20_order,
                "caps": p20_caps,
                "total_cap": p20_total_cap,
                "cap_exp": p20_total_cap.bit_length(),
                "sha256": exp20["sha256"],
                "orig_lines": exp20["native_lines"],
                "ascii_len": nodes["p20_join"]["ascii_len"],
                "target_key": "p20_join",
            },
        },
    }


# ---------------------------------------------------------------------------
# 4. Lean 4 Emitter (`analyzeDedFast` with Strict `PTree` + `O(1)` `fLen` Cache)
# ---------------------------------------------------------------------------

SEC0_LEAN_PUB = "/-! ### 1. Zero-Allocation Length & Closedness Helpers -/\n\ndef vrTermLen : ProtocolC.VerifiedReplay.Term → Nat\n  | .zero => 1\n  | .var i => i + 2\n  | .succ t => 1 + vrTermLen t\n  | .add a b => 1 + vrTermLen a + vrTermLen b\n  | .mul a b => 1 + vrTermLen a + vrTermLen b\n\ntheorem vrTermLen_eq (t : ProtocolC.VerifiedReplay.Term) :\n    vrTermLen t = termLen (vrTermToTC t) := by\n  induction t with\n  | zero => rfl\n  | var _ => rfl\n  | succ _ ih => simp [vrTermLen, vrTermToTC, termLen, ih]\n  | add _ _ iha ihb | mul _ _ iha ihb => simp [vrTermLen, vrTermToTC, termLen, iha, ihb]\n\ndef vrAsciiLen : ProtocolC.VerifiedReplay.Formula → Nat\n  | .eq a b => 1 + vrTermLen a + vrTermLen b\n  | .mem a X => 1 + vrTermLen a + (X + 2)\n  | .not p => 1 + vrAsciiLen p\n  | .and p q => 1 + vrAsciiLen p + vrAsciiLen q\n  | .or p q => 1 + vrAsciiLen p + vrAsciiLen q\n  | .imp p q => 1 + vrAsciiLen p + vrAsciiLen q\n  | .allN x p => 1 + (x + 2) + vrAsciiLen p\n  | .exN x p => 1 + (x + 2) + vrAsciiLen p\n  | .allS X p => 1 + (X + 2) + vrAsciiLen p\n  | .exS X p => 1 + (X + 2) + vrAsciiLen p\n\ntheorem vrAsciiLen_eq (f : ProtocolC.VerifiedReplay.Formula) :\n    vrAsciiLen f = asciiLen (vrFormToTC f) := by\n  induction f with\n  | eq _ _ | mem _ _ => simp [vrAsciiLen, vrFormToTC, asciiLen, vrTermLen_eq]\n  | not _ ih => simp [vrAsciiLen, vrFormToTC, asciiLen, ih]\n  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>\n      simp [vrAsciiLen, vrFormToTC, asciiLen, iha, ihb]\n  | allN _ _ ih | exN _ _ ih | allS _ _ ih | exS _ _ ih =>\n      simp [vrAsciiLen, vrFormToTC, asciiLen, ih]\n\ndef vrNnfLen : ProtocolC.VerifiedReplay.Formula → Polarity → Nat\n  | .eq a b, .pos => 1 + vrTermLen a + vrTermLen b\n  | .eq a b, .neg => 2 + vrTermLen a + vrTermLen b\n  | .mem a X, .pos => 1 + vrTermLen a + (X + 2)\n  | .mem a X, .neg => 2 + vrTermLen a + (X + 2)\n  | .not f, p => vrNnfLen f p.flip\n  | .and a b, p => 1 + vrNnfLen a p + vrNnfLen b p\n  | .or a b, p => 1 + vrNnfLen a p + vrNnfLen b p\n  | .imp a b, p => 1 + vrNnfLen a p.flip + vrNnfLen b p\n  | .allN x a, p => 1 + (x + 2) + vrNnfLen a p\n  | .exN x a, p => 1 + (x + 2) + vrNnfLen a p\n  | .allS X a, p => 1 + (X + 2) + vrNnfLen a p\n  | .exS X a, p => 1 + (X + 2) + vrNnfLen a p\n\ntheorem vrNnfLen_eq (f : ProtocolC.VerifiedReplay.Formula) (p : Polarity) :\n    vrNnfLen f p = nnfLen (nnf (vrFormToTC f) p) := by\n  induction f generalizing p with\n  | eq _ _ | mem _ _ => cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, vrTermLen_eq]\n  | not _ ih => exact ih p.flip\n  | and _ _ iha ihb | or _ _ iha ihb =>\n      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, iha, ihb]\n  | imp _ _ iha ihb =>\n      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, Polarity.flip, iha, ihb]\n  | allN _ _ ih | exN _ _ ih | allS _ _ ih | exS _ _ ih =>\n      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, ih]\n\ndef vrTermLenSubst (x valLen : Nat) : ProtocolC.VerifiedReplay.Term → Nat\n  | .zero => 1\n  | .var y => if y == x then valLen else y + 2\n  | .succ t => 1 + vrTermLenSubst x valLen t\n  | .add a b => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b\n  | .mul a b => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b\n\ntheorem vrTermLenSubst_eq (x : Nat) (val : ProtocolC.TargetCalculus.Term)\n    (t : ProtocolC.VerifiedReplay.Term) :\n    vrTermLenSubst x (termLen val) t = termLen (substTerm x val (vrTermToTC t)) := by\n  induction t with\n  | zero => rfl\n  | var y =>\n      simp only [vrTermLenSubst, vrTermToTC, substTerm]\n      by_cases h : y = x\n      · subst h; simp\n      · simp [h, termLen]\n  | succ _ ih => simp [vrTermLenSubst, vrTermToTC, substTerm, termLen, ih]\n  | add _ _ iha ihb | mul _ _ iha ihb =>\n      simp [vrTermLenSubst, vrTermToTC, substTerm, termLen, iha, ihb]\n\ndef vrNnfLenSubst (x valLen : Nat) : ProtocolC.VerifiedReplay.Formula → Polarity → Nat\n  | .eq a b, .pos => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b\n  | .eq a b, .neg => 2 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b\n  | .mem a X, .pos => 1 + vrTermLenSubst x valLen a + (X + 2)\n  | .mem a X, .neg => 2 + vrTermLenSubst x valLen a + (X + 2)\n  | .not f, p => vrNnfLenSubst x valLen f p.flip\n  | .and a b, p => 1 + vrNnfLenSubst x valLen a p + vrNnfLenSubst x valLen b p\n  | .or a b, p => 1 + vrNnfLenSubst x valLen a p + vrNnfLenSubst x valLen b p\n  | .imp a b, p => 1 + vrNnfLenSubst x valLen a p.flip + vrNnfLenSubst x valLen b p\n  | .allN y a, p => 1 + (y + 2) + (if y == x then vrNnfLen a p else vrNnfLenSubst x valLen a p)\n  | .exN y a, p => 1 + (y + 2) + (if y == x then vrNnfLen a p else vrNnfLenSubst x valLen a p)\n  | .allS X a, p => 1 + (X + 2) + vrNnfLenSubst x valLen a p\n  | .exS X a, p => 1 + (X + 2) + vrNnfLenSubst x valLen a p\n\ntheorem vrNnfLenSubst_eq (x : Nat) (val : ProtocolC.TargetCalculus.Term)\n    (f : ProtocolC.VerifiedReplay.Formula) (p : Polarity) :\n    vrNnfLenSubst x (termLen val) f p = nnfLen (substNNF x val (nnf (vrFormToTC f) p)) := by\n  induction f generalizing p with\n  | eq _ _ | mem _ _ =>\n      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, vrTermLenSubst_eq]\n  | not _ ih => exact ih p.flip\n  | and _ _ iha ihb | or _ _ iha ihb =>\n      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, iha, ihb]\n  | imp _ _ iha ihb =>\n      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, Polarity.flip, iha, ihb]\n  | allN y _ ih | exN y _ ih =>\n      cases p <;> (\n        simp only [vrNnfLenSubst, vrFormToTC, nnf, substNNF]\n        by_cases h : y = x\n        · subst h; simp [vrNnfLen_eq, nnfLen]\n        · simp [h, ih, nnfLen])\n  | allS _ _ ih | exS _ _ ih =>\n      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, ih]\n\ntheorem vrIsClosed_and {a b : ProtocolC.VerifiedReplay.Formula}\n    (ha : a.isClosed = true) (hb : b.isClosed = true) :\n    (ProtocolC.VerifiedReplay.Formula.and a b).isClosed = true := by\n  unfold ProtocolC.VerifiedReplay.Formula.isClosed at ha hb ⊢\n  simp [ProtocolC.VerifiedReplay.Formula.isClosedUnder, ha, hb]\n\ntheorem vrFormNoShadow_and {a b : ProtocolC.VerifiedReplay.Formula}\n    (ha : vrFormNoShadow a = true) (hb : vrFormNoShadow b = true) :\n    vrFormNoShadow (.and a b) = true := by\n  unfold vrFormNoShadow at ha hb ⊢\n  simp [vrFormNoShadowDirect, ha, hb]\n\ntheorem vrFormToTC_impChain_eq (ps : List ProtocolC.VerifiedReplay.Formula)\n    (target : ProtocolC.VerifiedReplay.Formula) :\n    impChainForm (ps.map vrFormToTC) (vrFormToTC target) =\n      vrFormToTC (ProtocolC.VerifiedReplay.impChain ps target) := by\n  induction ps with\n  | nil => rfl\n  | cons b bs ih => simp [ProtocolC.VerifiedReplay.impChain, impChainForm, vrFormToTC, ih]\n\ntheorem vrNnfLen_impChain (ps : List ProtocolC.VerifiedReplay.Formula)\n    (target : ProtocolC.VerifiedReplay.Formula) :\n    vrNnfLen (ProtocolC.VerifiedReplay.impChain ps target) .pos =\n      (ps.map (fun f => 1 + vrNnfLen f .neg)).sum + vrNnfLen target .pos := by\n  induction ps with\n  | nil => simp [ProtocolC.VerifiedReplay.impChain]\n  | cons a rest ih =>\n      simp only [ProtocolC.VerifiedReplay.impChain, vrNnfLen, Polarity.flip,\n                 List.map_cons, List.sum_cons, ih]; omega\n\ndef cutChainOverheadFromLens : List (Nat × Nat) → Nat → Nat\n  | [], _ => 0\n  | (pPos, _) :: rest, tgtPos =>\n      32 * (pPos + ((rest.map (fun x => 1 + x.2)).sum + tgtPos) + 4) ^ 2 +\n        cutChainOverheadFromLens rest tgtPos\n\ntheorem cutChainOverhead_eq_fromLens (ps : List ProtocolC.VerifiedReplay.Formula)\n    (target : ProtocolC.VerifiedReplay.Formula) :\n    cutChainOverhead (ps.map vrFormToTC) (vrFormToTC target) =\n      cutChainOverheadFromLens (ps.map (fun f => (vrNnfLen f .pos, vrNnfLen f .neg))) (vrNnfLen target .pos) := by\n  induction ps with\n  | nil => rfl\n  | cons a rest ih =>\n      simp only [List.map_cons, cutChainOverhead, cutChainOverheadFromLens, ih]\n      rw [vrFormToTC_impChain_eq]\n      simp only [cutMPOverhead, ← vrNnfLen_eq, vrNnfLen_impChain, List.map_map]\n      rfl\n\n/-! ### 2. Fused `substN` + `vrAsciiLen` and Cached `isNumClosed` -/\n\ndef termSubstNLen (x : Nat) (t : ProtocolC.VerifiedReplay.Term) (tl : Nat) :\n    ProtocolC.VerifiedReplay.Term → ProtocolC.VerifiedReplay.Term × Nat\n  | .zero => (.zero, 1)\n  | .var y => if y == x then (t, tl) else (.var y, y + 2)\n  | .succ a => let p := termSubstNLen x t tl a; (.succ p.1, 1 + p.2)\n  | .add a b => let pa := termSubstNLen x t tl a; let pb := termSubstNLen x t tl b; (.add pa.1 pb.1, 1 + pa.2 + pb.2)\n  | .mul a b => let pa := termSubstNLen x t tl a; let pb := termSubstNLen x t tl b; (.mul pa.1 pb.1, 1 + pa.2 + pb.2)\n\ntheorem termSubstNLen_eq (x : Nat) (t : ProtocolC.VerifiedReplay.Term) (u : ProtocolC.VerifiedReplay.Term) :\n    termSubstNLen x t (vrTermLen t) u = (u.substN x t, vrTermLen (u.substN x t)) := by\n  induction u with\n  | zero => rfl\n  | var y =>\n      simp only [termSubstNLen, ProtocolC.VerifiedReplay.Term.substN]\n      split <;> rfl\n  | succ a ih => simp [termSubstNLen, ProtocolC.VerifiedReplay.Term.substN, vrTermLen, ih]\n  | add a b iha ihb | mul a b iha ihb =>\n      simp [termSubstNLen, ProtocolC.VerifiedReplay.Term.substN, vrTermLen, iha, ihb]\n\ndef formSubstNLen (x : Nat) (t : ProtocolC.VerifiedReplay.Term) (tl : Nat) :\n    ProtocolC.VerifiedReplay.Formula → Option (ProtocolC.VerifiedReplay.Formula × Nat)\n  | .eq a b =>\n      let pa := termSubstNLen x t tl a\n      let pb := termSubstNLen x t tl b\n      some (.eq pa.1 pb.1, 1 + pa.2 + pb.2)\n  | .mem a X =>\n      let pa := termSubstNLen x t tl a\n      some (.mem pa.1 X, 1 + pa.2 + (X + 2))\n  | .not p =>\n      match formSubstNLen x t tl p with\n      | some (p', lp) => some (.not p', 1 + lp)\n      | none => none\n  | .and p q =>\n      match formSubstNLen x t tl p, formSubstNLen x t tl q with\n      | some (p', lp), some (q', lq) => some (.and p' q', 1 + lp + lq)\n      | _, _ => none\n  | .or p q =>\n      match formSubstNLen x t tl p, formSubstNLen x t tl q with\n      | some (p', lp), some (q', lq) => some (.or p' q', 1 + lp + lq)\n      | _, _ => none\n  | .imp p q =>\n      match formSubstNLen x t tl p, formSubstNLen x t tl q with\n      | some (p', lp), some (q', lq) => some (.imp p' q', 1 + lp + lq)\n      | _, _ => none\n  | .allN y p =>\n      if y == x || !p.hasFreeN x then some (.allN y p, 1 + (y + 2) + vrAsciiLen p)\n      else if t.hasFreeN y then none\n      else match formSubstNLen x t tl p with\n           | some (p', lp) => some (.allN y p', 1 + (y + 2) + lp)\n           | none => none\n  | .exN y p =>\n      if y == x || !p.hasFreeN x then some (.exN y p, 1 + (y + 2) + vrAsciiLen p)\n      else if t.hasFreeN y then none\n      else match formSubstNLen x t tl p with\n           | some (p', lp) => some (.exN y p', 1 + (y + 2) + lp)\n           | none => none\n  | .allS X p =>\n      match formSubstNLen x t tl p with\n      | some (p', lp) => some (.allS X p', 1 + (X + 2) + lp)\n      | none => none\n  | .exS X p =>\n      match formSubstNLen x t tl p with\n      | some (p', lp) => some (.exS X p', 1 + (X + 2) + lp)\n      | none => none\n\ntheorem formSubstNLen_eq (x : Nat) (t : ProtocolC.VerifiedReplay.Term)\n    (f : ProtocolC.VerifiedReplay.Formula) :\n    formSubstNLen x t (vrTermLen t) f = (f.substN x t).map (fun r => (r, vrAsciiLen r)) := by\n  induction f with\n  | eq a b => simp [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN, termSubstNLen_eq, vrAsciiLen]\n  | mem a X => simp [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN, termSubstNLen_eq, vrAsciiLen]\n  | not p ih =>\n      simp only [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN, ih]\n      cases p.substN x t <;> rfl\n  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>\n      simp only [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN, ihp, ihq]\n      cases p.substN x t <;> cases q.substN x t <;> rfl\n  | allN y p ih | exN y p ih =>\n      simp only [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN]\n      split\n      · rfl\n      · split\n        · rfl\n        · rw [ih]; cases p.substN x t <;> rfl\n  | allS X p ih | exS X p ih =>\n      simp only [formSubstNLen, ProtocolC.VerifiedReplay.Formula.substN, ih]\n      cases p.substN x t <;> rfl\n\ndef isNumClosedTerm (bnd : List Nat) : ProtocolC.VerifiedReplay.Term → Bool\n  | .zero => true\n  | .var i => listMemNat i bnd\n  | .succ a => isNumClosedTerm bnd a\n  | .add a b => isNumClosedTerm bnd a && isNumClosedTerm bnd b\n  | .mul a b => isNumClosedTerm bnd a && isNumClosedTerm bnd b\n\ntheorem isNumClosedTerm_hasFreeN_false {bnd : List Nat} {t : ProtocolC.VerifiedReplay.Term}\n    (hc : isNumClosedTerm bnd t = true) {x : Nat} (hx : listMemNat x bnd = false) :\n    t.hasFreeN x = false := by\n  induction t with\n  | zero => rfl\n  | var i =>\n      simp only [isNumClosedTerm] at hc\n      simp only [ProtocolC.VerifiedReplay.Term.hasFreeN]\n      cases heq : (i == x)\n      · rfl\n      · have hix : i = x := beq_iff_eq.mp heq\n        subst hix; rw [hc] at hx; cases hx\n  | succ a ih => exact ih hc\n  | add a b iha ihb | mul a b iha ihb =>\n      simp only [isNumClosedTerm, Bool.and_eq_true] at hc\n      simp [ProtocolC.VerifiedReplay.Term.hasFreeN, iha hc.1, ihb hc.2]\n\ndef isNumClosedForm (bnd : List Nat) : ProtocolC.VerifiedReplay.Formula → Bool\n  | .eq a b => isNumClosedTerm bnd a && isNumClosedTerm bnd b\n  | .mem a _ => isNumClosedTerm bnd a\n  | .not p => isNumClosedForm bnd p\n  | .and p q | .or p q | .imp p q => isNumClosedForm bnd p && isNumClosedForm bnd q\n  | .allN y p | .exN y p => isNumClosedForm (y :: bnd) p\n  | .allS _ p | .exS _ p => isNumClosedForm bnd p\n\ntheorem isNumClosedForm_hasFreeN_false {bnd : List Nat} {f : ProtocolC.VerifiedReplay.Formula}\n    (hc : isNumClosedForm bnd f = true) {x : Nat} (hx : listMemNat x bnd = false) :\n    f.hasFreeN x = false := by\n  induction f generalizing bnd with\n  | eq a b =>\n      simp only [isNumClosedForm, Bool.and_eq_true] at hc\n      simp [ProtocolC.VerifiedReplay.Formula.hasFreeN,\n            isNumClosedTerm_hasFreeN_false hc.1 hx, isNumClosedTerm_hasFreeN_false hc.2 hx]\n  | mem a _ =>\n      exact isNumClosedTerm_hasFreeN_false hc hx\n  | not p ih => exact ih hc hx\n  | and p q ihp ihq | or p q ihp ihq | imp p q ihp ihq =>\n      simp only [isNumClosedForm, Bool.and_eq_true] at hc\n      simp [ProtocolC.VerifiedReplay.Formula.hasFreeN, ihp hc.1 hx, ihq hc.2 hx]\n  | allN y p ih | exN y p ih =>\n      simp only [ProtocolC.VerifiedReplay.Formula.hasFreeN]\n      cases hyx : (y == x)\n      · simp only [Bool.false_eq_true, ↓reduceIte]\n        exact ih hc (by simp [listMemNat, hyx, hx])\n      · simp\n  | allS _ p ih | exS _ p ih => exact ih hc hx\n\n/-! ### 3. Radix-4 Strict `QTree` Store & Fused Single-Pass Evaluator -/\n\nstructure FAssump where\n  idx : Nat\n  form : ProtocolC.VerifiedReplay.Formula\n  numClosed : Bool\n\ndef FAssump.toPair (a : FAssump) : Nat × ProtocolC.VerifiedReplay.Formula :=\n  (a.idx, a.form)\n\ndef FAssump.OK (a : FAssump) : Prop :=\n  a.numClosed = true → ∀ x, a.form.hasFreeN x = false\n\ndef FAssumpsOK (xs : List FAssump) : Prop :=\n  ∀ a ∈ xs, a.OK\n\ndef hasAIdx (idx : Nat) : List FAssump → Bool\n  | [] => false\n  | a :: xs => (a.idx == idx) || hasAIdx idx xs\n\ntheorem hasAIdx_eq (idx : Nat) (xs : List FAssump) :\n    hasAIdx idx xs = hasAssumpIdx idx (xs.map FAssump.toPair) := by\n  induction xs with\n  | nil => rfl\n  | cons a rest ih => simp [hasAIdx, hasAssumpIdx, FAssump.toPair, ih]\n\ndef mergeFA : List FAssump → List FAssump → List FAssump\n  | [], ys => ys\n  | x :: xs, ys => let r := mergeFA xs ys; if hasAIdx x.idx r then r else x :: r\n\ntheorem mergeFA_map (xs ys : List FAssump) :\n    (mergeFA xs ys).map FAssump.toPair = mergeAssumps (xs.map FAssump.toPair) (ys.map FAssump.toPair) := by\n  induction xs with\n  | nil => rfl\n  | cons x rest ih =>\n      simp only [mergeFA, mergeAssumps, insertAssump, List.map_cons, FAssump.toPair, hasAIdx_eq, ih]\n      split\n      · exact ih\n      · simp [FAssump.toPair, ih]\n\ntheorem mergeFA_ok {xs ys : List FAssump} (hx : FAssumpsOK xs) (hy : FAssumpsOK ys) :\n    FAssumpsOK (mergeFA xs ys) := by\n  induction xs with\n  | nil => exact hy\n  | cons x rest ih =>\n      have hrest : FAssumpsOK (mergeFA rest ys) := ih (fun a ha => hx a (List.mem_cons_of_mem x ha))\n      simp only [mergeFA]\n      split\n      · exact hrest\n      · intro a ha\n        rcases List.mem_cons.mp ha with rfl | hmem\n        · exact hx a (List.mem_cons_self ..)\n        · exact hrest a hmem\n\ndef eraseFA (idx : Nat) : List FAssump → List FAssump\n  | [] => []\n  | a :: xs => if a.idx == idx then eraseFA idx xs else a :: eraseFA idx xs\n\ntheorem eraseFA_map (idx : Nat) (xs : List FAssump) :\n    (eraseFA idx xs).map FAssump.toPair = eraseAssump idx (xs.map FAssump.toPair) := by\n  induction xs with\n  | nil => rfl\n  | cons a rest ih =>\n      simp only [eraseFA, eraseAssump, List.map_cons, FAssump.toPair]\n      split <;> simp [FAssump.toPair, ih]\n\ntheorem eraseFA_ok (idx : Nat) {xs : List FAssump} (hx : FAssumpsOK xs) :\n    FAssumpsOK (eraseFA idx xs) := by\n  induction xs with\n  | nil => exact hx\n  | cons a rest ih =>\n      have hrest := ih (fun b hb => hx b (List.mem_cons_of_mem a hb))\n      simp only [eraseFA]\n      split\n      · exact hrest\n      · intro b hb\n        rcases List.mem_cons.mp hb with rfl | hmem\n        · exact hx b (List.mem_cons_self ..)\n        · exact hrest b hmem\n\ndef freshFAN (x : Nat) : List FAssump → Bool\n  | [] => true\n  | a :: xs => (a.numClosed || !a.form.hasFreeN x) && freshFAN x xs\n\ntheorem freshFAN_eq (x : Nat) {xs : List FAssump} (hok : FAssumpsOK xs) :\n    freshFAN x xs = freshAssumpsN x (xs.map FAssump.toPair) := by\n  induction xs with\n  | nil => rfl\n  | cons a rest ih =>\n      have ha := hok a (List.mem_cons_self ..)\n      have hrest := ih (fun b hb => hok b (List.mem_cons_of_mem a hb))\n      simp only [freshFAN, freshAssumpsN, List.map_cons, FAssump.toPair, hrest]\n      cases hnc : a.numClosed\n      · simp\n      · simp [ha hnc x]\n\ndef freshFAS (X : Nat) : List FAssump → Bool\n  | [] => true\n  | a :: xs => !a.form.hasFreeS X && freshFAS X xs\n\ntheorem freshFAS_eq (X : Nat) (xs : List FAssump) :\n    freshFAS X xs = freshAssumpsS X (xs.map FAssump.toPair) := by\n  induction xs with\n  | nil => rfl\n  | cons a rest ih => simp [freshFAS, freshAssumpsS, FAssump.toPair, ih]\n\nstructure FEntry where\n  formula : ProtocolC.VerifiedReplay.Formula\n  assumps : List FAssump\n  isHyp : Bool\n  st : LineStats\n  fl : Nat\n\ndef FEntry.toCL (e : FEntry) : ProtocolC.VerifiedReplay.CheckedLine :=\n  { formula := e.formula, assumps := e.assumps.map FAssump.toPair, isHyp := e.isHyp }\n\ninductive QTree (α : Type) where\n  | empty : QTree α\n  | node : Option α → QTree α → QTree α → QTree α → QTree α → QTree α\n\ndef QTree.cap : Nat → Nat\n  | 0 => 1\n  | fuel + 1 => 4 * QTree.cap fuel + 1\n\ndef QTree.getAux {α : Type} : Nat → QTree α → Nat → Option α\n  | _, .empty, _ => none\n  | 0, .node v _ _ _ _, _ => v\n  | fuel + 1, .node v c0 c1 c2 c3, i =>\n      match i with\n      | 0 => v\n      | j + 1 =>\n          match j % 4 with\n          | 0 => QTree.getAux fuel c0 (j / 4)\n          | 1 => QTree.getAux fuel c1 (j / 4)\n          | 2 => QTree.getAux fuel c2 (j / 4)\n          | _ => QTree.getAux fuel c3 (j / 4)\n\ndef QTree.setAux {α : Type} : Nat → QTree α → Nat → α → QTree α\n  | 0, .empty, _, x => .node (some x) .empty .empty .empty .empty\n  | 0, .node _ c0 c1 c2 c3, _, x => .node (some x) c0 c1 c2 c3\n  | fuel + 1, .empty, i, x =>\n      match i with\n      | 0 => .node (some x) .empty .empty .empty .empty\n      | j + 1 =>\n          let q := j / 4\n          match j % 4 with\n          | 0 => match QTree.setAux fuel .empty q x with\n                 | .empty => .node none .empty .empty .empty .empty\n                 | .node v a b c d => .node none (.node v a b c d) .empty .empty .empty\n          | 1 => match QTree.setAux fuel .empty q x with\n                 | .empty => .node none .empty .empty .empty .empty\n                 | .node v a b c d => .node none .empty (.node v a b c d) .empty .empty\n          | 2 => match QTree.setAux fuel .empty q x with\n                 | .empty => .node none .empty .empty .empty .empty\n                 | .node v a b c d => .node none .empty .empty (.node v a b c d) .empty\n          | _ => match QTree.setAux fuel .empty q x with\n                 | .empty => .node none .empty .empty .empty .empty\n                 | .node v a b c d => .node none .empty .empty .empty (.node v a b c d)\n  | fuel + 1, .node v c0 c1 c2 c3, i, x =>\n      match i with\n      | 0 => .node (some x) c0 c1 c2 c3\n      | j + 1 =>\n          let q := j / 4\n          match j % 4 with\n          | 0 => match QTree.setAux fuel c0 q x with\n                 | .empty => .node v .empty c1 c2 c3\n                 | .node u a b c d => .node v (.node u a b c d) c1 c2 c3\n          | 1 => match QTree.setAux fuel c1 q x with\n                 | .empty => .node v c0 .empty c2 c3\n                 | .node u a b c d => .node v c0 (.node u a b c d) c2 c3\n          | 2 => match QTree.setAux fuel c2 q x with\n                 | .empty => .node v c0 c1 .empty c3\n                 | .node u a b c d => .node v c0 c1 (.node u a b c d) c3\n          | _ => match QTree.setAux fuel c3 q x with\n                 | .empty => .node v c0 c1 c2 .empty\n                 | .node u a b c d => .node v c0 c1 c2 (.node u a b c d)\n\ntheorem QTree.getAux_empty {α : Type} (fuel i : Nat) :\n    QTree.getAux fuel (.empty : QTree α) i = none := by\n  cases fuel <;> rfl\n\ntheorem QTree.setAux_ne_empty {α : Type} (fuel : Nat) (t : QTree α) (i : Nat) (x : α) :\n    QTree.setAux fuel t i x ≠ .empty := by\n  cases fuel with\n  | zero => cases t <;> simp [QTree.setAux]\n  | succ fuel =>\n      cases t <;> cases i with\n      | zero => simp [QTree.setAux]\n      | succ j =>\n          have hm : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega\n          rcases hm with hm | hm | hm | hm <;> (simp only [QTree.setAux, hm]; split <;> simp)\n\ntheorem QTree.getAux_setAux_eq {α : Type} : ∀ (fuel : Nat) (t : QTree α) (i : Nat) (x : α),\n    i < QTree.cap fuel → QTree.getAux fuel (QTree.setAux fuel t i x) i = some x\n  | 0, .empty, _, _, _ => rfl\n  | 0, .node _ _ _ _ _, _, _, _ => rfl\n  | fuel + 1, .empty, 0, _, _ => rfl\n  | fuel + 1, .node _ _ _ _ _, 0, _, _ => rfl\n  | fuel + 1, .empty, j + 1, x, hi => by\n      have hq : j / 4 < QTree.cap fuel := by simp only [QTree.cap] at hi; omega\n      have hih := QTree.getAux_setAux_eq fuel .empty (j / 4) x hq\n      have hmod : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega\n      rcases hmod with hm | hm | hm | hm <;> (\n        simp only [QTree.setAux, hm]\n        cases hset : QTree.setAux fuel .empty (j / 4) x with\n        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)\n        | node u a b c d => rw [hset] at hih; simp only [QTree.getAux, hm]; exact hih)\n  | fuel + 1, .node v c0 c1 c2 c3, j + 1, x, hi => by\n      have hq : j / 4 < QTree.cap fuel := by simp only [QTree.cap] at hi; omega\n      have hmod : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3 := by omega\n      rcases hmod with hm | hm | hm | hm\n      · have hih := QTree.getAux_setAux_eq fuel c0 (j / 4) x hq\n        simp only [QTree.setAux, hm]\n        cases hset : QTree.setAux fuel c0 (j / 4) x with\n        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)\n        | node u a b c d => rw [hset] at hih; simp only [QTree.getAux, hm]; exact hih\n      · have hih := QTree.getAux_setAux_eq fuel c1 (j / 4) x hq\n        simp only [QTree.setAux, hm]\n        cases hset : QTree.setAux fuel c1 (j / 4) x with\n        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)\n        | node u a b c d => rw [hset] at hih; simp only [QTree.getAux, hm]; exact hih\n      · have hih := QTree.getAux_setAux_eq fuel c2 (j / 4) x hq\n        simp only [QTree.setAux, hm]\n        cases hset : QTree.setAux fuel c2 (j / 4) x with\n        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)\n        | node u a b c d => rw [hset] at hih; simp only [QTree.getAux, hm]; exact hih\n      · have hih := QTree.getAux_setAux_eq fuel c3 (j / 4) x hq\n        simp only [QTree.setAux, hm]\n        cases hset : QTree.setAux fuel c3 (j / 4) x with\n        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)\n        | node u a b c d => rw [hset] at hih; simp only [QTree.getAux, hm]; exact hih\n\ntheorem QTree.getAux_setAux_ne {α : Type} : ∀ (fuel : Nat) (t : QTree α) (i j : Nat) (x : α),\n    i < QTree.cap fuel → j < QTree.cap fuel → i ≠ j →\n    QTree.getAux fuel (QTree.setAux fuel t i x) j = QTree.getAux fuel t j\n  | 0, _, i, j, _, hi, hj, hne => by simp only [QTree.cap] at hi hj; omega\n  | fuel + 1, .empty, 0, 0, _, _, _, hne => absurd rfl hne\n  | fuel + 1, .empty, 0, b + 1, _, _, _, _ => by\n      have hm : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega\n      rcases hm with hm | hm | hm | hm <;> simp [QTree.setAux, QTree.getAux, hm, QTree.getAux_empty]\n  | fuel + 1, .node _ _ _ _ _, 0, 0, _, _, _, hne => absurd rfl hne\n  | fuel + 1, .node _ _ _ _ _, 0, _ + 1, _, _, _, _ => by simp [QTree.setAux, QTree.getAux]\n  | fuel + 1, .empty, a + 1, 0, x, _, _, _ => by\n      have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega\n      rcases hm with hm | hm | hm | hm <;> (\n        simp only [QTree.setAux, hm]\n        cases QTree.setAux fuel .empty (a / 4) x <;> rfl)\n  | fuel + 1, .node _ c0 c1 c2 c3, a + 1, 0, x, _, _, _ => by\n      have hm : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega\n      rcases hm with hm | hm | hm | hm\n      · simp only [QTree.setAux, hm]; cases QTree.setAux fuel c0 (a / 4) x <;> rfl\n      · simp only [QTree.setAux, hm]; cases QTree.setAux fuel c1 (a / 4) x <;> rfl\n      · simp only [QTree.setAux, hm]; cases QTree.setAux fuel c2 (a / 4) x <;> rfl\n      · simp only [QTree.setAux, hm]; cases QTree.setAux fuel c3 (a / 4) x <;> rfl\n  | fuel + 1, .empty, a + 1, b + 1, x, hi, hj, hne => by\n      have hqa : a / 4 < QTree.cap fuel := by simp only [QTree.cap] at hi; omega\n      have hqb : b / 4 < QTree.cap fuel := by simp only [QTree.cap] at hj; omega\n      have hma : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega\n      have hmb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega\n      rcases hma with hma | hma | hma | hma <;> (\n        simp only [QTree.setAux, hma]\n        cases hset : QTree.setAux fuel .empty (a / 4) x with\n        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)\n        | node u r0 r1 r2 r3 =>\n            simp only [QTree.getAux]\n            rcases hmb with hmb | hmb | hmb | hmb <;> (\n              simp only [hmb]\n              try exact QTree.getAux_empty _ _\n              try (rw [← hset, QTree.getAux_setAux_ne fuel .empty (a / 4) (b / 4) x hqa hqb (by omega), QTree.getAux_empty])))\n  | fuel + 1, .node v c0 c1 c2 c3, a + 1, b + 1, x, hi, hj, hne => by\n      have hqa : a / 4 < QTree.cap fuel := by simp only [QTree.cap] at hi; omega\n      have hqb : b / 4 < QTree.cap fuel := by simp only [QTree.cap] at hj; omega\n      have hma : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega\n      have hmb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega\n      rcases hma with hma | hma | hma | hma\n      · simp only [QTree.setAux, hma]\n        cases hset : QTree.setAux fuel c0 (a / 4) x with\n        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)\n        | node u r0 r1 r2 r3 =>\n            rcases hmb with hmb | hmb | hmb | hmb\n            · simp only [QTree.getAux, hmb]\n              rw [← hset, QTree.getAux_setAux_ne fuel c0 (a / 4) (b / 4) x hqa hqb (by omega)]\n            · simp only [QTree.getAux, hmb]\n            · simp only [QTree.getAux, hmb]\n            · simp only [QTree.getAux, hmb]\n      · simp only [QTree.setAux, hma]\n        cases hset : QTree.setAux fuel c1 (a / 4) x with\n        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)\n        | node u r0 r1 r2 r3 =>\n            rcases hmb with hmb | hmb | hmb | hmb\n            · simp only [QTree.getAux, hmb]\n            · simp only [QTree.getAux, hmb]\n              rw [← hset, QTree.getAux_setAux_ne fuel c1 (a / 4) (b / 4) x hqa hqb (by omega)]\n            · simp only [QTree.getAux, hmb]\n            · simp only [QTree.getAux, hmb]\n      · simp only [QTree.setAux, hma]\n        cases hset : QTree.setAux fuel c2 (a / 4) x with\n        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)\n        | node u r0 r1 r2 r3 =>\n            rcases hmb with hmb | hmb | hmb | hmb\n            · simp only [QTree.getAux, hmb]\n            · simp only [QTree.getAux, hmb]\n            · simp only [QTree.getAux, hmb]\n              rw [← hset, QTree.getAux_setAux_ne fuel c2 (a / 4) (b / 4) x hqa hqb (by omega)]\n            · simp only [QTree.getAux, hmb]\n      · simp only [QTree.setAux, hma]\n        cases hset : QTree.setAux fuel c3 (a / 4) x with\n        | empty => exact absurd hset (QTree.setAux_ne_empty _ _ _ _)\n        | node u r0 r1 r2 r3 =>\n            rcases hmb with hmb | hmb | hmb | hmb\n            · simp only [QTree.getAux, hmb]\n            · simp only [QTree.getAux, hmb]\n            · simp only [QTree.getAux, hmb]\n            · simp only [QTree.getAux, hmb]\n              rw [← hset, QTree.getAux_setAux_ne fuel c3 (a / 4) (b / 4) x hqa hqb (by omega)]\n\ndef fget (qt : QTree FEntry) (i : Nat) : Option FEntry :=\n  if i < 1365 then QTree.getAux 5 qt i else none\n\ndef fset (qt : QTree FEntry) (i : Nat) (e : FEntry) : QTree FEntry :=\n  QTree.setAux 5 qt i e\n\ndef QRel\n    (qt : QTree FEntry)\n    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)\n    (stats : ProtocolC.VerifiedReplay.PTree LineStats) : Prop :=\n  ∀ i e, fget qt i = some e →\n    store.get i = some e.toCL ∧\n    stats.get i = some e.st ∧\n    e.fl = vrAsciiLen e.formula ∧\n    FAssumpsOK e.assumps\n\ntheorem QRel_empty : QRel .empty .empty .empty := by\n  intro i e h\n  unfold fget at h\n  split at h\n  · rw [QTree.getAux_empty] at h; cases h\n  · cases h\n\ntheorem QRel_set {qt : QTree FEntry}\n    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}\n    {stats : ProtocolC.VerifiedReplay.PTree LineStats}\n    (hR : QRel qt store stats) {idx : Nat} (hIdx : idx < 1365) {e : FEntry}\n    (hFl : e.fl = vrAsciiLen e.formula) (hOk : FAssumpsOK e.assumps) :\n    QRel (fset qt idx e) (store.set idx e.toCL) (stats.set idx e.st) := by\n  have hCapQ : idx < QTree.cap 5 := by change idx < 1365; exact hIdx\n  have hCapP : idx < ProtocolC.VerifiedReplay.PTree.maxCap := by\n    have : (1365 : Nat) ≤ ProtocolC.VerifiedReplay.PTree.maxCap := by decide\n    omega\n  intro i e' hget\n  unfold fget at hget\n  split at hget\n  · rename_i hi\n    have hiQ : i < QTree.cap 5 := by change i < 1365; exact hi\n    by_cases heq : i = idx\n    · subst heq\n      rw [fset, QTree.getAux_setAux_eq 5 qt i e hCapQ] at hget\n      injection hget with hEq; subst hEq\n      exact ⟨ProtocolC.VerifiedReplay.PTree.get_set_eq store hCapP e.toCL,\n             ProtocolC.VerifiedReplay.PTree.get_set_eq stats hCapP e.st, hFl, hOk⟩\n    · rw [fset, QTree.getAux_setAux_ne 5 qt idx i e hCapQ hiQ (Ne.symm heq)] at hget\n      have hf : fget qt i = some e' := by simp [fget, hi, hget]\n      have ⟨hs, hst, hfl, hok⟩ := hR i e' hf\n      exact ⟨by rw [ProtocolC.VerifiedReplay.PTree.get_set_ne store hCapP (Ne.symm heq)]; exact hs,\n             by rw [ProtocolC.VerifiedReplay.PTree.get_set_ne stats hCapP (Ne.symm heq)]; exact hst,\n             hfl, hok⟩\n  · cases hget\n\ndef forceNatK {β : Type} (n : Nat) (k : Nat → β) : β :=\n  match n with\n  | 0 => k 0\n  | m + 1 => k (m + 1)\n\ntheorem forceNatK_eq {β : Type} (n : Nat) (k : Nat → β) : forceNatK n k = k n := by\n  cases n <;> rfl\n\ndef forceQK {α β : Type} (t : QTree α) (k : QTree α → β) : β :=\n  match t with\n  | .empty => k .empty\n  | .node v a b c d => k (.node v a b c d)\n\ntheorem forceQK_eq {α β : Type} (t : QTree α) (k : QTree α → β) : forceQK t k = k t := by\n  cases t <;> rfl\n\n/-! ### 4. Fused Single-Pass Step & Soundness Against `CertifiedShardCompilation.analyzeDed` -/\n\ndef getStatsFast (stats : ProtocolC.VerifiedReplay.PTree LineStats) (i : Nat) : LineStats :=\n  match stats.get i with\n  | some st => st\n  | none => ⟨1, 0, 0, true⟩\n\ndef stepExtraNS : ProtocolC.VerifiedReplay.DedStep → Bool\n  | .subst _ _ _ tmpl => vrFormNoShadow tmpl\n  | _ => true\n\ndef analyzeStepRef\n    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)\n    (stats : ProtocolC.VerifiedReplay.PTree LineStats)\n    (s : ProtocolC.VerifiedReplay.DedStep)\n    (cl : ProtocolC.VerifiedReplay.CheckedLine) (allNS : Bool) : LineStats :=\n  let fLen := vrAsciiLen cl.formula\n  let ns' := allNS && vrFormNoShadow cl.formula && stepExtraNS s\n  let mk (nodes ctxW extraW : Nat) : LineStats := ⟨nodes, ctxW, max ctxW (max fLen extraW), ns'⟩\n  match s with\n  | .hyp f => mk 1 (vrNnfLen f .neg + 2) 0\n  | .reflex t => mk 1 2 (vrTermLen t)\n  | .barNatPi11 _ _ _ _ _ => mk 1 2 0\n  | .comp x m U => mk 1 2 (max x (max (vrAsciiLen m) U))\n  | .addzero | .addsucc | .mulzero | .mulsucc | .succinj | .succnonzero | .em _ => mk 1 2 0\n  | .specN p t =>\n      let sp := getStatsFast stats p\n      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0\n      mk (1 + sp.nodes) sp.ctxWidth (max pLen (max (vrTermLen t) sp.maxWidth))\n  | .specS p Y =>\n      let sp := getStatsFast stats p\n      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0\n      mk (1 + sp.nodes) sp.ctxWidth (max pLen (max Y sp.maxWidth))\n  | .genN p x => let sp := getStatsFast stats p; mk (1 + sp.nodes) sp.ctxWidth (max x sp.maxWidth)\n  | .genS p X => let sp := getStatsFast stats p; mk (1 + sp.nodes) sp.ctxWidth (max X sp.maxWidth)\n  | .intro _ pB => let sB := getStatsFast stats pB; mk (1 + sB.nodes) sB.ctxWidth sB.maxWidth\n  | .both pA pB =>\n      let sA := getStatsFast stats pA; let sB := getStatsFast stats pB\n      mk (1 + sA.nodes + sB.nodes) (sA.ctxWidth + sB.ctxWidth) (max sA.maxWidth sB.maxWidth)\n  | .left p | .right p =>\n      let sp := getStatsFast stats p\n      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0\n      mk (1 + sp.nodes) sp.ctxWidth (max pLen sp.maxWidth)\n  | .apply pI pP =>\n      let sI := getStatsFast stats pI; let sP := getStatsFast stats pP\n      let iLen := match store.get pI with | some lI => vrAsciiLen lI.formula | none => 0\n      mk (1 + sI.nodes + sP.nodes) (sI.ctxWidth + sP.ctxWidth) (max iLen (max sI.maxWidth sP.maxWidth))\n  | .orleft p _ | .orright p _ => let sp := getStatsFast stats p; mk (1 + sp.nodes) sp.ctxWidth sp.maxWidth\n  | .cases pOr _ pRL _ pRR =>\n      let s0 := getStatsFast stats pOr; let s1 := getStatsFast stats pRL; let s2 := getStatsFast stats pRR\n      let oLen := match store.get pOr with | some l0 => vrAsciiLen l0.formula | none => 0\n      mk (1 + s0.nodes + s1.nodes + s2.nodes) (s0.ctxWidth + s1.ctxWidth + s2.ctxWidth)\n         (max oLen (max s0.maxWidth (max s1.maxWidth s2.maxWidth)))\n  | .notintro _ pP pN | .explode pP pN _ =>\n      let s1 := getStatsFast stats pP; let s2 := getStatsFast stats pN\n      let pLen := match store.get pP with | some lP => vrAsciiLen lP.formula | none => 0\n      mk (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) (max pLen (max s1.maxWidth s2.maxWidth))\n  | .sym p =>\n      let sp := getStatsFast stats p\n      mk (1 + sp.nodes) sp.ctxWidth\n        (match store.get p with\n         | some lp => match lp.formula with | .eq a b => max (vrTermLen a) (max (vrTermLen b) sp.maxWidth) | _ => sp.maxWidth\n         | none => sp.maxWidth)\n  | .trans pA pB =>\n      let sA := getStatsFast stats pA; let sB := getStatsFast stats pB\n      mk (1 + sA.nodes + sB.nodes) (sA.ctxWidth + sB.ctxWidth)\n        (match store.get pA, store.get pB with\n         | some lA, some lB => match lA.formula, lB.formula with\n             | .eq r s, .eq _ t => max (vrTermLen r) (max (vrTermLen s) (max (vrTermLen t) (max sA.maxWidth sB.maxWidth)))\n             | _, _ => max sA.maxWidth sB.maxWidth\n         | _, _ => max sA.maxWidth sB.maxWidth)\n  | .cong pEq x tmpl =>\n      let sE := getStatsFast stats pEq\n      mk (1 + sE.nodes) sE.ctxWidth\n        (match store.get pEq with\n         | some lE => match lE.formula with\n             | .eq s t => max x (max (vrTermLen s) (max (vrTermLen t) (max (vrTermLen tmpl) sE.maxWidth)))\n             | _ => sE.maxWidth\n         | none => sE.maxWidth)\n  | .subst pEq pP x tmpl =>\n      let sE := getStatsFast stats pEq; let sP := getStatsFast stats pP\n      mk (1 + sE.nodes + sP.nodes) (sE.ctxWidth + sP.ctxWidth)\n        (match store.get pEq, store.get pP with\n         | some lE, some lP => match lE.formula with\n             | .eq s t => max x (max (vrTermLen s) (max (vrTermLen t)\n                 (max (vrAsciiLen tmpl) (max (vrAsciiLen lP.formula) (max sE.maxWidth sP.maxWidth)))))\n             | _ => max sE.maxWidth sP.maxWidth\n         | _, _ => max sE.maxWidth sP.maxWidth)\n  | .ind pB pS x matrix =>\n      let sB := getStatsFast stats pB; let sS := getStatsFast stats pS\n      let extra := max x (max (vrAsciiLen matrix)\n        (max (vrNnfLenSubst x 1 matrix .pos)\n          (max (vrNnfLenSubst x (x + 3) matrix .pos) (max sB.maxWidth sS.maxWidth))))\n      mk (1 + sB.nodes + sS.nodes) (sB.ctxWidth + sS.ctxWidth) extra\n  | .witnessN p _ _ t => let sp := getStatsFast stats p; mk (1 + sp.nodes) sp.ctxWidth (max (vrTermLen t) sp.maxWidth)\n  | .witnessS p _ _ Y => let sp := getStatsFast stats p; mk (1 + sp.nodes) sp.ctxWidth (max Y sp.maxWidth)\n  | .openN pEx _ pC eigen | .openS pEx _ pC eigen =>\n      let s1 := getStatsFast stats pEx; let s2 := getStatsFast stats pC\n      let exLen := match store.get pEx with | some lEx => vrAsciiLen lEx.formula | none => 0\n      mk (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) (max eigen (max exLen (max s1.maxWidth s2.maxWidth)))\n\ntheorem analyzeStepRef_eq\n    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)\n    (stats : ProtocolC.VerifiedReplay.PTree LineStats)\n    (s : ProtocolC.VerifiedReplay.DedStep)\n    (cl : ProtocolC.VerifiedReplay.CheckedLine) (allNS : Bool) :\n    analyzeStepRef store stats s cl allNS = analyzeStep store stats s cl allNS := by\n  cases s with\n  | hyp f => simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrNnfLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl\n  | reflex t | witnessN _ _ _ t => simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl\n  | comp _ _ _ | barNatPi11 _ _ _ _ _ | addzero | addsucc | mulzero | mulsucc | succinj | succnonzero | em _\n  | genN _ _ | genS _ _ | intro _ _ | both _ _ | orleft _ _ | orright _ _ | witnessS _ _ _ _ =>\n      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl\n  | specN p t =>\n      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]\n      cases store.get p <;> rfl\n  | specS p _ | left p | right p | apply p _ | cases p _ _ _ _ | notintro _ p _ | explode p _ _\n  | openN p _ _ _ | openS p _ _ _ =>\n      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]\n      cases store.get p <;> rfl\n  | sym p =>\n      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]\n      cases store.get p with\n      | none => rfl\n      | some lp => dsimp only; cases lp.formula with | eq _ _ => dsimp only; simp only [vrTermLen_eq]; rfl | _ => rfl\n  | trans pA pB =>\n      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]\n      cases store.get pA with\n      | none => rfl\n      | some lA => cases store.get pB with\n          | none => rfl\n          | some lB => dsimp only; cases lA.formula with\n              | eq _ _ => cases lB.formula with | eq _ _ => dsimp only; simp only [vrTermLen_eq]; rfl | _ => rfl\n              | _ => rfl\n  | cong pEq _ _ =>\n      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]\n      cases store.get pEq with\n      | none => rfl\n      | some lE => dsimp only; cases lE.formula with | eq _ _ => rfl | _ => rfl\n  | subst pEq pP _ tmpl =>\n      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos, vrFormNoShadow_eq_noShadowingNNF tmpl .pos]\n      cases store.get pEq with\n      | none => rfl\n      | some lE => cases store.get pP with\n          | none => rfl\n          | some lP => dsimp only; cases lE.formula with | eq _ _ => dsimp only; simp only [vrTermLen_eq]; rfl | _ => rfl\n  | ind _ _ x matrix =>\n      have h0 : vrNnfLenSubst x 1 matrix .pos = nnfLen (substNNF x .zero (nnf (vrFormToTC matrix) .pos)) :=\n        vrNnfLenSubst_eq x .zero matrix .pos\n      have hs : vrNnfLenSubst x (x + 3) matrix .pos =\n          nnfLen (substNNF x (.succ (.var x)) (nnf (vrFormToTC matrix) .pos)) := by\n        have htl : termLen (ProtocolC.TargetCalculus.Term.succ (.var x)) = x + 3 := by simp [termLen]; omega\n        rw [← htl]; exact vrNnfLenSubst_eq x (.succ (.var x)) matrix .pos\n      simp only [analyzeStepRef, analyzeStep, stepExtraNS, vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos, h0, hs]; rfl\n\n\n\ndef fusedStep (qt : QTree FEntry) (idx : Nat) (allNS : Bool) (s : ProtocolC.VerifiedReplay.DedStep) :\n    Option FEntry :=\n  let mk (f : ProtocolC.VerifiedReplay.Formula) (as : List FAssump) (ih : Bool)\n      (fl nodes ctxW extraW : Nat) (extraNS : Bool) : Option FEntry :=\n    let ns' := allNS && vrFormNoShadow f && extraNS\n    some ⟨f, as, ih, ⟨nodes, ctxW, max ctxW (max fl extraW), ns'⟩, fl⟩\n  match s with\n  | .hyp f =>\n      let fl := vrAsciiLen f\n      let nc := isNumClosedForm [] f\n      mk f [⟨idx, f, nc⟩] true fl 1 (vrNnfLen f .neg + 2) 0 true\n  | .reflex t =>\n      let tl := vrTermLen t\n      mk (.eq t t) [] false (1 + tl + tl) 1 2 tl true\n  | .addzero => mk paAddZero [] false (vrAsciiLen paAddZero) 1 2 0 true\n  | .addsucc => mk paAddSucc [] false (vrAsciiLen paAddSucc) 1 2 0 true\n  | .mulzero => mk paMulZero [] false (vrAsciiLen paMulZero) 1 2 0 true\n  | .mulsucc => mk paMulSucc [] false (vrAsciiLen paMulSucc) 1 2 0 true\n  | .succinj => mk paSuccInj [] false (vrAsciiLen paSuccInj) 1 2 0 true\n  | .succnonzero => mk paSuccNonZero [] false (vrAsciiLen paSuccNonZero) 1 2 0 true\n  | .em f =>\n      let fl := vrAsciiLen f\n      mk (.or f (.not f)) [] false (2 + fl + fl) 1 2 0 true\n  | .specN p t =>\n      match fget qt p with\n      | some e => match e.formula with\n          | .allN x body =>\n              let tl := vrTermLen t\n              match formSubstNLen x t tl body with\n              | some (f, fl) => mk f e.assumps false fl (1 + e.st.nodes) e.st.ctxWidth (max e.fl (max tl e.st.maxWidth)) true\n              | none => none\n          | _ => none\n      | none => none\n  | .specS p Y =>\n      match fget qt p with\n      | some e => match e.formula with\n          | .allS X body => match body.substS X Y with\n              | some f => mk f e.assumps false (vrAsciiLen f) (1 + e.st.nodes) e.st.ctxWidth (max e.fl (max Y e.st.maxWidth)) true\n              | none => none\n          | _ => none\n      | none => none\n  | .genN p x =>\n      match fget qt p with\n      | some e =>\n          if freshFAN x e.assumps then\n            mk (.allN x e.formula) e.assumps false (1 + (x + 2) + e.fl) (1 + e.st.nodes) e.st.ctxWidth (max x e.st.maxWidth) true\n          else none\n      | none => none\n  | .genS p X =>\n      match fget qt p with\n      | some e =>\n          if freshFAS X e.assumps then\n            mk (.allS X e.formula) e.assumps false (1 + (X + 2) + e.fl) (1 + e.st.nodes) e.st.ctxWidth (max X e.st.maxWidth) true\n          else none\n      | none => none\n  | .intro pH pB =>\n      match fget qt pH, fget qt pB with\n      | some eH, some eB =>\n          if eH.isHyp then\n            mk (.imp eH.formula eB.formula) (eraseFA pH eB.assumps) false (1 + eH.fl + eB.fl) (1 + eB.st.nodes) eB.st.ctxWidth eB.st.maxWidth true\n          else none\n      | _, _ => none\n  | .both pA pB =>\n      match fget qt pA, fget qt pB with\n      | some eA, some eB =>\n          mk (.and eA.formula eB.formula) (mergeFA eA.assumps eB.assumps) false (1 + eA.fl + eB.fl) (1 + eA.st.nodes + eB.st.nodes) (eA.st.ctxWidth + eB.st.ctxWidth) (max eA.st.maxWidth eB.st.maxWidth) true\n      | _, _ => none\n  | .left p =>\n      match fget qt p with\n      | some e => match e.formula with\n          | .and a _ => mk a e.assumps false (vrAsciiLen a) (1 + e.st.nodes) e.st.ctxWidth (max e.fl e.st.maxWidth) true\n          | _ => none\n      | none => none\n  | .right p =>\n      match fget qt p with\n      | some e => match e.formula with\n          | .and _ b => mk b e.assumps false (vrAsciiLen b) (1 + e.st.nodes) e.st.ctxWidth (max e.fl e.st.maxWidth) true\n          | _ => none\n      | none => none\n  | .apply pI pP =>\n      match fget qt pI, fget qt pP with\n      | some eI, some eP => match eI.formula with\n          | .imp ant cons =>\n              if ant == eP.formula then\n                mk cons (mergeFA eI.assumps eP.assumps) false (eI.fl - eP.fl - 1) (1 + eI.st.nodes + eP.st.nodes) (eI.st.ctxWidth + eP.st.ctxWidth) (max eI.fl (max eI.st.maxWidth eP.st.maxWidth)) true\n              else none\n          | _ => none\n      | _, _ => none\n  | .orleft p other =>\n      match fget qt p with\n      | some e => mk (.or e.formula other) e.assumps false (1 + e.fl + vrAsciiLen other) (1 + e.st.nodes) e.st.ctxWidth e.st.maxWidth true\n      | none => none\n  | .orright p other =>\n      match fget qt p with\n      | some e => mk (.or other e.formula) e.assumps false (1 + vrAsciiLen other + e.fl) (1 + e.st.nodes) e.st.ctxWidth e.st.maxWidth true\n      | none => none\n  | .cases pOr pHL pRL pHR pRR =>\n      match fget qt pOr, fget qt pHL, fget qt pRL, fget qt pHR, fget qt pRR with\n      | some e0, some eHL, some eRL, some eHR, some eRR =>\n          if eHL.isHyp && eHR.isHyp && (e0.formula == .or eHL.formula eHR.formula) && (eRL.formula == eRR.formula) then\n            let aL := eraseFA pHL eRL.assumps\n            let aR := eraseFA pHR eRR.assumps\n            mk eRL.formula (mergeFA e0.assumps (mergeFA aL aR)) false eRL.fl (1 + e0.st.nodes + eRL.st.nodes + eRR.st.nodes) (e0.st.ctxWidth + eRL.st.ctxWidth + eRR.st.ctxWidth) (max e0.fl (max e0.st.maxWidth (max eRL.st.maxWidth eRR.st.maxWidth))) true\n          else none\n      | _, _, _, _, _ => none\n  | .notintro pH pP pN =>\n      match fget qt pH, fget qt pP, fget qt pN with\n      | some eH, some eP, some eN =>\n          if eH.isHyp && (eN.formula == .not eP.formula) then\n            mk (.not eH.formula) (eraseFA pH (mergeFA eP.assumps eN.assumps)) false (1 + eH.fl) (1 + eP.st.nodes + eN.st.nodes) (eP.st.ctxWidth + eN.st.ctxWidth) (max eP.fl (max eP.st.maxWidth eN.st.maxWidth)) true\n          else none\n      | _, _, _ => none\n  | .explode pP pN f =>\n      match fget qt pP, fget qt pN with\n      | some eP, some eN =>\n          if eN.formula == .not eP.formula then\n            mk f (mergeFA eP.assumps eN.assumps) false (vrAsciiLen f) (1 + eP.st.nodes + eN.st.nodes) (eP.st.ctxWidth + eN.st.ctxWidth) (max eP.fl (max eP.st.maxWidth eN.st.maxWidth)) true\n          else none\n      | _, _ => none\n  | .sym p =>\n      match fget qt p with\n      | some e => match e.formula with\n          | .eq a b => mk (.eq b a) e.assumps false e.fl (1 + e.st.nodes) e.st.ctxWidth (max (vrTermLen a) (max (vrTermLen b) e.st.maxWidth)) true\n          | _ => none\n      | none => none\n  | .trans pA pB =>\n      match fget qt pA, fget qt pB with\n      | some eA, some eB => match eA.formula, eB.formula with\n          | .eq r s, .eq s' t =>\n              if s == s' then\n                let lr := vrTermLen r; let ls := vrTermLen s; let lt := vrTermLen t\n                mk (.eq r t) (mergeFA eA.assumps eB.assumps) false (1 + lr + lt) (1 + eA.st.nodes + eB.st.nodes) (eA.st.ctxWidth + eB.st.ctxWidth) (max lr (max ls (max lt (max eA.st.maxWidth eB.st.maxWidth)))) true\n              else none\n          | _, _ => none\n      | _, _ => none\n  | .cong pEq x tmpl =>\n      match fget qt pEq with\n      | some e => match e.formula with\n          | .eq s t =>\n              let ls := vrTermLen s; let lt := vrTermLen t\n              let pa := termSubstNLen x s ls tmpl\n              let pb := termSubstNLen x t lt tmpl\n              mk (.eq pa.1 pb.1) e.assumps false (1 + pa.2 + pb.2) (1 + e.st.nodes) e.st.ctxWidth (max x (max ls (max lt (max (vrTermLen tmpl) e.st.maxWidth)))) true\n          | _ => none\n      | none => none\n  | .subst pEq pP x tmpl =>\n      match fget qt pEq, fget qt pP with\n      | some eE, some eP => match eE.formula with\n          | .eq s t =>\n              let ls := vrTermLen s; let lt := vrTermLen t\n              match tmpl.substN x s, formSubstNLen x t lt tmpl with\n              | some fs, some (ft, lft) =>\n                  if fs == eP.formula then\n                    mk ft (mergeFA eE.assumps eP.assumps) false lft (1 + eE.st.nodes + eP.st.nodes) (eE.st.ctxWidth + eP.st.ctxWidth)\n                       (max x (max ls (max lt (max (vrAsciiLen tmpl) (max eP.fl (max eE.st.maxWidth eP.st.maxWidth))))))\n                       (vrFormNoShadow tmpl)\n                  else none\n              | _, _ => none\n          | _ => none\n      | _, _ => none\n  | .ind pB pS x matrix =>\n      if !matrix.isArith then none else\n      match fget qt pB, fget qt pS with\n      | some eB, some eS =>\n          let aM := mergeFA eB.assumps eS.assumps\n          if freshFAN x aM then\n            match matrix.substN x .zero, matrix.substN x (.succ (.var x)) with\n            | some m0, some ms =>\n                if (eB.formula == m0) && (eS.formula == .allN x (.imp matrix ms)) then\n                  let ml := vrAsciiLen matrix\n                  let extra := max x (max ml (max (vrNnfLenSubst x 1 matrix .pos) (max (vrNnfLenSubst x (x + 3) matrix .pos) (max eB.st.maxWidth eS.st.maxWidth))))\n                  mk (.allN x matrix) aM false (1 + (x + 2) + ml) (1 + eB.st.nodes + eS.st.nodes) (eB.st.ctxWidth + eS.st.ctxWidth) extra true\n                else none\n            | _, _ => none\n          else none\n      | _, _ => none\n  | .witnessN p x mat t =>\n      match fget qt p with\n      | some e => match mat.substN x t with\n          | some inst =>\n              if e.formula == inst then\n                mk (.exN x mat) e.assumps false (1 + (x + 2) + vrAsciiLen mat) (1 + e.st.nodes) e.st.ctxWidth (max (vrTermLen t) e.st.maxWidth) true\n              else none\n          | none => none\n      | none => none\n  | .witnessS p X mat Y =>\n      match fget qt p with\n      | some e => match mat.substS X Y with\n          | some inst =>\n              if e.formula == inst then\n                mk (.exS X mat) e.assumps false (1 + (X + 2) + vrAsciiLen mat) (1 + e.st.nodes) e.st.ctxWidth (max Y e.st.maxWidth) true\n              else none\n          | none => none\n      | none => none\n  | .openN pEx pH pC eigen =>\n      match fget qt pEx, fget qt pH, fget qt pC with\n      | some eEx, some eH, some eC => match eEx.formula with\n          | .exN x body =>\n              if eH.isHyp then\n                match body.substN x (.var eigen) with\n                | some inst =>\n                    let aM := mergeFA eEx.assumps (eraseFA pH eC.assumps)\n                    if (eH.formula == inst) && !(ProtocolC.VerifiedReplay.Formula.exN x body).hasFreeN eigen &&\n                       !eC.formula.hasFreeN eigen && freshFAN eigen aM then\n                      mk eC.formula aM false eC.fl (1 + eEx.st.nodes + eC.st.nodes) (eEx.st.ctxWidth + eC.st.ctxWidth) (max eigen (max eEx.fl (max eEx.st.maxWidth eC.st.maxWidth))) true\n                    else none\n                | none => none\n              else none\n          | _ => none\n      | _, _, _ => none\n  | .openS pEx pH pC eigen =>\n      match fget qt pEx, fget qt pH, fget qt pC with\n      | some eEx, some eH, some eC => match eEx.formula with\n          | .exS X body =>\n              if eH.isHyp then\n                match body.substS X eigen with\n                | some inst =>\n                    let aM := mergeFA eEx.assumps (eraseFA pH eC.assumps)\n                    if (eH.formula == inst) && !(ProtocolC.VerifiedReplay.Formula.exS X body).hasFreeS eigen &&\n                       !eC.formula.hasFreeS eigen && freshFAS eigen aM then\n                      mk eC.formula aM false eC.fl (1 + eEx.st.nodes + eC.st.nodes) (eEx.st.ctxWidth + eC.st.ctxWidth) (max eigen (max eEx.fl (max eEx.st.maxWidth eC.st.maxWidth))) true\n                    else none\n                | none => none\n              else none\n          | _ => none\n      | _, _, _ => none\n  | _ => none\n\ntheorem fusedStep_sound\n    {qt : QTree FEntry}\n    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}\n    {stats : ProtocolC.VerifiedReplay.PTree LineStats}\n    (hR : QRel qt store stats) {idx : Nat} {allNS : Bool}\n    {s : ProtocolC.VerifiedReplay.DedStep} {e : FEntry}\n    (h : fusedStep qt idx allNS s = some e) :\n    stepArithInd s = true ∧\n    ProtocolC.VerifiedReplay.checkStep store idx s = some e.toCL ∧\n    analyzeStep store stats s e.toCL allNS = e.st ∧\n    e.fl = vrAsciiLen e.formula ∧\n    FAssumpsOK e.assumps := by\n  rw [← analyzeStepRef_eq]\n  cases s with\n  | hyp f =>\n      simp only [fusedStep, Option.some.injEq] at h; subst h\n      refine ⟨rfl, rfl, ?_, rfl, ?_⟩\n      · simp [analyzeStepRef, stepExtraNS, FEntry.toCL]\n      · intro a ha; simp only [List.mem_singleton] at ha; subst ha\n        intro hc x; exact isNumClosedForm_hasFreeN_false hc rfl\n  | reflex t =>\n      simp only [fusedStep, Option.some.injEq] at h; subst h\n      exact ⟨rfl, rfl, by simp [analyzeStepRef, stepExtraNS, FEntry.toCL, vrAsciiLen], by simp [vrAsciiLen], fun _ h => by cases h⟩\n  | addzero | addsucc | mulzero | mulsucc | succinj | succnonzero =>\n      simp only [fusedStep, Option.some.injEq] at h; subst h\n      exact ⟨rfl, rfl, by simp [analyzeStepRef, stepExtraNS, FEntry.toCL], rfl, fun _ h => by cases h⟩\n  | em f =>\n      simp only [fusedStep, Option.some.injEq] at h; subst h\n      refine ⟨rfl, rfl, ?_, by simp [vrAsciiLen]; omega, fun _ h => by cases h⟩\n      have hlen : 2 + vrAsciiLen f + vrAsciiLen f = vrAsciiLen (.or f (.not f)) := by simp [vrAsciiLen]; omega\n      simp [analyzeStepRef, stepExtraNS, FEntry.toCL, hlen]\n  | specN p t =>\n      simp only [fusedStep] at h\n      cases hg : fget qt p with\n      | none => rw [hg] at h; cases h\n      | some e0 =>\n          rw [hg] at h; dsimp only at h\n          have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg\n          cases hf : e0.formula with\n          | allN x body =>\n              rw [hf] at h; dsimp only at h\n              rw [formSubstNLen_eq] at h\n              cases hsub : body.substN x t with\n              | none => rw [hsub] at h; cases h\n              | some f' =>\n                  rw [hsub] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h\n                  refine ⟨rfl, ?_, ?_, rfl, hok⟩\n                  · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf, hsub]\n                  · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hfl]\n          | _ => rw [hf] at h; cases h\n  | specS p Y =>\n      simp only [fusedStep] at h\n      cases hg : fget qt p with\n      | none => rw [hg] at h; cases h\n      | some e0 =>\n          rw [hg] at h; dsimp only at h\n          have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg\n          cases hf : e0.formula with\n          | allS X body =>\n              rw [hf] at h; dsimp only at h\n              cases hsub : body.substS X Y with\n              | none => rw [hsub] at h; cases h\n              | some f' =>\n                  rw [hsub] at h; simp only [Option.some.injEq] at h; subst h\n                  refine ⟨rfl, ?_, ?_, rfl, hok⟩\n                  · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf, hsub]\n                  · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hfl]\n          | _ => rw [hf] at h; cases h\n  | genN p x =>\n      simp only [fusedStep] at h\n      cases hg : fget qt p with\n      | none => rw [hg] at h; cases h\n      | some e0 =>\n          rw [hg] at h; dsimp only at h\n          have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg\n          split at h\n          · rename_i hfr\n            simp only [Option.some.injEq] at h; subst h\n            rw [freshFAN_eq x hok] at hfr\n            refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hfl], hok⟩\n            · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hfr]\n            · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen, hfl]\n          · cases h\n  | genS p X =>\n      simp only [fusedStep] at h\n      cases hg : fget qt p with\n      | none => rw [hg] at h; cases h\n      | some e0 =>\n          rw [hg] at h; dsimp only at h\n          have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg\n          split at h\n          · rename_i hfr\n            simp only [Option.some.injEq] at h; subst h\n            rw [freshFAS_eq X e0.assumps] at hfr\n            refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hfl], hok⟩\n            · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hfr]\n            · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen, hfl]\n          · cases h\n  | intro pH pB =>\n      simp only [fusedStep] at h\n      cases hgH : fget qt pH <;> rw [hgH] at h; · cases h\n      cases hgB : fget qt pB <;> rw [hgB] at h; · cases h\n      rename_i eH eB; dsimp only at h\n      have ⟨hsH, _, hflH, _⟩ := hR pH eH hgH\n      have ⟨hsB, hstB, hflB, hokB⟩ := hR pB eB hgB\n      split at h\n      · rename_i hh\n        simp only [Option.some.injEq] at h; subst h\n        refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hflH, hflB], eraseFA_ok pH hokB⟩\n        · simp [ProtocolC.VerifiedReplay.checkStep, hsH, hsB, FEntry.toCL, hh, eraseFA_map]\n        · simp [analyzeStepRef, getStatsFast, stepExtraNS, hstB, FEntry.toCL, vrAsciiLen, hflH, hflB]\n      · cases h\n  | both pA pB =>\n      simp only [fusedStep] at h\n      cases hgA : fget qt pA <;> rw [hgA] at h; · cases h\n      cases hgB : fget qt pB <;> rw [hgB] at h; · cases h\n      rename_i eA eB; simp only [Option.some.injEq] at h; subst h\n      have ⟨hsA, hstA, hflA, hokA⟩ := hR pA eA hgA\n      have ⟨hsB, hstB, hflB, hokB⟩ := hR pB eB hgB\n      refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hflA, hflB], mergeFA_ok hokA hokB⟩\n      · simp [ProtocolC.VerifiedReplay.checkStep, hsA, hsB, FEntry.toCL, mergeFA_map]\n      · simp [analyzeStepRef, getStatsFast, stepExtraNS, hstA, hstB, FEntry.toCL, vrAsciiLen, hflA, hflB]\n  | left p =>\n      simp only [fusedStep] at h\n      cases hg : fget qt p <;> rw [hg] at h; · cases h\n      rename_i e0; dsimp only at h\n      have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg\n      cases hf : e0.formula with\n      | and a b =>\n          rw [hf] at h; simp only [Option.some.injEq] at h; subst h\n          refine ⟨rfl, ?_, ?_, rfl, hok⟩\n          · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf]\n          · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hfl]\n      | _ => rw [hf] at h; cases h\n  | right p =>\n      simp only [fusedStep] at h\n      cases hg : fget qt p <;> rw [hg] at h; · cases h\n      rename_i e0; dsimp only at h\n      have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg\n      cases hf : e0.formula with\n      | and a b =>\n          rw [hf] at h; simp only [Option.some.injEq] at h; subst h\n          refine ⟨rfl, ?_, ?_, rfl, hok⟩\n          · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf]\n          · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hfl]\n      | _ => rw [hf] at h; cases h\n  | apply pI pP =>\n      simp only [fusedStep] at h\n      cases hgI : fget qt pI <;> rw [hgI] at h; · cases h\n      cases hgP : fget qt pP <;> rw [hgP] at h; · cases h\n      rename_i eI eP; dsimp only at h\n      have ⟨hsI, hstI, hflI, hokI⟩ := hR pI eI hgI\n      have ⟨hsP, hstP, hflP, hokP⟩ := hR pP eP hgP\n      cases hf : eI.formula with\n      | imp ant cons =>\n          rw [hf] at h; dsimp only at h\n          split at h\n          · rename_i heq\n            have hAnt : ant = eP.formula := beq_iff_eq.mp heq\n            simp only [Option.some.injEq] at h; subst h\n            have hflC : eI.fl - eP.fl - 1 = vrAsciiLen cons := by\n              rw [hflI, hflP, hf, ← hAnt]; simp [vrAsciiLen]; omega\n            refine ⟨rfl, ?_, ?_, hflC, mergeFA_ok hokI hokP⟩\n            · simp [ProtocolC.VerifiedReplay.checkStep, hsI, hsP, FEntry.toCL, hf, heq, mergeFA_map]\n            · rw [hflC]; simp [analyzeStepRef, getStatsFast, stepExtraNS, hsI, hstI, hstP, FEntry.toCL, hflI]\n          · cases h\n      | _ => rw [hf] at h; cases h\n  | orleft p other =>\n      simp only [fusedStep] at h\n      cases hg : fget qt p <;> rw [hg] at h; · cases h\n      rename_i e0; simp only [Option.some.injEq] at h; subst h\n      have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg\n      refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hfl], hok⟩\n      · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL]\n      · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen, hfl]\n  | orright p other =>\n      simp only [fusedStep] at h\n      cases hg : fget qt p <;> rw [hg] at h; · cases h\n      rename_i e0; simp only [Option.some.injEq] at h; subst h\n      have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg\n      refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hfl], hok⟩\n      · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL]\n      · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen, hfl]\n  | cases pOr pHL pRL pHR pRR =>\n      simp only [fusedStep] at h\n      cases hg0 : fget qt pOr <;> rw [hg0] at h; · cases h\n      cases hgHL : fget qt pHL <;> rw [hgHL] at h; · cases h\n      cases hgRL : fget qt pRL <;> rw [hgRL] at h; · cases h\n      cases hgHR : fget qt pHR <;> rw [hgHR] at h; · cases h\n      cases hgRR : fget qt pRR <;> rw [hgRR] at h; · cases h\n      rename_i e0 eHL eRL eHR eRR; dsimp only at h\n      have ⟨hs0, hst0, hfl0, hok0⟩ := hR pOr e0 hg0\n      have ⟨hsHL, _, _, _⟩ := hR pHL eHL hgHL\n      have ⟨hsRL, hstRL, hflRL, hokRL⟩ := hR pRL eRL hgRL\n      have ⟨hsHR, _, _, _⟩ := hR pHR eHR hgHR\n      have ⟨hsRR, hstRR, _, hokRR⟩ := hR pRR eRR hgRR\n      split at h\n      · rename_i hc\n        simp only [Option.some.injEq] at h; subst h\n        refine ⟨rfl, ?_, ?_, hflRL, mergeFA_ok hok0 (mergeFA_ok (eraseFA_ok pHL hokRL) (eraseFA_ok pHR hokRR))⟩\n        · simp [ProtocolC.VerifiedReplay.checkStep, hs0, hsHL, hsRL, hsHR, hsRR, FEntry.toCL, hc, mergeFA_map, eraseFA_map]\n        · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs0, hst0, hstRL, hstRR, FEntry.toCL, hfl0, hflRL]\n      · cases h\n  | notintro pH pP pN =>\n      simp only [fusedStep] at h\n      cases hgH : fget qt pH <;> rw [hgH] at h; · cases h\n      cases hgP : fget qt pP <;> rw [hgP] at h; · cases h\n      cases hgN : fget qt pN <;> rw [hgN] at h; · cases h\n      rename_i eH eP eN; dsimp only at h\n      have ⟨hsH, _, hflH, _⟩ := hR pH eH hgH\n      have ⟨hsP, hstP, hflP, hokP⟩ := hR pP eP hgP\n      have ⟨hsN, hstN, _, hokN⟩ := hR pN eN hgN\n      split at h\n      · rename_i hc\n        simp only [Option.some.injEq] at h; subst h\n        refine ⟨rfl, ?_, ?_, by simp [vrAsciiLen, hflH], eraseFA_ok pH (mergeFA_ok hokP hokN)⟩\n        · simp [ProtocolC.VerifiedReplay.checkStep, hsH, hsP, hsN, FEntry.toCL, hc, mergeFA_map, eraseFA_map]\n        · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsP, hstP, hstN, FEntry.toCL, vrAsciiLen, hflH, hflP]\n      · cases h\n  | explode pP pN f =>\n      simp only [fusedStep] at h\n      cases hgP : fget qt pP <;> rw [hgP] at h; · cases h\n      cases hgN : fget qt pN <;> rw [hgN] at h; · cases h\n      rename_i eP eN; dsimp only at h\n      have ⟨hsP, hstP, hflP, hokP⟩ := hR pP eP hgP\n      have ⟨hsN, hstN, _, hokN⟩ := hR pN eN hgN\n      split at h\n      · rename_i hc\n        simp only [Option.some.injEq] at h; subst h\n        refine ⟨rfl, ?_, ?_, rfl, mergeFA_ok hokP hokN⟩\n        · simp [ProtocolC.VerifiedReplay.checkStep, hsP, hsN, FEntry.toCL, hc, mergeFA_map]\n        · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsP, hstP, hstN, FEntry.toCL, hflP]\n      · cases h\n  | sym p =>\n      simp only [fusedStep] at h\n      cases hg : fget qt p <;> rw [hg] at h; · cases h\n      rename_i e0; dsimp only at h\n      have ⟨hs, hst, hfl, hok⟩ := hR p e0 hg\n      cases hf : e0.formula with\n      | eq a b =>\n          rw [hf] at h; simp only [Option.some.injEq] at h; subst h\n          have hfl' : e0.fl = vrAsciiLen (.eq b a) := by rw [hfl, hf]; simp [vrAsciiLen]; omega\n          refine ⟨rfl, ?_, ?_, hfl', hok⟩\n          · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf]\n          · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hf, hfl',\n                  vrFormNoShadow_eq_noShadowingNNF (.eq b a) .pos]\n      | _ => rw [hf] at h; cases h\n  | trans pA pB =>\n      simp only [fusedStep] at h\n      cases hgA : fget qt pA <;> rw [hgA] at h; · cases h\n      cases hgB : fget qt pB <;> rw [hgB] at h; · cases h\n      rename_i eA eB; dsimp only at h\n      have ⟨hsA, hstA, _, hokA⟩ := hR pA eA hgA\n      have ⟨hsB, hstB, _, hokB⟩ := hR pB eB hgB\n      cases hfA : eA.formula with\n      | eq r s =>\n          cases hfB : eB.formula with\n          | eq s' t =>\n              rw [hfA, hfB] at h; dsimp only at h\n              split at h\n              · rename_i heq\n                simp only [Option.some.injEq] at h; subst h\n                refine ⟨rfl, ?_, ?_, rfl, mergeFA_ok hokA hokB⟩\n                · simp [ProtocolC.VerifiedReplay.checkStep, hsA, hsB, FEntry.toCL, hfA, hfB, heq, mergeFA_map]\n                · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsA, hsB, hstA, hstB, FEntry.toCL, hfA, hfB,\n                        vrAsciiLen, vrFormNoShadow_eq_noShadowingNNF (.eq r t) .pos]\n              · cases h\n          | _ => rw [hfA, hfB] at h; cases h\n      | _ => rw [hfA] at h; cases h\n  | cong pEq x tmpl =>\n      simp only [fusedStep] at h\n      cases hg : fget qt pEq <;> rw [hg] at h; · cases h\n      rename_i e0; dsimp only at h\n      have ⟨hs, hst, _, hok⟩ := hR pEq e0 hg\n      cases hf : e0.formula with\n      | eq s t =>\n          rw [hf] at h; dsimp only at h\n          rw [termSubstNLen_eq, termSubstNLen_eq] at h\n          simp only [Option.some.injEq] at h; subst h\n          refine ⟨rfl, ?_, ?_, rfl, hok⟩\n          · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hf]\n          · simp [analyzeStepRef, getStatsFast, stepExtraNS, hs, hst, FEntry.toCL, hf, vrAsciiLen]\n      | _ => rw [hf] at h; cases h\n  | subst pEq pP x tmpl =>\n      simp only [fusedStep] at h\n      cases hgE : fget qt pEq <;> rw [hgE] at h; · cases h\n      cases hgP : fget qt pP <;> rw [hgP] at h; · cases h\n      rename_i eE eP; dsimp only at h\n      have ⟨hsE, hstE, _, hokE⟩ := hR pEq eE hgE\n      have ⟨hsP, hstP, hflP, hokP⟩ := hR pP eP hgP\n      cases hf : eE.formula with\n      | eq s t =>\n          rw [hf] at h; dsimp only at h\n          rw [formSubstNLen_eq] at h\n          cases hs1 : tmpl.substN x s with\n          | none => rw [hs1] at h; cases h\n          | some fs =>\n              cases hs2 : tmpl.substN x t with\n              | none => rw [hs1, hs2] at h; cases h\n              | some ft =>\n                  rw [hs1, hs2] at h; simp only [Option.map_some] at h\n                  split at h\n                  · rename_i heq\n                    have hEq : fs = eP.formula := beq_iff_eq.mp heq\n                    simp only [Option.some.injEq] at h; subst h\n                    refine ⟨rfl, ?_, ?_, rfl, mergeFA_ok hokE hokP⟩\n                    · simp [ProtocolC.VerifiedReplay.checkStep, hsE, hsP, FEntry.toCL, hf, hs1, hs2, hEq, mergeFA_map]\n                    · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsE, hsP, hstE, hstP, FEntry.toCL, hf, hflP]\n                  · cases h\n      | _ => rw [hf] at h; cases h\n  | ind pB pS x matrix =>\n      simp only [fusedStep] at h\n      split at h; · cases h\n      rename_i har\n      have har' : matrix.isArith = true := by cases hma : matrix.isArith <;> simp [hma] at har ⊢\n      cases hgB : fget qt pB <;> rw [hgB] at h; · cases h\n      cases hgS : fget qt pS <;> rw [hgS] at h; · cases h\n      rename_i eB eS; dsimp only at h\n      have ⟨hsB, hstB, _, hokB⟩ := hR pB eB hgB\n      have ⟨hsS, hstS, _, hokS⟩ := hR pS eS hgS\n      split at h; rotate_left; · cases h\n      rename_i hfr\n      rw [freshFAN_eq x (mergeFA_ok hokB hokS), mergeFA_map] at hfr\n      cases hm0 : matrix.substN x .zero with\n      | none => rw [hm0] at h; cases h\n      | some m0 =>\n          cases hms : matrix.substN x (.succ (.var x)) with\n          | none => rw [hm0, hms] at h; cases h\n          | some ms =>\n              rw [hm0, hms] at h; dsimp only at h\n              split at h\n              · rename_i hc\n                simp only [Option.some.injEq] at h; subst h\n                refine ⟨by simp [stepArithInd, har'], ?_, ?_, rfl, mergeFA_ok hokB hokS⟩\n                · simp [ProtocolC.VerifiedReplay.checkStep, hsB, hsS, FEntry.toCL, hfr, hm0, hms, hc, mergeFA_map]\n                · simp [analyzeStepRef, getStatsFast, stepExtraNS, hstB, hstS, FEntry.toCL, vrAsciiLen]\n              · cases h\n  | witnessN p x mat t =>\n      simp only [fusedStep] at h\n      cases hg : fget qt p <;> rw [hg] at h; · cases h\n      rename_i e0; dsimp only at h\n      have ⟨hs, hst, _, hok⟩ := hR p e0 hg\n      cases hsub : mat.substN x t with\n      | none => rw [hsub] at h; cases h\n      | some inst =>\n          rw [hsub] at h; dsimp only at h\n          split at h\n          · rename_i heq\n            simp only [Option.some.injEq] at h; subst h\n            refine ⟨rfl, ?_, ?_, rfl, hok⟩\n            · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hsub, heq]\n            · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen]\n          · cases h\n  | witnessS p X mat Y =>\n      simp only [fusedStep] at h\n      cases hg : fget qt p <;> rw [hg] at h; · cases h\n      rename_i e0; dsimp only at h\n      have ⟨hs, hst, _, hok⟩ := hR p e0 hg\n      cases hsub : mat.substS X Y with\n      | none => rw [hsub] at h; cases h\n      | some inst =>\n          rw [hsub] at h; dsimp only at h\n          split at h\n          · rename_i heq\n            simp only [Option.some.injEq] at h; subst h\n            refine ⟨rfl, ?_, ?_, rfl, hok⟩\n            · simp [ProtocolC.VerifiedReplay.checkStep, hs, FEntry.toCL, hsub, heq]\n            · simp [analyzeStepRef, getStatsFast, stepExtraNS, hst, FEntry.toCL, vrAsciiLen]\n          · cases h\n  | openN pEx pH pC eigen =>\n      simp only [fusedStep] at h\n      cases hgEx : fget qt pEx <;> rw [hgEx] at h; · cases h\n      cases hgH : fget qt pH <;> rw [hgH] at h; · cases h\n      cases hgC : fget qt pC <;> rw [hgC] at h; · cases h\n      rename_i eEx eH eC; dsimp only at h\n      have ⟨hsEx, hstEx, hflEx, hokEx⟩ := hR pEx eEx hgEx\n      have ⟨hsH, _, _, _⟩ := hR pH eH hgH\n      have ⟨hsC, hstC, hflC, hokC⟩ := hR pC eC hgC\n      cases hf : eEx.formula with\n      | exN x body =>\n          rw [hf] at h; dsimp only at h\n          split at h; rotate_left; · cases h\n          rename_i hh\n          cases hsub : body.substN x (.var eigen) with\n          | none => rw [hsub] at h; cases h\n          | some inst =>\n              rw [hsub] at h; dsimp only at h\n              split at h\n              · rename_i hc\n                simp only [Option.some.injEq] at h; subst h\n                have hfr := freshFAN_eq eigen (mergeFA_ok hokEx (eraseFA_ok pH hokC))\n                rw [hfr, mergeFA_map, eraseFA_map] at hc\n                refine ⟨rfl, ?_, ?_, hflC, mergeFA_ok hokEx (eraseFA_ok pH hokC)⟩\n                · simp [ProtocolC.VerifiedReplay.checkStep, hsEx, hsH, hsC, FEntry.toCL, hf, hh, hsub, hc, mergeFA_map, eraseFA_map]\n                · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsEx, hstEx, hstC, FEntry.toCL, hflEx, hflC]\n              · cases h\n      | _ => rw [hf] at h; cases h\n  | openS pEx pH pC eigen =>\n      simp only [fusedStep] at h\n      cases hgEx : fget qt pEx <;> rw [hgEx] at h; · cases h\n      cases hgH : fget qt pH <;> rw [hgH] at h; · cases h\n      cases hgC : fget qt pC <;> rw [hgC] at h; · cases h\n      rename_i eEx eH eC; dsimp only at h\n      have ⟨hsEx, hstEx, hflEx, hokEx⟩ := hR pEx eEx hgEx\n      have ⟨hsH, _, _, _⟩ := hR pH eH hgH\n      have ⟨hsC, hstC, hflC, hokC⟩ := hR pC eC hgC\n      cases hf : eEx.formula with\n      | exS X body =>\n          rw [hf] at h; dsimp only at h\n          split at h; rotate_left; · cases h\n          rename_i hh\n          cases hsub : body.substS X eigen with\n          | none => rw [hsub] at h; cases h\n          | some inst =>\n              rw [hsub] at h; dsimp only at h\n              split at h\n              · rename_i hc\n                simp only [Option.some.injEq] at h; subst h\n                rw [freshFAS_eq eigen (mergeFA eEx.assumps (eraseFA pH eC.assumps)), mergeFA_map, eraseFA_map] at hc\n                refine ⟨rfl, ?_, ?_, hflC, mergeFA_ok hokEx (eraseFA_ok pH hokC)⟩\n                · simp [ProtocolC.VerifiedReplay.checkStep, hsEx, hsH, hsC, FEntry.toCL, hf, hh, hsub, hc, mergeFA_map, eraseFA_map]\n                · simp [analyzeStepRef, getStatsFast, stepExtraNS, hsEx, hstEx, hstC, FEntry.toCL, hflEx, hflC]\n              · cases h\n      | _ => rw [hf] at h; cases h\n  | barNatPi11 _ _ _ _ _ | comp _ _ _ => simp [fusedStep] at h\n\ndef analyzeFusedAux (qt : QTree FEntry) (idx : Nat) (allNS : Bool) :\n    List ProtocolC.VerifiedReplay.DedStep → Option (ProtocolC.VerifiedReplay.Formula × List FAssump × LineStats)\n  | [] => none\n  | [s] =>\n      if idx < 1365 then\n        match fusedStep qt idx allNS s with\n        | some e => some (e.formula, e.assumps, e.st)\n        | none => none\n      else none\n  | s :: rest =>\n      if idx < 1365 then\n        match fusedStep qt idx allNS s with\n        | none => none\n        | some ⟨f, as, ih, ⟨n, cw, mw, ns⟩, fl⟩ =>\n            forceNatK fl (fun fl' =>\n              forceNatK n (fun n' =>\n                forceNatK cw (fun cw' =>\n                  forceNatK mw (fun mw' =>\n                    forceNatK (idx + 1) (fun idx' =>\n                      forceQK (fset qt idx ⟨f, as, ih, ⟨n', cw', mw', ns⟩, fl'⟩) (fun qt' =>\n                        analyzeFusedAux qt' idx' ns rest))))))\n      else none\n\ntheorem analyzeFusedAux_sound\n    (dag : List ProtocolC.VerifiedReplay.DedStep)\n    (qt : QTree FEntry)\n    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)\n    (stats : ProtocolC.VerifiedReplay.PTree LineStats)\n    (hR : QRel qt store stats) (idx : Nat) (allNS : Bool)\n    {f : ProtocolC.VerifiedReplay.Formula} {as : List FAssump} {st : LineStats}\n    (h : analyzeFusedAux qt idx allNS dag = some (f, as, st)) :\n    ∃ cl, cl.formula = f ∧ cl.assumps = as.map FAssump.toPair ∧\n      analyzeDedAux store stats idx allNS dag = some (cl, st) := by\n  induction dag generalizing qt store stats idx allNS with\n  | nil => simp [analyzeFusedAux] at h\n  | cons s rest ih =>\n      cases rest with\n      | nil =>\n          simp only [analyzeFusedAux] at h\n          split at h\n          · rename_i hlt\n            cases hf : fusedStep qt idx allNS s with\n            | none => rw [hf] at h; cases h\n            | some e =>\n                rw [hf] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h\n                rcases h with ⟨rfl, rfl, rfl⟩\n                have ⟨har, hcs, has, _, _⟩ := fusedStep_sound hR hf\n                have hCapP : idx < ProtocolC.VerifiedReplay.PTree.maxCap := by\n                  have : (1365 : Nat) ≤ ProtocolC.VerifiedReplay.PTree.maxCap := by decide\n                  omega\n                refine ⟨e.toCL, rfl, rfl, ?_⟩\n                simp [analyzeDedAux, hCapP, har, hcs, has]\n          · cases h\n      | cons s2 rest' =>\n          simp only [analyzeFusedAux] at h\n          split at h\n          · rename_i hlt\n            cases hf : fusedStep qt idx allNS s with\n            | none => rw [hf] at h; cases h\n            | some e =>\n                rcases e with ⟨ef, eas, eih, ⟨en, ecw, emw, ens⟩, efl⟩\n                rw [hf] at h\n                simp only [forceNatK_eq, forceQK_eq] at h\n                have ⟨har, hcs, has, hfl, hok⟩ := fusedStep_sound hR hf\n                have hCapP : idx < ProtocolC.VerifiedReplay.PTree.maxCap := by\n                  have : (1365 : Nat) ≤ ProtocolC.VerifiedReplay.PTree.maxCap := by decide\n                  omega\n                have hR' := QRel_set hR hlt hfl hok\n                have ⟨cl, hclF, hclA, hdag⟩ := ih _ _ _ hR' (idx + 1) ens h\n                refine ⟨cl, hclF, hclA, ?_⟩\n                simp only [analyzeDedAux, hCapP, har, hcs, has]\n                exact hdag\n          · cases h\n\ndef analyzeFused (dag : ProtocolC.VerifiedReplay.DedDAG) :\n    Option (ProtocolC.VerifiedReplay.Formula × LineStats) :=\n  match analyzeFusedAux .empty 0 true dag with\n  | some (f, as, st) => if as.isEmpty then some (f, st) else none\n  | none => none\n\ntheorem analyzeFused_sound\n    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}\n    (h : analyzeFused dag = some (f, st)) :\n    analyzeDed dag = some (f, st) := by\n  unfold analyzeFused at h\n  cases haux : analyzeFusedAux .empty 0 true dag with\n  | none => rw [haux] at h; cases h\n  | some r =>\n      rcases r with ⟨f0, as0, st0⟩\n      rw [haux] at h; dsimp only at h\n      split at h\n      · rename_i hemp\n        simp only [Option.some.injEq, Prod.mk.injEq] at h\n        rcases h with ⟨rfl, rfl⟩\n        have ⟨cl, hclF, hclA, hdag⟩ := analyzeFusedAux_sound dag .empty .empty .empty QRel_empty 0 true haux\n        have hclEmp : cl.assumps.isEmpty = true := by\n          rw [hclA]; cases as0 with | nil => rfl | cons _ _ => simp at hemp\n        simp [analyzeDed, hdag, hclEmp, hclF]\n      · cases h\n\n/-! ### 5. Single-Pass `analyzeDed` → `checkDed`, `dagArithInd`, AND `checkLinesNoShadow` Bridges -/\n\ntheorem BTree.noShadow_imp_base {ns ss : List Nat} {b : BTree}\n    (h : b.noShadow ns ss = true) : b.noShadow [] [] = true := by\n  induction b generalizing ns ss with\n  | atom => rfl\n  | bin a b iha ihb =>\n      simp only [BTree.noShadow, Bool.and_eq_true] at h ⊢\n      exact ⟨iha h.1, ihb h.2⟩\n  | bindN x p ih =>\n      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢\n      refine ⟨rfl, ?_⟩\n      -- p.noShadow (x :: ns) ss = true → p.noShadow [x] [] = true\n      have mono : ∀ (ns1 ns2 ss1 ss2 : List Nat) (t : BTree),\n          (∀ z, listMemNat z ns2 = true → listMemNat z ns1 = true) →\n          (∀ Z, listMemNat Z ss2 = true → listMemNat Z ss1 = true) →\n          t.noShadow ns1 ss1 = true → t.noShadow ns2 ss2 = true := by\n        intro ns1 ns2 ss1 ss2 t\n        induction t generalizing ns1 ns2 ss1 ss2 with\n        | atom => intros; rfl\n        | bin a b iha ihb =>\n            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true] at hm ⊢\n            exact ⟨iha _ _ _ _ h1 h2 hm.1, ihb _ _ _ _ h1 h2 hm.2⟩\n        | bindN y q ihq =>\n            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢\n            refine ⟨?_, ihq _ _ _ _ (fun z hz => by\n              simp only [listMemNat, Bool.or_eq_true] at hz ⊢\n              rcases hz with hzy | htl\n              · exact Or.inl hzy\n              · exact Or.inr (h1 z htl)) h2 hm.2⟩\n            cases hy : listMemNat y ns2\n            · rfl\n            · have := h1 y hy; rw [hm.1] at this; cases this\n        | bindS Y q ihq =>\n            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢\n            refine ⟨?_, ihq _ _ _ _ h1 (fun Z hZ => by\n              simp only [listMemNat, Bool.or_eq_true] at hZ ⊢\n              rcases hZ with hZY | htl\n              · exact Or.inl hZY\n              · exact Or.inr (h2 Z htl)) hm.2⟩\n            cases hY : listMemNat Y ss2\n            · rfl\n            · have := h2 Y hY; rw [hm.1] at this; cases this\n      exact mono (x :: ns) [x] ss [] p\n        (fun z hz => by simp only [listMemNat, Bool.or_eq_true, Bool.or_false] at hz ⊢; exact Or.inl hz)\n        (fun _ hZ => by simp [listMemNat] at hZ) h.2\n  | bindS X p ih =>\n      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢\n      refine ⟨rfl, ?_⟩\n      have mono : ∀ (ns1 ns2 ss1 ss2 : List Nat) (t : BTree),\n          (∀ z, listMemNat z ns2 = true → listMemNat z ns1 = true) →\n          (∀ Z, listMemNat Z ss2 = true → listMemNat Z ss1 = true) →\n          t.noShadow ns1 ss1 = true → t.noShadow ns2 ss2 = true := by\n        intro ns1 ns2 ss1 ss2 t\n        induction t generalizing ns1 ns2 ss1 ss2 with\n        | atom => intros; rfl\n        | bin a b iha ihb =>\n            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true] at hm ⊢\n            exact ⟨iha _ _ _ _ h1 h2 hm.1, ihb _ _ _ _ h1 h2 hm.2⟩\n        | bindN y q ihq =>\n            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢\n            refine ⟨?_, ihq _ _ _ _ (fun z hz => by\n              simp only [listMemNat, Bool.or_eq_true] at hz ⊢\n              rcases hz with hzy | htl\n              · exact Or.inl hzy\n              · exact Or.inr (h1 z htl)) h2 hm.2⟩\n            cases hy : listMemNat y ns2\n            · rfl\n            · have := h1 y hy; rw [hm.1] at this; cases this\n        | bindS Y q ihq =>\n            intro h1 h2 hm; simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at hm ⊢\n            refine ⟨?_, ihq _ _ _ _ h1 (fun Z hZ => by\n              simp only [listMemNat, Bool.or_eq_true] at hZ ⊢\n              rcases hZ with hZY | htl\n              · exact Or.inl hZY\n              · exact Or.inr (h2 Z htl)) hm.2⟩\n            cases hY : listMemNat Y ss2\n            · rfl\n            · have := h2 Y hY; rw [hm.1] at this; cases this\n      exact mono ns [] (X :: ss) [X] p\n        (fun _ hz => by simp [listMemNat] at hz)\n        (fun Z hZ => by simp only [listMemNat, Bool.or_eq_true, Bool.or_false] at hZ ⊢; exact Or.inl hZ) h.2\n\ntheorem BTree.noShadow_imp_hasBindN_false {x : Nat} {ns ss : List Nat} {b : BTree}\n    (hx : listMemNat x ns = true) (h : b.noShadow ns ss = true) : b.hasBindN x = false := by\n  induction b generalizing ns ss with\n  | atom => rfl\n  | bin a b iha ihb =>\n      simp only [BTree.noShadow, Bool.and_eq_true] at h\n      simp [BTree.hasBindN, iha hx h.1, ihb hx h.2]\n  | bindN y p ih =>\n      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h\n      have hne : (y == x) = false := by\n        cases hc : (y == x)\n        · rfl\n        · have heq : y = x := beq_iff_eq.mp hc\n          subst heq; rw [hx] at h; cases h.1\n      simp only [BTree.hasBindN, hne, Bool.false_or]\n      exact ih (by simp [listMemNat, hx]) h.2\n  | bindS X p ih =>\n      simp only [BTree.noShadow, Bool.and_eq_true] at h\n      exact ih hx h.2\n\ntheorem BTree.noShadow_imp_hasBindS_false {X : Nat} {ns ss : List Nat} {b : BTree}\n    (hX : listMemNat X ss = true) (h : b.noShadow ns ss = true) : b.hasBindS X = false := by\n  induction b generalizing ns ss with\n  | atom => rfl\n  | bin a b iha ihb =>\n      simp only [BTree.noShadow, Bool.and_eq_true] at h\n      simp [BTree.hasBindS, iha hX h.1, ihb hX h.2]\n  | bindN y p ih =>\n      simp only [BTree.noShadow, Bool.and_eq_true] at h\n      exact ih hX h.2\n  | bindS Y p ih =>\n      simp only [BTree.noShadow, Bool.and_eq_true, Bool.not_eq_true'] at h\n      have hne : (Y == X) = false := by\n        cases hc : (Y == X)\n        · rfl\n        · have heq : Y = X := beq_iff_eq.mp hc\n          subst heq; rw [hX] at h; cases h.1\n      simp only [BTree.hasBindS, hne, Bool.false_or]\n      exact ih (by simp [listMemNat, hX]) h.2\n\ntheorem btreeStep_of_analyzeStep\n    {store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}\n    {bstore : ProtocolC.VerifiedReplay.PTree BTree}\n    (hB : ∀ i l, store.get i = some l → bstore.get i = some (BTree.ofFormula l.formula))\n    {idx : Nat} {s : ProtocolC.VerifiedReplay.DedStep} {cl : ProtocolC.VerifiedReplay.CheckedLine}\n    (har : stepArithInd s = true)\n    (hStep : ProtocolC.VerifiedReplay.checkStep store idx s = some cl)\n    (hNS : vrFormNoShadow cl.formula = true)\n    (hEx : stepExtraNS s = true) :\n    btreeStep bstore s = some (BTree.ofFormula cl.formula) := by\n  have hBNS : (BTree.ofFormula cl.formula).noShadow [] [] = true := by\n    rw [BTree.noShadow_ofFormula]; exact hNS\n  cases s with\n  | hyp f =>\n      simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep\n      simp [btreeStep, hBNS]\n  | reflex _ =>\n      simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep; rfl\n  | addzero | addsucc | mulzero | mulsucc | succinj | succnonzero =>\n      simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep; rfl\n  | barNatPi11 x mat y slack U =>\n      simp only [ProtocolC.VerifiedReplay.checkStep, Option.map_eq_some_iff] at hStep\n      rcases hStep with ⟨f, hbar, rfl⟩\n      unfold naturalBarFormula at hbar\n      split at hbar; · cases hbar\n      cases hmat : mat with\n      | allS Y body =>\n          rw [hmat] at hbar; dsimp only at hbar\n          split at hbar; · cases hbar\n          cases hsub : (ProtocolC.VerifiedReplay.Formula.allS Y body).substN x (.var y) with\n          | none => rw [hsub] at hbar; cases hbar\n          | some matY =>\n              rw [hsub] at hbar; simp only [Option.some.injEq] at hbar; subst hbar\n              have hMy := BTree.ofFormula_substN hsub\n              rw [← hmat] at hMy hBNS\n              have hBNS' : (BTree.bin (BTree.bindS U (BTree.bin (BTree.bindN x (BTree.bin (BTree.bindN y (BTree.bin (BTree.bindN slack BTree.atom) BTree.atom)) BTree.atom)) (BTree.bindN x BTree.atom)))\n                (BTree.bin (BTree.bindN x (BTree.bin (BTree.bindN y (BTree.bin (BTree.bindN slack BTree.atom) (BTree.ofFormula mat))) (BTree.ofFormula mat))) (BTree.bindN x (BTree.ofFormula mat)))).noShadow [] [] = true := by\n                simpa [BTree.ofFormula, hMy] using hBNS\n              have hm : (BTree.ofFormula mat).noShadow [] [] = true := by\n                simp only [BTree.noShadow, Bool.and_eq_true] at hBNS'\n                exact BTree.noShadow_imp_base hBNS'.2.2.2\n              rw [← hmat]; simp [btreeStep, hm, hBNS', BTree.ofFormula, hMy]\n      | _ => rw [hmat] at hbar; cases hbar\n  | comp x mat U =>\n      simp only [ProtocolC.VerifiedReplay.checkStep, Option.map_eq_some_iff] at hStep\n      rcases hStep with ⟨f, hcf, rfl⟩\n      unfold compFormula at hcf\n      split at hcf; · cases hcf\n      simp only [Option.some.injEq] at hcf; subst hcf\n      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS\n      have hm : (BTree.ofFormula mat).noShadow [] [] = true := BTree.noShadow_imp_base hBNS.2.2.1.1\n      simp only [btreeStep, hm, Bool.true_and]\n      have hres : (BTree.bindS U (BTree.bindN x (BTree.bin (BTree.bin (BTree.ofFormula mat) BTree.atom)\n          (BTree.bin BTree.atom (BTree.ofFormula mat))))).noShadow [] [] = true := by\n        simpa [BTree.noShadow] using hBNS\n      simp [hres, BTree.ofFormula]\n  | specN p t =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep\n      rename_i lp; dsimp only at hStep\n      cases hf : lp.formula with\n      | allN x body =>\n          rw [hf] at hStep; simp only [Option.map_eq_some_iff] at hStep\n          rcases hStep with ⟨f', hsub, rfl⟩\n          have hb := hB p lp hg\n          rw [hf] at hb\n          simp [btreeStep, hb, BTree.ofFormula, BTree.ofFormula_substN hsub]\n      | _ => rw [hf] at hStep; cases hStep\n  | specS p Y =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep\n      rename_i lp; dsimp only at hStep\n      cases hf : lp.formula with\n      | allS X body =>\n          rw [hf] at hStep; simp only [Option.map_eq_some_iff] at hStep\n          rcases hStep with ⟨f', hsub, rfl⟩\n          have hb := hB p lp hg\n          rw [hf] at hb\n          simp [btreeStep, hb, BTree.ofFormula, BTree.ofFormula_substS hsub]\n      | _ => rw [hf] at hStep; cases hStep\n  | genN p x =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep\n      rename_i lp; dsimp only at hStep\n      split at hStep; rotate_left; · cases hStep\n      simp only [Option.some.injEq] at hStep; subst hStep\n      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS\n      have hnb := BTree.noShadow_imp_hasBindN_false (x := x) (by simp [listMemNat]) hBNS.2\n      simp [btreeStep, hB p lp hg, hnb, BTree.ofFormula]\n  | genS p X =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep\n      rename_i lp; dsimp only at hStep\n      split at hStep; rotate_left; · cases hStep\n      simp only [Option.some.injEq] at hStep; subst hStep\n      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS\n      have hnb := BTree.noShadow_imp_hasBindS_false (X := X) (by simp [listMemNat]) hBNS.2\n      simp [btreeStep, hB p lp hg, hnb, BTree.ofFormula]\n  | intro pH pB =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases h1 : store.get pH <;> rw [h1] at hStep; · cases hStep\n      cases h2 : store.get pB <;> rw [h2] at hStep; · cases hStep\n      rename_i lH lB; dsimp only at hStep\n      split at hStep; rotate_left; · cases hStep\n      simp only [Option.some.injEq] at hStep; subst hStep\n      simp [btreeStep, hB pH lH h1, hB pB lB h2, BTree.ofFormula]\n  | both pA pB =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases h1 : store.get pA <;> rw [h1] at hStep; · cases hStep\n      cases h2 : store.get pB <;> rw [h2] at hStep; · cases hStep\n      rename_i lA lB; simp only [Option.some.injEq] at hStep; subst hStep\n      simp [btreeStep, hB pA lA h1, hB pB lB h2, BTree.ofFormula]\n  | left p =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep\n      rename_i lp; dsimp only at hStep\n      cases hf : lp.formula with\n      | and a b =>\n          rw [hf] at hStep; simp only [Option.some.injEq] at hStep; subst hStep\n          have hb := hB p lp hg; rw [hf] at hb\n          simp [btreeStep, hb, BTree.ofFormula]\n      | _ => rw [hf] at hStep; cases hStep\n  | right p =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep\n      rename_i lp; dsimp only at hStep\n      cases hf : lp.formula with\n      | and a b =>\n          rw [hf] at hStep; simp only [Option.some.injEq] at hStep; subst hStep\n          have hb := hB p lp hg; rw [hf] at hb\n          simp [btreeStep, hb, BTree.ofFormula]\n      | _ => rw [hf] at hStep; cases hStep\n  | apply pI pP =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases h1 : store.get pI <;> rw [h1] at hStep; · cases hStep\n      cases h2 : store.get pP <;> rw [h2] at hStep; · cases hStep\n      rename_i lI lP; dsimp only at hStep\n      cases hf : lI.formula with\n      | imp ant cons =>\n          rw [hf] at hStep; dsimp only at hStep\n          split at hStep; rotate_left; · cases hStep\n          simp only [Option.some.injEq] at hStep; subst hStep\n          have hb := hB pI lI h1; rw [hf] at hb\n          simp [btreeStep, hb, BTree.ofFormula]\n      | _ => rw [hf] at hStep; cases hStep\n  | em f =>\n      simp only [ProtocolC.VerifiedReplay.checkStep, Option.some.injEq] at hStep; subst hStep\n      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS\n      simp [btreeStep, hBNS.1, BTree.ofFormula]\n  | orleft p other =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep\n      rename_i lp; simp only [Option.some.injEq] at hStep; subst hStep\n      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS\n      simp [btreeStep, hB p lp hg, hBNS.2, BTree.ofFormula]\n  | orright p other =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep\n      rename_i lp; simp only [Option.some.injEq] at hStep; subst hStep\n      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS\n      simp [btreeStep, hB p lp hg, hBNS.1, BTree.ofFormula]\n  | cases pOr pHL pRL pHR pRR =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases h0 : store.get pOr <;> rw [h0] at hStep; · cases hStep\n      cases h1 : store.get pHL <;> rw [h1] at hStep; · cases hStep\n      cases h2 : store.get pRL <;> rw [h2] at hStep; · cases hStep\n      cases h3 : store.get pHR <;> rw [h3] at hStep; · cases hStep\n      cases h4 : store.get pRR <;> rw [h4] at hStep; · cases hStep\n      rename_i l0 lHL lRL lHR lRR; dsimp only at hStep\n      split at hStep; rotate_left; · cases hStep\n      simp only [Option.some.injEq] at hStep; subst hStep\n      simp [btreeStep, hB pRL lRL h2]\n  | notintro pH pP pN =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases h1 : store.get pH <;> rw [h1] at hStep; · cases hStep\n      cases h2 : store.get pP <;> rw [h2] at hStep; · cases hStep\n      cases h3 : store.get pN <;> rw [h3] at hStep; · cases hStep\n      rename_i lH lP lN; dsimp only at hStep\n      split at hStep; rotate_left; · cases hStep\n      simp only [Option.some.injEq] at hStep; subst hStep\n      simp [btreeStep, hB pH lH h1, BTree.ofFormula]\n  | explode pP pN f =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases h1 : store.get pP <;> rw [h1] at hStep; · cases hStep\n      cases h2 : store.get pN <;> rw [h2] at hStep; · cases hStep\n      rename_i lP lN; dsimp only at hStep\n      split at hStep; rotate_left; · cases hStep\n      simp only [Option.some.injEq] at hStep; subst hStep\n      simp [btreeStep, hBNS]\n  | sym p =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep\n      rename_i lp; dsimp only at hStep\n      cases hf : lp.formula with\n      | eq a b => rw [hf] at hStep; simp only [Option.some.injEq] at hStep; subst hStep; rfl\n      | _ => rw [hf] at hStep; cases hStep\n  | trans pA pB =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases h1 : store.get pA <;> rw [h1] at hStep; · cases hStep\n      cases h2 : store.get pB <;> rw [h2] at hStep; · cases hStep\n      rename_i lA lB; dsimp only at hStep\n      cases hfA : lA.formula with\n      | eq r s =>\n          cases hfB : lB.formula with\n          | eq s' t =>\n              rw [hfA, hfB] at hStep; dsimp only at hStep\n              split at hStep; rotate_left; · cases hStep\n              simp only [Option.some.injEq] at hStep; subst hStep; rfl\n          | _ => rw [hfA, hfB] at hStep; cases hStep\n      | _ => rw [hfA] at hStep; cases hStep\n  | cong pEq x tmpl =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get pEq <;> rw [hg] at hStep; · cases hStep\n      rename_i lE; dsimp only at hStep\n      cases hf : lE.formula with\n      | eq s t => rw [hf] at hStep; simp only [Option.some.injEq] at hStep; subst hStep; rfl\n      | _ => rw [hf] at hStep; cases hStep\n  | subst pEq pP x tmpl =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases h1 : store.get pEq <;> rw [h1] at hStep; · cases hStep\n      cases h2 : store.get pP <;> rw [h2] at hStep; · cases hStep\n      rename_i lE lP; dsimp only at hStep\n      cases hf : lE.formula with\n      | eq s t =>\n          rw [hf] at hStep; dsimp only at hStep\n          cases hs1 : tmpl.substN x s <;> rw [hs1] at hStep; · cases hStep\n          cases hs2 : tmpl.substN x t <;> rw [hs2] at hStep; · cases hStep\n          rename_i fs ft; dsimp only at hStep\n          split at hStep; rotate_left; · cases hStep\n          simp only [Option.some.injEq] at hStep; subst hStep\n          have hTNS : (BTree.ofFormula tmpl).noShadow [] [] = true := by\n            rw [BTree.noShadow_ofFormula]; exact hEx\n          simp [btreeStep, hTNS, BTree.ofFormula_substN hs2]\n      | _ => rw [hf] at hStep; cases hStep\n  | ind pB pS x mat =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases h1 : store.get pB <;> rw [h1] at hStep; · cases hStep\n      cases h2 : store.get pS <;> rw [h2] at hStep; · cases hStep\n      rename_i lB lS; dsimp only at hStep\n      split at hStep; rotate_left; · cases hStep\n      cases hm0 : mat.substN x .zero <;> rw [hm0] at hStep; · cases hStep\n      cases hms : mat.substN x (.succ (.var x)) <;> rw [hms] at hStep; · cases hStep\n      rename_i m0 ms; dsimp only at hStep\n      split at hStep; rotate_left; · cases hStep\n      simp only [Option.some.injEq] at hStep; subst hStep\n      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS\n      have hnb := BTree.noShadow_imp_hasBindN_false (x := x) (by simp [listMemNat]) hBNS.2\n      have hbm := BTree.noShadow_imp_base hBNS.2\n      simp [btreeStep, hnb, hbm, BTree.ofFormula]\n  | witnessN p x mat t =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep\n      rename_i lp; dsimp only at hStep\n      cases hs : mat.substN x t <;> rw [hs] at hStep; · cases hStep\n      rename_i inst; dsimp only at hStep\n      split at hStep; rotate_left; · cases hStep\n      simp only [Option.some.injEq] at hStep; subst hStep\n      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS\n      have hnb := BTree.noShadow_imp_hasBindN_false (x := x) (by simp [listMemNat]) hBNS.2\n      have hbm := BTree.noShadow_imp_base hBNS.2\n      simp [btreeStep, hnb, hbm, BTree.ofFormula]\n  | witnessS p X mat Y =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases hg : store.get p <;> rw [hg] at hStep; · cases hStep\n      rename_i lp; dsimp only at hStep\n      cases hs : mat.substS X Y <;> rw [hs] at hStep; · cases hStep\n      rename_i inst; dsimp only at hStep\n      split at hStep; rotate_left; · cases hStep\n      simp only [Option.some.injEq] at hStep; subst hStep\n      simp only [BTree.ofFormula, BTree.noShadow, Bool.and_eq_true] at hBNS\n      have hnb := BTree.noShadow_imp_hasBindS_false (X := X) (by simp [listMemNat]) hBNS.2\n      have hbm := BTree.noShadow_imp_base hBNS.2\n      simp [btreeStep, hnb, hbm, BTree.ofFormula]\n  | openN pEx pH pC eigen =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases h1 : store.get pEx <;> rw [h1] at hStep; · cases hStep\n      cases h2 : store.get pH <;> rw [h2] at hStep; · cases hStep\n      cases h3 : store.get pC <;> rw [h3] at hStep; · cases hStep\n      rename_i lEx lH lC; dsimp only at hStep\n      cases hf : lEx.formula with\n      | exN x body =>\n          rw [hf] at hStep; dsimp only at hStep\n          split at hStep; rotate_left; · cases hStep\n          cases hs : body.substN x (.var eigen) <;> rw [hs] at hStep; · cases hStep\n          rename_i inst; dsimp only at hStep\n          split at hStep; rotate_left; · cases hStep\n          simp only [Option.some.injEq] at hStep; subst hStep\n          simp [btreeStep, hB pC lC h3]\n      | _ => rw [hf] at hStep; cases hStep\n  | openS pEx pH pC eigen =>\n      simp only [ProtocolC.VerifiedReplay.checkStep] at hStep\n      cases h1 : store.get pEx <;> rw [h1] at hStep; · cases hStep\n      cases h2 : store.get pH <;> rw [h2] at hStep; · cases hStep\n      cases h3 : store.get pC <;> rw [h3] at hStep; · cases hStep\n      rename_i lEx lH lC; dsimp only at hStep\n      cases hf : lEx.formula with\n      | exS X body =>\n          rw [hf] at hStep; dsimp only at hStep\n          split at hStep; rotate_left; · cases hStep\n          cases hs : body.substS X eigen <;> rw [hs] at hStep; · cases hStep\n          rename_i inst; dsimp only at hStep\n          split at hStep; rotate_left; · cases hStep\n          simp only [Option.some.injEq] at hStep; subst hStep\n          simp [btreeStep, hB pC lC h3]\n      | _ => rw [hf] at hStep; cases hStep\n\ntheorem analyzeStep_noShadow_eq\n    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)\n    (stats : ProtocolC.VerifiedReplay.PTree LineStats)\n    (s : ProtocolC.VerifiedReplay.DedStep) (cl : ProtocolC.VerifiedReplay.CheckedLine) (allNS : Bool) :\n    (analyzeStep store stats s cl allNS).noShadow =\n      (allNS && vrFormNoShadow cl.formula && stepExtraNS s) := by\n  rw [← analyzeStepRef_eq]; cases s <;> simp [analyzeStepRef, stepExtraNS]\n\ntheorem analyzeDedAux_noShadow_false_stays\n    (dag : List ProtocolC.VerifiedReplay.DedStep)\n    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)\n    (stats : ProtocolC.VerifiedReplay.PTree LineStats) (idx : Nat)\n    {cl : ProtocolC.VerifiedReplay.CheckedLine} {st : LineStats}\n    (h : analyzeDedAux store stats idx false dag = some (cl, st)) :\n    st.noShadow = false := by\n  induction dag generalizing store stats idx with\n  | nil => simp [analyzeDedAux] at h\n  | cons s rest ih =>\n      cases rest with\n      | nil =>\n          simp only [analyzeDedAux] at h\n          split at h; rotate_left; · cases h\n          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h\n          rename_i cl0; simp only [Option.some.injEq, Prod.mk.injEq] at h\n          rcases h with ⟨rfl, rfl⟩\n          simp [analyzeStep_noShadow_eq]\n      | cons s2 rest' =>\n          simp only [analyzeDedAux] at h\n          split at h; rotate_left; · cases h\n          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h\n          rename_i cl0; dsimp only at h\n          have hns : (analyzeStep store stats s cl0 false).noShadow = false := by simp [analyzeStep_noShadow_eq]\n          rw [hns] at h\n          exact ih _ _ _ h\n\ntheorem analyzeDedAux_implies_checkLinesNoShadowAux\n    (dag : List ProtocolC.VerifiedReplay.DedStep)\n    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)\n    (stats : ProtocolC.VerifiedReplay.PTree LineStats)\n    (bstore : ProtocolC.VerifiedReplay.PTree BTree)\n    (hB : ∀ i l, store.get i = some l → bstore.get i = some (BTree.ofFormula l.formula))\n    (idx : Nat) {cl : ProtocolC.VerifiedReplay.CheckedLine} {st : LineStats}\n    (h : analyzeDedAux store stats idx true dag = some (cl, st))\n    (hns : st.noShadow = true) :\n    checkLinesNoShadowAux bstore idx dag = true := by\n  induction dag generalizing store stats bstore idx with\n  | nil => simp [analyzeDedAux] at h\n  | cons s rest ih =>\n      cases rest with\n      | nil =>\n          simp only [analyzeDedAux] at h\n          split at h; rotate_left; · cases h\n          rename_i hcond\n          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond\n          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h\n          rename_i cl0; simp only [Option.some.injEq, Prod.mk.injEq] at h\n          rcases h with ⟨rfl, rfl⟩\n          rw [analyzeStep_noShadow_eq] at hns\n          simp only [Bool.true_and, Bool.and_eq_true] at hns\n          have hbt := btreeStep_of_analyzeStep hB hcond.2 hs hns.1 hns.2\n          simp [checkLinesNoShadowAux, hcond.1, hbt]\n      | cons s2 rest' =>\n          simp only [analyzeDedAux] at h\n          split at h; rotate_left; · cases h\n          rename_i hcond\n          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond\n          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h\n          rename_i cl0; dsimp only at h\n          cases hns0 : (analyzeStep store stats s cl0 true).noShadow with\n          | false =>\n              rw [hns0] at h\n              have := analyzeDedAux_noShadow_false_stays (s2 :: rest') _ _ _ h\n              rw [hns] at this; cases this\n          | true =>\n              rw [hns0] at h\n              rw [analyzeStep_noShadow_eq] at hns0\n              simp only [Bool.true_and, Bool.and_eq_true] at hns0\n              have hbt := btreeStep_of_analyzeStep hB hcond.2 hs hns0.1 hns0.2\n              simp only [checkLinesNoShadowAux, hcond.1, ↓reduceIte, hbt]\n              apply ih (store.set idx cl0) _ (bstore.set idx (BTree.ofFormula cl0.formula)) _ (idx + 1) h\n              intro i l hi\n              by_cases heq : i = idx\n              · subst heq\n                rw [ProtocolC.VerifiedReplay.PTree.get_set_eq store hcond.1] at hi\n                injection hi with hEq; subst hEq\n                exact ProtocolC.VerifiedReplay.PTree.get_set_eq bstore hcond.1 (BTree.ofFormula cl0.formula)\n              · rw [ProtocolC.VerifiedReplay.PTree.get_set_ne store hcond.1 (Ne.symm heq)] at hi\n                rw [ProtocolC.VerifiedReplay.PTree.get_set_ne bstore hcond.1 (Ne.symm heq)]\n                exact hB i l hi\n\ntheorem analyzeDed_implies_checkLinesNoShadow\n    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}\n    (h : analyzeDed dag = some (f, st)) (hns : st.noShadow = true) :\n    checkLinesNoShadow dag = true := by\n  unfold analyzeDed at h\n  cases haux : analyzeDedAux .empty .empty 0 true dag with\n  | none => rw [haux] at h; cases h\n  | some p =>\n      rcases p with ⟨cl, st0⟩\n      rw [haux] at h; dsimp only at h\n      split at h; rotate_left; · cases h\n      simp only [Option.some.injEq, Prod.mk.injEq] at h\n      rcases h with ⟨_, rfl⟩\n      exact analyzeDedAux_implies_checkLinesNoShadowAux dag .empty .empty .empty\n        (fun i l hi => by simp [ProtocolC.VerifiedReplay.PTree.get_empty] at hi) 0 haux hns\n\n/-! ### 6. Zero-Reduction Symbolic Binary Conjunction Join (`conj2Dag`) -/\n\ndef conj2Dag (a b : ProtocolC.VerifiedReplay.Formula) : ProtocolC.VerifiedReplay.DedDAG :=\n  [.hyp a, .hyp b, .both 0 1, .intro 1 2, .intro 0 3]\n\ndef conj2Stats (la lb na nb : Nat) : LineStats :=\n  let cw0 := na + 2\n  let mw0 := max cw0 la\n  let cw1 := nb + 2\n  let mw1 := max cw1 lb\n  let cw2 := cw0 + cw1\n  let mw2 := max cw2 (max (1 + la + lb) (max mw0 mw1))\n  let mw3 := max cw2 (max (1 + lb + (1 + la + lb)) mw2)\n  let mw4 := max cw2 (max (1 + la + (1 + lb + (1 + la + lb))) mw3)\n  ⟨5, cw2, mw4, true⟩\n\ntheorem analyzeDed_conj2\n    (a b : ProtocolC.VerifiedReplay.Formula) {la lb na nb : Nat}\n    (hla : vrAsciiLen a = la) (hlb : vrAsciiLen b = lb)\n    (hna : vrNnfLen a .neg = na) (hnb : vrNnfLen b .neg = nb)\n    (hnsa : vrFormNoShadow a = true) (hnsb : vrFormNoShadow b = true) :\n    analyzeDed (conj2Dag a b) =\n      some (ProtocolC.VerifiedReplay.impChain [a, b] (.and a b), conj2Stats la lb na nb) := by\n  apply analyzeFused_sound\n  simp only [vrFormNoShadow] at hnsa hnsb\n  simp only [analyzeFused, analyzeFusedAux, conj2Dag, fusedStep, fget, fset,\n             QTree.setAux, QTree.getAux, forceNatK_eq, forceQK_eq,\n             hla, hlb, hna, hnb,\n             vrFormNoShadow, vrFormNoShadowDirect,\n             ProtocolC.VerifiedReplay.impChain, conj2Stats]\n  simp [vrFormNoShadowDirect, mergeFA, eraseFA, hasAIdx, hnsa, hnsb]\n\n\ntheorem analyzeDedAux_implies_checkDedAux_and_arith\n    (dag : List ProtocolC.VerifiedReplay.DedStep)\n    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)\n    (stats : ProtocolC.VerifiedReplay.PTree LineStats)\n    (idx : Nat) (allNS : Bool)\n    {cl : ProtocolC.VerifiedReplay.CheckedLine} {st : LineStats}\n    (h : analyzeDedAux store stats idx allNS dag = some (cl, st)) :\n    ProtocolC.VerifiedReplay.checkDedAux store idx dag = some cl ∧ dag.all stepArithInd = true := by\n  induction dag generalizing store stats idx allNS with\n  | nil => simp [analyzeDedAux] at h\n  | cons s rest ih =>\n      cases rest with\n      | nil =>\n          simp only [analyzeDedAux] at h\n          split at h\n          · rename_i hcond\n            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond\n            cases hs : ProtocolC.VerifiedReplay.checkStep store idx s with\n            | none => rw [hs] at h; cases h\n            | some cl0 =>\n                rw [hs] at h; injection h with hpair\n                have hcl : cl0 = cl := congrArg Prod.fst hpair\n                subst hcl\n                simp [ProtocolC.VerifiedReplay.checkDedAux, hcond.1, hcond.2, hs]\n          · cases h\n      | cons s2 rest' =>\n          simp only [analyzeDedAux] at h\n          split at h\n          · rename_i hcond\n            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond\n            cases hs : ProtocolC.VerifiedReplay.checkStep store idx s with\n            | none => rw [hs] at h; cases h\n            | some cl0 =>\n                rw [hs] at h\n                have ⟨hcd, har⟩ := ih (store.set idx cl0) _ (idx + 1) _ h\n                exact ⟨by simp [ProtocolC.VerifiedReplay.checkDedAux, hcond.1, hs, hcd],\n                       by simp [hcond.2, har]⟩\n          · cases h\n\ntheorem analyzeDed_implies_checkDed\n    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}\n    (h : analyzeDed dag = some (f, st)) :\n    ProtocolC.VerifiedReplay.checkDed dag = some f := by\n  unfold analyzeDed at h\n  cases haux : analyzeDedAux .empty .empty 0 true dag with\n  | none => rw [haux] at h; cases h\n  | some p =>\n      rcases p with ⟨cl, st0⟩\n      rw [haux] at h; dsimp only at h\n      have hcd := (analyzeDedAux_implies_checkDedAux_and_arith dag .empty .empty 0 true haux).1\n      simp only [ProtocolC.VerifiedReplay.checkDed, hcd]\n      cases hemp : cl.assumps.isEmpty with\n      | false => simp [hemp] at h\n      | true =>\n          simp only [hemp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢\n          exact h.1\n\ntheorem analyzeDed_implies_dagArithInd\n    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}\n    (h : analyzeDed dag = some (f, st)) :\n    dagArithInd dag = true := by\n  unfold analyzeDed at h\n  cases haux : analyzeDedAux .empty .empty 0 true dag with\n  | none => rw [haux] at h; cases h\n  | some p =>\n      exact (analyzeDedAux_implies_checkDedAux_and_arith dag .empty .empty 0 true haux).2\n\ntheorem analyzeDedAux_implies_vrFormNoShadow\n    (dag : List ProtocolC.VerifiedReplay.DedStep)\n    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)\n    (stats : ProtocolC.VerifiedReplay.PTree LineStats)\n    (idx : Nat) (allNS : Bool)\n    {cl : ProtocolC.VerifiedReplay.CheckedLine} {st : LineStats}\n    (h : analyzeDedAux store stats idx allNS dag = some (cl, st))\n    (hns : st.noShadow = true) :\n    vrFormNoShadow cl.formula = true := by\n  induction dag generalizing store stats idx allNS with\n  | nil => simp [analyzeDedAux] at h\n  | cons s rest ih =>\n      cases rest with\n      | nil =>\n          simp only [analyzeDedAux] at h\n          split at h; rotate_left; · cases h\n          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h\n          rename_i cl0; simp only [Option.some.injEq, Prod.mk.injEq] at h\n          rcases h with ⟨rfl, rfl⟩\n          rw [analyzeStep_noShadow_eq] at hns\n          simp only [Bool.and_eq_true] at hns\n          exact hns.1.2\n      | cons s2 rest' =>\n          simp only [analyzeDedAux] at h\n          split at h; rotate_left; · cases h\n          cases hs : ProtocolC.VerifiedReplay.checkStep store idx s <;> rw [hs] at h; · cases h\n          exact ih _ _ _ _ h\n\ntheorem analyzeDed_implies_vrFormNoShadow\n    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}\n    (h : analyzeDed dag = some (f, st)) (hns : st.noShadow = true) :\n    vrFormNoShadow f = true := by\n  unfold analyzeDed at h\n  cases haux : analyzeDedAux .empty .empty 0 true dag with\n  | none => rw [haux] at h; cases h\n  | some p =>\n      rcases p with ⟨cl, st0⟩\n      rw [haux] at h; dsimp only at h\n      split at h; rotate_left; · cases h\n      simp only [Option.some.injEq, Prod.mk.injEq] at h\n      rcases h with ⟨rfl, rfl⟩\n      exact analyzeDedAux_implies_vrFormNoShadow dag .empty .empty 0 true haux hns\n\ntheorem vrFormNoShadow_of_impChain {ps : List ProtocolC.VerifiedReplay.Formula}\n    {t : ProtocolC.VerifiedReplay.Formula}\n    (h : vrFormNoShadow (ProtocolC.VerifiedReplay.impChain ps t) = true) :\n    vrFormNoShadow t = true := by\n  induction ps with\n  | nil => exact h\n  | cons a rest ih =>\n      unfold vrFormNoShadow at h\n      simp only [ProtocolC.VerifiedReplay.impChain, vrFormNoShadowDirect, Bool.and_eq_true] at h\n      exact ih h.2"


def render_lean_modules(data: dict) -> tuple[dict[str, str], int, int]:
    """Render 5 clean, pure-`Init` + `ProtocolC.*` Lean modules so every standalone
    `lean.exe -j 1 -R . -D Elab.async=false` compilation stays well below `< 90 s`
    and `< 1.2 GB` peak RSS while kernel-certifying exact `P18-1`, `P19-1`, and `P20-1`."""
    nodes: dict[str, dict] = data["nodes"]
    all_order: list[str] = data["all_order"]
    cutdags: dict[str, dict] = data["cutdags"]

    conj2_leaf_keys: set[str] = set()
    for k in all_order:
        nd = nodes[k]
        if nd.get("is_conj2"):
            for pk in nd["prem_keys"]:
                if not nodes[pk].get("is_conj2"):
                    conj2_leaf_keys.add(pk)

    pool = LeanAstPool(prefix="e1820", weight_threshold=48, min_reuse_weight=8, depth_limit=12, succ_chunk=24)
    for k in all_order:
        nd = nodes[k]
        if nd.get("is_conj2"):
            continue
        for ln in nd["ded"].lines:
            pool.count_step(ln.rule, ln.data)
        pool.count_formula(nd["target"])
        pool.count_formula(nd["concl"])

    rendered_nodes: dict[str, tuple[list[str], str]] = {}
    for k in all_order:
        nd = nodes[k]
        if nd.get("is_conj2"):
            continue
        steps_s = [pool.emit_step(ln.rule, ln.parents, ln.data) for ln in nd["ded"].lines]
        tgt_s = pool.emit_formula(nd["target"])
        rendered_nodes[k] = (steps_s, tgt_s)

    p18_leaf_keys = [f"e11_pre{i}" for i in range(11)] + ["e11_obs1", "e11_rank30", "e11_underflow", "e11_symbolic"]
    p19_node_keys = ["e11_g67_g157", "p19_u_helpers", "p19_universal", "p19_tent_cube"]
    p20_node_keys = ["p20_mul_eq_one", "p20_prod9_eq_one", "p20_nine_p8", "p20_nine_factor", "p20_mul16_8", "p20_ray_chart"]
    conj2_keys = [k for k in all_order if nodes[k].get("is_conj2")]

    assert set(p18_leaf_keys + p19_node_keys + p20_node_keys + conj2_keys) == set(all_order)

    def emit_node_block(k: str) -> list[str]:
        nd = nodes[k]
        st = nd["stats"]
        steps_s, tgt_s = rendered_nodes[k]
        blk: list[str] = []
        blk.append(f"/-! ### Node `{nd['label']}` (`{len(steps_s)}` native lines, premises `{nd['prem_keys']}`) -/")
        blk.append(f"def {k}_dag : ProtocolC.VerifiedReplay.DedDAG := [")
        for idx_s, s in enumerate(steps_s):
            comma = "," if idx_s + 1 < len(steps_s) else ""
            blk.append(f"  {s}{comma}")
        blk.append("]")
        blk.append(f"def {k}_target : ProtocolC.VerifiedReplay.Formula := {tgt_s}")
        if nd["prem_keys"]:
            prem_list_str = ", ".join(f"{pk}_target" for pk in nd["prem_keys"])
            blk.append(f"def {k}_concl : ProtocolC.VerifiedReplay.Formula := ProtocolC.VerifiedReplay.impChain [{prem_list_str}] {k}_target")
        else:
            blk.append(f"abbrev {k}_concl : ProtocolC.VerifiedReplay.Formula := {k}_target")
        blk.append(f"def {k}_stats : LineStats := ⟨{st['nodes']}, {st['ctxWidth']}, {st['maxWidth']}, true⟩")
        blk.append(f"private theorem {k}_analyzeFused : analyzeFused {k}_dag = some ({k}_concl, {k}_stats) := rfl")
        blk.append(f"theorem {k}_analyzeDed : analyzeDed {k}_dag = some ({k}_concl, {k}_stats) :=")
        blk.append(f"  analyzeFused_sound {k}_analyzeFused")
        blk.append(f"theorem {k}_checkDed : ProtocolC.VerifiedReplay.checkDed {k}_dag = some {k}_concl :=")
        blk.append(f"  analyzeDed_implies_checkDed {k}_analyzeDed")
        blk.append(f"theorem {k}_dagArithInd : dagArithInd {k}_dag = true :=")
        blk.append(f"  analyzeDed_implies_dagArithInd {k}_analyzeDed")
        blk.append(f"theorem {k}_noShadow_check : checkLinesNoShadow {k}_dag = true :=")
        blk.append(f"  analyzeDed_implies_checkLinesNoShadow {k}_analyzeDed rfl")
        blk.append(f"theorem {k}_noShadowDed :")
        blk.append(f"    HoldsNoShadowDed (checkDed_to_NatDed_public {k}_dag {k}_concl {k}_checkDed {k}_dagArithInd) :=")
        blk.append(f"  checkLinesNoShadow_implies_HoldsNoShadowDed {k}_dag {k}_concl {k}_checkDed {k}_dagArithInd {k}_noShadow_check")
        blk.append(f"def {k}_rwProof_via_noShadowBridge :=")
        blk.append(f"  compileCheckDed_certified_of_noShadow {k}_dag {k}_concl {k}_checkDed {k}_dagArithInd {k}_noShadow_check")
        blk.append(f"theorem {k}_nnfPos : vrNnfLen {k}_target .pos = {nd['nnf_pos']} := rfl")
        blk.append(f"theorem {k}_nnfNeg : vrNnfLen {k}_target .neg = {nd['nnf_neg']} := rfl")
        if k in conj2_leaf_keys:
            blk.append(f"theorem {k}_vrAsciiLen : vrAsciiLen {k}_target = {nd['ascii_len']} := rfl")
            blk.append(f"theorem {k}_closed : {k}_target.isClosed = true := rfl")
            if nd["prem_keys"]:
                blk.append(f"theorem {k}_noShadowForm : vrFormNoShadow {k}_target = true :=")
                blk.append(f"  vrFormNoShadow_of_impChain (analyzeDed_implies_vrFormNoShadow {k}_analyzeDed rfl)")
            else:
                blk.append(f"theorem {k}_noShadowForm : vrFormNoShadow {k}_target = true :=")
                blk.append(f"  analyzeDed_implies_vrFormNoShadow {k}_analyzeDed rfl")
        blk.append("")
        return blk

    # --- Module 1: `E11Phase18To20KernelFast.lean` ---
    m_base: list[str] = [
        "/-",
        "  Protocol C (`CP-E11-P18-20-LEAN-COMPILE`): Shared Fused `QTree` Kernel Evaluator,",
        "  Soundness Bridges, Symbolic `conj2` Combinator & Interned AST Pool (`E11Phase18To20KernelFast`).",
        "  Pure Lean 4 (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`).",
        "-/",
        "",
        "import ProtocolC.TargetCalculus",
        "import ProtocolC.VerifiedReplay",
        "import ProtocolC.NatDedToRWCompiler",
        "import ProtocolC.ReceiptComposition",
        "import ProtocolC.CheckDedNoShadowBridge",
        "import ProtocolC.CertifiedShardCompilation",
        "",
        "namespace ProtocolC.E11Phase18To20KernelFast",
        "",
        "open ProtocolC.TargetCalculus",
        "open ProtocolC.VerifiedReplay",
        "open ProtocolC.NatDedToRWCompiler",
        "open ProtocolC.ReceiptComposition",
        "open ProtocolC.CheckDedNoShadowBridge",
        "open ProtocolC.CertifiedShardCompilation",
        "",
        "set_option maxRecDepth 32768",
        "",
        SEC0_LEAN_PUB,
        "",
        "/-! ### 7. Shared Interned AST Pool (`Term` and `Formula`) -/",
        "",
    ]
    for name, expr in pool.term_defs:
        m_base.append(f"def {name} : ProtocolC.VerifiedReplay.Term := {expr}")
    if pool.term_defs:
        m_base.append("")
    for name, expr in pool.form_defs:
        m_base.append(f"def {name} : ProtocolC.VerifiedReplay.Formula := {expr}")
    m_base.append("")
    m_base.append("end ProtocolC.E11Phase18To20KernelFast")
    m_base.append("")

    # --- Module 2: `E11Phase18NodesRW.lean` ---
    m_p18: list[str] = [
        "/-",
        "  Protocol C (`CP-E11-P18-20-LEAN-COMPILE`): Kernel-Certified E11 Phase 18 Pure-PA Leaf Nodes.",
        "  Pure Lean 4 (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`).",
        "-/",
        "",
        "import ProtocolC.E11Phase18To20KernelFast",
        "",
        "namespace ProtocolC.E11Phase18NodesRW",
        "",
        "open ProtocolC.TargetCalculus",
        "open ProtocolC.VerifiedReplay",
        "open ProtocolC.NatDedToRWCompiler",
        "open ProtocolC.ReceiptComposition",
        "open ProtocolC.CheckDedNoShadowBridge",
        "open ProtocolC.CertifiedShardCompilation",
        "open ProtocolC.E11Phase18To20KernelFast",
        "",
        "set_option maxRecDepth 32768",
        "",
    ]
    for k in p18_leaf_keys:
        m_p18.extend(emit_node_block(k))
    m_p18.append("end ProtocolC.E11Phase18NodesRW")
    m_p18.append("")

    # --- Module 3: `E11Phase19NodesRW.lean` ---
    m_p19: list[str] = [
        "/-",
        "  Protocol C (`CP-E11-P18-20-LEAN-COMPILE`): Kernel-Certified E11 Phase 19 Pure-PA Leaf & Helper Nodes.",
        "  Pure Lean 4 (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`).",
        "-/",
        "",
        "import ProtocolC.E11Phase18To20KernelFast",
        "",
        "namespace ProtocolC.E11Phase19NodesRW",
        "",
        "open ProtocolC.TargetCalculus",
        "open ProtocolC.VerifiedReplay",
        "open ProtocolC.NatDedToRWCompiler",
        "open ProtocolC.ReceiptComposition",
        "open ProtocolC.CheckDedNoShadowBridge",
        "open ProtocolC.CertifiedShardCompilation",
        "open ProtocolC.E11Phase18To20KernelFast",
        "",
        "set_option maxRecDepth 32768",
        "",
    ]
    for k in p19_node_keys:
        m_p19.extend(emit_node_block(k))
    m_p19.append("end ProtocolC.E11Phase19NodesRW")
    m_p19.append("")

    # --- Module 4: `E11Phase20NodesRW.lean` ---
    m_p20: list[str] = [
        "/-",
        "  Protocol C (`CP-E11-P18-20-LEAN-COMPILE`): Kernel-Certified E11 Phase 20 Pure-PA Leaf & Helper Nodes.",
        "  Pure Lean 4 (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`).",
        "-/",
        "",
        "import ProtocolC.E11Phase18To20KernelFast",
        "import ProtocolC.E11Phase19NodesRW",
        "",
        "namespace ProtocolC.E11Phase20NodesRW",
        "",
        "open ProtocolC.TargetCalculus",
        "open ProtocolC.VerifiedReplay",
        "open ProtocolC.NatDedToRWCompiler",
        "open ProtocolC.ReceiptComposition",
        "open ProtocolC.CheckDedNoShadowBridge",
        "open ProtocolC.CertifiedShardCompilation",
        "open ProtocolC.E11Phase18To20KernelFast",
        "open ProtocolC.E11Phase19NodesRW",
        "",
        "set_option maxRecDepth 32768",
        "",
    ]
    for k in p20_node_keys:
        m_p20.extend(emit_node_block(k))
    m_p20.append("end ProtocolC.E11Phase20NodesRW")
    m_p20.append("")

    # --- Module 5 (Top-Level Target): `CompiledE11Phase18To20CoresRW.lean` ---
    total_unique_lines = sum(len(nodes[k]["ded"].lines) for k in all_order if not nodes[k].get("is_conj2"))
    m_top: list[str] = [
        "/-",
        "  Protocol C (`CP-E11-P18-20-LEAN-COMPILE`): Live Kernel Compilation of Verified",
        "  E11 Phase 18-20 Pure Counted-PA Cores (`P18-1`, `P19-1`, `P20-1`) into",
        "  `checkDomain`-Passing `TargetCalculus.RWProof`s < `tower 5` < `tower 1000`",
        "  ==================================================================================",
        "  Generated by untrusted exporter `export_e11_phase18_20_cores_to_lean.py` from real",
        "  closed E11 Phase 18-20 pure counted-PA proof cores (`0` BI leaves, `0` open",
        "  assumptions, `0` shadowed binders across every line & operand). Pure Lean 4",
        "  (`v4.30.0-rc2`, `Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `admit`,",
        "  ZERO `native_decide`, ZERO custom axioms, ZERO hardcoded paths).",
        "",
        f"  Shared Modular Pure-PA `CutDAG` ({len(all_order)} zero-shadowing nodes,",
        f"  {total_unique_lines} unique non-join deduction lines + symbolic `conj2` joins)",
        "  certifying exact bit-for-bit Phase 18-20 conclusions live inside Lean's kernel:",
    ]
    for cid in ("p18_1", "p19_1", "p20_1"):
        cd = cutdags[cid]
        m_top.append(
            f"    - `{cd['title']}` (orig `{cd['orig_lines']}` lines, SHA-256 `{cd['sha256']}`,"
        )
        m_top.append(
            f"      `asciiLen = {cd['ascii_len']}`): {len(cd['order'])}-node `CutDAG` ->"
            f" `rwLen <= {cd['total_cap']}` (< `2^{cd['cap_exp']}` < `tower 5` < `tower 1000`)."
        )
    m_top.extend(
        [
            "-/",
            "",
            "import ProtocolC.TargetCalculus",
            "import ProtocolC.VerifiedReplay",
            "import ProtocolC.NatDedToRWCompiler",
            "import ProtocolC.ReceiptComposition",
            "import ProtocolC.CheckDedNoShadowBridge",
            "import ProtocolC.CertifiedShardCompilation",
            "import ProtocolC.E11Phase18To20KernelFast",
            "import ProtocolC.E11Phase18NodesRW",
            "import ProtocolC.E11Phase19NodesRW",
            "import ProtocolC.E11Phase20NodesRW",
            "",
            "namespace ProtocolC.CompiledE11Phase18To20CoresRW",
            "",
            "open ProtocolC.TargetCalculus",
            "open ProtocolC.VerifiedReplay",
            "open ProtocolC.NatDedToRWCompiler",
            "open ProtocolC.ReceiptComposition",
            "open ProtocolC.CheckDedNoShadowBridge",
            "open ProtocolC.CertifiedShardCompilation",
            "open ProtocolC.E11Phase18To20KernelFast",
            "open ProtocolC.E11Phase18NodesRW",
            "open ProtocolC.E11Phase19NodesRW",
            "open ProtocolC.E11Phase20NodesRW",
            "",
            "set_option maxRecDepth 32768",
            "",
            "/-! ## Section 1. Shared Symbolic `conj2` Join Nodes (Zero-Reduction Conjunction Composition) -/",
            "",
        ]
    )

    axiom_exports: list[str] = []
    for k in conj2_keys:
        nd = nodes[k]
        st = nd["stats"]
        ak, bk = nd["prem_keys"]
        m_top.append(f"/-! ### Symbolic Join Node `{nd['label']}` (`{ak} ∧ {bk}`) -/")
        m_top.append(f"def {k}_target : ProtocolC.VerifiedReplay.Formula := .and {ak}_target {bk}_target")
        m_top.append(f"def {k}_concl : ProtocolC.VerifiedReplay.Formula := ProtocolC.VerifiedReplay.impChain [{ak}_target, {bk}_target] {k}_target")
        m_top.append(f"def {k}_dag : ProtocolC.VerifiedReplay.DedDAG := conj2Dag {ak}_target {bk}_target")
        m_top.append(f"def {k}_stats : LineStats := ⟨{st['nodes']}, {st['ctxWidth']}, {st['maxWidth']}, true⟩")
        m_top.append(f"private theorem {k}_vrAsciiLen : vrAsciiLen {k}_target = {nd['ascii_len']} := by")
        m_top.append(f"  simp [vrAsciiLen, {k}_target, {ak}_vrAsciiLen, {bk}_vrAsciiLen]")
        m_top.append(f"private theorem {k}_nnfPos : vrNnfLen {k}_target .pos = {nd['nnf_pos']} := by")
        m_top.append(f"  simp [vrNnfLen, {k}_target, {ak}_nnfPos, {bk}_nnfPos]")
        m_top.append(f"private theorem {k}_nnfNeg : vrNnfLen {k}_target .neg = {nd['nnf_neg']} := by")
        m_top.append(f"  simp [vrNnfLen, {k}_target, {ak}_nnfNeg, {bk}_nnfNeg]")
        m_top.append(f"private theorem {k}_closed : {k}_target.isClosed = true := vrIsClosed_and {ak}_closed {bk}_closed")
        m_top.append(f"private theorem {k}_noShadowForm : vrFormNoShadow {k}_target = true := vrFormNoShadow_and {ak}_noShadowForm {bk}_noShadowForm")
        m_top.append(f"theorem {k}_analyzeDed : analyzeDed {k}_dag = some ({k}_concl, {k}_stats) :=")
        m_top.append(f"  analyzeDed_conj2 {ak}_target {bk}_target {ak}_vrAsciiLen {bk}_vrAsciiLen {ak}_nnfNeg {bk}_nnfNeg {ak}_noShadowForm {bk}_noShadowForm")
        m_top.append(f"theorem {k}_checkDed : ProtocolC.VerifiedReplay.checkDed {k}_dag = some {k}_concl :=")
        m_top.append(f"  analyzeDed_implies_checkDed {k}_analyzeDed")
        m_top.append(f"theorem {k}_dagArithInd : dagArithInd {k}_dag = true :=")
        m_top.append(f"  analyzeDed_implies_dagArithInd {k}_analyzeDed")
        m_top.append(f"theorem {k}_noShadow_check : checkLinesNoShadow {k}_dag = true :=")
        m_top.append(f"  analyzeDed_implies_checkLinesNoShadow {k}_analyzeDed rfl")
        m_top.append("")
        if k in ("p18_join", "p19_join", "p20_join"):
            axiom_exports.extend([f"{k}_analyzeDed", f"{k}_noShadow_check"])

    m_top.extend([
        "/-! ## Section 2. Live Kernel-Compiled Exact `CutDAG`s for `P18-1`, `P19-1`, and `P20-1` -/",
        "",
        "private theorem lt_maxCap_100 {n : Nat} (h : n < 100 := by decide) :",
        "    n < ProtocolC.VerifiedReplay.PTree.maxCap :=",
        "  Nat.lt_trans h (by decide : 100 < ProtocolC.VerifiedReplay.PTree.maxCap)",
        "",
        "private theorem ptree_hit {α : Type} {t : ProtocolC.VerifiedReplay.PTree α} {i : Nat} {x : α}",
        "    (hi : i < 100 := by decide) :",
        "    (t.set i x).get i = some x :=",
        "  ProtocolC.VerifiedReplay.PTree.get_set_eq t (lt_maxCap_100 hi) x",
        "",
        "private theorem ptree_skip {α : Type} {t : ProtocolC.VerifiedReplay.PTree α} {i j : Nat} {x y : α}",
        "    (h : t.get j = some y) (hi : i < 100 := by decide) (hne : i ≠ j := by decide) :",
        "    (t.set i x).get j = some y := by",
        "  rw [ProtocolC.VerifiedReplay.PTree.get_set_ne t (lt_maxCap_100 hi) hne x]; exact h",
        "",
        "private theorem cutStep0",
        "    {store : ProtocolC.VerifiedReplay.PTree (ProtocolC.VerifiedReplay.Formula × Nat)}",
        "    {idx : Nat} {lbl : String} {tgt : ProtocolC.VerifiedReplay.Formula}",
        "    {dag : ProtocolC.VerifiedReplay.DedDAG} {cc : Nat} {rest : ProtocolC.VerifiedReplay.CutDAG}",
        "    {st : LineStats} {cap : Nat}",
        "    (hRest : rest ≠ [])",
        "    (hIdx : idx < ProtocolC.VerifiedReplay.PTree.maxCap)",
        "    (hAn : analyzeDed dag = some (tgt, st))",
        "    (hNS : st.noShadow = true)",
        "    (hCap : st.nodes * localStepCap st.maxWidth = cap) :",
        "    analyzeCutDAGAux store idx ({ label := lbl, premises := [], target := tgt, dag := dag, claimedCap := cc } :: rest) =",
        "      analyzeCutDAGAux (store.set idx (tgt, cap)) (idx + 1) rest := by",
        "  cases rest with",
        "  | nil => exact absurd rfl hRest",
        "  | cons r rs =>",
        "      conv => lhs; unfold analyzeCutDAGAux",
        "      dsimp only",
        "      rw [hAn]",
        "      simp only [hIdx, ↓reduceIte]",
        "      change (if st.noShadow && (tgt == ProtocolC.VerifiedReplay.impChain ([].map Prod.fst) tgt) then",
        "        analyzeCutDAGAux (store.set idx (tgt,",
        "          st.nodes * localStepCap st.maxWidth + ([].map Prod.snd).sum +",
        "          cutChainOverhead (([] : List (ProtocolC.VerifiedReplay.Formula × Nat)).map (fun pr => vrFormToTC pr.1)) (vrFormToTC tgt))) (idx + 1) (r :: rs)",
        "        else none) = _",
        "      simp only [hNS, List.map_nil, List.sum_nil, ProtocolC.VerifiedReplay.impChain,",
        "                 beq_self_eq_true, Bool.and_self, ↓reduceIte, cutChainOverhead, Nat.add_zero, hCap]",
        "",
        "private theorem cutStep1",
        "    {store : ProtocolC.VerifiedReplay.PTree (ProtocolC.VerifiedReplay.Formula × Nat)}",
        "    {idx j0 : Nat} {lbl : String} {tgt : ProtocolC.VerifiedReplay.Formula}",
        "    {dag : ProtocolC.VerifiedReplay.DedDAG} {cc : Nat} {rest : ProtocolC.VerifiedReplay.CutDAG}",
        "    {f0 : ProtocolC.VerifiedReplay.Formula} {c0 : Nat} {st : LineStats} {ov cap : Nat}",
        "    (hRest : rest ≠ [])",
        "    (hIdx : idx < ProtocolC.VerifiedReplay.PTree.maxCap)",
        "    (hj0 : j0 < idx)",
        "    (hAn : analyzeDed dag = some (ProtocolC.VerifiedReplay.impChain [f0] tgt, st))",
        "    (hNS : st.noShadow = true)",
        "    (hOv : cutChainOverhead [vrFormToTC f0] (vrFormToTC tgt) = ov)",
        "    (hg0 : store.get j0 = some (f0, c0))",
        "    (hCap : st.nodes * localStepCap st.maxWidth + c0 + ov = cap) :",
        "    analyzeCutDAGAux store idx ({ label := lbl, premises := [j0], target := tgt, dag := dag, claimedCap := cc } :: rest) =",
        "      analyzeCutDAGAux (store.set idx (tgt, cap)) (idx + 1) rest := by",
        "  cases rest with",
        "  | nil => exact absurd rfl hRest",
        "  | cons r rs =>",
        "      conv => lhs; unfold analyzeCutDAGAux",
        "      dsimp only",
        "      rw [hAn]",
        "      simp only [hIdx, ↓reduceIte]",
        "      have hl : (if j0 < idx then match store.get j0, some ([] : List (ProtocolC.VerifiedReplay.Formula × Nat)) with",
        "          | some entry, some r => some (entry :: r) | _, _ => none else none) = some [(f0, c0)] := by",
        "        simp [hj0, hg0]",
        "      change (match (if j0 < idx then match store.get j0, some ([] : List (ProtocolC.VerifiedReplay.Formula × Nat)) with",
        "          | some entry, some r => some (entry :: r) | _, _ => none else none),",
        "          some (ProtocolC.VerifiedReplay.impChain [f0] tgt, st) with",
        "        | some prems, some (f, st) =>",
        "            if st.noShadow && (f == ProtocolC.VerifiedReplay.impChain (prems.map Prod.fst) tgt) then",
        "              analyzeCutDAGAux (store.set idx (tgt,",
        "                st.nodes * localStepCap st.maxWidth + (prems.map Prod.snd).sum +",
        "                cutChainOverhead (prems.map (fun pr : ProtocolC.VerifiedReplay.Formula × Nat => vrFormToTC pr.1)) (vrFormToTC tgt))) (idx + 1) (r :: rs)",
        "            else none",
        "        | _, _ => none) = _",
        "      rw [hl]; dsimp only",
        "      simp only [hNS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,",
        "                 beq_self_eq_true, Bool.and_self, ↓reduceIte, hOv, hCap]",
        "",
        "private theorem cutStep2",
        "    {store : ProtocolC.VerifiedReplay.PTree (ProtocolC.VerifiedReplay.Formula × Nat)}",
        "    {idx j0 j1 : Nat} {lbl : String} {tgt : ProtocolC.VerifiedReplay.Formula}",
        "    {dag : ProtocolC.VerifiedReplay.DedDAG} {cc : Nat} {rest : ProtocolC.VerifiedReplay.CutDAG}",
        "    {f0 f1 : ProtocolC.VerifiedReplay.Formula} {c0 c1 : Nat} {st : LineStats} {ov cap : Nat}",
        "    (hRest : rest ≠ [])",
        "    (hIdx : idx < ProtocolC.VerifiedReplay.PTree.maxCap)",
        "    (hj0 : j0 < idx) (hj1 : j1 < idx)",
        "    (hAn : analyzeDed dag = some (ProtocolC.VerifiedReplay.impChain [f0, f1] tgt, st))",
        "    (hNS : st.noShadow = true)",
        "    (hOv : cutChainOverhead [vrFormToTC f0, vrFormToTC f1] (vrFormToTC tgt) = ov)",
        "    (hg0 : store.get j0 = some (f0, c0)) (hg1 : store.get j1 = some (f1, c1))",
        "    (hCap : st.nodes * localStepCap st.maxWidth + (c0 + c1) + ov = cap) :",
        "    analyzeCutDAGAux store idx ({ label := lbl, premises := [j0, j1], target := tgt, dag := dag, claimedCap := cc } :: rest) =",
        "      analyzeCutDAGAux (store.set idx (tgt, cap)) (idx + 1) rest := by",
        "  cases rest with",
        "  | nil => exact absurd rfl hRest",
        "  | cons r rs =>",
        "      conv => lhs; unfold analyzeCutDAGAux",
        "      dsimp only",
        "      rw [hAn]",
        "      simp only [hIdx, ↓reduceIte]",
        "      have hl : (if j0 < idx then match store.get j0,",
        "          (if j1 < idx then match store.get j1, some ([] : List (ProtocolC.VerifiedReplay.Formula × Nat)) with",
        "            | some entry, some r => some (entry :: r) | _, _ => none else none) with",
        "          | some entry, some r => some (entry :: r) | _, _ => none else none) = some [(f0, c0), (f1, c1)] := by",
        "        simp [hj0, hj1, hg0, hg1]",
        "      change (match (if j0 < idx then match store.get j0,",
        "          (if j1 < idx then match store.get j1, some ([] : List (ProtocolC.VerifiedReplay.Formula × Nat)) with",
        "            | some entry, some r => some (entry :: r) | _, _ => none else none) with",
        "          | some entry, some r => some (entry :: r) | _, _ => none else none),",
        "          some (ProtocolC.VerifiedReplay.impChain [f0, f1] tgt, st) with",
        "        | some prems, some (f, st) =>",
        "            if st.noShadow && (f == ProtocolC.VerifiedReplay.impChain (prems.map Prod.fst) tgt) then",
        "              analyzeCutDAGAux (store.set idx (tgt,",
        "                st.nodes * localStepCap st.maxWidth + (prems.map Prod.snd).sum +",
        "                cutChainOverhead (prems.map (fun pr : ProtocolC.VerifiedReplay.Formula × Nat => vrFormToTC pr.1)) (vrFormToTC tgt))) (idx + 1) (r :: rs)",
        "            else none",
        "        | _, _ => none) = _",
        "      rw [hl]; dsimp only",
        "      simp only [hNS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,",
        "                 beq_self_eq_true, Bool.and_self, ↓reduceIte, hOv, hCap]",
        "",
        "private theorem cutLast2",
        "    {store : ProtocolC.VerifiedReplay.PTree (ProtocolC.VerifiedReplay.Formula × Nat)}",
        "    {idx j0 j1 : Nat} {lbl : String} {tgt : ProtocolC.VerifiedReplay.Formula}",
        "    {dag : ProtocolC.VerifiedReplay.DedDAG} {cc : Nat}",
        "    {f0 f1 : ProtocolC.VerifiedReplay.Formula} {c0 c1 : Nat} {st : LineStats} {ov cap : Nat}",
        "    (hIdx : idx < ProtocolC.VerifiedReplay.PTree.maxCap)",
        "    (hj0 : j0 < idx) (hj1 : j1 < idx)",
        "    (hAn : analyzeDed dag = some (ProtocolC.VerifiedReplay.impChain [f0, f1] tgt, st))",
        "    (hNS : st.noShadow = true)",
        "    (hOv : cutChainOverhead [vrFormToTC f0, vrFormToTC f1] (vrFormToTC tgt) = ov)",
        "    (hg0 : store.get j0 = some (f0, c0)) (hg1 : store.get j1 = some (f1, c1))",
        "    (hCap : st.nodes * localStepCap st.maxWidth + (c0 + c1) + ov = cap) :",
        "    analyzeCutDAGAux store idx [{ label := lbl, premises := [j0, j1], target := tgt, dag := dag, claimedCap := cc }] = some (tgt, cap) := by",
        "  unfold analyzeCutDAGAux",
        "  dsimp only",
        "  rw [hAn]",
        "  simp only [hIdx, ↓reduceIte]",
        "  have hl : (if j0 < idx then match store.get j0,",
        "      (if j1 < idx then match store.get j1, some ([] : List (ProtocolC.VerifiedReplay.Formula × Nat)) with",
        "        | some entry, some r => some (entry :: r) | _, _ => none else none) with",
        "      | some entry, some r => some (entry :: r) | _, _ => none else none) = some [(f0, c0), (f1, c1)] := by",
        "    simp [hj0, hj1, hg0, hg1]",
        "  change (match (if j0 < idx then match store.get j0,",
        "      (if j1 < idx then match store.get j1, some ([] : List (ProtocolC.VerifiedReplay.Formula × Nat)) with",
        "        | some entry, some r => some (entry :: r) | _, _ => none else none) with",
        "      | some entry, some r => some (entry :: r) | _, _ => none else none),",
        "      some (ProtocolC.VerifiedReplay.impChain [f0, f1] tgt, st) with",
        "    | some prems, some (f, st) =>",
        "        if st.noShadow && (f == ProtocolC.VerifiedReplay.impChain (prems.map Prod.fst) tgt) then",
        "          some (tgt,",
        "            st.nodes * localStepCap st.maxWidth + (prems.map Prod.snd).sum +",
        "            cutChainOverhead (prems.map (fun pr : ProtocolC.VerifiedReplay.Formula × Nat => vrFormToTC pr.1)) (vrFormToTC tgt))",
        "        else none",
        "    | _, _ => none) = _",
        "  rw [hl]; dsimp only",
        "  simp only [hNS, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,",
        "             beq_self_eq_true, Bool.and_self, ↓reduceIte, hOv, hCap]",
        "",
    ])

    for cid in ("p18_1", "p19_1", "p20_1"):
        cd = cutdags[cid]
        order = cd["order"]
        tkey = cd["target_key"]
        key_to_idx = {k: i for i, k in enumerate(order)}
        m_top.append(
            f"/-! ### Exact Phase Core `{cd['title']}` (SHA-256 `{cd['sha256']}`, `asciiLen = {cd['ascii_len']}`, {len(order)}-Node `CutDAG`) -/"
        )
        m_top.append(f"def {cid}_target : ProtocolC.VerifiedReplay.Formula := {tkey}_target")
        m_top.append(f"theorem {cid}_target_closed : {cid}_target.isClosed = true := {tkey}_closed")
        m_top.append(f"theorem {cid}_target_asciiLen : asciiLen (vrFormToTC {cid}_target) = {cd['ascii_len']} :=")
        m_top.append(f"  (vrAsciiLen_eq {cid}_target).symm.trans {tkey}_vrAsciiLen")
        m_top.append("")
        m_top.append(f"def {cid}_cut_dag : ProtocolC.VerifiedReplay.CutDAG := [")
        for idx_o, k in enumerate(order):
            nd = nodes[k]
            prem_idxs = [key_to_idx[pk] for pk in nd["prem_keys"]]
            prem_str = "[" + ", ".join(str(j) for j in prem_idxs) + "]"
            comma = "," if idx_o + 1 < len(order) else ""
            m_top.append(
                f'  {{ label := "{nd["label"]}", premises := {prem_str}, target := {k}_target, dag := {k}_dag, claimedCap := 100000000 }}{comma}'
            )
        m_top.append("]")
        m_top.append("")
        for idx_o, k in enumerate(order):
            nd = nodes[k]
            if nd["prem_keys"]:
                ov = cut_chain_overhead([nodes[pk]["target"] for pk in nd["prem_keys"]], nd["target"])
                tc_list = "[" + ", ".join(f"vrFormToTC {pk}_target" for pk in nd["prem_keys"]) + "]"
                vr_list = "[" + ", ".join(f"{pk}_target" for pk in nd["prem_keys"]) + "]"
                nnf_rws = ", ".join([f"{pk}_nnfPos, {pk}_nnfNeg" for pk in nd["prem_keys"]] + [f"{k}_nnfPos"])
                m_top.append(
                    f"private theorem {cid}_ov_{idx_o} : cutChainOverhead {tc_list} (vrFormToTC {k}_target) = {ov} := by"
                )
                m_top.append(f"  have h := cutChainOverhead_eq_fromLens {vr_list} {k}_target")
                m_top.append(f"  simp only [List.map_cons, List.map_nil, {nnf_rws}] at h")
                m_top.append("  exact h")
        m_top.append("")
        def ptree_proof(cur_idx: int, target_j: int) -> str:
            d = (cur_idx - 1) - target_j
            assert d >= 0
            s = "ptree_hit"
            for _ in range(d):
                s = f"(ptree_skip {s})"
            return s

        m_top.append(f"theorem {cid}_cut_analyzed :")
        m_top.append(f"    analyzeCutDAG {cid}_cut_dag = some ({cid}_target, {cd['total_cap']}) := by")
        m_top.append(f"  unfold {cid}_cut_dag analyzeCutDAG")
        caps_list = cd["caps"]
        for idx_o, k in enumerate(order):
            nd = nodes[k]
            cap_o = caps_list[idx_o]
            nprems = len(nd["prem_keys"])
            is_last = idx_o + 1 == len(order)
            if is_last:
                assert nprems == 2
                j0, j1 = key_to_idx[nd["prem_keys"][0]], key_to_idx[nd["prem_keys"][1]]
                p0, p1 = ptree_proof(idx_o, j0), ptree_proof(idx_o, j1)
                m_top.append(
                    f"  exact cutLast2 (lt_maxCap_100) (by decide) (by decide) {k}_analyzeDed rfl {cid}_ov_{idx_o} {p0} {p1} (by rfl)"
                )
            elif nprems == 0:
                m_top.append(
                    f"  refine Eq.trans (cutStep0 (by decide) (lt_maxCap_100) {k}_analyzeDed rfl (by rfl : {k}_stats.nodes * localStepCap {k}_stats.maxWidth = {cap_o})) ?_"
                )
            elif nprems == 1:
                j0 = key_to_idx[nd["prem_keys"][0]]
                p0 = ptree_proof(idx_o, j0)
                c0 = caps_list[j0]
                ov = cut_chain_overhead([nodes[nd["prem_keys"][0]]["target"]], nd["target"])
                m_top.append(
                    f"  refine Eq.trans (cutStep1 (by decide) (lt_maxCap_100) (by decide) {k}_analyzeDed rfl {cid}_ov_{idx_o} {p0} (by rfl : {k}_stats.nodes * localStepCap {k}_stats.maxWidth + {c0} + {ov} = {cap_o})) ?_"
                )
            elif nprems == 2:
                j0, j1 = key_to_idx[nd["prem_keys"][0]], key_to_idx[nd["prem_keys"][1]]
                p0, p1 = ptree_proof(idx_o, j0), ptree_proof(idx_o, j1)
                c0, c1 = caps_list[j0], caps_list[j1]
                ov = cut_chain_overhead([nodes[pk]["target"] for pk in nd["prem_keys"]], nd["target"])
                m_top.append(
                    f"  refine Eq.trans (cutStep2 (by decide) (lt_maxCap_100) (by decide) (by decide) {k}_analyzeDed rfl {cid}_ov_{idx_o} {p0} {p1} (by rfl : {k}_stats.nodes * localStepCap {k}_stats.maxWidth + ({c0} + {c1}) + {ov} = {cap_o})) ?_"
                )
            else:
                raise ValueError(f"Unexpected prem count {nprems}")
        m_top.append("")
        m_top.append(f"def {cid}_certified_rwProof_below_tower_1000 :")
        m_top.append(f"    {{ p : RWProof [nnf (vrFormToTC {cid}_target) .pos] //")
        m_top.append("        checkDomain p ∧")
        m_top.append(f"        rwLen p ≤ {cd['total_cap']} ∧")
        m_top.append("        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧")
        m_top.append("        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=")
        m_top.append(f"  let hT5 : {cd['total_cap']} ≤ ProtocolC.ReceiptComposition.tower 5 :=")
        m_top.append(f"    le_tower_5_of_le_pow2 (e := {cd['cap_exp']}) (by decide) (by decide)")
        m_top.append(f"  let hT1000 : {cd['total_cap']} ≤ ProtocolC.ReceiptComposition.tower 1000 :=")
        m_top.append("    Nat.le_trans hT5 (Nat.le_of_lt tower_5_lt_tower_1000)")
        m_top.append(f"  match compileCutDAG_certified_below_tower_1000 {cid}_cut_dag {cid}_target")
        m_top.append(f"      {cd['total_cap']} {cid}_cut_analyzed hT1000 with")
        m_top.append("  | ⟨p, hDom, hLen, hT1000'⟩ => ⟨p, hDom, hLen, Nat.le_trans hLen hT5, hT1000'⟩")
        m_top.append("")
        m_top.append(f"theorem {cid}_rwLen_lt_pow2 : rwLen {cid}_certified_rwProof_below_tower_1000.1 < 2 ^ {cd['cap_exp']} :=")
        m_top.append(f"  Nat.lt_of_le_of_lt {cid}_certified_rwProof_below_tower_1000.2.2.1 (by decide)")
        m_top.append("")
        m_top.append(f"theorem {cid}_rwLen_lt_tower_1000 : rwLen {cid}_certified_rwProof_below_tower_1000.1 < ProtocolC.ReceiptComposition.tower 1000 :=")
        m_top.append(f"  Nat.lt_of_le_of_lt {cid}_certified_rwProof_below_tower_1000.2.2.2.1 tower_5_lt_tower_1000")
        m_top.append("")
        m_top.append(f"theorem {cid}_sound : ∀ env : Env, holds env (vrFormToTC {cid}_target) :=")
        m_top.append(f"  rwProof_sound {cid}_certified_rwProof_below_tower_1000.1")
        m_top.append("")
        axiom_exports.extend([
            f"{cid}_target_closed",
            f"{cid}_target_asciiLen",
            f"{cid}_cut_analyzed",
            f"{cid}_certified_rwProof_below_tower_1000",
            f"{cid}_rwLen_lt_pow2",
            f"{cid}_rwLen_lt_tower_1000",
            f"{cid}_sound",
        ])

    m_top.extend(
        [
            "/-! ## Section 3. Joint E11 Phase 18-20 Certification Bundle & Negative Tamper Check -/",
            "",
            "/-- **Joint E11 Phase 18-20 Pure Counted-PA Kernel Certification Theorem**:",
            "    Certifies simultaneously that all three real E11 Phase 18-20 pure counted-PA",
            "    proof cores (`P18-1`, `P19-1`, `P20-1`) compile live inside Lean 4's kernel into",
            "    literal closed `checkDomain`-passing `TargetCalculus.RWProof`s matching their",
            "    Phase 18-20 receipt formulas bit-for-bit with exact literal `rwLen` ceilings",
            "    strictly below `tower 5 < tower 1000`. -/",
            "theorem e11_phase18_to_20_all_cores_certified_rw :",
            "    (∃ p : RWProof [nnf (vrFormToTC p18_1_target) .pos],",
            f"        checkDomain p ∧ rwLen p ≤ {cutdags['p18_1']['total_cap']} ∧",
            "        rwLen p < ProtocolC.ReceiptComposition.tower 1000) ∧",
            "    (∃ p : RWProof [nnf (vrFormToTC p19_1_target) .pos],",
            f"        checkDomain p ∧ rwLen p ≤ {cutdags['p19_1']['total_cap']} ∧",
            "        rwLen p < ProtocolC.ReceiptComposition.tower 1000) ∧",
            "    (∃ p : RWProof [nnf (vrFormToTC p20_1_target) .pos],",
            f"        checkDomain p ∧ rwLen p ≤ {cutdags['p20_1']['total_cap']} ∧",
            "        rwLen p < ProtocolC.ReceiptComposition.tower 1000) :=",
            "  match p18_1_certified_rwProof_below_tower_1000,",
            "        p19_1_certified_rwProof_below_tower_1000,",
            "        p20_1_certified_rwProof_below_tower_1000 with",
            "  | ⟨p18, h18d, h18l, h18t5, _⟩, ⟨p19, h19d, h19l, h19t5, _⟩, ⟨p20, h20d, h20l, h20t5, _⟩ =>",
            "    ⟨⟨p18, h18d, h18l, Nat.lt_of_le_of_lt h18t5 tower_5_lt_tower_1000⟩,",
            "     ⟨p19, h19d, h19l, Nat.lt_of_le_of_lt h19t5 tower_5_lt_tower_1000⟩,",
            "     ⟨p20, h20d, h20l, Nat.lt_of_le_of_lt h20t5 tower_5_lt_tower_1000⟩⟩",
            "",
            "/-- Negative tamper check: prepending a malformed `.apply 0 0` step to real E11 core",
            "    node `e11_obs1_dag` is rejected live inside Lean's kernel. -/",
            "theorem neg_e11_obs1_tampered_rejected :",
            "    ProtocolC.VerifiedReplay.checkDed (.apply 0 0 :: e11_obs1_dag) = none := rfl",
            "",
            "end ProtocolC.CompiledE11Phase18To20CoresRW",
            "",
            "-- Pure-kernel axiom audit: MUST be ⊆ {propext, Classical.choice, Quot.sound}",
        ]
    )
    # Audit key kernel exports across all 4 imported modules AND all top-level Phase 18-20 exports
    m_top.append("#print axioms ProtocolC.E11Phase18To20KernelFast.analyzeDed_implies_checkDed")
    m_top.append("#print axioms ProtocolC.E11Phase18To20KernelFast.analyzeDed_implies_dagArithInd")
    m_top.append("#print axioms ProtocolC.E11Phase18To20KernelFast.analyzeDed_implies_checkLinesNoShadow")
    for k in p18_leaf_keys:
        m_top.append(f"#print axioms ProtocolC.E11Phase18NodesRW.{k}_rwProof_via_noShadowBridge")
    for k in p19_node_keys:
        m_top.append(f"#print axioms ProtocolC.E11Phase19NodesRW.{k}_rwProof_via_noShadowBridge")
    for k in p20_node_keys:
        m_top.append(f"#print axioms ProtocolC.E11Phase20NodesRW.{k}_rwProof_via_noShadowBridge")
    axiom_exports.extend(["e11_phase18_to_20_all_cores_certified_rw", "neg_e11_obs1_tampered_rejected"])
    for ex in axiom_exports:
        m_top.append(f"#print axioms ProtocolC.CompiledE11Phase18To20CoresRW.{ex}")

    modules = {
        "E11Phase18To20KernelFast.lean": "\n".join(m_base) + "\n",
        "E11Phase18NodesRW.lean": "\n".join(m_p18) + "\n",
        "E11Phase19NodesRW.lean": "\n".join(m_p19) + "\n",
        "E11Phase20NodesRW.lean": "\n".join(m_p20) + "\n",
        "CompiledE11Phase18To20CoresRW.lean": "\n".join(m_top) + "\n",
    }
    return modules, len(pool.term_defs), len(pool.form_defs)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Export real E11 Phase 18-20 pure counted-PA cores (P18-1, P19-1, P20-1) to Lean 4."
    )
    parser.add_argument(
        "--out-dir",
        default=None,
        help="Output ProtocolC directory (defaults to ProtocolC/ inside protocol_c_lean).",
    )
    args = parser.parse_args()
    paths = discover_paths()
    out_dir = Path(args.out_dir).resolve() if args.out_dir else paths["protocol_c_lean"] / "ProtocolC"
    data = build_shared_phase18_to_20_nodes(paths)
    modules, n_tdefs, n_fdefs = render_lean_modules(data)
    mod_stats = {}
    for fname, content in modules.items():
        fpath = out_dir / fname
        fpath.write_text(content, encoding="utf-8", newline="\n")
        mod_stats[fname] = {"lines": content.count("\n"), "bytes": len(content.encode("utf-8"))}

    summary = {
        "modules": mod_stats,
        "pool_term_defs": n_tdefs,
        "pool_form_defs": n_fdefs,
        "unique_nodes": len(data["all_order"]),
        "total_nonjoin_ded_lines": sum(len(data["nodes"][k]["ded"].lines) for k in data["all_order"] if not data["nodes"][k].get("is_conj2")),
        "cutdags": {
            cid: {
                "title": cd["title"],
                "orig_lines": cd["orig_lines"],
                "cut_nodes": len(cd["order"]),
                "sha256": cd["sha256"],
                "ascii_len": cd["ascii_len"],
                "total_cap": cd["total_cap"],
                "cap_exp": cd["cap_exp"],
            }
            for cid, cd in data["cutdags"].items()
        },
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
