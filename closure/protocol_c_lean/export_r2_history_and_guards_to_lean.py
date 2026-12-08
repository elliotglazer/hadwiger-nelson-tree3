"""Repo-portable untrusted exporter compiling the second half of real R2 Phase 21-22
pure-PA zero-shadowing proof cores (`V1b`, `U1b`, `U1c`) into kernel-checked Lean 4
certificates (`ProtocolC/CompiledR2HistoryAndGuardsRW.lean`).

TRUST BOUNDARY:
  This Python script is COMPLETELY UNTRUSTED. It invokes the R2 Phase 21-22 pure-PA
  proof builders, cross-checks their canonical SHA-256 digests and ASCII lengths
  against the Phase 21-22 receipt JSONs, and emits pure Lean 4 data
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


def insert_assump_py(p: tuple[int, tuple], xs: list[tuple[int, tuple]]) -> list[tuple[int, tuple]]:
    for i, _ in xs:
        if i == p[0]:
            return xs
    return [p] + xs


def merge_assumps_py(xs: list[tuple[int, tuple]], ys: list[tuple[int, tuple]]) -> list[tuple[int, tuple]]:
    acc = ys
    for x in reversed(xs):
        acc = insert_assump_py(x, acc)
    return acc


def erase_assump_py(idx: int, xs: list[tuple[int, tuple]]) -> list[tuple[int, tuple]]:
    return [p for p in xs if p[0] != idx]


def predict_line_stats(ded) -> dict:
    """Predict exact `CertifiedShardCompilation.LineStats` (`nodes`, `ctxWidth`, `maxWidth`)
    AND exact per-line `VerifiedReplay.CheckedLine.assumps` lists for chunked kernel replay."""
    stats: list[tuple[int, int, int]] = []
    assumps_list: list[list[tuple[int, tuple]]] = []
    lines = ded.lines
    for idx, ln in enumerate(lines):
        rule = ln.rule
        p = ln.parents
        d = ln.data
        f_len = tc_ascii_len(ln.formula)

        def mk(nodes: int, ctx_w: int, extra_w: int) -> tuple[int, int, int]:
            return (nodes, ctx_w, max(ctx_w, max(f_len, extra_w)))

        if rule == "hyp":
            st = mk(1, tc_nnf_len(d[0], False) + 2, 0)
            asmp = [(idx, d[0])]
        elif rule == "reflex":
            st = mk(1, 2, tc_term_len(d[0]))
            asmp = []
        elif rule == "barNatPi11":
            st = mk(1, 2, 0)
            asmp = []
        elif rule == "comp":
            st = mk(1, 2, max(d[0][1], max(tc_ascii_len(d[1]), d[2][1])))
            asmp = []
        elif rule in ("addzero", "addsucc", "mulzero", "mulsucc", "succinj", "succnonzero", "em"):
            st = mk(1, 2, 0)
            asmp = []
        elif rule == "spec":
            sp = stats[p[0]]
            p_len = tc_ascii_len(lines[p[0]].formula)
            arg = d[0]
            arg_w = arg[1] if arg[0] == "V" else tc_term_len(arg)
            st = mk(1 + sp[0], sp[1], max(p_len, max(arg_w, sp[2])))
            asmp = assumps_list[p[0]]
        elif rule == "gen":
            sp = stats[p[0]]
            st = mk(1 + sp[0], sp[1], max(d[0][1], sp[2]))
            asmp = assumps_list[p[0]]
        elif rule == "intro":
            sb = stats[p[1]]
            st = mk(1 + sb[0], sb[1], sb[2])
            asmp = erase_assump_py(p[0], assumps_list[p[1]])
        elif rule == "both":
            sa, sb = stats[p[0]], stats[p[1]]
            st = mk(1 + sa[0] + sb[0], sa[1] + sb[1], max(sa[2], sb[2]))
            asmp = merge_assumps_py(assumps_list[p[0]], assumps_list[p[1]])
        elif rule in ("left", "right"):
            sp = stats[p[0]]
            p_len = tc_ascii_len(lines[p[0]].formula)
            st = mk(1 + sp[0], sp[1], max(p_len, sp[2]))
            asmp = assumps_list[p[0]]
        elif rule == "apply":
            si, sp = stats[p[0]], stats[p[1]]
            i_len = tc_ascii_len(lines[p[0]].formula)
            st = mk(1 + si[0] + sp[0], si[1] + sp[1], max(i_len, max(si[2], sp[2])))
            asmp = merge_assumps_py(assumps_list[p[0]], assumps_list[p[1]])
        elif rule in ("orleft", "orright"):
            sp = stats[p[0]]
            st = mk(1 + sp[0], sp[1], sp[2])
            asmp = assumps_list[p[0]]
        elif rule == "cases":
            s0, s1, s2 = stats[p[0]], stats[p[2]], stats[p[4]]
            o_len = tc_ascii_len(lines[p[0]].formula)
            st = mk(
                1 + s0[0] + s1[0] + s2[0],
                s0[1] + s1[1] + s2[1],
                max(o_len, max(s0[2], max(s1[2], s2[2]))),
            )
            asmp = merge_assumps_py(
                assumps_list[p[0]],
                merge_assumps_py(
                    erase_assump_py(p[1], assumps_list[p[2]]),
                    erase_assump_py(p[3], assumps_list[p[4]]),
                ),
            )
        elif rule == "notintro":
            s1, s2 = stats[p[1]], stats[p[2]]
            p_len = tc_ascii_len(lines[p[1]].formula)
            st = mk(1 + s1[0] + s2[0], s1[1] + s2[1], max(p_len, max(s1[2], s2[2])))
            asmp = erase_assump_py(p[0], merge_assumps_py(assumps_list[p[1]], assumps_list[p[2]]))
        elif rule == "explode":
            s1, s2 = stats[p[0]], stats[p[1]]
            p_len = tc_ascii_len(lines[p[0]].formula)
            st = mk(1 + s1[0] + s2[0], s1[1] + s2[1], max(p_len, max(s1[2], s2[2])))
            asmp = merge_assumps_py(assumps_list[p[0]], assumps_list[p[1]])
        elif rule == "sym":
            sp = stats[p[0]]
            lf = lines[p[0]].formula
            assert lf[0] == "="
            extra = max(tc_term_len(lf[1]), max(tc_term_len(lf[2]), sp[2]))
            st = mk(1 + sp[0], sp[1], extra)
            asmp = assumps_list[p[0]]
        elif rule == "trans":
            sa, sb = stats[p[0]], stats[p[1]]
            la, lb = lines[p[0]].formula, lines[p[1]].formula
            assert la[0] == "=" and lb[0] == "="
            extra = max(
                tc_term_len(la[1]),
                max(tc_term_len(la[2]), max(tc_term_len(lb[2]), max(sa[2], sb[2]))),
            )
            st = mk(1 + sa[0] + sb[0], sa[1] + sb[1], extra)
            asmp = merge_assumps_py(assumps_list[p[0]], assumps_list[p[1]])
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
            asmp = assumps_list[p[0]]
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
            asmp = merge_assumps_py(assumps_list[p[0]], assumps_list[p[1]])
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
            asmp = merge_assumps_py(assumps_list[p[0]], assumps_list[p[1]])
        elif rule == "witness":
            sp = stats[p[0]]
            b, _mat, val = d
            w_val = val[1] if b[0] == "V" else tc_term_len(val)
            st = mk(1 + sp[0], sp[1], max(w_val, sp[2]))
            asmp = assumps_list[p[0]]
        elif rule == "open":
            s1, s2 = stats[p[0]], stats[p[2]]
            e_len = tc_ascii_len(lines[p[0]].formula)
            eig = d[0][1]
            st = mk(1 + s1[0] + s2[0], s1[1] + s2[1], max(eig, max(e_len, max(s1[2], s2[2]))))
            asmp = merge_assumps_py(assumps_list[p[0]], erase_assump_py(p[1], assumps_list[p[2]]))
        else:
            raise ValueError(f"Unsupported rule: {rule}")
        stats.append(st)
        assumps_list.append(asmp)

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
        "per_line_stats": stats,
        "per_line_assumps": assumps_list,
    }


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
        if tag == "s":
            # Build succ^k(base) in pure constructor form, interning only every 16 steps
            # (and the top of any reused chain). Zero `Nat.rec` overhead in Lean's kernel,
            # and ~16x fewer `private def`s than per-step interning!
            chain: list[tuple] = []
            cur = t
            while cur[0] == "s" and cur not in self.term_names:
                chain.append(cur)
                cur = cur[1]
            acc = self.emit_term(cur, depth + 1)
            chunk = 0
            for idx_c, node in enumerate(reversed(chain)):
                acc = f"(.succ {acc})"
                chunk += 1
                is_last = (idx_c + 1 == len(chain))
                if chunk >= 16 or (is_last and self.term_counts[node] >= 2 and ast_size(node) >= 6):
                    name = f"{self.prefix}_t{len(self.term_defs)}"
                    self.term_defs.append((name, acc))
                    self.term_names[node] = name
                    acc = name
                    chunk = 0
            return acc
        must_intern = (
            (self.term_counts[t] >= 2 and ast_size(t) >= 6)
            or (ast_size(t) >= self.size_threshold)
            or (depth >= self.depth_limit)
        )
        next_d = 0 if must_intern else depth + 1
        if tag == "+":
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


def emit_btree_of_formula(f: tuple) -> str:
    """Exact Python mirror of `CheckDedNoShadowBridge.BTree.ofFormula`."""
    tag = f[0]
    if tag in ("=", "m"):
        return ".atom"
    if tag == "!":
        return emit_btree_of_formula(f[1])
    if tag in ("&", "|", ">"):
        return f"(.bin {emit_btree_of_formula(f[1])} {emit_btree_of_formula(f[2])})"
    if tag in ("A", "E"):
        b = f[1]
        ctor = ".bindN" if b[0] == "v" else ".bindS"
        return f"({ctor} {b[1]} {emit_btree_of_formula(f[2])})"
    raise ValueError(f"Unknown formula for BTree: {f!r}")


# Exact Python mirror of `VerifiedReplay.PTree` (depth = 20) with structural sharing
PTREE_EMPTY = None  # represents `.empty`; non-empty node is `(val_or_None, left, right)`


def ptree_set_aux(fuel: int, node, i: int, val: str):
    if fuel == 0:
        if node is PTREE_EMPTY:
            return (val, PTREE_EMPTY, PTREE_EMPTY)
        return (val, node[1], node[2])
    if node is PTREE_EMPTY:
        if i == 0:
            return (val, PTREE_EMPTY, PTREE_EMPTY)
        if i % 2 == 1:
            return (None, ptree_set_aux(fuel - 1, PTREE_EMPTY, i // 2, val), PTREE_EMPTY)
        return (None, PTREE_EMPTY, ptree_set_aux(fuel - 1, PTREE_EMPTY, (i - 1) // 2, val))
    v, l, r = node
    if i == 0:
        return (val, l, r)
    if i % 2 == 1:
        return (v, ptree_set_aux(fuel - 1, l, i // 2, val), r)
    return (v, l, ptree_set_aux(fuel - 1, r, (i - 1) // 2, val))


def ptree_set(node, i: int, val: str):
    return ptree_set_aux(20, node, i, val)


class PTreeEmitter:
    """Emits persistent `VerifiedReplay.PTree` snapshots with maximal subtree sharing so
    each incremental checkpoint only introduces `O(chunk_size * log N)` new `private def`s
    and Lean's kernel checks unmodified subtrees by `O(1)` constant identity!"""

    def __init__(self, prefix: str, ty_name: str):
        self.prefix = prefix
        self.ty_name = ty_name
        self.names: dict[object, str] = {}
        self.defs: list[tuple[str, str]] = []

    def emit(self, node, force_def: bool = False) -> str:
        if node is PTREE_EMPTY:
            return ".empty"
        if node in self.names:
            return self.names[node]
        v, l, r = node
        v_str = f"(some {v})" if v is not None else "none"
        l_str = self.emit(l, force_def=False)
        r_str = self.emit(r, force_def=False)
        expr = f"(.node {v_str} {l_str} {r_str})"
        # Intern every non-leaf or forced node so snapshots share subtrees identically
        if force_def or l is not PTREE_EMPTY or r is not PTREE_EMPTY:
            name = f"{self.prefix}_{len(self.defs)}"
            self.defs.append((name, expr))
            self.names[node] = name
            return name
        return expr


def load_expected_receipt_hashes(r2_dir: Path) -> dict[str, tuple[str, int]]:
    expected: dict[str, tuple[str, int]] = {}
    p21 = json.loads((r2_dir / "r2_b6_phase21_all_heads_noshadow_receipt.json").read_text(encoding="utf-8"))
    for entry in p21["pure_pa_noshadow_cores_U1a_to_U1f"]:
        expected[entry["name"]] = (entry["formula_sha256"], int(entry["formula_ascii_len"]))
    p22 = json.loads((r2_dir / "r2_b6_phase22_rw_certified_ports_and_finebox_splice_receipt.json").read_text(encoding="utf-8"))
    for entry in p22["pure_pa_noshadow_cores_V1a_V1b"]:
        expected[entry["name"]] = (entry["formula_sha256"], int(entry["formula_ascii_len"]))
    return expected


def export_cores(selected: list[str], out_path: Path, chunk_size: int = 0) -> list[dict]:
    paths = discover_paths()
    r2_dir = paths["r2_b6_cap_rows"]
    sys.path.insert(0, str(r2_dir))

    import prove_b6_phase21_all_heads_noshadow_and_rw_ports as p21
    import prove_b6_phase22_rw_certified_ports_and_finebox_splice as p22
    from tree3_recurrence_proof import encode

    builders = {
        "v1b": ("V1b_noshadow_rank30_discrepancy_5cols_guards", p22.prove_v1b_noshadow_rank30_discrepancy_5cols_guards),
        "u1b": ("U1b_noshadow_rslot_sbody_step_part_rlen", p21.prove_u1b_noshadow_rslot_sbody_step_part_rlen),
        "u1c": ("U1c_noshadow_install_11_banks_onto_V_ext_12eq", p21.prove_u1c_noshadow_install_11_banks_onto_V_ext_12eq),
    }

    expected = load_expected_receipt_hashes(r2_dir)
    pool = LeanAstPool(prefix="r2hg")
    records: list[dict] = []

    built: list[tuple[str, str, object, str, int, dict]] = []
    for key in selected:
        full_name, fn = builders[key]
        ded = fn()
        last = ded.lines[-1]
        assert not last.assumptions, f"{full_name} has open assumptions!"
        concl = last.formula
        enc = encode(concl)
        sha = hashlib.sha256(enc.encode("ascii")).hexdigest()
        exp_sha, exp_len = expected[full_name]
        assert sha == exp_sha, f"SHA-256 mismatch on {full_name}: {sha} != {exp_sha}"
        assert len(enc) == exp_len, f"ASCII length mismatch on {full_name}: {len(enc)} != {exp_len}"
        assert tc_ascii_len(concl) == exp_len, f"tc_ascii_len mismatch on {full_name}: {tc_ascii_len(concl)} != {exp_len}"

        st = predict_line_stats(ded)
        for ln in ded.lines:
            pool.count_step(ln.rule, ln.data)
        # Count formulas for checkpointed prefix lines (all lines except the last chunk)
        n_lines = len(ded.lines)
        if chunk_size > 0 and n_lines > chunk_size:
            last_start = ((n_lines - 1) // chunk_size) * chunk_size
            for i in range(last_start):
                pool.count_formula(ded.lines[i].formula)
                for _ai, af in st["per_line_assumps"][i]:
                    pool.count_formula(af)
        pool.count_formula(concl)
        built.append((key, full_name, ded, sha, exp_len, st))

    rendered_shards: list[tuple[str, str, list[str], list[str], list[str], list[str], str, str, int, dict]] = []
    for key, full_name, ded, sha, ascii_len, st in built:
        steps_str = [pool.emit_step(ln.rule, ln.parents, ln.data) for ln in ded.lines]
        n_lines = len(ded.lines)
        cl_strs: list[str] = []
        st_strs: list[str] = []
        bt_strs: list[str] = []
        if chunk_size > 0 and n_lines > chunk_size:
            last_start = ((n_lines - 1) // chunk_size) * chunk_size
            for i in range(last_start):
                ln = ded.lines[i]
                f_expr = pool.emit_formula(ln.formula)
                a_items = ", ".join(f"({ai}, {pool.emit_formula(af)})" for ai, af in st["per_line_assumps"][i])
                is_h = "true" if ln.rule == "hyp" else "false"
                cl_strs.append(f"⟨{f_expr}, [{a_items}], {is_h}⟩")
                sn, sc, sm = st["per_line_stats"][i]
                st_strs.append(f"⟨{sn}, {sc}, {sm}, true⟩")
                bt_strs.append(emit_btree_of_formula(ln.formula))
        target_str = pool.emit_formula(ded.lines[-1].formula)
        rendered_shards.append((key, full_name, steps_str, cl_strs, st_strs, bt_strs, target_str, sha, ascii_len, st))
        records.append({
            "key": key,
            "name": full_name,
            "lines": n_lines,
            "formula_sha256": sha,
            "formula_ascii_len": ascii_len,
            "stats": {k: st[k] for k in ("nodes", "ctxWidth", "maxWidth", "cap", "s_exp", "w_exp", "cap_exp")},
        })

    out: list[str] = [
        "/-",
        "  Protocol C (`CP-R2-HISTORY-GUARDS-RW`): Kernel-Compiled Real R2 Phase 21-22",
        "  Zero-Shadowing History & Guard Proof Cores into `checkDomain`-Certified",
        "  `TargetCalculus.RWProof`s Below `tower 5 < tower 1000`",
        "  ==============================================================================",
        "  Generated by `export_r2_history_and_guards_to_lean.py` (untrusted exporter);",
        "  ALL verification executes strictly inside Lean `4.30.0-rc2`'s kernel",
        "  (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`,",
        "  ZERO custom axioms).",
        "",
        "  Zero overlap with `ProtocolC.CompiledR2CoreShardsRW` (`U1f`, `V1a`, `W1a`, `U1e`).",
        "  Covers the complementary R2 Phase 21-22 zero-shadowing guard & history cores:",
        "    - `V1b_noshadow_rank30_discrepancy_5cols_guards` (all 50 numeral guards)",
        "    - `U1b_noshadow_rslot_sbody_step_part_rlen` (history rslot/sbody/step/part/rlen)",
        "    - `U1c_noshadow_install_11_banks_onto_V_ext_12eq` (11-bank `V_ext` installation)",
        "",
        "  Each embedded R2 pure-PA proof core is independently verified inside Lean's kernel for:",
        "    1. Exact `VerifiedReplay.checkDed dag = some target` (`by rfl`),",
        "    2. Exact arithmetic-induction admissibility `dagArithInd dag = true` (`by rfl`),",
        "    3. Exact closedness `target.isClosed = true` and canonical `TargetCalculus.asciiLen`",
        "       matching the Phase 21-22 receipt JSONs bit-for-bit (`by rfl`),",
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
        "namespace ProtocolC.CompiledR2HistoryAndGuardsRW",
        "",
        "open ProtocolC.TargetCalculus",
        "open ProtocolC.VerifiedReplay",
        "open ProtocolC.NatDedToRWCompiler",
        "open ProtocolC.ReceiptComposition",
        "open ProtocolC.CheckDedNoShadowBridge",
        "open ProtocolC.CertifiedShardCompilation",
        "",
        "/-! ## Section 0. Zero-Allocation `analyzeDedFast` Equivalence & Single-Pass Bridges -/",
        "",
        "private def vrTermLen : ProtocolC.VerifiedReplay.Term → Nat",
        "  | .zero => 1",
        "  | .var i => i + 2",
        "  | .succ t => 1 + vrTermLen t",
        "  | .add a b => 1 + vrTermLen a + vrTermLen b",
        "  | .mul a b => 1 + vrTermLen a + vrTermLen b",
        "",
        "private theorem vrTermLen_eq (t : ProtocolC.VerifiedReplay.Term) :",
        "    vrTermLen t = termLen (vrTermToTC t) := by",
        "  induction t with",
        "  | zero => rfl",
        "  | var _ => rfl",
        "  | succ _ ih => simp [vrTermLen, vrTermToTC, termLen, ih]",
        "  | add _ _ iha ihb | mul _ _ iha ihb => simp [vrTermLen, vrTermToTC, termLen, iha, ihb]",
        "",
        "private def vrAsciiLen : ProtocolC.VerifiedReplay.Formula → Nat",
        "  | .eq a b => 1 + vrTermLen a + vrTermLen b",
        "  | .mem a X => 1 + vrTermLen a + (X + 2)",
        "  | .not p => 1 + vrAsciiLen p",
        "  | .and p q => 1 + vrAsciiLen p + vrAsciiLen q",
        "  | .or p q => 1 + vrAsciiLen p + vrAsciiLen q",
        "  | .imp p q => 1 + vrAsciiLen p + vrAsciiLen q",
        "  | .allN x p => 1 + (x + 2) + vrAsciiLen p",
        "  | .exN x p => 1 + (x + 2) + vrAsciiLen p",
        "  | .allS X p => 1 + (X + 2) + vrAsciiLen p",
        "  | .exS X p => 1 + (X + 2) + vrAsciiLen p",
        "",
        "private theorem vrAsciiLen_eq (f : ProtocolC.VerifiedReplay.Formula) :",
        "    vrAsciiLen f = asciiLen (vrFormToTC f) := by",
        "  induction f with",
        "  | eq _ _ | mem _ _ => simp [vrAsciiLen, vrFormToTC, asciiLen, vrTermLen_eq]",
        "  | not _ ih => simp [vrAsciiLen, vrFormToTC, asciiLen, ih]",
        "  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>",
        "      simp [vrAsciiLen, vrFormToTC, asciiLen, iha, ihb]",
        "  | allN _ _ ih | exN _ _ ih | allS _ _ ih | exS _ _ ih =>",
        "      simp [vrAsciiLen, vrFormToTC, asciiLen, ih]",
        "",
        "private def vrNnfLen : ProtocolC.VerifiedReplay.Formula → Polarity → Nat",
        "  | .eq a b, .pos => 1 + vrTermLen a + vrTermLen b",
        "  | .eq a b, .neg => 2 + vrTermLen a + vrTermLen b",
        "  | .mem a X, .pos => 1 + vrTermLen a + (X + 2)",
        "  | .mem a X, .neg => 2 + vrTermLen a + (X + 2)",
        "  | .not f, p => vrNnfLen f p.flip",
        "  | .and a b, p => 1 + vrNnfLen a p + vrNnfLen b p",
        "  | .or a b, p => 1 + vrNnfLen a p + vrNnfLen b p",
        "  | .imp a b, p => 1 + vrNnfLen a p.flip + vrNnfLen b p",
        "  | .allN x a, p => 1 + (x + 2) + vrNnfLen a p",
        "  | .exN x a, p => 1 + (x + 2) + vrNnfLen a p",
        "  | .allS X a, p => 1 + (X + 2) + vrNnfLen a p",
        "  | .exS X a, p => 1 + (X + 2) + vrNnfLen a p",
        "",
        "private theorem vrNnfLen_eq (f : ProtocolC.VerifiedReplay.Formula) (p : Polarity) :",
        "    vrNnfLen f p = nnfLen (nnf (vrFormToTC f) p) := by",
        "  induction f generalizing p with",
        "  | eq _ _ | mem _ _ => cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, vrTermLen_eq]",
        "  | not _ ih => exact ih p.flip",
        "  | and _ _ iha ihb | or _ _ iha ihb =>",
        "      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, iha, ihb]",
        "  | imp _ _ iha ihb =>",
        "      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, Polarity.flip, iha, ihb]",
        "  | allN _ _ ih | exN _ _ ih | allS _ _ ih | exS _ _ ih =>",
        "      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, ih]",
        "",
        "private def vrTermLenSubst (x valLen : Nat) : ProtocolC.VerifiedReplay.Term → Nat",
        "  | .zero => 1",
        "  | .var y => if y == x then valLen else y + 2",
        "  | .succ t => 1 + vrTermLenSubst x valLen t",
        "  | .add a b => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b",
        "  | .mul a b => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b",
        "",
        "private theorem vrTermLenSubst_eq (x : Nat) (val : ProtocolC.TargetCalculus.Term)",
        "    (t : ProtocolC.VerifiedReplay.Term) :",
        "    vrTermLenSubst x (termLen val) t = termLen (substTerm x val (vrTermToTC t)) := by",
        "  induction t with",
        "  | zero => rfl",
        "  | var y =>",
        "      simp only [vrTermLenSubst, vrTermToTC, substTerm]",
        "      by_cases h : y = x",
        "      · subst h; simp",
        "      · simp [h, termLen]",
        "  | succ _ ih => simp [vrTermLenSubst, vrTermToTC, substTerm, termLen, ih]",
        "  | add _ _ iha ihb | mul _ _ iha ihb =>",
        "      simp [vrTermLenSubst, vrTermToTC, substTerm, termLen, iha, ihb]",
        "",
        "private def vrNnfLenSubst (x valLen : Nat) : ProtocolC.VerifiedReplay.Formula → Polarity → Nat",
        "  | .eq a b, .pos => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b",
        "  | .eq a b, .neg => 2 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b",
        "  | .mem a X, .pos => 1 + vrTermLenSubst x valLen a + (X + 2)",
        "  | .mem a X, .neg => 2 + vrTermLenSubst x valLen a + (X + 2)",
        "  | .not f, p => vrNnfLenSubst x valLen f p.flip",
        "  | .and a b, p => 1 + vrNnfLenSubst x valLen a p + vrNnfLenSubst x valLen b p",
        "  | .or a b, p => 1 + vrNnfLenSubst x valLen a p + vrNnfLenSubst x valLen b p",
        "  | .imp a b, p => 1 + vrNnfLenSubst x valLen a p.flip + vrNnfLenSubst x valLen b p",
        "  | .allN y a, p => 1 + (y + 2) + (if y == x then vrNnfLen a p else vrNnfLenSubst x valLen a p)",
        "  | .exN y a, p => 1 + (y + 2) + (if y == x then vrNnfLen a p else vrNnfLenSubst x valLen a p)",
        "  | .allS X a, p => 1 + (X + 2) + vrNnfLenSubst x valLen a p",
        "  | .exS X a, p => 1 + (X + 2) + vrNnfLenSubst x valLen a p",
        "",
        "private theorem vrNnfLenSubst_eq (x : Nat) (val : ProtocolC.TargetCalculus.Term)",
        "    (f : ProtocolC.VerifiedReplay.Formula) (p : Polarity) :",
        "    vrNnfLenSubst x (termLen val) f p = nnfLen (substNNF x val (nnf (vrFormToTC f) p)) := by",
        "  induction f generalizing p with",
        "  | eq _ _ | mem _ _ =>",
        "      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, vrTermLenSubst_eq]",
        "  | not _ ih => exact ih p.flip",
        "  | and _ _ iha ihb | or _ _ iha ihb =>",
        "      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, iha, ihb]",
        "  | imp _ _ iha ihb =>",
        "      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, Polarity.flip, iha, ihb]",
        "  | allN y _ ih | exN y _ ih =>",
        "      cases p <;> (",
        "        simp only [vrNnfLenSubst, vrFormToTC, nnf, substNNF]",
        "        by_cases h : y = x",
        "        · subst h; simp [vrNnfLen_eq, nnfLen]",
        "        · simp [h, ih, nnfLen])",
        "  | allS _ _ ih | exS _ _ ih =>",
        "      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, ih]",
        "",
        "private def getStatsFast (stats : ProtocolC.VerifiedReplay.PTree LineStats) (i : Nat) : LineStats :=",
        "  match stats.get i with",
        "  | some st => st",
        "  | none => ⟨1, 0, 0, true⟩",
        "",
        "private def stepExtraNoShadowFast : ProtocolC.VerifiedReplay.DedStep → Bool",
        "  | .subst _ _ _ tmpl => vrFormNoShadow tmpl",
        "  | _ => true",
        "",
        "private def analyzeStepFast",
        "    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)",
        "    (stats : ProtocolC.VerifiedReplay.PTree LineStats)",
        "    (s : ProtocolC.VerifiedReplay.DedStep)",
        "    (cl : ProtocolC.VerifiedReplay.CheckedLine)",
        "    (allNS : Bool) : LineStats :=",
        "  let fLen := vrAsciiLen cl.formula",
        "  let ns' := allNS && vrFormNoShadow cl.formula && stepExtraNoShadowFast s",
        "  let mk (nodes ctxW extraW : Nat) : LineStats :=",
        "    ⟨nodes, ctxW, max ctxW (max fLen extraW), ns'⟩",
        "  match s with",
        "  | .hyp f => mk 1 (vrNnfLen f .neg + 2) 0",
        "  | .reflex t => mk 1 2 (vrTermLen t)",
        "  | .barNatPi11 _ _ _ _ _ => mk 1 2 0",
        "  | .comp x m U => mk 1 2 (max x (max (vrAsciiLen m) U))",
        "  | .addzero | .addsucc | .mulzero | .mulsucc | .succinj | .succnonzero | .em _ => mk 1 2 0",
        "  | .specN p t =>",
        "      let sp := getStatsFast stats p",
        "      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0",
        "      mk (1 + sp.nodes) sp.ctxWidth (max pLen (max (vrTermLen t) sp.maxWidth))",
        "  | .specS p Y =>",
        "      let sp := getStatsFast stats p",
        "      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0",
        "      mk (1 + sp.nodes) sp.ctxWidth (max pLen (max Y sp.maxWidth))",
        "  | .genN p x =>",
        "      let sp := getStatsFast stats p",
        "      mk (1 + sp.nodes) sp.ctxWidth (max x sp.maxWidth)",
        "  | .genS p X =>",
        "      let sp := getStatsFast stats p",
        "      mk (1 + sp.nodes) sp.ctxWidth (max X sp.maxWidth)",
        "  | .intro _ pB =>",
        "      let sB := getStatsFast stats pB",
        "      mk (1 + sB.nodes) sB.ctxWidth sB.maxWidth",
        "  | .both pA pB =>",
        "      let sA := getStatsFast stats pA; let sB := getStatsFast stats pB",
        "      mk (1 + sA.nodes + sB.nodes) (sA.ctxWidth + sB.ctxWidth) (max sA.maxWidth sB.maxWidth)",
        "  | .left p | .right p =>",
        "      let sp := getStatsFast stats p",
        "      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0",
        "      mk (1 + sp.nodes) sp.ctxWidth (max pLen sp.maxWidth)",
        "  | .apply pI pP =>",
        "      let sI := getStatsFast stats pI; let sP := getStatsFast stats pP",
        "      let iLen := match store.get pI with | some lI => vrAsciiLen lI.formula | none => 0",
        "      mk (1 + sI.nodes + sP.nodes) (sI.ctxWidth + sP.ctxWidth) (max iLen (max sI.maxWidth sP.maxWidth))",
        "  | .orleft p _ | .orright p _ =>",
        "      let sp := getStatsFast stats p",
        "      mk (1 + sp.nodes) sp.ctxWidth sp.maxWidth",
        "  | .cases pOr _ pRL _ pRR =>",
        "      let s0 := getStatsFast stats pOr; let s1 := getStatsFast stats pRL; let s2 := getStatsFast stats pRR",
        "      let oLen := match store.get pOr with | some l0 => vrAsciiLen l0.formula | none => 0",
        "      mk (1 + s0.nodes + s1.nodes + s2.nodes) (s0.ctxWidth + s1.ctxWidth + s2.ctxWidth)",
        "         (max oLen (max s0.maxWidth (max s1.maxWidth s2.maxWidth)))",
        "  | .notintro _ pP pN | .explode pP pN _ =>",
        "      let s1 := getStatsFast stats pP; let s2 := getStatsFast stats pN",
        "      let pLen := match store.get pP with | some lP => vrAsciiLen lP.formula | none => 0",
        "      mk (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) (max pLen (max s1.maxWidth s2.maxWidth))",
        "  | .sym p =>",
        "      let sp := getStatsFast stats p",
        "      mk (1 + sp.nodes) sp.ctxWidth",
        "        (match store.get p with",
        "         | some lp => match lp.formula with",
        "             | .eq a b => max (vrTermLen a) (max (vrTermLen b) sp.maxWidth)",
        "             | _ => sp.maxWidth",
        "         | none => sp.maxWidth)",
        "  | .trans pA pB =>",
        "      let sA := getStatsFast stats pA; let sB := getStatsFast stats pB",
        "      mk (1 + sA.nodes + sB.nodes) (sA.ctxWidth + sB.ctxWidth)",
        "        (match store.get pA, store.get pB with",
        "         | some lA, some lB => match lA.formula, lB.formula with",
        "             | .eq r s, .eq _ t =>",
        "                 max (vrTermLen r) (max (vrTermLen s) (max (vrTermLen t) (max sA.maxWidth sB.maxWidth)))",
        "             | _, _ => max sA.maxWidth sB.maxWidth",
        "         | _, _ => max sA.maxWidth sB.maxWidth)",
        "  | .cong pEq x tmpl =>",
        "      let sE := getStatsFast stats pEq",
        "      mk (1 + sE.nodes) sE.ctxWidth",
        "        (match store.get pEq with",
        "         | some lE => match lE.formula with",
        "             | .eq s t => max x (max (vrTermLen s) (max (vrTermLen t) (max (vrTermLen tmpl) sE.maxWidth)))",
        "             | _ => sE.maxWidth",
        "         | none => sE.maxWidth)",
        "  | .subst pEq pP x tmpl =>",
        "      let sE := getStatsFast stats pEq; let sP := getStatsFast stats pP",
        "      mk (1 + sE.nodes + sP.nodes) (sE.ctxWidth + sP.ctxWidth)",
        "        (match store.get pEq, store.get pP with",
        "         | some lE, some lP => match lE.formula with",
        "             | .eq s t =>",
        "                 max x (max (vrTermLen s) (max (vrTermLen t)",
        "                   (max (vrAsciiLen tmpl) (max (vrAsciiLen lP.formula) (max sE.maxWidth sP.maxWidth)))))",
        "             | _ => max sE.maxWidth sP.maxWidth",
        "         | _, _ => max sE.maxWidth sP.maxWidth)",
        "  | .ind pB pS x matrix =>",
        "      let sB := getStatsFast stats pB; let sS := getStatsFast stats pS",
        "      let extra := max x (max (vrAsciiLen matrix)",
        "        (max (vrNnfLenSubst x 1 matrix .pos)",
        "          (max (vrNnfLenSubst x (x + 3) matrix .pos) (max sB.maxWidth sS.maxWidth))))",
        "      mk (1 + sB.nodes + sS.nodes) (sB.ctxWidth + sS.ctxWidth) extra",
        "  | .witnessN p _ _ t =>",
        "      let sp := getStatsFast stats p",
        "      mk (1 + sp.nodes) sp.ctxWidth (max (vrTermLen t) sp.maxWidth)",
        "  | .witnessS p _ _ Y =>",
        "      let sp := getStatsFast stats p",
        "      mk (1 + sp.nodes) sp.ctxWidth (max Y sp.maxWidth)",
        "  | .openN pEx _ pC eigen | .openS pEx _ pC eigen =>",
        "      let s1 := getStatsFast stats pEx; let s2 := getStatsFast stats pC",
        "      let eLen := match store.get pEx with | some lEx => vrAsciiLen lEx.formula | none => 0",
        "      mk (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) (max eigen (max eLen (max s1.maxWidth s2.maxWidth)))",
        "",
        "private theorem analyzeStepFast_eq",
        "    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)",
        "    (stats : ProtocolC.VerifiedReplay.PTree LineStats)",
        "    (s : ProtocolC.VerifiedReplay.DedStep)",
        "    (cl : ProtocolC.VerifiedReplay.CheckedLine) (allNS : Bool) :",
        "    analyzeStepFast store stats s cl allNS = analyzeStep store stats s cl allNS := by",
        "  cases s with",
        "  | hyp f =>",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrNnfLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl",
        "  | reflex t =>",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl",
        "  | comp x m U =>",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl",
        "  | barNatPi11 _ _ _ _ _ | addzero | addsucc | mulzero | mulsucc | succinj | succnonzero | em _",
        "  | genN _ _ | genS _ _ | intro _ _ | both _ _ | orleft _ _ | orright _ _ | witnessS _ _ _ _ =>",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl",
        "  | specN p t =>",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]",
        "      cases store.get p <;> rfl",
        "  | specS p Y | left p | right p | apply p _ | cases p _ _ _ _ | notintro _ p _ | explode p _ _",
        "  | openN p _ _ _ | openS p _ _ _ =>",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]",
        "      cases store.get p <;> rfl",
        "  | sym p =>",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]",
        "      cases store.get p with",
        "      | none => rfl",
        "      | some lp => dsimp only; cases lp.formula with",
        "        | eq a b => dsimp only; simp only [vrTermLen_eq]; rfl",
        "        | _ => rfl",
        "  | trans pA pB =>",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]",
        "      cases store.get pA with",
        "      | none => rfl",
        "      | some lA =>",
        "          cases store.get pB with",
        "          | none => rfl",
        "          | some lB =>",
        "              dsimp only",
        "              cases lA.formula with",
        "              | eq r s => cases lB.formula with",
        "                | eq _ t => dsimp only; simp only [vrTermLen_eq]; rfl",
        "                | _ => rfl",
        "              | _ => rfl",
        "  | cong pEq x tmpl =>",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]",
        "      cases store.get pEq with",
        "      | none => rfl",
        "      | some lE => dsimp only; cases lE.formula with",
        "        | eq s t => rfl",
        "        | _ => rfl",
        "  | subst pEq pP x tmpl =>",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos,",
        "                 vrFormNoShadow_eq_noShadowingNNF tmpl .pos]",
        "      cases store.get pEq with",
        "      | none => rfl",
        "      | some lE =>",
        "          cases store.get pP with",
        "          | none => rfl",
        "          | some lP => dsimp only; cases lE.formula with",
        "            | eq s t => dsimp only; simp only [vrTermLen_eq]; rfl",
        "            | _ => rfl",
        "  | ind pB pS x matrix =>",
        "      have h0 : vrNnfLenSubst x 1 matrix .pos = nnfLen (substNNF x .zero (nnf (vrFormToTC matrix) .pos)) :=",
        "        vrNnfLenSubst_eq x .zero matrix .pos",
        "      have hs : vrNnfLenSubst x (x + 3) matrix .pos =",
        "          nnfLen (substNNF x (.succ (.var x)) (nnf (vrFormToTC matrix) .pos)) := by",
        "        have htl : termLen (ProtocolC.TargetCalculus.Term.succ (.var x)) = x + 3 := by simp [termLen]; omega",
        "        rw [← htl]; exact vrNnfLenSubst_eq x (.succ (.var x)) matrix .pos",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos, h0, hs]; rfl",
        "  | witnessN p _ _ t =>",
        "      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,",
        "                 vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl",
        "",
        "private def analyzeDedAuxFast",
        "    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)",
        "    (stats : ProtocolC.VerifiedReplay.PTree LineStats)",
        "    (idx : Nat) (allNS : Bool) :",
        "    List ProtocolC.VerifiedReplay.DedStep → Option (ProtocolC.VerifiedReplay.CheckedLine × LineStats)",
        "  | [] => none",
        "  | [s] =>",
        "      if idx < ProtocolC.VerifiedReplay.PTree.maxCap && stepArithInd s then",
        "        match ProtocolC.VerifiedReplay.checkStep store idx s with",
        "        | none => none",
        "        | some cl => some (cl, analyzeStepFast store stats s cl allNS)",
        "      else none",
        "  | s :: rest =>",
        "      if idx < ProtocolC.VerifiedReplay.PTree.maxCap && stepArithInd s then",
        "        match ProtocolC.VerifiedReplay.checkStep store idx s with",
        "        | none => none",
        "        | some cl =>",
        "            let st := analyzeStepFast store stats s cl allNS",
        "            analyzeDedAuxFast (store.set idx cl) (stats.set idx st) (idx + 1) st.noShadow rest",
        "      else none",
        "",
        "private theorem analyzeDedAuxFast_eq",
        "    (dag : List ProtocolC.VerifiedReplay.DedStep)",
        "    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)",
        "    (stats : ProtocolC.VerifiedReplay.PTree LineStats)",
        "    (idx : Nat) (allNS : Bool) :",
        "    analyzeDedAuxFast store stats idx allNS dag = analyzeDedAux store stats idx allNS dag := by",
        "  induction dag generalizing store stats idx allNS with",
        "  | nil => rfl",
        "  | cons s rest ih =>",
        "      cases rest with",
        "      | nil =>",
        "          simp only [analyzeDedAuxFast, analyzeDedAux]",
        "          split",
        "          · cases ProtocolC.VerifiedReplay.checkStep store idx s with",
        "            | none => rfl",
        "            | some cl => simp [analyzeStepFast_eq]",
        "          · rfl",
        "      | cons s2 rest' =>",
        "          simp only [analyzeDedAuxFast, analyzeDedAux]",
        "          split",
        "          · cases ProtocolC.VerifiedReplay.checkStep store idx s with",
        "            | none => rfl",
        "            | some cl => simp only [analyzeStepFast_eq]; exact ih _ _ _ _",
        "          · rfl",
        "",
        "private def analyzeDedFast (dag : ProtocolC.VerifiedReplay.DedDAG) :",
        "    Option (ProtocolC.VerifiedReplay.Formula × LineStats) :=",
        "  match analyzeDedAuxFast .empty .empty 0 true dag with",
        "  | some (cl, st) => if cl.assumps.isEmpty then some (cl.formula, st) else none",
        "  | none => none",
        "",
        "private theorem analyzeDedFast_eq (dag : ProtocolC.VerifiedReplay.DedDAG) :",
        "    analyzeDedFast dag = analyzeDed dag := by",
        "  simp only [analyzeDedFast, analyzeDed, analyzeDedAuxFast_eq]; rfl",
        "",
        "private def buildPTreeAux {α : Type} (t : ProtocolC.VerifiedReplay.PTree α) (idx : Nat) :",
        "    List α → ProtocolC.VerifiedReplay.PTree α",
        "  | [] => t",
        "  | x :: xs => buildPTreeAux (t.set idx x) (idx + 1) xs",
        "",
        "private def analyzeChunk",
        "    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)",
        "    (stats : ProtocolC.VerifiedReplay.PTree LineStats)",
        "    (idx : Nat) (allNS : Bool) :",
        "    List ProtocolC.VerifiedReplay.DedStep →",
        "    Option (ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine ×",
        "            ProtocolC.VerifiedReplay.PTree LineStats × Nat × Bool)",
        "  | [] => some (store, stats, idx, allNS)",
        "  | s :: rest =>",
        "      if idx < ProtocolC.VerifiedReplay.PTree.maxCap && stepArithInd s then",
        "        match ProtocolC.VerifiedReplay.checkStep store idx s with",
        "        | none => none",
        "        | some cl =>",
        "            let st := analyzeStepFast store stats s cl allNS",
        "            analyzeChunk (store.set idx cl) (stats.set idx st) (idx + 1) st.noShadow rest",
        "      else none",
        "",
        "private def checkedLineEq (a b : ProtocolC.VerifiedReplay.CheckedLine) : Bool :=",
        "  (a.formula == b.formula) && (a.assumps == b.assumps) && (a.isHyp == b.isHyp)",
        "",
        "private theorem checkedLineEq_sound {a b : ProtocolC.VerifiedReplay.CheckedLine}",
        "    (h : checkedLineEq a b = true) : a = b := by",
        "  cases a; cases b",
        "  simp only [checkedLineEq, Bool.and_eq_true, beq_iff_eq] at h",
        "  rcases h with ⟨⟨rfl, rfl⟩, rfl⟩; rfl",
        "",
        "private def checkChunkMatch",
        "    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)",
        "    (stats : ProtocolC.VerifiedReplay.PTree LineStats)",
        "    (idx : Nat) (allNS : Bool) :",
        "    List ProtocolC.VerifiedReplay.DedStep →",
        "    List ProtocolC.VerifiedReplay.CheckedLine →",
        "    List LineStats → Bool",
        "  | [], [], [] => true",
        "  | s :: rs, clExp :: rcl, stExp :: rst =>",
        "      if idx < ProtocolC.VerifiedReplay.PTree.maxCap && stepArithInd s then",
        "        match ProtocolC.VerifiedReplay.checkStep store idx s with",
        "        | none => false",
        "        | some cl =>",
        "            let st := analyzeStepFast store stats s cl allNS",
        "            checkedLineEq cl clExp && (st == stExp) && stExp.noShadow &&",
        "              checkChunkMatch (store.set idx clExp) (stats.set idx stExp) (idx + 1) true rs rcl rst",
        "      else false",
        "  | _, _, _ => false",
        "",
        "private theorem checkChunkMatch_sound",
        "    (steps : List ProtocolC.VerifiedReplay.DedStep)",
        "    (cls : List ProtocolC.VerifiedReplay.CheckedLine)",
        "    (sts : List LineStats)",
        "    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)",
        "    (stats : ProtocolC.VerifiedReplay.PTree LineStats)",
        "    (idx : Nat)",
        "    (h : checkChunkMatch store stats idx true steps cls sts = true) :",
        "    analyzeChunk store stats idx true steps =",
        "      some (buildPTreeAux store idx cls, buildPTreeAux stats idx sts, idx + steps.length, true) := by",
        "  induction steps generalizing cls sts store stats idx with",
        "  | nil =>",
        "      cases cls with",
        "      | nil =>",
        "          cases sts with",
        "          | nil => rfl",
        "          | cons _ _ => simp [checkChunkMatch] at h",
        "      | cons _ _ => simp [checkChunkMatch] at h",
        "  | cons s rs ih =>",
        "      cases cls with",
        "      | nil => simp [checkChunkMatch] at h",
        "      | cons clExp rcl =>",
        "          cases sts with",
        "          | nil => simp [checkChunkMatch] at h",
        "          | cons stExp rst =>",
        "              simp only [checkChunkMatch] at h",
        "              split at h",
        "              · rename_i hcond",
        "                cases hs : ProtocolC.VerifiedReplay.checkStep store idx s with",
        "                | none => rw [hs] at h; cases h",
        "                | some cl =>",
        "                    rw [hs] at h",
        "                    simp only [Bool.and_eq_true, beq_iff_eq] at h",
        "                    rcases h with ⟨⟨⟨hcl, hst⟩, hns⟩, hrest⟩",
        "                    have hclEq : cl = clExp := checkedLineEq_sound hcl",
        "                    subst hclEq",
        "                    have hstEq : analyzeStepFast store stats s cl true = stExp := hst",
        "                    simp only [analyzeChunk, hcond, ↓reduceIte, hs, hstEq, hns, buildPTreeAux]",
        "                    have hih := ih rcl rst (store.set idx cl) (stats.set idx stExp) (idx + 1) hrest",
        "                    have hlen : idx + (s :: rs).length = idx + 1 + rs.length := by simp [List.length_cons]; omega",
        "                    rw [hlen]; exact hih",
        "              · cases h",
        "",
        "private def checkBTreeChunkMatch",
        "    (bstore : ProtocolC.VerifiedReplay.PTree BTree) (idx : Nat) :",
        "    List ProtocolC.VerifiedReplay.DedStep → List BTree → Bool",
        "  | [], [] => true",
        "  | s :: rs, bExp :: rb =>",
        "      if idx < ProtocolC.VerifiedReplay.PTree.maxCap then",
        "        match btreeStep bstore s with",
        "        | none => false",
        "        | some b => (b == bExp) && checkBTreeChunkMatch (bstore.set idx bExp) (idx + 1) rs rb",
        "      else false",
        "  | _, _ => false",
        "",
        "private theorem checkBTreeChunkMatch_append",
        "    (c1 c2 : List ProtocolC.VerifiedReplay.DedStep) (bs : List BTree)",
        "    (h2 : c2 ≠ [])",
        "    (bstore : ProtocolC.VerifiedReplay.PTree BTree) (idx : Nat)",
        "    (h1 : checkBTreeChunkMatch bstore idx c1 bs = true) :",
        "    checkLinesNoShadowAux bstore idx (c1 ++ c2) =",
        "      checkLinesNoShadowAux (buildPTreeAux bstore idx bs) (idx + c1.length) c2 := by",
        "  induction c1 generalizing bs bstore idx with",
        "  | nil =>",
        "      cases bs with",
        "      | nil => rfl",
        "      | cons _ _ => simp [checkBTreeChunkMatch] at h1",
        "  | cons s rs ih =>",
        "      cases bs with",
        "      | nil => simp [checkBTreeChunkMatch] at h1",
        "      | cons bExp rb =>",
        "          have hne : rs ++ c2 ≠ [] := by intro h; cases rs <;> simp_all",
        "          cases hrc : rs ++ c2 with",
        "          | nil => exact absurd hrc hne",
        "          | cons s2 rest2 =>",
        "              simp only [checkBTreeChunkMatch] at h1",
        "              simp only [List.cons_append, hrc, checkLinesNoShadowAux, buildPTreeAux]",
        "              split at h1",
        "              · rename_i hlt",
        "                simp only [hlt, ↓reduceIte]",
        "                cases hb : btreeStep bstore s with",
        "                | none => rw [hb] at h1; cases h1",
        "                | some b =>",
        "                    rw [hb] at h1",
        "                    simp only [Bool.and_eq_true, beq_iff_eq] at h1",
        "                    rcases h1 with ⟨rfl, hrest⟩",
        "                    have hih := ih rb (bstore.set idx b) (idx + 1) hrest",
        "                    rw [← hrc]",
        "                    have hlen : idx + (s :: rs).length = idx + 1 + rs.length := by simp [List.length_cons]; omega",
        "                    rw [hlen]; exact hih",
        "              · cases h1",
        "",
        "private theorem checkBTreeChunkMatch_append_eq",
        "    (c1 c2 : List ProtocolC.VerifiedReplay.DedStep) (bs : List BTree)",
        "    (h2 : c2 ≠ [])",
        "    (bstore bstore' : ProtocolC.VerifiedReplay.PTree BTree) (idx idx' : Nat)",
        "    (hb : bstore' = buildPTreeAux bstore idx bs)",
        "    (hi : idx' = idx + c1.length)",
        "    (h1 : checkBTreeChunkMatch bstore idx c1 bs = true) :",
        "    checkLinesNoShadowAux bstore idx (c1 ++ c2) =",
        "      checkLinesNoShadowAux bstore' idx' c2 := by",
        "  rw [hb, hi]; exact checkBTreeChunkMatch_append c1 c2 bs h2 bstore idx h1",
        "",
        "private theorem analyzeDedAuxFast_append",
        "    (c1 c2 : List ProtocolC.VerifiedReplay.DedStep)",
        "    (h2 : c2 ≠ [])",
        "    (store0 : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)",
        "    (stats0 : ProtocolC.VerifiedReplay.PTree LineStats)",
        "    (idx0 : Nat) (allNS0 : Bool)",
        "    {store1 : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}",
        "    {stats1 : ProtocolC.VerifiedReplay.PTree LineStats}",
        "    {idx1 : Nat} {allNS1 : Bool}",
        "    (h1 : analyzeChunk store0 stats0 idx0 allNS0 c1 = some (store1, stats1, idx1, allNS1)) :",
        "    analyzeDedAuxFast store0 stats0 idx0 allNS0 (c1 ++ c2) =",
        "      analyzeDedAuxFast store1 stats1 idx1 allNS1 c2 := by",
        "  induction c1 generalizing store0 stats0 idx0 allNS0 with",
        "  | nil =>",
        "      simp only [analyzeChunk, Option.some.injEq, Prod.mk.injEq] at h1",
        "      rcases h1 with ⟨rfl, rfl, rfl, rfl⟩",
        "      rfl",
        "  | cons s rest ih =>",
        "      have hne : rest ++ c2 ≠ [] := by intro h; cases rest <;> simp_all",
        "      cases hrc : rest ++ c2 with",
        "      | nil => exact absurd hrc hne",
        "      | cons s2 rest2 =>",
        "          simp only [analyzeChunk] at h1",
        "          simp only [List.cons_append, hrc, analyzeDedAuxFast]",
        "          split at h1",
        "          · rename_i hcond",
        "            simp only [hcond, ↓reduceIte]",
        "            cases hs : ProtocolC.VerifiedReplay.checkStep store0 idx0 s with",
        "            | none => rw [hs] at h1; cases h1",
        "            | some cl =>",
        "                rw [hs] at h1",
        "                simpa [hrc] using ih (store0.set idx0 cl) _ (idx0 + 1) _ h1",
        "          · cases h1",
        "",
        "private theorem analyzeDedAux_implies_checkDedAux_and_arith",
        "    (dag : List ProtocolC.VerifiedReplay.DedStep)",
        "    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)",
        "    (stats : ProtocolC.VerifiedReplay.PTree LineStats)",
        "    (idx : Nat) (allNS : Bool)",
        "    {cl : ProtocolC.VerifiedReplay.CheckedLine} {st : LineStats}",
        "    (h : analyzeDedAux store stats idx allNS dag = some (cl, st)) :",
        "    ProtocolC.VerifiedReplay.checkDedAux store idx dag = some cl ∧ dag.all stepArithInd = true := by",
        "  induction dag generalizing store stats idx allNS with",
        "  | nil => simp [analyzeDedAux] at h",
        "  | cons s rest ih =>",
        "      cases rest with",
        "      | nil =>",
        "          simp only [analyzeDedAux] at h",
        "          split at h",
        "          · rename_i hcond",
        "            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond",
        "            cases hs : ProtocolC.VerifiedReplay.checkStep store idx s with",
        "            | none => rw [hs] at h; cases h",
        "            | some cl0 =>",
        "                rw [hs] at h; injection h with hpair",
        "                have hcl : cl0 = cl := congrArg Prod.fst hpair",
        "                subst hcl",
        "                simp [ProtocolC.VerifiedReplay.checkDedAux, hcond.1, hcond.2, hs]",
        "          · cases h",
        "      | cons s2 rest' =>",
        "          simp only [analyzeDedAux] at h",
        "          split at h",
        "          · rename_i hcond",
        "            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond",
        "            cases hs : ProtocolC.VerifiedReplay.checkStep store idx s with",
        "            | none => rw [hs] at h; cases h",
        "            | some cl0 =>",
        "                rw [hs] at h",
        "                have ⟨hcd, har⟩ := ih (store.set idx cl0) _ (idx + 1) _ h",
        "                refine ⟨?_, ?_⟩",
        "                · simp [ProtocolC.VerifiedReplay.checkDedAux, hcond.1, hs, hcd]",
        "                · simp [hcond.2, har]",
        "          · cases h",
        "",
        "theorem analyzeDed_implies_checkDed",
        "    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}",
        "    (h : analyzeDed dag = some (f, st)) :",
        "    ProtocolC.VerifiedReplay.checkDed dag = some f := by",
        "  unfold analyzeDed at h",
        "  cases haux : analyzeDedAux .empty .empty 0 true dag with",
        "  | none => rw [haux] at h; cases h",
        "  | some p =>",
        "      rcases p with ⟨cl, st0⟩",
        "      rw [haux] at h",
        "      dsimp only at h",
        "      have hcd := (analyzeDedAux_implies_checkDedAux_and_arith dag .empty .empty 0 true haux).1",
        "      simp only [ProtocolC.VerifiedReplay.checkDed, hcd]",
        "      cases hemp : cl.assumps.isEmpty with",
        "      | false => simp [hemp] at h",
        "      | true =>",
        "          simp only [hemp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢",
        "          exact h.1",
        "",
        "theorem analyzeDed_implies_dagArithInd",
        "    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}",
        "    (h : analyzeDed dag = some (f, st)) :",
        "    dagArithInd dag = true := by",
        "  unfold analyzeDed at h",
        "  cases haux : analyzeDedAux .empty .empty 0 true dag with",
        "  | none => rw [haux] at h; cases h",
        "  | some p =>",
        "      exact (analyzeDedAux_implies_checkDedAux_and_arith dag .empty .empty 0 true haux).2",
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

    out.append("/-! ## Section 2. Kernel-Compiled R2 Phase 21-22 History & Guard Shards -/")
    out.append("")

    axiom_exports: list[str] = []

    for key, full_name, steps_str, cl_strs, st_strs, bt_strs, target_str, sha, ascii_len, st in rendered_shards:
        needs_depth = len(steps_str) >= 150
        depth_opt = "set_option maxRecDepth 32768 in\n" if needs_depth else ""
        out.append(f"/-! ### Shard `{full_name}` (`{len(steps_str)}` native lines, SHA-256 `{sha[:16]}...`) -/")
        out.append("")
        out.append(f"def {key}_target : ProtocolC.VerifiedReplay.Formula := {target_str}")
        out.append("")
        out.append(f"def {key}_stats : LineStats :=")
        out.append(f"  ⟨{st['nodes']}, {st['ctxWidth']}, {st['maxWidth']}, true⟩")
        out.append("")

        if chunk_size > 0 and len(steps_str) > chunk_size:
            # Split into bounded chunks so Lean frees its C++ kernel WHNF cache after every chunk,
            # keeping peak RSS comfortably below 800 MB even on 600-800 line shards!
            chunks: list[tuple[int, list[str]]] = []
            for start in range(0, len(steps_str), chunk_size):
                chunks.append((start, steps_str[start:start + chunk_size]))
            for ci, (start, csteps) in enumerate(chunks):
                out.append(f"private def {key}_c{ci} : List ProtocolC.VerifiedReplay.DedStep := [")
                for idx_s, s in enumerate(csteps):
                    comma = "," if idx_s + 1 < len(csteps) else ""
                    out.append(f"  {s}{comma}")
                out.append("]")
            out.append("")
            # Right-associated append so chunk lemmas peel one chunk at a time
            dag_expr = f"{key}_c{len(chunks) - 1}"
            for ci in range(len(chunks) - 2, -1, -1):
                dag_expr = f"{key}_c{ci} ++ ({dag_expr})"
            out.append(f"def {key}_dag : ProtocolC.VerifiedReplay.DedDAG := {dag_expr}")
            out.append("")
            # Emit literal persistent `PTree` snapshots with maximal subtree sharing!
            # Each chunk `ci` only evaluates `chunk_size` steps and `chunk_size` `PTree.set`s
            # (ZERO re-evaluation of earlier chunks — strictly `O(chunk_size)` RAM & time!).
            store_tree = PTREE_EMPTY
            stats_tree = PTREE_EMPTY
            bstore_tree = PTREE_EMPTY
            store_em = PTreeEmitter(f"{key}_sn", "ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine")
            stats_em = PTreeEmitter(f"{key}_tn", "ProtocolC.VerifiedReplay.PTree LineStats")
            bstore_em = PTreeEmitter(f"{key}_bn", "ProtocolC.VerifiedReplay.PTree BTree")
            prev_store = ".empty"
            prev_stats = ".empty"
            prev_bstore = ".empty"
            for ci in range(len(chunks) - 1):
                start, csteps = chunks[ci]
                end = start + len(csteps)
                # Named per-line defs so `PTree.node (some ...)` and `cl{ci}` share exact constants
                cl_refs: list[str] = []
                st_refs: list[str] = []
                bt_refs: list[str] = []
                for j in range(start, end):
                    cl_name = f"{key}_l{j}"
                    st_name = f"{key}_s{j}"
                    out.append(f"private def {cl_name} : ProtocolC.VerifiedReplay.CheckedLine := {cl_strs[j]}")
                    out.append(f"private def {st_name} : LineStats := {st_strs[j]}")
                    cl_refs.append(cl_name)
                    st_refs.append(st_name)
                    bt_refs.append(bt_strs[j])
                    store_tree = ptree_set(store_tree, j, cl_name)
                    stats_tree = ptree_set(stats_tree, j, st_name)
                    bstore_tree = ptree_set(bstore_tree, j, bt_strs[j])
                out.append(f"private def {key}_cl{ci} : List ProtocolC.VerifiedReplay.CheckedLine := [{', '.join(cl_refs)}]")
                out.append(f"private def {key}_st{ci} : List LineStats := [{', '.join(st_refs)}]")
                out.append(f"private def {key}_bt{ci} : List BTree := [{', '.join(bt_refs)}]")
                s_old_len = len(store_em.defs)
                t_old_len = len(stats_em.defs)
                b_old_len = len(bstore_em.defs)
                cur_store = store_em.emit(store_tree, force_def=True)
                cur_stats = stats_em.emit(stats_tree, force_def=True)
                cur_bstore = bstore_em.emit(bstore_tree, force_def=True)
                for nm, ex in store_em.defs[s_old_len:]:
                    out.append(f"private def {nm} : {store_em.ty_name} := {ex}")
                for nm, ex in stats_em.defs[t_old_len:]:
                    out.append(f"private def {nm} : {stats_em.ty_name} := {ex}")
                for nm, ex in bstore_em.defs[b_old_len:]:
                    out.append(f"private def {nm} : {bstore_em.ty_name} := {ex}")
                out.append(f"set_option maxRecDepth 32768 in")
                out.append(f"private theorem {key}_store{ci + 1}_eq : buildPTreeAux {prev_store} {start} {key}_cl{ci} = {cur_store} := rfl")
                out.append(f"set_option maxRecDepth 32768 in")
                out.append(f"private theorem {key}_stats{ci + 1}_eq : buildPTreeAux {prev_stats} {start} {key}_st{ci} = {cur_stats} := rfl")
                out.append(f"set_option maxRecDepth 32768 in")
                out.append(f"private theorem {key}_bstore{ci + 1}_eq : {cur_bstore} = buildPTreeAux {prev_bstore} {start} {key}_bt{ci} := rfl")
                out.append(f"set_option maxRecDepth 32768 in")
                out.append(f"private theorem {key}_chk{ci}_bool :")
                out.append(f"    checkChunkMatch {prev_store} {prev_stats} {start} true {key}_c{ci} {key}_cl{ci} {key}_st{ci} = true := rfl")
                out.append(f"set_option maxRecDepth 32768 in")
                out.append(f"private theorem {key}_chk{ci} :")
                out.append(f"    analyzeChunk {prev_store} {prev_stats} {start} true {key}_c{ci} = some ({cur_store}, {cur_stats}, {end}, true) := by")
                out.append(f"  rw [← {key}_store{ci + 1}_eq, ← {key}_stats{ci + 1}_eq]")
                out.append(f"  exact checkChunkMatch_sound {key}_c{ci} {key}_cl{ci} {key}_st{ci} {prev_store} {prev_stats} {start} {key}_chk{ci}_bool")
                out.append(f"set_option maxRecDepth 32768 in")
                out.append(f"private theorem {key}_bchk{ci} :")
                out.append(f"    checkBTreeChunkMatch {prev_bstore} {start} {key}_c{ci} {key}_bt{ci} = true := rfl")
                out.append("")
                prev_store = cur_store
                prev_stats = cur_stats
                prev_bstore = cur_bstore
                # Record snapshot names for stitching `noShadow_check`
                chunks[ci] = (start, csteps, cur_bstore)  # type: ignore[assignment]
            last_ci = len(chunks) - 1
            last_start = chunks[last_ci][0]
            out.append("set_option maxRecDepth 32768 in")
            out.append(f"private theorem {key}_chk{last_ci} :")
            out.append(f"    analyzeDedAuxFast {prev_store} {prev_stats} {last_start} true {key}_c{last_ci} =")
            out.append(f"      some (⟨{key}_target, [], false⟩, {key}_stats) := rfl")
            out.append("set_option maxRecDepth 32768 in")
            out.append(f"private theorem {key}_bchk{last_ci} :")
            out.append(f"    checkLinesNoShadowAux {prev_bstore} {last_start} {key}_c{last_ci} = true := rfl")
            out.append("")
            out.append("set_option maxRecDepth 32768 in")
            out.append(f"theorem {key}_analyzeDed : analyzeDed {key}_dag = some ({key}_target, {key}_stats) := by")
            out.append(f"  rw [← analyzeDedFast_eq]")
            out.append(f"  unfold analyzeDedFast {key}_dag")
            for ci in range(len(chunks) - 1):
                if ci + 1 == last_ci:
                    ne_pf = f"(by unfold {key}_c{ci + 1}; exact List.cons_ne_nil _ _)"
                else:
                    ne_pf = f"(List.append_ne_nil_of_left_ne_nil (by unfold {key}_c{ci + 1}; exact List.cons_ne_nil _ _) _)"
                out.append(f"  rw [analyzeDedAuxFast_append _ _ {ne_pf} _ _ _ _ {key}_chk{ci}]")
            out.append(f"  rw [{key}_chk{last_ci}]; rfl")
            out.append("")
            out.append(f"theorem {key}_checkDed : ProtocolC.VerifiedReplay.checkDed {key}_dag = some {key}_target :=")
            out.append(f"  analyzeDed_implies_checkDed {key}_analyzeDed")
            out.append(f"theorem {key}_dagArithInd : dagArithInd {key}_dag = true :=")
            out.append(f"  analyzeDed_implies_dagArithInd {key}_analyzeDed")
            out.append(f"{depth_opt}theorem {key}_target_closed : {key}_target.isClosed = true := rfl")
            out.append(f"{depth_opt}private theorem {key}_vrAsciiLen : vrAsciiLen {key}_target = {ascii_len} := rfl")
            out.append(f"theorem {key}_target_asciiLen : asciiLen (vrFormToTC {key}_target) = {ascii_len} :=")
            out.append(f"  (vrAsciiLen_eq {key}_target).symm.trans {key}_vrAsciiLen")
            out.append("set_option maxRecDepth 32768 in")
            out.append(f"theorem {key}_noShadow_check : checkLinesNoShadow {key}_dag = true := by")
            out.append(f"  unfold checkLinesNoShadow {key}_dag")
            for ci in range(len(chunks) - 1):
                start, csteps, cur_bstore = chunks[ci]  # type: ignore[misc]
                end = start + len(csteps)
                if ci + 1 == last_ci:
                    ne_pf = f"(by unfold {key}_c{ci + 1}; exact List.cons_ne_nil _ _)"
                else:
                    ne_pf = f"(List.append_ne_nil_of_left_ne_nil (by unfold {key}_c{ci + 1}; exact List.cons_ne_nil _ _) _)"
                out.append(f"  rw [checkBTreeChunkMatch_append_eq _ _ _ {ne_pf} _ {cur_bstore} _ {end} {key}_bstore{ci + 1}_eq rfl {key}_bchk{ci}]")
            out.append(f"  exact {key}_bchk{last_ci}")
        else:
            out.append(f"def {key}_dag : ProtocolC.VerifiedReplay.DedDAG := [")
            for idx_s, s in enumerate(steps_str):
                comma = "," if idx_s + 1 < len(steps_str) else ""
                out.append(f"  {s}{comma}")
            out.append("]")
            out.append("")
            out.append(f"{depth_opt}private theorem {key}_analyzeDedFast : analyzeDedFast {key}_dag = some ({key}_target, {key}_stats) := rfl")
            out.append(f"theorem {key}_analyzeDed : analyzeDed {key}_dag = some ({key}_target, {key}_stats) :=")
            out.append(f"  (analyzeDedFast_eq {key}_dag).symm.trans {key}_analyzeDedFast")
            out.append("")
            out.append(f"theorem {key}_checkDed : ProtocolC.VerifiedReplay.checkDed {key}_dag = some {key}_target :=")
            out.append(f"  analyzeDed_implies_checkDed {key}_analyzeDed")
            out.append(f"theorem {key}_dagArithInd : dagArithInd {key}_dag = true :=")
            out.append(f"  analyzeDed_implies_dagArithInd {key}_analyzeDed")
            out.append(f"{depth_opt}theorem {key}_target_closed : {key}_target.isClosed = true := rfl")
            out.append(f"{depth_opt}private theorem {key}_vrAsciiLen : vrAsciiLen {key}_target = {ascii_len} := rfl")
            out.append(f"theorem {key}_target_asciiLen : asciiLen (vrFormToTC {key}_target) = {ascii_len} :=")
            out.append(f"  (vrAsciiLen_eq {key}_target).symm.trans {key}_vrAsciiLen")
            out.append(f"{depth_opt}theorem {key}_noShadow_check : checkLinesNoShadow {key}_dag = true := rfl")
        out.append("")
        out.append(f"theorem {key}_noShadowDed :")
        out.append(f"    HoldsNoShadowDed (checkDed_to_NatDed_public {key}_dag {key}_target {key}_checkDed {key}_dagArithInd) :=")
        out.append(f"  checkLinesNoShadow_implies_HoldsNoShadowDed {key}_dag {key}_target {key}_checkDed {key}_dagArithInd {key}_noShadow_check")
        out.append("")
        out.append(f"def {key}_rwProof_via_noShadowBridge :=")
        out.append(f"  compileCheckDed_certified_of_noShadow {key}_dag {key}_target {key}_checkDed {key}_dagArithInd {key}_noShadow_check")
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

    out.append("end ProtocolC.CompiledR2HistoryAndGuardsRW")
    out.append("")
    out.append("-- Pure-kernel axiom audit: MUST be ⊆ {propext, Classical.choice, Quot.sound}")
    out.append("-- (ZERO sorryAx, ZERO Lean.ofReduceBool, ZERO Lean.trustCompiler!)")
    for ex in axiom_exports:
        out.append(f"#print axioms ProtocolC.CompiledR2HistoryAndGuardsRW.{ex}")

    out_path.write_text("\n".join(out) + "\n", encoding="utf-8", newline="\n")
    return records


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Export real R2 Phase 21-22 zero-shadowing history & guard proof cores to Lean 4."
    )
    parser.add_argument(
        "--shards",
        default="v1b,u1b,u1c",
        help="Comma-separated shard keys to export (subset of v1b,u1b,u1c).",
    )
    parser.add_argument(
        "--out",
        default=None,
        help="Output .lean path (defaults to ProtocolC/CompiledR2HistoryAndGuardsRW.lean).",
    )
    parser.add_argument(
        "--chunk-size",
        type=int,
        default=0,
        help="Optional chunk size for checkpointed kernel replay (0 = direct zero-allocation single-pass).",
    )
    args = parser.parse_args()
    paths = discover_paths()
    out_path = (
        Path(args.out).resolve()
        if args.out
        else paths["protocol_c_lean"] / "ProtocolC" / "CompiledR2HistoryAndGuardsRW.lean"
    )
    selected = [s.strip().lower() for s in args.shards.split(",") if s.strip()]
    records = export_cores(selected, out_path, chunk_size=args.chunk_size)
    print(json.dumps({"out": str(out_path.name), "shards": records}, indent=2))


if __name__ == "__main__":
    main()
