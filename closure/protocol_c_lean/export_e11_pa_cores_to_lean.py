"""Reproducible untrusted exporter for `ProtocolC/CompiledE11CoreShardsRW.lean`.

TRUST BOUNDARY:
  This Python script is COMPLETELY UNTRUSTED. It extracts real closed pure-PA E11
  Phase 14-17 proof cores from `../e11_spindle_cut/`, cross-checks every conclusion's
  canonical SHA-256 against the corresponding Phase 14-17 receipt JSON, and emits
  pure Lean 4 (`Init` + `ProtocolC.{VerifiedReplay, ReceiptComposition,
  CheckDedNoShadowBridge, CertifiedShardCompilation}` ONLY) data definitions plus
  live kernel-verified `by rfl` / `by decide` proofs (ZERO `sorry`, ZERO `admit`,
  ZERO `native_decide`, ZERO custom axioms).

  ALL proof checking, zero-shadowing verification, `NatDed -> RWProof` compilation,
  `checkDomain` preservation, and exact literal `rwLen < tower 5 < tower 1000`
  certification execute LIVE inside Lean 4's kernel.

Usage:
  PYTHONDONTWRITEBYTECODE=1 python -B export_e11_pa_cores_to_lean.py

Directory discovery (zero hardcoded local paths):
  - `HADWIGER_E11_SPINDLE_CUT` (optional; defaults to `../e11_spindle_cut`)
  - `HADWIGER_UNIT_DISTANCE_CUTOFF` (optional; defaults to `../../unit-distance-cutoff`)
"""

from __future__ import annotations

import ast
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
            f"Could not locate directory for {env_name}; set {env_name} or place it in a standard sibling path."
        )

    e11_dir = pick("HADWIGER_E11_SPINDLE_CUT", [closure_dir / "e11_spindle_cut"])
    cutoff_dir = pick(
        "HADWIGER_UNIT_DISTANCE_CUTOFF",
        [
            closure_dir.parent / "unit-distance-cutoff",
            closure_dir / "unit-distance-cutoff",
        ],
    )
    return {
        "protocol_c_lean": here,
        "e11_dir": e11_dir,
        "cutoff_dir": cutoff_dir,
    }


# ---------------------------------------------------------------------------
# 1. Exact Python Mirror of TargetCalculus Lengths & CertifiedShardCompilation DP
# ---------------------------------------------------------------------------

@cache
def term_len(t: tuple) -> int:
    tag = t[0]
    if tag == "0":
        return 1
    if tag == "v":
        return t[1] + 2
    if tag == "s":
        return 1 + term_len(t[1])
    if tag in ("+", "*"):
        return 1 + term_len(t[1]) + term_len(t[2])
    raise ValueError(f"Unsupported term: {t!r}")


@cache
def form_ascii_len(f: tuple) -> int:
    tag = f[0]
    if tag == "=":
        return 1 + term_len(f[1]) + term_len(f[2])
    if tag == "m":
        return 1 + term_len(f[1]) + (f[2][1] + 2)
    if tag == "!":
        return 1 + form_ascii_len(f[1])
    if tag in ("&", "|", ">"):
        return 1 + form_ascii_len(f[1]) + form_ascii_len(f[2])
    if tag in ("A", "E"):
        b = f[1]
        return 1 + (b[1] + 2) + form_ascii_len(f[2])
    raise ValueError(f"Unsupported formula: {f!r}")


@cache
def nnf_len(f: tuple, pos: bool) -> int:
    tag = f[0]
    if tag == "=":
        base = 1 + term_len(f[1]) + term_len(f[2])
        return base if pos else base + 1
    if tag == "m":
        base = 1 + term_len(f[1]) + (f[2][1] + 2)
        return base if pos else base + 1
    if tag == "!":
        return nnf_len(f[1], not pos)
    if tag in ("&", "|"):
        return 1 + nnf_len(f[1], pos) + nnf_len(f[2], pos)
    if tag == ">":
        if pos:
            return 1 + nnf_len(f[1], False) + nnf_len(f[2], True)
        return 1 + nnf_len(f[1], True) + nnf_len(f[2], False)
    if tag in ("A", "E"):
        b = f[1]
        return 1 + (b[1] + 2) + nnf_len(f[2], pos)
    raise ValueError(f"Unsupported formula: {f!r}")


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
    raise ValueError(f"Unsupported formula: {f!r}")


def analyze_ded_stats(lines: list) -> tuple[int, int, int, bool]:
    """Exact mirror of `CertifiedShardCompilation.analyzeStep` / `analyzeDed`."""
    stats: list[tuple[int, int, int, bool]] = []
    all_ns = True
    for row in lines:
        rule, p, d = row.rule, row.parents, row.data
        f_len = form_ascii_len(row.formula)
        extra_ns = check_no_shadow(d[1]) if rule == "subst" else True
        ns_next = all_ns and check_no_shadow(row.formula) and extra_ns

        def mk(nodes: int, ctx_w: int, extra_w: int) -> tuple[int, int, int, bool]:
            return (nodes, ctx_w, max(ctx_w, max(f_len, extra_w)), ns_next)

        if rule == "hyp":
            st = mk(1, nnf_len(d[0], False) + 2, 0)
        elif rule == "reflex":
            st = mk(1, 2, term_len(d[0]))
        elif rule == "barNatPi11":
            st = mk(1, 2, 0)
        elif rule == "comp":
            st = mk(1, 2, max(d[0][1], max(form_ascii_len(d[1]), d[2][1])))
        elif rule in ("addzero", "addsucc", "mulzero", "mulsucc", "succinj", "succnonzero", "em"):
            st = mk(1, 2, 0)
        elif rule == "spec":
            sp = stats[p[0]]
            p_len = form_ascii_len(lines[p[0]].formula)
            if d[0][0] == "V":
                st = mk(1 + sp[0], sp[1], max(p_len, max(d[0][1], sp[2])))
            else:
                st = mk(1 + sp[0], sp[1], max(p_len, max(term_len(d[0]), sp[2])))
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
            p_len = form_ascii_len(lines[p[0]].formula)
            st = mk(1 + sp[0], sp[1], max(p_len, sp[2]))
        elif rule == "apply":
            si, sp = stats[p[0]], stats[p[1]]
            i_len = form_ascii_len(lines[p[0]].formula)
            st = mk(1 + si[0] + sp[0], si[1] + sp[1], max(i_len, max(si[2], sp[2])))
        elif rule in ("orleft", "orright"):
            sp = stats[p[0]]
            st = mk(1 + sp[0], sp[1], sp[2])
        elif rule == "cases":
            s0, s1, s2 = stats[p[0]], stats[p[2]], stats[p[4]]
            o_len = form_ascii_len(lines[p[0]].formula)
            st = mk(
                1 + s0[0] + s1[0] + s2[0],
                s0[1] + s1[1] + s2[1],
                max(o_len, max(s0[2], max(s1[2], s2[2]))),
            )
        elif rule in ("notintro", "explode"):
            if rule == "notintro":
                s1, s2 = stats[p[1]], stats[p[2]]
                p_len = form_ascii_len(lines[p[1]].formula)
            else:
                s1, s2 = stats[p[0]], stats[p[1]]
                p_len = form_ascii_len(lines[p[0]].formula)
            st = mk(1 + s1[0] + s2[0], s1[1] + s2[1], max(p_len, max(s1[2], s2[2])))
        elif rule == "sym":
            sp = stats[p[0]]
            lf = lines[p[0]].formula
            ex = max(term_len(lf[1]), max(term_len(lf[2]), sp[2])) if lf[0] == "=" else sp[2]
            st = mk(1 + sp[0], sp[1], ex)
        elif rule == "trans":
            sa, sb = stats[p[0]], stats[p[1]]
            la, lb = lines[p[0]].formula, lines[p[1]].formula
            if la[0] == "=" and lb[0] == "=":
                ex = max(term_len(la[1]), max(term_len(la[2]), max(term_len(lb[2]), max(sa[2], sb[2]))))
            else:
                ex = max(sa[2], sb[2])
            st = mk(1 + sa[0] + sb[0], sa[1] + sb[1], ex)
        elif rule == "cong":
            se = stats[p[0]]
            le = lines[p[0]].formula
            if le[0] == "=":
                ex = max(d[0][1], max(term_len(le[1]), max(term_len(le[2]), max(term_len(d[1]), se[2]))))
            else:
                ex = se[2]
            st = mk(1 + se[0], se[1], ex)
        elif rule == "subst":
            se, sp = stats[p[0]], stats[p[1]]
            le, lp = lines[p[0]].formula, lines[p[1]].formula
            if le[0] == "=":
                ex = max(
                    d[0][1],
                    max(
                        term_len(le[1]),
                        max(
                            term_len(le[2]),
                            max(form_ascii_len(d[1]), max(form_ascii_len(lp), max(se[2], sp[2]))),
                        ),
                    ),
                )
            else:
                ex = max(se[2], sp[2])
            st = mk(1 + se[0] + sp[0], se[1] + sp[1], ex)
        elif rule == "witness":
            sp = stats[p[0]]
            b, _mat, val = d
            if b[0] == "V":
                st = mk(1 + sp[0], sp[1], max(val[1], sp[2]))
            else:
                st = mk(1 + sp[0], sp[1], max(term_len(val), sp[2]))
        elif rule == "open":
            s1, s2 = stats[p[0]], stats[p[2]]
            e_len = form_ascii_len(lines[p[0]].formula)
            st = mk(1 + s1[0] + s2[0], s1[1] + s2[1], max(d[0][1], max(e_len, max(s1[2], s2[2]))))
        else:
            raise ValueError(f"Unsupported rule for analyze_ded_stats: {rule!r}")
        stats.append(st)
        all_ns = st[3]
    return stats[-1]


# ---------------------------------------------------------------------------
# 2. Compact DAG-Interned Lean 4 AST Pool (Shallow Depth for Fast Elaboration)
# ---------------------------------------------------------------------------

@cache
def ast_size(x: tuple) -> int:
    tag = x[0]
    if tag in ("v", "V", "0"):
        return 1
    return 1 + sum(ast_size(c) for c in x[1:])


class LeanAstPool:
    def __init__(self, prefix: str = "e11c", size_threshold: int = 48, depth_limit: int = 12):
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
            tag = t[0]
            if tag == "s":
                self.count_term(t[1])
            elif tag in ("+", "*"):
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

    def emit_term(self, t: tuple, depth: int = 0) -> str:
        if t in self.term_names:
            return self.term_names[t]
        tag = t[0]
        if tag == "v":
            return f"(.var {t[1]})"
        if tag == "0":
            return ".zero"
        must_intern = (
            (self.term_counts[t] >= 2 and ast_size(t) >= 8)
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
            raise ValueError(f"Unsupported term AST: {t!r}")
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
            (self.form_counts[f] >= 2 and ast_size(f) >= 8)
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
            expr = f"(.allN {b[1]} {self.emit_formula(f[2], next_d)})" if b[0] == "v" else f"(.allS {b[1]} {self.emit_formula(f[2], next_d)})"
        elif tag == "E":
            b = f[1]
            expr = f"(.exN {b[1]} {self.emit_formula(f[2], next_d)})" if b[0] == "v" else f"(.exS {b[1]} {self.emit_formula(f[2], next_d)})"
        else:
            raise ValueError(f"Unsupported formula AST: {f!r}")
        if must_intern:
            name = f"{self.prefix}_f{len(self.form_defs)}"
            self.form_defs.append((name, expr))
            self.form_names[f] = name
            return name
        return expr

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
            return f".openS {p[0]} {p[1]} {p[2]} {eig[1]}" if eig[0] == "V" else f".openN {p[0]} {p[1]} {p[2]} {eig[1]}"
        raise ValueError(f"Unsupported Deduction rule: {rule!r}")

    def render_defs(self) -> str:
        lines = []
        for name, expr in self.term_defs:
            lines.append(f"private def {name} : VerifiedReplay.Term := {expr}")
        for name, expr in self.form_defs:
            lines.append(f"private def {name} : VerifiedReplay.Formula := {expr}")
        return "\n".join(lines)


# ---------------------------------------------------------------------------
# 3. Verbatim AST Extraction of E11 Phase 14-17 Pure-PA Proof Cores
# ---------------------------------------------------------------------------

def load_e11_pa_cores(paths: dict[str, Path]) -> list[dict]:
    cutoff = paths["cutoff_dir"]
    e11_dir = paths["e11_dir"]
    if str(cutoff) not in sys.path:
        sys.path.insert(0, str(cutoff))

    from tree3_hole_deletion import lt, relation
    from tree3_packing_gram import pair, reachable
    from tree3_r1_audited_axis_hash import digest
    from tree3_recurrence_proof import Deduction, ZERO, add, equal, exists, free, setvar, succ, v
    from tree3_spindle_area import numeral as unary_num
    from tree3_spindle_cover import close
    from tree3_spindle_cover_composition import conj, quantify
    from tree3_spindle_natural_polynomial import ONE, mul
    from tree3_spindle_tuple_graph import RowProof

    def load_fns(py_path: Path, fn_names: set[str], extra_ns: dict | None = None) -> dict:
        tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
        nodes = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in fn_names]
        ns = dict(
            Deduction=Deduction, ZERO=ZERO, ONE=ONE, add=add, mul=mul, pair=pair,
            equal=equal, exists=exists, forall=lambda var, body: ("A", var, body),
            imp=lambda a, b: (">", a, b), free=free, setvar=setvar, succ=succ, v=v,
            unary_num=unary_num, close=close, conj=conj, quantify=quantify,
            RowProof=RowProof, reachable=reachable, relation=relation, lt=lt, digest=digest,
        )
        if extra_ns:
            ns.update(extra_ns)
        exec(compile(ast.Module(body=nodes, type_ignores=[]), str(py_path), "exec"), ns)
        return ns

    check_no_shadowing_nnf = load_fns(
        e11_dir / "prove_e11_phase16_0b401570_and_noshadow_audit.py",
        {"check_no_shadowing_nnf"},
    )["check_no_shadowing_nnf"]

    specs = [
        (
            "P17-1",
            "p17_1",
            "prove_e11_phase17_named_mean_stride_and_rw706_join.py",
            "e11_phase17_named_mean_stride_and_rw706_receipt.json",
            "pure_pa_core_p17_1",
            {"_rank_mem", "_six_rank30_clauses_and_concl", "build_p17_1_stride_obs1_and_rank30_core"},
            "build_p17_1_stride_obs1_and_rank30_core",
            {
                "check_no_shadowing_nnf": check_no_shadowing_nnf,
                "EXPECTED": {
                    "d4_cap_nonzero_concl": "f280c891f59b5914b9c58f8a0935d19ec1718b4c69ac957f1c62bb189a9af2fe",
                },
            },
            "Phase 17 11/11 b5206dc1 preconditions + OBS-1 + 6-clause rank-30 exclusion f280c891 core (PR=0, BI=0)",
        ),
        (
            "P16-1",
            "p16_1",
            "prove_e11_phase16_0b401570_and_noshadow_audit.py",
            "e11_phase16_0b401570_and_noshadow_receipt.json",
            "pure_pa_core_p16_1",
            {"build_p16_1_named_negative_and_obs1_core"},
            "build_p16_1_named_negative_and_obs1_core",
            {"check_no_shadowing_nnf": check_no_shadowing_nnf},
            "Phase 16 11/11 313b2fce precondition discharge & OBS-1 K-floor transport core (PR=0, BI=0)",
        ),
        (
            "P15-1",
            "p15_1",
            "prove_e11_phase15_angular_and_guarded_path_join.py",
            "e11_phase15_angular_and_guarded_path_receipt.json",
            "pure_pa_core_p15_1",
            {"build_p15_1_source_axes_and_obs1_core"},
            "build_p15_1_source_axes_and_obs1_core",
            {},
            "Phase 15 source-axes positivity & OBS-1 K-floor transport core (PR=0, BI=0)",
        ),
        (
            "P14-1",
            "p14_1",
            "prove_e11_phase14_owner_obs1_and_d4_audit.py",
            "e11_phase14_owner_obs1_and_d4_audit_receipt.json",
            "pure_pa_core_p14_1",
            {"build_p14_1_owner_and_obs1_connector_core"},
            "build_p14_1_owner_and_obs1_connector_core",
            {},
            "Phase 14 OBS-1 discharge & owner/K-floor transport connector core (PR=0, BI=0)",
        ),
    ]

    shards = []
    for label, lean_id, py_name, receipt_name, receipt_key, fn_set, entry, extra, desc in specs:
        receipt = json.loads((e11_dir / receipt_name).read_text(encoding="utf-8"))
        expected_entry = receipt[receipt_key]
        expected_sha = expected_entry["sha256"]
        expected_lines = expected_entry["native_lines"]

        ns = load_fns(e11_dir / py_name, fn_set, extra)
        res = ns[entry]()
        ded = res[0] if isinstance(res, tuple) else res
        concl = ded.lines[-1].formula
        sha = digest(concl)
        assert not free(concl), f"{label} has free variables: {free(concl)}"
        assert not ded.lines[-1].assumptions, f"{label} has open assumptions"
        assert len(ded.lines) == expected_lines, f"{label} line count mismatch: {len(ded.lines)} vs {expected_lines}"
        assert sha == expected_sha, f"{label} SHA-256 mismatch: {sha} vs {expected_sha}"

        nodes, ctx_w, max_w, no_shad = analyze_ded_stats(ded.lines)
        assert no_shad is True, f"{label} failed zero-shadowing check"
        cap = nodes * 32768 * ((max_w + 32) ** 4)
        s_exp = nodes.bit_length()
        assert nodes < (1 << s_exp)
        w_exp = (max_w + 64).bit_length()
        assert max_w + 64 < (1 << w_exp)
        assert 8 + 3 * s_exp + 4 * max(20 + 4 * w_exp, 9 + 4 + w_exp) <= 65536

        shards.append(
            {
                "label": label,
                "lean_id": lean_id,
                "source": f"e11_spindle_cut/{py_name}::{entry}",
                "receipt": f"e11_spindle_cut/{receipt_name}::{receipt_key}",
                "desc": desc,
                "sha": sha,
                "native_lines": len(ded.lines),
                "steps": [(row.rule, row.parents, row.data) for row in ded.lines],
                "target": concl,
                "rules": sorted({row.rule for row in ded.lines}),
                "nodes": nodes,
                "ctx_w": ctx_w,
                "max_w": max_w,
                "cap": cap,
                "s_exp": s_exp,
                "w_exp": w_exp,
            }
        )
    return shards


def render_lean_module(shards: list[dict]) -> str:
    pool = LeanAstPool(prefix="e11c", size_threshold=48, depth_limit=12)
    for sh in shards:
        for rule, _, data in sh["steps"]:
            pool.count_step(rule, data)
        pool.count_formula(sh["target"])

    emitted_blocks = []
    for sh in shards:
        step_strs = [f"  {pool.emit_step(r, p, d)}" for r, p, d in sh["steps"]]
        dag_str = "[\n" + ",\n".join(step_strs) + "\n]"
        tgt_str = pool.emit_formula(sh["target"])
        emitted_blocks.append((sh, dag_str, tgt_str))

    header_lines = [
        "/-",
        "  Protocol C (`CP-E11-CORES-RW`): Live Kernel Compilation of Real E11 Phase 14-17",
        "  Pure-PA Proof Cores into `checkDomain`-Passing `TargetCalculus.RWProof`s < tower 5",
        "  ====================================================================================",
        "  Generated by untrusted exporter `export_e11_pa_cores_to_lean.py` from real closed",
        "  E11 Phase 14-17 pure-PA proof cores (`PR = 0`, `BI = 0`, `noShadowingNNF = true`).",
        "  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{VerifiedReplay, ReceiptComposition,",
        "  CheckDedNoShadowBridge, CertifiedShardCompilation}` ONLY — ZERO Mathlib, ZERO `sorry`,",
        "  ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).",
        "",
        "  Real E11 Phase 14-17 Pure-PA Cores Certified Verbatim Live Inside Lean's Kernel:",
    ]
    for sh in shards:
        header_lines.append(
            f"    - `{sh['label']}` (`{sh['native_lines']}` native lines, SHA-256 `{sh['sha']}`):"
        )
        header_lines.append(
            f"      {sh['desc']} | exact literal `rwLen <= {sh['cap']}` < `tower 5` < `tower 1000`."
        )
    header_lines.append("-/")
    header_lines.append("")
    header_lines.append("import ProtocolC.VerifiedReplay")
    header_lines.append("import ProtocolC.ReceiptComposition")
    header_lines.append("import ProtocolC.CheckDedNoShadowBridge")
    header_lines.append("import ProtocolC.CertifiedShardCompilation")
    header_lines.append("")
    header_lines.append("namespace ProtocolC.CompiledE11CoreShardsRW")
    header_lines.append("")
    header_lines.append("open ProtocolC.VerifiedReplay")
    header_lines.append("open ProtocolC.TargetCalculus")
    header_lines.append("open ProtocolC.NatDedToRWCompiler")
    header_lines.append("open ProtocolC.CheckDedNoShadowBridge")
    header_lines.append("open ProtocolC.CertifiedShardCompilation")
    header_lines.append("")
    header_lines.append("set_option maxRecDepth 32768")
    header_lines.append("")
    header_lines.append("/-! ## Section 0. Single-Pass Bridge `analyzeDed → checkDed ∧ dagArithInd` -/")
    header_lines.append("")
    header_lines.append("private theorem analyzeDedAux_implies_checkDedAux_and_arith :")
    header_lines.append("    ∀ (steps : List VerifiedReplay.DedStep)")
    header_lines.append("      (store : VerifiedReplay.PTree VerifiedReplay.CheckedLine)")
    header_lines.append("      (stats : VerifiedReplay.PTree LineStats) (idx : Nat) (allNS : Bool)")
    header_lines.append("      {cl : VerifiedReplay.CheckedLine} {st : LineStats},")
    header_lines.append("      analyzeDedAux store stats idx allNS steps = some (cl, st) →")
    header_lines.append("      VerifiedReplay.checkDedAux store idx steps = some cl ∧")
    header_lines.append("      steps.all stepArithInd = true")
    header_lines.append("  | [], _, _, _, _, _, _, h => by simp [analyzeDedAux] at h")
    header_lines.append("  | [s], store, stats, idx, allNS, cl, st, h => by")
    header_lines.append("      simp only [analyzeDedAux] at h")
    header_lines.append("      split at h")
    header_lines.append("      · rename_i hcond")
    header_lines.append("        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond")
    header_lines.append("        cases hs : VerifiedReplay.checkStep store idx s with")
    header_lines.append("        | none => rw [hs] at h; cases h")
    header_lines.append("        | some cl0 =>")
    header_lines.append("            rw [hs] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h")
    header_lines.append("            rcases h with ⟨rfl, _⟩")
    header_lines.append("            exact ⟨by simp [VerifiedReplay.checkDedAux, hcond.1, hs], by simp [hcond.2]⟩")
    header_lines.append("      · cases h")
    header_lines.append("  | s :: s2 :: rest, store, stats, idx, allNS, cl, st, h => by")
    header_lines.append("      simp only [analyzeDedAux] at h")
    header_lines.append("      split at h")
    header_lines.append("      · rename_i hcond")
    header_lines.append("        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond")
    header_lines.append("        cases hs : VerifiedReplay.checkStep store idx s with")
    header_lines.append("        | none => rw [hs] at h; cases h")
    header_lines.append("        | some cl0 =>")
    header_lines.append("            rw [hs] at h")
    header_lines.append("            have ih := analyzeDedAux_implies_checkDedAux_and_arith (s2 :: rest)")
    header_lines.append("              (store.set idx cl0) (stats.set idx (analyzeStep store stats s cl0 allNS))")
    header_lines.append("              (idx + 1) (analyzeStep store stats s cl0 allNS).noShadow h")
    header_lines.append("            exact ⟨by simp [VerifiedReplay.checkDedAux, hcond.1, hs, ih.1],")
    header_lines.append("                   by simp [List.all_cons, hcond.2, ih.2]⟩")
    header_lines.append("      · cases h")
    header_lines.append("")
    header_lines.append("theorem analyzeDed_implies_checkDed_and_arith")
    header_lines.append("    {dag : VerifiedReplay.DedDAG} {f : VerifiedReplay.Formula} {st : LineStats}")
    header_lines.append("    (hA : analyzeDed dag = some (f, st)) :")
    header_lines.append("    checkDed dag = some f ∧ dagArithInd dag = true := by")
    header_lines.append("  unfold analyzeDed at hA")
    header_lines.append("  cases hAux : analyzeDedAux .empty .empty 0 true dag with")
    header_lines.append("  | none => rw [hAux] at hA; cases hA")
    header_lines.append("  | some res =>")
    header_lines.append("      rcases res with ⟨cl, st0⟩")
    header_lines.append("      rw [hAux] at hA")
    header_lines.append("      dsimp only at hA")
    header_lines.append("      split at hA")
    header_lines.append("      · rename_i hemp")
    header_lines.append("        simp only [Option.some.injEq, Prod.mk.injEq] at hA")
    header_lines.append("        rcases hA with ⟨rfl, _⟩")
    header_lines.append("        have h := analyzeDedAux_implies_checkDedAux_and_arith dag .empty .empty 0 true hAux")
    header_lines.append("        exact ⟨by simp [checkDed, h.1, hemp], h.2⟩")
    header_lines.append("      · cases hA")
    header_lines.append("")
    header_lines.append("/-! ## Section 1. Shared DAG-Interned AST Pool (`Term` / `Formula`) -/")
    header_lines.append("")
    header_lines.append(pool.render_defs())
    header_lines.append("")

    body_lines = []
    for idx, (sh, dag_str, tgt_str) in enumerate(emitted_blocks, start=2):
        lid = sh["lean_id"]
        body_lines.extend(
            [
                f"/-! ## Section {idx}. Real E11 Core `{sh['label']}` (`{sh['native_lines']}` native lines, SHA-256 `{sh['sha']}`)",
                f"    Source: `{sh['source']}`",
                f"    Receipt: `{sh['receipt']}`",
                f"    Rules exercised: `{', '.join(sh['rules'])}` -/",
                "",
                f"def {lid}_cert : VerifiedReplay.DedDAG := {dag_str}",
                "",
                f"def {lid}_target : VerifiedReplay.Formula := {tgt_str}",
                "",
                f"theorem {lid}_analyzed :",
                f"    analyzeDed {lid}_cert =",
                f"      some ({lid}_target, ⟨{sh['nodes']}, {sh['ctx_w']}, {sh['max_w']}, true⟩) := rfl",
                "",
                f"theorem {lid}_kernel_check : checkDed {lid}_cert = some {lid}_target :=",
                f"  (analyzeDed_implies_checkDed_and_arith {lid}_analyzed).1",
                "",
                f"theorem {lid}_dagArithInd : dagArithInd {lid}_cert = true :=",
                f"  (analyzeDed_implies_checkDed_and_arith {lid}_analyzed).2",
                "",
                f"theorem {lid}_noShadow_check : checkLinesNoShadow {lid}_cert = true := rfl",
                "",
                f"theorem {lid}_noShadowDed :",
                f"    HoldsNoShadowDed (checkDed_to_NatDed_public {lid}_cert {lid}_target",
                f"      {lid}_kernel_check {lid}_dagArithInd) :=",
                f"  checkLinesNoShadow_implies_HoldsNoShadowDed {lid}_cert {lid}_target",
                f"    {lid}_kernel_check {lid}_dagArithInd {lid}_noShadow_check",
                "",
                f"/-- Live kernel-compiled `TargetCalculus.RWProof` for `{sh['label']}` via",
                f"    `CheckDedNoShadowBridge.compileCheckDed_certified_of_noShadow`. -/",
                f"def {lid}_rwProof_via_noShadowBridge :=",
                f"  compileCheckDed_certified_of_noShadow {lid}_cert {lid}_target",
                f"    {lid}_kernel_check {lid}_dagArithInd {lid}_noShadow_check",
                "",
                f"/-- Literal kernel-certified `checkDomain`-passing `TargetCalculus.RWProof` for `{sh['label']}`",
                f"    with exact unshared `rwLen p <= {sh['cap']} < tower 5 < tower 1000`. -/",
                f"def {lid}_certified_rw :",
                f"    {{ p : RWProof [nnf (vrFormToTC {lid}_target) .pos] //",
                f"        checkDomain p ∧",
                f"        rwLen p ≤ {sh['cap']} ∧",
                f"        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧",
                f"        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 }} :=",
                f"  compileAnalyzedDed_certified_below_tower_1000",
                f"    {lid}_cert {lid}_target ⟨{sh['nodes']}, {sh['ctx_w']}, {sh['max_w']}, true⟩",
                f"    {lid}_analyzed rfl",
                f"    (s := {sh['s_exp']}) (w := {sh['w_exp']}) (by decide) (by decide) (by decide)",
                "",
            ]
        )

    by_id = {sh["lean_id"]: sh for sh in shards}
    # Joint 4-core theorem + negative tamper check
    body_lines.extend(
        [
            f"/-! ## Section {len(shards) + 2}. Joint 4-Core Certification Bundle & Negative Tamper Check -/",
            "",
            "/-- **Joint E11 Phase 14-17 Pure-PA Kernel Certification Theorem**:",
            "    Certifies simultaneously that all four real E11 Phase 14-17 pure-PA proof cores",
            "    (`P14-1`, `P15-1`, `P16-1`, `P17-1`, `337` total native lines) compile live inside",
            "    Lean 4's kernel into literal closed `checkDomain`-passing `TargetCalculus.RWProof`s",
            "    with exact concrete unshared `rwLen` ceilings strictly below `tower 5 < tower 1000`. -/",
            "theorem e11_phase14_to_17_all_cores_certified_rw :",
            "    (∃ p : RWProof [nnf (vrFormToTC p14_1_target) .pos],",
            f"        checkDomain p ∧ rwLen p ≤ {by_id['p14_1']['cap']} ∧",
            "        rwLen p < ProtocolC.ReceiptComposition.tower 1000) ∧",
            "    (∃ p : RWProof [nnf (vrFormToTC p15_1_target) .pos],",
            f"        checkDomain p ∧ rwLen p ≤ {by_id['p15_1']['cap']} ∧",
            "        rwLen p < ProtocolC.ReceiptComposition.tower 1000) ∧",
            "    (∃ p : RWProof [nnf (vrFormToTC p16_1_target) .pos],",
            f"        checkDomain p ∧ rwLen p ≤ {by_id['p16_1']['cap']} ∧",
            "        rwLen p < ProtocolC.ReceiptComposition.tower 1000) ∧",
            "    (∃ p : RWProof [nnf (vrFormToTC p17_1_target) .pos],",
            f"        checkDomain p ∧ rwLen p ≤ {by_id['p17_1']['cap']} ∧",
            "        rwLen p < ProtocolC.ReceiptComposition.tower 1000) :=",
            "  ⟨⟨p14_1_certified_rw.1, p14_1_certified_rw.2.1, p14_1_certified_rw.2.2.1,",
            "    Nat.lt_of_le_of_lt p14_1_certified_rw.2.2.2.1 tower_5_lt_tower_1000⟩,",
            "   ⟨p15_1_certified_rw.1, p15_1_certified_rw.2.1, p15_1_certified_rw.2.2.1,",
            "    Nat.lt_of_le_of_lt p15_1_certified_rw.2.2.2.1 tower_5_lt_tower_1000⟩,",
            "   ⟨p16_1_certified_rw.1, p16_1_certified_rw.2.1, p16_1_certified_rw.2.2.1,",
            "    Nat.lt_of_le_of_lt p16_1_certified_rw.2.2.2.1 tower_5_lt_tower_1000⟩,",
            "   ⟨p17_1_certified_rw.1, p17_1_certified_rw.2.1, p17_1_certified_rw.2.2.1,",
            "    Nat.lt_of_le_of_lt p17_1_certified_rw.2.2.2.1 tower_5_lt_tower_1000⟩⟩",
            "",
            "/-- Negative tamper test: prepending a malformed `.apply 0 0` step to real shard",
            "    `P16-1` is immediately rejected (`= none`) by `checkDed` via pure kernel `rfl`. -/",
            "theorem neg_p16_1_tampered_rejected :",
            "    checkDed (.apply 0 0 :: p16_1_cert) = none := rfl",
            "",
            "end ProtocolC.CompiledE11CoreShardsRW",
            "",
        ]
    )
    return "\n".join(header_lines + body_lines)


def main() -> None:
    paths = discover_paths()
    shards = load_e11_pa_cores(paths)
    out_path = paths["protocol_c_lean"] / "ProtocolC" / "CompiledE11CoreShardsRW.lean"
    lean_src = render_lean_module(shards)
    out_path.write_bytes(lean_src.encode("utf-8"))
    for sh in shards:
        print(
            f"[EXPORTED] {sh['label']}: lines={sh['native_lines']} nodes={sh['nodes']} "
            f"ctxW={sh['ctx_w']} maxW={sh['max_w']} cap={sh['cap']} "
            f"(s={sh['s_exp']}, w={sh['w_exp']}) sha256={sh['sha']}"
        )
    print(f"[WROTE] {out_path.name} ({len(lean_src.splitlines())} lines, {len(lean_src.encode('utf-8'))} bytes)")


if __name__ == "__main__":
    main()
