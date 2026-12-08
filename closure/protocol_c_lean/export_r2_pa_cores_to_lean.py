"""Repo-portable untrusted exporter compiling real R2 Phase 21-23 pure-PA proof cores
into kernel-checked Lean 4 certificates (`ProtocolC/CompiledR2CoreShardsRW.lean`).

TRUST BOUNDARY:
  This Python script is COMPLETELY UNTRUSTED. It invokes the R2 Phase 21-23 pure-PA
  proof builders, cross-checks their canonical SHA-256 digests against the Phase 21-23
  receipt JSONs, and emits pure Lean 4 data (`VerifiedReplay.DedDAG`, `Formula`,
  `LineStats`) plus pure-kernel `rfl` / `decide` theorems (ZERO `native_decide`,
  ZERO `sorry`, ZERO custom axioms). ALL verification runs inside Lean `4.30.0-rc2`'s
  kernel via `ProtocolC.CheckDedNoShadowBridge` and `ProtocolC.CertifiedShardCompilation`.

Zero hardcoded local paths: discovers sibling directories relative to `__file__` or
optional environment variables (`HADWIGER_R2_B6_CAP_ROWS`, `HADWIGER_UNIT_DISTANCE_CUTOFF`).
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
    p21 = json.loads((r2_dir / "r2_b6_phase21_all_heads_noshadow_receipt.json").read_text(encoding="utf-8"))
    for entry in p21["pure_pa_noshadow_cores_U1a_to_U1f"]:
        expected[entry["name"]] = (entry["formula_sha256"], int(entry["formula_ascii_len"]))
    p22 = json.loads((r2_dir / "r2_b6_phase22_rw_certified_ports_and_finebox_splice_receipt.json").read_text(encoding="utf-8"))
    for entry in p22["pure_pa_noshadow_cores_V1a_V1b"]:
        expected[entry["name"]] = (entry["formula_sha256"], int(entry["formula_ascii_len"]))
    p23 = json.loads((r2_dir / "r2_b6_phase23_supplier_prewiring_and_compiler_audit_receipt.json").read_text(encoding="utf-8"))
    for entry in p23["pure_pa_noshadow_cores_W1a_W1b"]:
        expected[entry["name"]] = (entry["formula_sha256"], int(entry["formula_ascii_len"]))
    return expected


def export_cores(selected: list[str], out_path: Path, namespace_name: str | None = None) -> list[dict]:
    ns = namespace_name or f"ProtocolC.{out_path.stem}"
    paths = discover_paths()
    r2_dir = paths["r2_b6_cap_rows"]
    sys.path.insert(0, str(r2_dir))

    import prove_b6_phase21_all_heads_noshadow_and_rw_ports as p21
    import prove_b6_phase22_rw_certified_ports_and_finebox_splice as p22
    import prove_b6_phase23_supplier_prewiring_and_compiler_audit as p23
    from tree3_recurrence_proof import encode

    builders = {
        "u1f": ("U1f_rank106_transport_81fb1c2e", p21.prove_u1f_rank106_transport_81fb1c2e),
        "v1a": ("V1a_noshadow_finebox_r2_and_rank30_transport", p22.prove_v1a_noshadow_finebox_r2_and_rank30_transport),
        "w1a": ("W1a_noshadow_supplier_prewiring_ports", p23.prove_w1a_noshadow_supplier_prewiring_ports),
        "u1e": ("U1e_noshadow_six_col_196_199_and_7f8b08f5_congruence", p21.prove_u1e_noshadow_six_col_196_199_and_7f8b08f5_congruence),
    }

    expected = load_expected_receipt_hashes(r2_dir)
    pool = LeanAstPool(prefix="r2c")
    records: list[dict] = []

    built: list[tuple[str, str, object, str, int, dict[str, int]]] = []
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
        pool.count_formula(concl)
        built.append((key, full_name, ded, sha, exp_len, st))

    rendered_shards: list[tuple[str, str, list[str], str, str, int, dict[str, int]]] = []
    for key, full_name, ded, sha, ascii_len, st in built:
        steps_str = [pool.emit_step(ln.rule, ln.parents, ln.data) for ln in ded.lines]
        target_str = pool.emit_formula(ded.lines[-1].formula)
        rendered_shards.append((key, full_name, steps_str, target_str, sha, ascii_len, st))
        records.append({
            "key": key,
            "name": full_name,
            "lines": len(ded.lines),
            "formula_sha256": sha,
            "formula_ascii_len": ascii_len,
            "stats": st,
        })

    out: list[str] = [
        "/-",
        "  Protocol C (`CP-R2-CORES-RW`): Kernel-Compiled Real R2 Phase 21-23 Pure-PA Cores",
        "  into `checkDomain`-Certified `TargetCalculus.RWProof`s Below `tower 5 < tower 1000`",
        "  ====================================================================================",
        "  Generated by `export_r2_pa_cores_to_lean.py` (untrusted exporter); ALL verification",
        "  executes strictly inside Lean `4.30.0-rc2`'s kernel (`Init` + `ProtocolC.*` ONLY —",
        "  ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).",
        "",
        "  Each embedded R2 pure-PA proof core is independently verified for:",
        "    1. Exact `VerifiedReplay.checkDed dag = some target` (`by rfl`),",
        "    2. Exact arithmetic-induction admissibility `dagArithInd dag = true` (`by rfl`),",
        "    3. Exact closedness `target.isClosed = true` and canonical `TargetCalculus.asciiLen`",
        "       matching the Phase 21-23 receipt JSONs bit-for-bit (`by rfl`),",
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
        f"namespace {ns}",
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

    out.append("/-! ## Section 2. Kernel-Compiled R2 Phase 21-23 Pure-PA Core Shards -/")
    out.append("")

    axiom_exports: list[str] = []

    for key, full_name, steps_str, target_str, sha, ascii_len, st in rendered_shards:
        depth_opt = "set_option maxRecDepth 16384 in\n"
        out.append(f"/-! ### Shard `{full_name}` (`{len(steps_str)}` native lines, SHA-256 `{sha[:16]}...`) -/")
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
        out.append(f"{depth_opt}theorem {key}_target_closed : {key}_target.isClosed = true := rfl")
        out.append(f"{depth_opt}theorem {key}_target_asciiLen : asciiLen (vrFormToTC {key}_target) = {ascii_len} := rfl")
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
            f"{key}_noShadow_check",
            f"{key}_noShadowDed",
            f"{key}_rwProof_via_noShadowBridge",
            f"{key}_analyzeDed",
            f"{key}_certified_rwProof_below_tower_1000",
            f"{key}_rwLen_lt_pow2",
            f"{key}_rwLen_lt_tower_1000",
            f"{key}_sound",
        ])

    out.append(f"end {ns}")
    out.append("")
    out.append("-- Pure-kernel axiom audit: MUST be ⊆ {propext, Classical.choice, Quot.sound}")
    out.append("-- (ZERO sorryAx, ZERO Lean.ofReduceBool, ZERO Lean.trustCompiler!)")
    for ex in axiom_exports:
        out.append(f"#print axioms {ns}.{ex}")

    out_path.write_text("\n".join(out) + "\n", encoding="utf-8", newline="\n")
    return records


def main() -> None:
    parser = argparse.ArgumentParser(description="Export real R2 Phase 21-23 pure-PA proof cores to Lean 4.")
    parser.add_argument(
        "--shards",
        default="u1f,v1a,w1a",
        help="Comma-separated shard keys to export (default: u1f,v1a,w1a; full set: u1f,v1a,w1a,u1e).",
    )
    parser.add_argument(
        "--out",
        default=None,
        help="Output .lean path (defaults to ProtocolC/CompiledR2CoreShardsRW.lean).",
    )
    args = parser.parse_args()
    paths = discover_paths()
    out_path = Path(args.out).resolve() if args.out else paths["protocol_c_lean"] / "ProtocolC" / "CompiledR2CoreShardsRW.lean"
    selected = [s.strip().lower() for s in args.shards.split(",") if s.strip()]
    records = export_cores(selected, out_path)
    print(json.dumps({"out": str(out_path.name), "shards": records}, indent=2))


if __name__ == "__main__":
    main()
