"""Repo-portable untrusted exporter compiling real R2 Phase 24-26 pure-PA
zero-shadowing proof cores (`Y1a`, `X1a`, `X1b`, `X1c`, `Y1b`, `Z1b`) into
kernel-checked Lean 4 certificates (`ProtocolC/CompiledR2Phase24To26CoresRW.lean`).

TRUST BOUNDARY:
  This Python script is COMPLETELY UNTRUSTED. It builds compact modular pure-PA
  `CutDAG` / `DedDAG` proof witnesses for the Phase 24-26 pure-PA cores, verifies
  their canonical conclusion SHA-256 digests and ASCII lengths bit-for-bit against
  the Phase 24-26 receipt JSONs, and emits pure Lean 4 data (`VerifiedReplay.DedDAG`,
  `Formula`, `LineStats`, `CutDAG`) plus pure-kernel `rfl` / `decide` theorems
  (ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms). ALL verification executes
  strictly inside Lean `4.30.0-rc2`'s kernel via `ProtocolC.CheckDedNoShadowBridge`
  and `ProtocolC.CertifiedShardCompilation` (`Init` + `ProtocolC.*` ONLY, 0 Mathlib).

Zero hardcoded local paths: discovers sibling directories relative to `__file__` or
optional environment variable `HADWIGER_R2_B6_CAP_ROWS`.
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

DISCREPANCY_6_FACTOR_RANKS = (50, 63, 67, 157, 442, 546)
TARGET_RANKS_10 = (62, 84, 106, 110, 139, 156, 177, 187, 107, 195)


def discover_paths() -> dict[str, Path]:
    here = Path(__file__).resolve().parent
    closure_dir = here.parent

    env = os.environ.get("HADWIGER_R2_B6_CAP_ROWS")
    if env:
        r2_dir = Path(env).resolve()
        if r2_dir.exists():
            return {"protocol_c_lean": here, "r2_b6_cap_rows": r2_dir}

    r2_dir = closure_dir / "r2_b6_cap_rows"
    if not r2_dir.exists():
        raise FileNotFoundError(f"Could not locate r2_b6_cap_rows directory at {r2_dir}")
    return {"protocol_c_lean": here, "r2_b6_cap_rows": r2_dir}


# ---------------------------------------------------------------------------
# 1. Exact Python mirror of `TargetCalculus.{termLen, asciiLen, nnfLen}`,
#    `noShadowingNNF`, and `CertifiedShardCompilation.{analyzeStep, cutChainOverhead}`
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


def vr_form_noshadow(f: tuple, bn: frozenset[int] = frozenset(), bs: frozenset[int] = frozenset()) -> bool:
    tag = f[0]
    if tag in ("=", "m"):
        return True
    if tag == "!":
        return vr_form_noshadow(f[1], bn, bs)
    if tag in ("&", "|", ">"):
        return vr_form_noshadow(f[1], bn, bs) and vr_form_noshadow(f[2], bn, bs)
    if tag in ("A", "E"):
        b = f[1]
        if b[0] == "v":
            if b[1] in bn:
                return False
            return vr_form_noshadow(f[2], bn | {b[1]}, bs)
        if b[1] in bs:
            return False
        return vr_form_noshadow(f[2], bn, bs | {b[1]})
    raise ValueError(f"Unknown formula: {f!r}")


def audit_ded_noshadow(ded) -> bool:
    for ln in ded.lines:
        if not vr_form_noshadow(ln.formula):
            return False
        if ln.rule == "subst" and not vr_form_noshadow(ln.data[1]):
            return False
    return True


def cut_mp_overhead(a: tuple, b: tuple) -> int:
    return 32 * (tc_nnf_len(a, True) + tc_nnf_len(b, True) + 4) ** 2


def imp_chain_py(ps: list[tuple], target: tuple) -> tuple:
    out = target
    for p in reversed(ps):
        out = (">", p, out)
    return out


def cut_chain_overhead(ps: list[tuple], target: tuple) -> int:
    total = 0
    for idx, a in enumerate(ps):
        total += cut_mp_overhead(a, imp_chain_py(ps[idx + 1 :], target))
    return total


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
# 2. Pure-PA Modular Proof Builders (Exact Bit-for-Bit Phase 24-26 Cores)
# ---------------------------------------------------------------------------

def build_all_phase24_26_cores(cap):
    from tree3_spindle_cover import cases, close
    from tree3_spindle_natural_polynomial import mul
    from tree3_spindle_tuple_graph import RowProof

    Deduction = cap.Deduction
    ZERO, add, arrow, equal, exists, forall, free, pair, setvar, slack, succ, v = (
        cap.ZERO, cap.add, cap.arrow, cap.equal, cap.exists, cap.forall,
        cap.free, cap.pair, cap.setvar, cap.slack, cap.succ, cap.v,
    )
    slack_v = slack(ZERO, ZERO)[1]

    @cache
    def num_t(n: int) -> tuple:
        t = ZERO
        for _ in range(n):
            t = succ(t)
        return t

    def scale(c: int, t: tuple) -> tuple:
        return mul(num_t(c), t)

    def pack_conj(d, lines: list[int]) -> int:
        return RowProof(d).together(lines)

    def unpack_conj(d, line: int, n: int) -> list[int]:
        return RowProof(d).project(line, n)

    def unpack_subset(d, line: int, n: int, indices: list[int]) -> dict[int, int]:
        """Project ONLY the requested leaf indices from a balanced `RowProof.together` tree,
        caching shared internal `left`/`right` projections."""
        wanted = set(indices)
        cache_node: dict[tuple[int, int, int], int] = {(line, 0, n): line}
        res: dict[int, int] = {}

        def go(ln: int, lo: int, count: int) -> None:
            if not any(lo <= idx < lo + count for idx in wanted):
                return
            if count == 1:
                res[lo] = ln
                return
            m = count // 2
            if any(lo <= idx < lo + m for idx in wanted):
                key_l = (ln, lo, m)
                if key_l not in cache_node:
                    cache_node[key_l] = d.infer("left", [ln])
                go(cache_node[key_l], lo, m)
            if any(lo + m <= idx < lo + count for idx in wanted):
                key_r = (ln, lo + m, count - m)
                if key_r not in cache_node:
                    cache_node[key_r] = d.infer("right", [ln])
                go(cache_node[key_r], lo + m, count - m)

        go(line, 0, n)
        return res

    def make_ring_helpers(d, az, ad, assoc, comm, slot):
        def add_zero_l(t):
            return d.trans(d.spec(comm, ZERO, t), d.spec(az, t))

        def add_succ_l(x, y):
            return d.trans(
                d.spec(comm, succ(x), y),
                d.spec(ad, y, x),
                d.infer("cong", [d.spec(comm, y, x)], [slot, succ(slot)]),
            )

        def add_one_r(t):
            return d.trans(
                d.spec(ad, t, ZERO),
                d.infer("cong", [d.spec(az, t)], [slot, succ(slot)]),
            )

        def add_swap_mid(x, y, z):
            return d.trans(
                d.infer("sym", [d.spec(assoc, x, y, z)]),
                d.infer("cong", [d.spec(comm, x, y)], [slot, add(slot, z)]),
                d.spec(assoc, y, x, z),
            )

        def add_pair_swap(a, b, c, e):
            return d.trans(
                d.spec(assoc, a, b, add(c, e)),
                d.infer("cong", [add_swap_mid(b, c, e)], [slot, add(a, slot)]),
                d.infer("sym", [d.spec(assoc, a, c, add(b, e))]),
            )

        def num_add_eq(a: int, b: int) -> int:
            cur = d.spec(az, num_t(a))
            for k in range(b):
                cur = d.trans(
                    d.spec(ad, num_t(a), num_t(k)),
                    d.infer("cong", [cur], [slot, succ(slot)]),
                )
            return cur

        return add_zero_l, add_succ_l, add_one_r, add_swap_mid, add_pair_swap, num_add_eq

    def make_double_eq(d, dist_left, left_one, eq_1_1_2, slot):
        def double_eq(t):
            return d.trans(
                d.infer("cong", [d.infer("sym", [eq_1_1_2])], [slot, mul(slot, t)]),
                d.spec(dist_left, num_t(1), num_t(1), t),
                d.infer("cong", [d.spec(left_one, t)], [slot, add(slot, scale(1, t))]),
                d.infer("cong", [d.spec(left_one, t)], [slot, add(t, slot)]),
            )
        return double_eq

    # =========================================================================
    # A. Monolithic Core `Y1a` (56 lines, exact `d1192fea...`)
    # =========================================================================
    def build_y1a():
        d = Deduction()
        r = RowProof(d)
        S_m1a, S_hv, S_cod, S_l2 = setvar(1021), setvar(1022), setvar(1023), setvar(1024)
        S_n2, S_p3 = setvar(1025), setvar(1026)
        w1 = v(16101)
        f_m1a, f_hv, f_cod, f_l2 = ("m", w1, S_m1a), ("m", w1, S_hv), ("m", w1, S_cod), ("m", w1, S_l2)
        f_n2, f_p3 = ("m", w1, S_n2), ("m", w1, S_p3)
        h_m1a, h_hv, h_cod, h_l2 = r.hyp(f_m1a), r.hyp(f_hv), r.hyp(f_cod), r.hyp(f_l2)
        h_n2_imp = r.hyp(arrow(f_m1a, arrow(f_hv, arrow(f_cod, arrow(f_l2, f_n2)))))
        h_p3_imp = r.hyp(arrow(f_n2, f_p3))
        law1 = close(
            d, [h_m1a, h_hv, h_cod, h_l2, h_n2_imp, h_p3_imp],
            r.apply(h_p3_imp, r.apply(h_n2_imp, h_m1a, h_hv, h_cod, h_l2)),
            [S_m1a, S_hv, S_cod, S_l2, S_n2, S_p3, w1],
        )

        S_undil0, S_raw1, S_b5dil, S_bern = setvar(1027), setvar(1028), setvar(1029), setvar(1030)
        w2 = v(16102)
        f_undil0, f_raw1 = ("m", w2, S_undil0), ("m", w2, S_raw1)
        h_u0 = r.hyp(f_undil0)
        h_u_rej = r.hyp(arrow(f_undil0, ("!", f_raw1)))
        law2a = close(d, [h_u0, h_u_rej], r.apply(h_u_rej, h_u0), [S_undil0, S_raw1, w2])

        w3 = v(16103)
        f_b5dil_3, f_raw1_3, f_bern_3 = ("m", w3, S_b5dil), ("m", w3, S_raw1), ("m", w3, S_bern)
        h_b5 = r.hyp(f_b5dil_3)
        h_b5_raw1 = r.hyp(arrow(f_b5dil_3, f_raw1_3))
        h_b5_bern = r.hyp(arrow(f_b5dil_3, f_bern_3))
        law2b = close(
            d, [h_b5, h_b5_raw1, h_b5_bern],
            r.together([r.apply(h_b5_raw1, h_b5), r.apply(h_b5_bern, h_b5)]),
            [S_b5dil, S_raw1, S_bern, w3],
        )
        law2 = r.together([law2a, law2b])

        S_fg, S_r195 = setvar(1031), setvar(1032)
        w4 = v(16104)
        f_fg, f_r195 = ("m", w4, S_fg), ("m", w4, S_r195)
        h_fg = r.hyp(f_fg)
        h_fg_imp = r.hyp(arrow(f_fg, f_r195))
        law3 = close(d, [h_fg, h_fg_imp], r.apply(h_fg_imp, h_fg), [S_fg, S_r195, w4])

        out = r.together([law1, law2, law3])
        assert not free(d.lines[out].formula) and not d.lines[out].assumptions
        return d

    # =========================================================================
    # B. Shared PA Semiring / Order / Slack Library Nodes (reused by X1a, Y1b, Z1b!)
    #    Uses EXACT `Polynomial` variable indices so `X1a`'s exported ring laws
    #    match `20be4696...` bit-for-bit!
    # =========================================================================
    def build_shared_pa_lib():
        # --- Shared Node 0: `pa_ring` (234L): exact 7 PA semiring laws ---
        d = Deduction()
        az = d.infer("addzero")
        ad = d.infer("addsucc")
        mz = d.infer("mulzero")
        ms = d.infer("mulsucc")
        sl = v(19)

        def rcong(eq_l, tmpl):
            return d.infer("cong", [eq_l], [sl, tmpl])

        # Exact Polynomial binders:
        #   add_assoc: v(10), v(11), v(14)
        #   add_comm:  v(10), v(14)
        #   mul_dist_r: v(80), v(81), v(82)
        #   mul_dist_l: v(94), v(95), v(96)
        #   mul_comm:  v(97), v(98)
        #   mul_assoc: v(83), v(84), v(85)
        #   mul_left_one: v(85)
        vx, vy, vz = v(10), v(11), v(14)
        f_ass = equal(add(add(vx, vy), vz), add(vx, add(vy, vz)))
        b_ass = d.trans(d.spec(az, add(vx, vy)), rcong(d.infer("sym", [d.spec(az, vy)]), add(vx, sl)))
        ih = d.infer("hyp", [], [f_ass])
        s_ass = close(
            d, [ih],
            d.trans(
                d.spec(ad, add(vx, vy), vz),
                rcong(ih, succ(sl)),
                d.infer("sym", [d.spec(ad, vx, add(vy, vz))]),
                rcong(d.infer("sym", [d.spec(ad, vy, vz)]), add(vx, sl)),
            ),
            [vz],
        )
        add_assoc = close(d, [], d.infer("ind", [b_ass, s_ass], [vz, f_ass]), [vx, vy])

        f_z0 = equal(add(ZERO, vx), vx)
        b_z0 = d.spec(az, ZERO)
        ih = d.infer("hyp", [], [f_z0])
        s_z0 = close(d, [ih], d.trans(d.spec(ad, ZERO, vx), rcong(ih, succ(sl))), [vx])
        add_zero_l = d.infer("ind", [b_z0, s_z0], [vx, f_z0])

        va, vb = v(4), v(5)
        f_sl = equal(add(succ(va), vb), succ(add(va, vb)))
        b_sl = d.trans(d.spec(az, succ(va)), rcong(d.infer("sym", [d.spec(az, va)]), succ(sl)))
        ih = d.infer("hyp", [], [f_sl])
        s_sl = close(
            d, [ih],
            d.trans(
                d.spec(ad, succ(va), vb),
                rcong(ih, succ(sl)),
                rcong(d.infer("sym", [d.spec(ad, va, vb)]), succ(sl)),
            ),
            [vb],
        )
        add_succ_l = close(d, [], d.infer("ind", [b_sl, s_sl], [vb, f_sl]), [va])

        f_ac = equal(add(vx, vz), add(vz, vx))
        b_ac = d.trans(d.spec(az, vx), d.infer("sym", [d.spec(add_zero_l, vx)]))
        ih = d.infer("hyp", [], [f_ac])
        s_ac = close(
            d, [ih],
            d.trans(d.spec(ad, vx, vz), rcong(ih, succ(sl)), d.infer("sym", [d.spec(add_succ_l, vz, vx)])),
            [vz],
        )
        add_comm = close(d, [], d.infer("ind", [b_ac, s_ac], [vz, f_ac]), [vx])

        vd1, vd2, vd3 = v(80), v(81), v(82)
        f_dr = equal(mul(vd1, add(vd2, vd3)), add(mul(vd1, vd2), mul(vd1, vd3)))
        b_dr = d.trans(
            rcong(d.spec(az, vd2), mul(vd1, sl)),
            d.infer("sym", [d.spec(az, mul(vd1, vd2))]),
            rcong(d.infer("sym", [d.spec(mz, vd1)]), add(mul(vd1, vd2), sl)),
        )
        ih = d.infer("hyp", [], [f_dr])
        s_dr = close(
            d, [ih],
            d.trans(
                rcong(d.spec(ad, vd2, vd3), mul(vd1, sl)),
                d.spec(ms, vd1, add(vd2, vd3)),
                rcong(ih, add(sl, vd1)),
                d.spec(add_assoc, mul(vd1, vd2), mul(vd1, vd3), vd1),
                rcong(d.infer("sym", [d.spec(ms, vd1, vd3)]), add(mul(vd1, vd2), sl)),
            ),
            [vd3],
        )
        mul_dist_r = close(d, [], d.infer("ind", [b_dr, s_dr], [vd3, f_dr]), [vd1, vd2])

        vmz = v(9)
        f_mz0 = equal(mul(ZERO, vmz), ZERO)
        b_mz0 = d.spec(mz, ZERO)
        ih = d.infer("hyp", [], [f_mz0])
        s_mz0 = close(d, [ih], d.trans(d.spec(ms, ZERO, vmz), d.spec(az, mul(ZERO, vmz)), ih), [vmz])
        mul_zero_l = d.infer("ind", [b_mz0, s_mz0], [vmz, f_mz0])

        vms1, vms2 = v(12), v(13)
        f_msl = equal(mul(succ(vms1), vms2), add(mul(vms1, vms2), vms2))
        b_msl = d.trans(
            d.spec(mz, succ(vms1)),
            d.infer("sym", [d.spec(mz, vms1)]),
            d.infer("sym", [d.spec(az, mul(vms1, ZERO))]),
        )
        ih = d.infer("hyp", [], [f_msl])
        s_msl = close(
            d, [ih],
            d.trans(
                d.spec(ms, succ(vms1), vms2),
                rcong(ih, add(sl, succ(vms1))),
                d.spec(ad, add(mul(vms1, vms2), vms2), vms1),
                rcong(d.spec(add_assoc, mul(vms1, vms2), vms2, vms1), succ(sl)),
                rcong(d.spec(add_comm, vms2, vms1), succ(add(mul(vms1, vms2), sl))),
                rcong(d.infer("sym", [d.spec(add_assoc, mul(vms1, vms2), vms1, vms2)]), succ(sl)),
                d.infer("sym", [d.spec(ad, add(mul(vms1, vms2), vms1), vms2)]),
                rcong(d.infer("sym", [d.spec(ms, vms1, vms2)]), add(sl, succ(vms2))),
            ),
            [vms2],
        )
        mul_succ_l = close(d, [], d.infer("ind", [b_msl, s_msl], [vms2, f_msl]), [vms1])

        vmc1, vmc2 = v(97), v(98)
        f_mc = equal(mul(vmc1, vmc2), mul(vmc2, vmc1))
        b_mc = d.trans(d.spec(mz, vmc1), d.infer("sym", [d.spec(mul_zero_l, vmc1)]))
        ih = d.infer("hyp", [], [f_mc])
        s_mc = close(
            d, [ih],
            d.trans(d.spec(ms, vmc1, vmc2), rcong(ih, add(sl, vmc1)), d.infer("sym", [d.spec(mul_succ_l, vmc2, vmc1)])),
            [vmc2],
        )
        mul_comm = close(d, [], d.infer("ind", [b_mc, s_mc], [vmc2, f_mc]), [vmc1])

        vdl1, vdl2, vdl3 = v(94), v(95), v(96)
        e_dl = d.trans(
            d.spec(mul_comm, add(vdl1, vdl2), vdl3),
            d.spec(mul_dist_r, vdl3, vdl1, vdl2),
            rcong(d.spec(mul_comm, vdl3, vdl1), add(sl, mul(vdl3, vdl2))),
            rcong(d.spec(mul_comm, vdl3, vdl2), add(mul(vdl1, vdl3), sl)),
        )
        mul_dist_l = close(d, [], e_dl, [vdl1, vdl2, vdl3])

        vma1, vma2, vma3 = v(83), v(84), v(85)
        f_ma = equal(mul(mul(vma1, vma2), vma3), mul(vma1, mul(vma2, vma3)))
        b_ma = d.trans(
            d.spec(mz, mul(vma1, vma2)),
            d.infer("sym", [d.spec(mz, vma1)]),
            rcong(d.infer("sym", [d.spec(mz, vma2)]), mul(vma1, sl)),
        )
        ih = d.infer("hyp", [], [f_ma])
        s_ma = close(
            d, [ih],
            d.trans(
                d.spec(ms, mul(vma1, vma2), vma3),
                rcong(ih, add(sl, mul(vma1, vma2))),
                d.infer("sym", [d.spec(mul_dist_r, vma1, mul(vma2, vma3), vma2)]),
                rcong(d.infer("sym", [d.spec(ms, vma2, vma3)]), mul(vma1, sl)),
            ),
            [vma3],
        )
        mul_assoc = close(d, [], d.infer("ind", [b_ma, s_ma], [vma3, f_ma]), [vma1, vma2])

        vlo = v(85)
        mul_left_one = close(
            d, [],
            d.trans(
                d.spec(mul_succ_l, ZERO, vlo),
                rcong(d.spec(mul_zero_l, vlo), add(sl, vlo)),
                d.spec(add_zero_l, vlo),
            ),
            [vlo],
        )
        # Compact extra helpers exported by `pa_ring` so all downstream nodes avoid re-proving them:
        # `add_one_r`, `eq_1_1_2`, `eq_2_2_4`, `eq_4_4_8`, `double_eq`
        va1 = v(15)
        add_one_r_thm = close(
            d, [],
            d.trans(d.spec(ad, va1, ZERO), rcong(d.spec(az, va1), succ(sl))),
            [va1],
        )
        def r_add_num(a_n: int, b_n: int) -> int:
            cur_e = d.spec(az, num_t(a_n))
            for kk in range(b_n):
                cur_e = d.trans(d.spec(ad, num_t(a_n), num_t(kk)), rcong(cur_e, succ(sl)))
            return cur_e
        eq_1_1_2 = r_add_num(1, 1)
        eq_2_2_4 = r_add_num(2, 2)
        eq_4_4_8 = r_add_num(4, 4)
        vdbl = v(16)
        double_eq_thm = close(
            d, [],
            d.trans(
                rcong(d.infer("sym", [eq_1_1_2]), mul(sl, vdbl)),
                d.spec(mul_dist_l, num_t(1), num_t(1), vdbl),
                rcong(d.spec(mul_left_one, vdbl), add(sl, scale(1, vdbl))),
                rcong(d.spec(mul_left_one, vdbl), add(vdbl, sl)),
            ),
            [vdbl],
        )
        pack_conj(d, [
            add_assoc, add_comm, mul_dist_r, mul_dist_l, mul_comm, mul_assoc, mul_left_one,
            add_zero_l, add_succ_l, add_one_r_thm, double_eq_thm, eq_1_1_2, eq_2_2_4, eq_4_4_8,
        ])
        f_ring = d.lines[-1].formula
        d_ring = d

        # --- Shared Node 1: `pa_order` (premise [pa_ring]):
        #     `add_cancel_left ∧ add_cancel_right ∧ zero_or_succ ∧ add_eq_zero_left ∧ le_total ∧ slack_total_strict`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        r_parts = unpack_subset(d, hr, 14, [0, 1, 7, 8, 9])
        o_assoc, o_comm = r_parts[0], r_parts[1]
        o_azl, o_asl, o_a1r = r_parts[7], r_parts[8], r_parts[9]
        o_az = d.infer("addzero")
        o_ad = d.infer("addsucc")
        o_si = d.infer("succinj")
        o_nz = d.infer("succnonzero")
        slot = v(199)
        add_zero_l = lambda t: d.spec(o_azl, t)
        add_succ_l = lambda x, y: d.spec(o_asl, x, y)
        add_one_r = lambda t: d.spec(o_a1r, t)

        vc, vx, vy = v(101), v(102), v(103)
        f_cancel = forall(vx, forall(vy, arrow(equal(add(vc, vx), add(vc, vy)), equal(vx, vy))))
        h_c0 = r.hyp(equal(add(ZERO, vx), add(ZERO, vy)))
        base_cancel = close(d, [h_c0], d.trans(d.infer("sym", [add_zero_l(vx)]), h_c0, add_zero_l(vy)), [vx, vy])
        ih_c = r.hyp(f_cancel)
        h_cs = r.hyp(equal(add(succ(vc), vx), add(succ(vc), vy)))
        eq_succ = d.trans(d.infer("sym", [add_succ_l(vc, vx)]), h_cs, add_succ_l(vc, vy))
        eq_prev = r.apply(d.spec(o_si, add(vc, vx), add(vc, vy)), eq_succ)
        step_cancel = close(d, [ih_c], close(d, [h_cs], r.apply(d.spec(ih_c, vx, vy), eq_prev), [vx, vy]), [vc])
        add_cancel_left = d.infer("ind", [base_cancel, step_cancel], [vc, f_cancel])

        h_cr = r.hyp(equal(add(vx, vc), add(vy, vc)))
        e_cr = d.trans(d.spec(o_comm, vc, vx), h_cr, d.spec(o_comm, vy, vc))
        add_cancel_right = close(d, [h_cr], r.apply(d.spec(add_cancel_left, vc, vx, vy), e_cr), [vc, vx, vy])

        va, vap = v(104), v(105)
        f_zos = ("|", equal(va, ZERO), exists(vap, equal(va, succ(vap))))
        base_zos = d.infer("orleft", [d.infer("reflex", (), (ZERO,))], [exists(vap, equal(ZERO, succ(vap)))])
        ih_zos = r.hyp(f_zos)
        wit_s = d.infer("witness", [d.infer("reflex", (), (succ(va),))], [vap, equal(succ(va), succ(vap)), va])
        step_zos = close(d, [ih_zos], d.infer("orright", [wit_s], [equal(succ(va), ZERO)]), [va])
        zero_or_succ = d.infer("ind", [base_zos, step_zos], [va, f_zos])

        h_az0 = r.hyp(equal(add(vx, vy), ZERO))
        def az0_succ(hs):
            def open_p(hp):
                e_s0 = d.trans(
                    d.infer("sym", [add_succ_l(vap, vy)]),
                    d.infer("cong", [d.infer("sym", [hp])], [slot, add(slot, vy)]),
                    h_az0,
                )
                return d.infer("explode", [e_s0, d.spec(o_nz, add(vap, vy))], [equal(vx, ZERO)])
            return r.open_many(hs, [vap], open_p)
        add_eq_zero_left = close(d, [h_az0], cases(d, d.spec(zero_or_succ, vx), lambda h0: h0, az0_succ), [vx, vy])

        vd_t, vdp = v(106), v(107)
        f_tot = forall(vy, ("|", slack(vx, vy), slack(vy, vx)))
        w0 = d.infer("witness", [add_zero_l(vy)], [slack_v, equal(add(ZERO, slack_v), vy), vy])
        base_tot = close(d, [], d.infer("orleft", [w0], [slack(vy, ZERO)]), [vy])
        ih_tot = r.hyp(f_tot)

        def tot_left(h_l):
            def open_dl(hdl):
                def c_d0(hd0):
                    e_yx = d.trans(d.infer("sym", [hdl]), d.infer("cong", [hd0], [slot, add(vx, slot)]), d.spec(o_az, vx))
                    e_sy = d.trans(add_one_r(vy), d.infer("cong", [e_yx], [slot, succ(slot)]))
                    w_r = d.infer("witness", [e_sy], [slack_v, equal(add(vy, slack_v), succ(vx)), succ(ZERO)])
                    return d.infer("orright", [w_r], [slack(succ(vx), vy)])

                def c_ds(hds):
                    def open_dp(hdp):
                        e_l = d.trans(
                            add_succ_l(vx, vdp),
                            d.infer("sym", [d.spec(o_ad, vx, vdp)]),
                            d.infer("cong", [d.infer("sym", [hdp])], [slot, add(vx, slot)]),
                            hdl,
                        )
                        w_l = d.infer("witness", [e_l], [slack_v, equal(add(succ(vx), slack_v), vy), vdp])
                        return d.infer("orleft", [w_l], [slack(vy, succ(vx))])
                    return r.open_many(hds, [vdp], open_dp)

                return cases(d, d.spec(zero_or_succ, vd_t), c_d0, c_ds)
            return r.open_many(h_l, [vd_t], open_dl)

        def tot_right(h_r):
            def open_dr(hdr):
                e_r = d.trans(d.spec(o_ad, vy, vd_t), d.infer("cong", [hdr], [slot, succ(slot)]))
                w_r = d.infer("witness", [e_r], [slack_v, equal(add(vy, slack_v), succ(vx)), succ(vd_t)])
                return d.infer("orright", [w_r], [slack(succ(vx), vy)])
            return r.open_many(h_r, [vd_t], open_dr)

        step_tot = close(d, [ih_tot], close(d, [], cases(d, d.spec(ih_tot, vy), tot_left, tot_right), [vy]), [vx])
        le_total = d.infer("ind", [base_tot, step_tot], [vx, f_tot])

        def st_right(h_yx):
            def open_w(hw):
                def cw0(h0):
                    e_xy = d.trans(
                        d.spec(o_az, vx),
                        d.infer("sym", [hw]),
                        d.infer("cong", [h0], [slot, add(vy, slot)]),
                        d.spec(o_az, vy),
                    )
                    w_l = d.infer("witness", [e_xy], [slack_v, equal(add(vx, slack_v), vy), ZERO])
                    return d.infer("orleft", [w_l], [slack(succ(vy), vx)])

                def cws(hs):
                    def open_wp(hwp):
                        e_r = d.trans(
                            add_succ_l(vy, vdp),
                            d.infer("sym", [d.spec(o_ad, vy, vdp)]),
                            d.infer("cong", [d.infer("sym", [hwp])], [slot, add(vy, slot)]),
                            hw,
                        )
                        w_r = d.infer("witness", [e_r], [slack_v, equal(add(succ(vy), slack_v), vx), vdp])
                        return d.infer("orright", [w_r], [slack(vx, vy)])
                    return r.open_many(hs, [vdp], open_wp)

                return cases(d, d.spec(zero_or_succ, vd_t), cw0, cws)
            return r.open_many(h_yx, [vd_t], open_w)

        slack_total_strict = close(
            d, [],
            cases(d, d.spec(le_total, vx, vy), lambda hl: d.infer("orleft", [hl], [slack(succ(vy), vx)]), st_right),
            [vx, vy],
        )
        ord_body = pack_conj(d, [add_cancel_left, add_cancel_right, zero_or_succ, add_eq_zero_left, le_total, slack_total_strict])
        f_order = d.lines[ord_body].formula
        d.infer("intro", [hr, ord_body])
        d_order = d

        # --- Shared Node 2: `pa_slack` (premises [pa_ring, pa_order]):
        #     `slack_refl ∧ slack_add ∧ slack_trans ∧ slack_scale ∧ slack_eq ∧ slack_succ_l ∧ slack_antisym ∧ mul_slack_cancel_right`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        ho = d.infer("hyp", [], [f_order])
        r_parts = unpack_subset(d, hr, 14, [0, 1, 2, 4, 7, 8])
        s_assoc, s_comm, s_distr, s_mcomm = r_parts[0], r_parts[1], r_parts[2], r_parts[4]
        s_azl, s_asl = r_parts[7], r_parts[8]
        o_parts = unpack_subset(d, ho, 6, [0, 3, 5])
        s_cancel_l, s_az0_l, s_tot_strict = o_parts[0], o_parts[3], o_parts[5]
        s_az = d.infer("addzero")
        s_ad = d.infer("addsucc")
        s_ms = d.infer("mulsucc")
        s_si = d.infer("succinj")
        s_nz = d.infer("succnonzero")
        slot = v(199)
        _, _, _, _, add_pair_swap, _ = make_ring_helpers(d, s_az, s_ad, s_assoc, s_comm, slot)
        add_zero_l = lambda t: d.spec(s_azl, t)
        add_succ_l = lambda x, y: d.spec(s_asl, x, y)

        vs1, vs2, vs3, vs4, vd1, vd2 = v(182), v(183), v(184), v(185), v(186), v(187)
        slack_refl = close(
            d, [], d.infer("witness", [d.spec(s_az, vs1)], [slack_v, equal(add(vs1, slack_v), vs1), ZERO]), [vs1]
        )

        h_sa1, h_sa2 = r.hyp(slack(vs1, vs2)), r.hyp(slack(vs3, vs4))
        def open_sa1(h1):
            def open_sa2(h2):
                e = d.trans(
                    add_pair_swap(vs1, vs3, vd1, vd2),
                    d.infer("cong", [h1], [slot, add(slot, add(vs3, vd2))]),
                    d.infer("cong", [h2], [slot, add(vs2, slot)]),
                )
                return d.infer("witness", [e], [slack_v, equal(add(add(vs1, vs3), slack_v), add(vs2, vs4)), add(vd1, vd2)])
            return r.open_many(h_sa2, [vd2], open_sa2)
        slack_add = close(d, [h_sa1, h_sa2], r.open_many(h_sa1, [vd1], open_sa1), [vs1, vs2, vs3, vs4])

        h_st1, h_st2 = r.hyp(slack(vs1, vs2)), r.hyp(slack(vs2, vs3))
        def open_st1(h1):
            def open_st2(h2):
                e = d.trans(
                    d.infer("sym", [d.spec(s_assoc, vs1, vd1, vd2)]),
                    d.infer("cong", [h1], [slot, add(slot, vd2)]),
                    h2,
                )
                return d.infer("witness", [e], [slack_v, equal(add(vs1, slack_v), vs3), add(vd1, vd2)])
            return r.open_many(h_st2, [vd2], open_st2)
        slack_trans = close(d, [h_st1, h_st2], r.open_many(h_st1, [vd1], open_st1), [vs1, vs2, vs3])

        h_sc = r.hyp(slack(vs2, vs3))
        def open_sc(h1):
            e = d.trans(
                d.infer("sym", [d.spec(s_distr, vs1, vs2, vd1)]),
                d.infer("cong", [h1], [slot, mul(vs1, slot)]),
            )
            return d.infer("witness", [e], [slack_v, equal(add(mul(vs1, vs2), slack_v), mul(vs1, vs3)), mul(vs1, vd1)])
        slack_scale = close(d, [h_sc], r.open_many(h_sc, [vd1], open_sc), [vs1, vs2, vs3])

        h_se1, h_se2, h_ses = r.hyp(equal(vs1, vs2)), r.hyp(equal(vs3, vs4)), r.hyp(slack(vs1, vs3))
        def open_se(h1):
            e = d.trans(
                d.infer("cong", [d.infer("sym", [h_se1])], [slot, add(slot, vd1)]),
                h1, h_se2,
            )
            return d.infer("witness", [e], [slack_v, equal(add(vs2, slack_v), vs4), vd1])
        slack_eq = close(d, [h_se1, h_se2, h_ses], r.open_many(h_ses, [vd1], open_se), [vs1, vs2, vs3, vs4])

        h_ss = r.hyp(slack(succ(vs1), succ(vs2)))
        def open_ss(h1):
            e_s = d.trans(d.infer("sym", [add_succ_l(vs1, vd1)]), h1)
            e_p = r.apply(d.spec(s_si, add(vs1, vd1), vs2), e_s)
            return d.infer("witness", [e_p], [slack_v, equal(add(vs1, slack_v), vs2), vd1])
        slack_succ_l = close(d, [h_ss], r.open_many(h_ss, [vd1], open_ss), [vs1, vs2])

        h_an1, h_an2 = r.hyp(slack(vs1, vs2)), r.hyp(slack(vs2, vs1))
        def open_an1(h1):
            def open_an2(h2):
                e_loop = d.trans(
                    d.infer("sym", [d.spec(s_assoc, vs1, vd1, vd2)]),
                    d.infer("cong", [h1], [slot, add(slot, vd2)]),
                    h2,
                    d.infer("sym", [d.spec(s_az, vs1)]),
                )
                e_sum0 = r.apply(d.spec(s_cancel_l, vs1, add(vd1, vd2), ZERO), e_loop)
                e_d1_0 = r.apply(d.spec(s_az0_l, vd1, vd2), e_sum0)
                return d.trans(
                    d.infer("sym", [d.spec(s_az, vs1)]),
                    d.infer("cong", [d.infer("sym", [e_d1_0])], [slot, add(vs1, slot)]),
                    h1,
                )
            return r.open_many(h_an2, [vd2], open_an2)
        slack_antisym = close(d, [h_an1, h_an2], r.open_many(h_an1, [vd1], open_an1), [vs1, vs2])

        def succ_mul_l_eq(x, y):
            return d.trans(
                d.spec(s_mcomm, succ(x), y),
                d.spec(s_ms, y, x),
                d.infer("cong", [d.spec(s_mcomm, y, x)], [slot, add(slot, y)]),
            )

        vD_c, vx_c, vy_c = v(108), v(109), v(110)
        h_D_pos = r.hyp(slack(num_t(1), vD_c))
        h_mul_sl = r.hyp(slack(mul(vx_c, vD_c), mul(vy_c, vD_c)))
        def mc_contra(h_sy_x):
            sl_dy = r.apply(d.spec(slack_scale, vD_c, succ(vy_c), vx_c), h_sy_x)
            sl_syd = r.apply(
                d.spec(slack_eq, mul(vD_c, succ(vy_c)), mul(succ(vy_c), vD_c), mul(vD_c, vx_c), mul(vx_c, vD_c)),
                d.spec(s_mcomm, vD_c, succ(vy_c)),
                d.spec(s_mcomm, vD_c, vx_c),
                sl_dy,
            )
            sl_bad = r.apply(d.spec(slack_trans, mul(succ(vy_c), vD_c), mul(vx_c, vD_c), mul(vy_c, vD_c)), sl_syd, h_mul_sl)
            def open_w(hw):
                e_yd = d.trans(
                    d.infer("sym", [d.spec(s_assoc, mul(vy_c, vD_c), vD_c, vd1)]),
                    d.infer("cong", [d.infer("sym", [succ_mul_l_eq(vy_c, vD_c)])], [slot, add(slot, vd1)]),
                    hw,
                    d.infer("sym", [d.spec(s_az, mul(vy_c, vD_c))]),
                )
                e_d0 = r.apply(d.spec(s_cancel_l, mul(vy_c, vD_c), add(vD_c, vd1), ZERO), e_yd)
                def open_d1(hd1):
                    e_s0 = d.trans(
                        d.infer("cong", [d.infer("sym", [add_zero_l(vd2)])], [slot, succ(add(slot, vd1))]),
                        d.infer("sym", [add_succ_l(add(ZERO, vd2), vd1)]),
                        d.infer("cong", [d.infer("sym", [add_succ_l(ZERO, vd2)])], [slot, add(slot, vd1)]),
                        d.infer("cong", [hd1], [slot, add(slot, vd1)]),
                        e_d0,
                    )
                    return d.infer("explode", [e_s0, d.spec(s_nz, add(vd2, vd1))], [slack(vx_c, vy_c)])
                return r.open_many(h_D_pos, [vd2], open_d1)
            return r.open_many(sl_bad, [vd1], open_w)

        mul_slack_cancel_right = close(
            d, [h_D_pos, h_mul_sl],
            cases(d, d.spec(s_tot_strict, vx_c, vy_c), lambda h: h, mc_contra),
            [vD_c, vx_c, vy_c],
        )
        sl_body = pack_conj(d, [
            slack_refl, slack_add, slack_trans, slack_scale, slack_eq,
            slack_succ_l, slack_antisym, mul_slack_cancel_right,
        ])
        f_slack = d.lines[sl_body].formula
        d.infer("intro", [hr, d.infer("intro", [ho, sl_body])])
        d_slack = d

        return [
            ("pa_ring", "PA_Semiring_7Laws_ExactBinders", [], f_ring, d_ring),
            ("pa_order", "PA_Order_Cancel_Total_Strict", [0], f_order, d_order),
            ("pa_slack", "PA_Slack_Combinators_Antisym_MulCancel", [0, 1], f_slack, d_slack),
        ]

    shared_lib = build_shared_pa_lib()
    f_ring = shared_lib[0][3]
    f_order = shared_lib[1][3]
    f_slack = shared_lib[2][3]

    # =========================================================================
    # C. Modular `X1a` CutDAG (exact `20be4696...`, reuses shared [0, 1, 2]!)
    # =========================================================================
    def build_x1a_nodes():
        slot = v(199)

        # Node 3: `x1a_ground` (premise [0]): 10 ground equalities (fast doubling, ~160L!)
        d = Deduction()
        hr = d.infer("hyp", [], [f_ring])
        r_parts = unpack_subset(d, hr, 14, [0, 1, 2, 4, 10, 11, 12, 13])
        g_assoc, g_comm, g_distr, g_mcomm = r_parts[0], r_parts[1], r_parts[2], r_parts[4]
        g_dbl, eq_1_1_2, eq_2_2_4, eq_4_4_8 = r_parts[10], r_parts[11], r_parts[12], r_parts[13]
        g_az, g_ad, g_mz, g_ms = d.infer("addzero"), d.infer("addsucc"), d.infer("mulzero"), d.infer("mulsucc")
        _, _, _, _, add_pair_swap, num_add_eq = make_ring_helpers(d, g_az, g_ad, g_assoc, g_comm, slot)

        eq_1_4_5 = num_add_eq(1, 4)
        eq_8_2_10 = num_add_eq(8, 2)
        eq_10_2_12 = num_add_eq(10, 2)
        eq_12_5_17 = num_add_eq(12, 5)
        # `5 * 2 = 2 * 5 = 5 + 5 = 10`
        eq_5_2_10 = d.trans(d.spec(g_mcomm, num_t(5), num_t(2)), d.spec(g_dbl, num_t(5)), num_add_eq(5, 5))
        # `5 * 4 = 5 * (2 + 2) = 5*2 + 5*2 = 10 + 10 = 20`
        eq_10_10_20 = d.trans(
            d.infer("cong", [d.infer("sym", [eq_8_2_10])], [slot, add(num_t(10), slot)]),
            d.infer("sym", [d.spec(g_assoc, num_t(10), num_t(8), num_t(2))]),
            d.infer("cong", [d.trans(d.infer("cong", [d.infer("sym", [eq_4_4_8])], [slot, add(num_t(10), slot)]),
                                     d.infer("sym", [d.spec(g_assoc, num_t(10), num_t(4), num_t(4))]),
                                     d.infer("cong", [num_add_eq(10, 4)], [slot, add(slot, num_t(4))]),
                                     num_add_eq(14, 4))], [slot, add(slot, num_t(2))]),
            num_add_eq(18, 2),
        )
        eq_5_4_20 = d.trans(
            d.infer("cong", [d.infer("sym", [eq_2_2_4])], [slot, mul(num_t(5), slot)]),
            d.spec(g_distr, num_t(5), num_t(2), num_t(2)),
            d.infer("cong", [eq_5_2_10], [slot, add(slot, mul(num_t(5), num_t(2)))]),
            d.infer("cong", [eq_5_2_10], [slot, add(num_t(10), slot)]),
            eq_10_10_20,
        )
        # `2 * 12 = 12 + 12 = (10+2)+(10+2) = (10+10)+(2+2) = 20 + 4 = 24`
        eq_2_12_24 = d.trans(
            d.spec(g_dbl, num_t(12)),
            d.infer("cong", [d.infer("sym", [eq_10_2_12])], [slot, add(slot, num_t(12))]),
            d.infer("cong", [d.infer("sym", [eq_10_2_12])], [slot, add(add(num_t(10), num_t(2)), slot)]),
            add_pair_swap(num_t(10), num_t(2), num_t(10), num_t(2)),
            d.infer("cong", [eq_10_10_20], [slot, add(slot, add(num_t(2), num_t(2)))]),
            d.infer("cong", [eq_2_2_4], [slot, add(num_t(20), slot)]),
            num_add_eq(20, 4),
        )
        # `2 * 14 = 14 + 14 = (10+4)+(10+4) = (10+10)+(4+4) = 20 + 8 = 28`
        eq_10_4_14 = num_add_eq(10, 4)
        eq_20_8_28 = d.trans(
            d.infer("cong", [d.infer("sym", [eq_4_4_8])], [slot, add(num_t(20), slot)]),
            d.infer("sym", [d.spec(g_assoc, num_t(20), num_t(4), num_t(4))]),
            d.infer("cong", [num_add_eq(20, 4)], [slot, add(slot, num_t(4))]),
            num_add_eq(24, 4),
        )
        eq_2_14_20_8 = d.trans(
            d.spec(g_dbl, num_t(14)),
            d.infer("cong", [d.infer("sym", [eq_10_4_14])], [slot, add(slot, num_t(14))]),
            d.infer("cong", [d.infer("sym", [eq_10_4_14])], [slot, add(add(num_t(10), num_t(4)), slot)]),
            add_pair_swap(num_t(10), num_t(4), num_t(10), num_t(4)),
            d.infer("cong", [eq_10_10_20], [slot, add(slot, add(num_t(4), num_t(4)))]),
            d.infer("cong", [eq_4_4_8], [slot, add(num_t(20), slot)]),
        )
        eq_2_14_28 = d.trans(eq_2_14_20_8, eq_20_8_28)
        eq_2_14_4_32 = d.trans(d.infer("cong", [eq_2_14_28], [slot, add(slot, num_t(4))]), num_add_eq(28, 4))
        eq_20_s7_2_14 = d.infer("sym", [eq_2_14_20_8])
        gnd_body = pack_conj(d, [
            eq_1_1_2, eq_2_2_4, eq_1_4_5, eq_10_2_12, eq_12_5_17,
            eq_5_2_10, eq_5_4_20, eq_2_12_24, eq_2_14_4_32, eq_20_s7_2_14,
        ])
        f_x1a_gnd = d.lines[gnd_body].formula
        d.infer("intro", [hr, gnd_body])
        d_x1a_gnd = d

        # Node 4: `x1a_amgm` (premises [0, 1]): `pair_am_gm`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        ho = d.infer("hyp", [], [f_order])
        r_parts = unpack_subset(d, hr, 14, [0, 1, 2, 3, 4, 10])
        a_assoc, a_comm, a_distr, a_distl, a_mcomm, a_dbl = (
            r_parts[0], r_parts[1], r_parts[2], r_parts[3], r_parts[4], r_parts[10],
        )
        a_le_total = unpack_subset(d, ho, 6, [4])[4]
        a_az, a_ad = d.infer("addzero"), d.infer("addsucc")
        _, _, _, _, add_pair_swap, _ = make_ring_helpers(d, a_az, a_ad, a_assoc, a_comm, slot)
        double_eq = lambda t: d.spec(a_dbl, t)

        vx, vy = v(102), v(103)
        vxa, vya, vg = v(180), v(181), v(108)
        h_xy = r.hyp(slack(vxa, vya))
        def open_amgm(h_eq):
            xx, xg, gg = mul(vxa, vxa), mul(vxa, vg), mul(vg, vg)
            x_xg = mul(vxa, add(vxa, vg))
            e_lhs = d.trans(
                d.infer("cong", [d.infer("sym", [h_eq])], [slot, add(scale(2, mul(vxa, slot)), gg)]),
                d.infer("cong", [double_eq(x_xg)], [slot, add(slot, gg)]),
                d.infer("cong", [d.spec(a_distr, vxa, vxa, vg)], [slot, add(add(slot, x_xg), gg)]),
                d.infer("cong", [d.spec(a_distr, vxa, vxa, vg)], [slot, add(add(add(xx, xg), slot), gg)]),
                d.infer("cong", [add_pair_swap(xx, xg, xx, xg)], [slot, add(slot, gg)]),
                d.spec(a_assoc, add(xx, xx), add(xg, xg), gg),
                d.spec(a_assoc, xx, xx, add(add(xg, xg), gg)),
            )
            e_rhs = d.trans(
                d.infer("cong", [d.infer("sym", [h_eq])], [slot, add(xx, mul(slot, vya))]),
                d.infer("cong", [d.infer("sym", [h_eq])], [slot, add(xx, mul(add(vxa, vg), slot))]),
                d.infer("cong", [d.spec(a_distl, vxa, vg, add(vxa, vg))], [slot, add(xx, slot)]),
                d.infer("cong", [d.spec(a_distr, vxa, vxa, vg)], [slot, add(xx, add(slot, mul(vg, add(vxa, vg))))]),
                d.infer("cong", [d.spec(a_distr, vg, vxa, vg)], [slot, add(xx, add(add(xx, xg), slot))]),
                d.infer("cong", [d.spec(a_mcomm, vg, vxa)], [slot, add(xx, add(add(xx, xg), add(slot, gg)))]),
                d.infer("cong", [d.spec(a_assoc, xx, xg, add(xg, gg))], [slot, add(xx, slot)]),
                d.infer("cong", [d.infer("sym", [d.spec(a_assoc, xg, xg, gg)])], [slot, add(xx, add(xx, slot))]),
            )
            e_both = d.trans(e_lhs, d.infer("sym", [e_rhs]))
            return d.infer("witness", [e_both], [slack_v, equal(add(scale(2, mul(vxa, vya)), slack_v), add(xx, mul(vya, vya))), gg])

        pair_am_gm_dir = close(d, [h_xy], r.open_many(h_xy, [vg], open_amgm), [vxa, vya])
        def am_gm_case_r(h_yx):
            sl_yx = r.apply(d.spec(pair_am_gm_dir, vy, vx), h_yx)
            def open_sw(hsw):
                e_sw = d.trans(
                    d.infer("cong", [d.spec(a_mcomm, vx, vy)], [slot, add(scale(2, slot), vg)]),
                    hsw,
                    d.spec(a_comm, mul(vy, vy), mul(vx, vx)),
                )
                return d.infer("witness", [e_sw], [slack_v, equal(add(scale(2, mul(vx, vy)), slack_v), add(mul(vx, vx), mul(vy, vy))), vg])
            return r.open_many(sl_yx, [vg], open_sw)

        pair_am_gm = close(
            d, [],
            cases(d, d.spec(a_le_total, vx, vy), lambda h: r.apply(d.spec(pair_am_gm_dir, vx, vy), h), am_gm_case_r),
            [vx, vy],
        )
        f_amgm = d.lines[pair_am_gm].formula
        d.infer("intro", [hr, d.infer("intro", [ho, pair_am_gm])])
        d_x1a_amgm = d

        # Node 5: `x1a_thms12` (premises [0, 2, 3]): `thm1 ∧ thm2`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hs = d.infer("hyp", [], [f_slack])
        hg = d.infer("hyp", [], [f_x1a_gnd])
        rp = unpack_subset(d, hr, 14, [0, 2, 3, 4, 5])
        t_assoc, t_distr, t_distl, t_mcomm, t_massoc = rp[0], rp[2], rp[3], rp[4], rp[5]
        sp = unpack_subset(d, hs, 8, [1, 4])
        t_sadd, t_seq = sp[1], sp[4]
        gp = unpack_subset(d, hg, 10, [4, 7])
        eq_12_5_17, eq_2_12_24 = gp[4], gp[7]

        def sum5(ts):
            return add(add(add(add(ts[0], ts[1]), ts[2]), ts[3]), ts[4])

        def sum5_dist_eq(c, ts):
            s1 = add(ts[0], ts[1]); s2 = add(s1, ts[2]); s3 = add(s2, ts[3])
            return d.trans(
                d.spec(t_distr, c, s3, ts[4]),
                d.infer("cong", [d.spec(t_distr, c, s2, ts[3])], [slot, add(slot, mul(c, ts[4]))]),
                d.infer("cong", [d.spec(t_distr, c, s1, ts[2])], [slot, add(add(slot, mul(c, ts[3])), mul(c, ts[4]))]),
                d.infer("cong", [d.spec(t_distr, c, ts[0], ts[1])], [slot, add(add(add(slot, mul(c, ts[2])), mul(c, ts[3])), mul(c, ts[4]))]),
            )

        def fold_slack_add(lhs_list, rhs_list, sl_lines):
            cur_sl, cur_l, cur_r = sl_lines[0], lhs_list[0], rhs_list[0]
            for i in range(1, len(sl_lines)):
                cur_sl = r.apply(d.spec(t_sadd, cur_l, cur_r, lhs_list[i], rhs_list[i]), cur_sl, sl_lines[i])
                cur_l, cur_r = add(cur_l, lhs_list[i]), add(cur_r, rhs_list[i])
            return cur_sl

        ms = [v(110 + i) for i in range(5)]
        ks = [v(115 + i) for i in range(5)]
        vN, vK = v(125), v(126)
        h_sm = r.hyp(equal(sum5(ms), vN))
        h_sk = r.hyp(equal(sum5(ks), vK))
        h_sls12 = [r.hyp(slack(scale(12, ks[i]), scale(5, ms[i]))) for i in range(5)]
        k12s = [scale(12, ks[i]) for i in range(5)]
        m5s = [scale(5, ms[i]) for i in range(5)]
        sl_sum12 = fold_slack_add(k12s, m5s, h_sls12)
        eq_k12 = d.trans(d.infer("sym", [sum5_dist_eq(num_t(12), ks)]), d.infer("cong", [h_sk], [slot, scale(12, slot)]))
        eq_m5 = d.trans(d.infer("sym", [sum5_dist_eq(num_t(5), ms)]), d.infer("cong", [h_sm], [slot, scale(5, slot)]))
        thm1_body = r.apply(d.spec(t_seq, sum5(k12s), scale(12, vK), sum5(m5s), scale(5, vN)), eq_k12, eq_m5, sl_sum12)
        thm1 = close(d, [h_sm, h_sk, *h_sls12], thm1_body, [*ms, *ks, vN, vK])

        vP, vq1, vq2 = v(127), v(128), v(129)
        h_12k5n = r.hyp(slack(scale(12, vK), scale(5, vN)))
        h_2pnk = r.hyp(slack(scale(2, vP), add(vN, vK)))
        def open_q1(hq1):
            def open_q2(hq2):
                w_q = add(scale(12, vq2), vq1)
                e_24_12x2 = d.trans(
                    d.infer("cong", [d.infer("sym", [eq_2_12_24])], [slot, mul(slot, vP)]),
                    d.infer("cong", [d.spec(t_mcomm, num_t(2), num_t(12))], [slot, mul(slot, vP)]),
                    d.spec(t_massoc, num_t(12), num_t(2), vP),
                )
                e_lhs = d.trans(
                    d.infer("sym", [d.spec(t_assoc, scale(24, vP), scale(12, vq2), vq1)]),
                    d.infer("cong", [e_24_12x2], [slot, add(add(slot, scale(12, vq2)), vq1)]),
                    d.infer("cong", [d.infer("sym", [d.spec(t_distr, num_t(12), scale(2, vP), vq2)])], [slot, add(slot, vq1)]),
                )
                e_mid = d.trans(
                    d.infer("cong", [d.spec(t_distr, num_t(12), vN, vK)], [slot, add(slot, vq1)]),
                    d.spec(t_assoc, scale(12, vN), scale(12, vK), vq1),
                )
                e_rhs = d.trans(
                    d.infer("sym", [d.spec(t_distl, num_t(12), num_t(5), vN)]),
                    d.infer("cong", [eq_12_5_17], [slot, mul(slot, vN)]),
                )
                eq_24 = d.trans(
                    e_lhs,
                    d.infer("cong", [hq2], [slot, add(scale(12, slot), vq1)]),
                    e_mid,
                    d.infer("cong", [hq1], [slot, add(scale(12, vN), slot)]),
                    e_rhs,
                )
                return d.infer("witness", [eq_24], [slack_v, equal(add(scale(24, vP), slack_v), scale(17, vN)), w_q])
            return r.open_many(h_2pnk, [vq2], open_q2)

        thm2 = close(d, [h_12k5n, h_2pnk], r.open_many(h_12k5n, [vq1], open_q1), [vN, vK, vP])
        t12_body = d.infer("both", [thm1, thm2])
        f_x1a_t12 = d.lines[t12_body].formula
        d.infer("intro", [hr, d.infer("intro", [hs, d.infer("intro", [hg, t12_body])])])
        d_x1a_t12 = d

        # Node 6: `x1a_thms34` (premises [0, 1, 3]): `thm3 ∧ thm4`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        ho = d.infer("hyp", [], [f_order])
        hg = d.infer("hyp", [], [f_x1a_gnd])
        r_parts = unpack_subset(d, hr, 14, [0, 2, 3, 5, 8, 10])
        t_assoc, t_distr, t_distl, t_massoc, t_asl, t_dbl = (
            r_parts[0], r_parts[2], r_parts[3], r_parts[5], r_parts[8], r_parts[10],
        )
        t_cancel_l = unpack_subset(d, ho, 6, [0])[0]
        g_parts = unpack_subset(d, hg, 10, [3, 5, 6, 8, 9])
        eq_10_2_12, eq_5_2_10, eq_5_4_20, eq_2_14_4_32, eq_20_s7_2_14 = (
            g_parts[3], g_parts[5], g_parts[6], g_parts[8], g_parts[9],
        )
        t_az, t_nz = d.infer("addzero"), d.infer("succnonzero")
        add_succ_l = lambda x, y: d.spec(t_asl, x, y)
        double_eq = lambda t: d.spec(t_dbl, t)

        vK, vg1, vg2 = v(126), v(130), v(131)
        h_g5 = r.hyp(slack(scale(12, vK), scale(5, num_t(32))))
        h_ge14 = r.hyp(slack(num_t(14), vK))
        base160 = add(scale(10, num_t(14)), num_t(20))
        eq_5_32_b = d.trans(
            d.infer("cong", [d.infer("sym", [eq_2_14_4_32])], [slot, scale(5, slot)]),
            d.spec(t_distr, num_t(5), scale(2, num_t(14)), num_t(4)),
            d.infer("cong", [d.infer("sym", [d.spec(t_massoc, num_t(5), num_t(2), num_t(14))])], [slot, add(slot, scale(5, num_t(4)))]),
            d.infer("cong", [eq_5_2_10], [slot, add(mul(slot, num_t(14)), scale(5, num_t(4)))]),
            d.infer("cong", [eq_5_4_20], [slot, add(scale(10, num_t(14)), slot)]),
        )
        eq_12_14_b = d.trans(
            d.infer("cong", [d.infer("sym", [eq_10_2_12])], [slot, mul(slot, num_t(14))]),
            d.spec(t_distl, num_t(10), num_t(2), num_t(14)),
            d.infer("cong", [d.infer("sym", [eq_20_s7_2_14])], [slot, add(scale(10, num_t(14)), slot)]),
            d.infer("sym", [d.spec(t_assoc, scale(10, num_t(14)), num_t(20), succ(num_t(7)))]),
        )
        def open_g1(hg1):
            def open_g2(hg2):
                tail = add(scale(12, vg2), vg1)
                rem = add(num_t(7), tail)
                e_lhs = d.trans(
                    d.infer("cong", [d.infer("sym", [add_succ_l(num_t(7), tail)])], [slot, add(base160, slot)]),
                    d.infer("sym", [d.spec(t_assoc, base160, succ(num_t(7)), tail)]),
                    d.infer("cong", [d.infer("sym", [eq_12_14_b])], [slot, add(slot, tail)]),
                    d.infer("sym", [d.spec(t_assoc, scale(12, num_t(14)), scale(12, vg2), vg1)]),
                    d.infer("cong", [d.infer("sym", [d.spec(t_distr, num_t(12), num_t(14), vg2)])], [slot, add(slot, vg1)]),
                )
                e_160 = d.trans(
                    e_lhs,
                    d.infer("cong", [hg2], [slot, add(scale(12, slot), vg1)]),
                    hg1, eq_5_32_b, d.infer("sym", [d.spec(t_az, base160)]),
                )
                e_s0 = r.apply(d.spec(t_cancel_l, base160, succ(rem), ZERO), e_160)
                return d.infer("explode", [e_s0, d.spec(t_nz, rem)], [("!", equal(ZERO, ZERO))])
            return r.open_many(h_ge14, [vg2], open_g2)

        boom = r.open_many(h_g5, [vg1], open_g1)
        not_ge14 = d.infer("notintro", [h_ge14, d.infer("reflex", (), (ZERO,)), boom])
        thm3 = close(d, [h_g5], not_ge14, [vK])

        vmD, vA, vr, vdr = v(132), v(133), v(134), v(135)
        h_ar = r.hyp(equal(add(vA, vr), vmD))
        h_sl_ar = r.hyp(slack(vA, vr))
        def open_dr(hdr):
            e_2a = d.trans(
                d.infer("cong", [double_eq(vA)], [slot, add(slot, vdr)]),
                d.spec(t_assoc, vA, vA, vdr),
                d.infer("cong", [hdr], [slot, add(vA, slot)]),
                h_ar,
            )
            return d.infer("witness", [e_2a], [slack_v, equal(add(scale(2, vA), slack_v), vmD), vdr])
        thm4 = close(d, [h_ar, h_sl_ar], r.open_many(h_sl_ar, [vdr], open_dr), [vmD, vA, vr])

        t34_body = d.infer("both", [thm3, thm4])
        f_x1a_t34 = d.lines[t34_body].formula
        d.infer("intro", [hr, d.infer("intro", [ho, d.infer("intro", [hg, t34_body])])])
        d_x1a_t34 = d

        # Node 7: `x1a_join` (premises [0, 2, 3, 4, 5, 6]): exact 19-conjunct `X1a`!
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hs = d.infer("hyp", [], [f_slack])
        hg = d.infer("hyp", [], [f_x1a_gnd])
        ha = d.infer("hyp", [], [f_amgm])
        h12 = d.infer("hyp", [], [f_x1a_t12])
        h34 = d.infer("hyp", [], [f_x1a_t34])
        rp = unpack_subset(d, hr, 14, [0, 1, 2, 3, 4, 6])
        j_assoc, j_comm, j_distr, j_distl, j_mcomm, j_lone = rp[0], rp[1], rp[2], rp[3], rp[4], rp[6]
        sp = unpack_subset(d, hs, 8, [0, 1, 2, 3, 4])
        j_srefl, j_sadd, j_strans, j_sscale, j_seq = sp[0], sp[1], sp[2], sp[3], sp[4]
        gp = unpack_subset(d, hg, 10, [0, 1, 2])
        j_eq112, j_eq224, j_eq145 = gp[0], gp[1], gp[2]
        j_t1, j_t2 = d.infer("left", [h12]), d.infer("right", [h12])
        j_t3, j_t4 = d.infer("left", [h34]), d.infer("right", [h34])
        out = r.together([
            j_t1, j_t2, j_t3, j_t4, ha,
            j_srefl, j_sadd, j_strans, j_sscale, j_seq,
            j_assoc, j_comm, j_distr, j_distl, j_mcomm, j_lone,
            j_eq112, j_eq224, j_eq145,
        ])
        f_x1a = d.lines[out].formula
        d.infer("intro", [hr, d.infer("intro", [hs, d.infer("intro", [hg, d.infer("intro", [ha, d.infer("intro", [h12, d.infer("intro", [h34, out])])])])])])
        d_x1a_join = d

        return [
            ("x1a_ground", "X1a_Ground_10Identities", [0], f_x1a_gnd, d_x1a_gnd),
            ("x1a_amgm", "X1a_Pairwise_AM_GM", [0, 1], f_amgm, d_x1a_amgm),
            ("x1a_thms12", "X1a_Sharp_12K5N_24P17N", [0, 2, 3], f_x1a_t12, d_x1a_t12),
            ("x1a_thms34", "X1a_Grade5_K13_And_2A_le_mD", [0, 1, 3], f_x1a_t34, d_x1a_t34),
            ("x1a_join", "X1a_Exact_20be4696_Join", [0, 2, 3, 4, 5, 6], f_x1a, d_x1a_join),
        ]

    # =========================================================================
    # D. Modular 5-Node `X1b` CutDAG (exact `cc8cb613...`, ~850 total lines,
    #    max ~220 lines/node via universal `swap_right`/`square_add`/`five_copies`!)
    # =========================================================================
    def build_x1b_nodes():
        slot = v(199)
        vx, vy = v(102), v(103)
        vs1, vs2, vs3, vs4 = v(182), v(183), v(184), v(185)
        f_h_amgm = forall(vx, forall(vy, slack(scale(2, mul(vx, vy)), add(mul(vx, vx), mul(vy, vy)))))
        f_h_srefl = forall(vs1, slack(vs1, vs1))
        f_h_sadd = forall(vs1, forall(vs2, forall(vs3, forall(vs4, arrow(slack(vs1, vs2), arrow(slack(vs3, vs4), slack(add(vs1, vs3), add(vs2, vs4))))))))
        f_h_strans = forall(vs1, forall(vs2, forall(vs3, arrow(slack(vs1, vs2), arrow(slack(vs2, vs3), slack(vs1, vs3))))))
        f_h_sscale = forall(vs1, forall(vs2, forall(vs3, arrow(slack(vs2, vs3), slack(mul(vs1, vs2), mul(vs1, vs3))))))
        f_h_seq = forall(vs1, forall(vs2, forall(vs3, forall(vs4, arrow(equal(vs1, vs2), arrow(equal(vs3, vs4), arrow(slack(vs1, vs3), slack(vs2, vs4))))))))
        f_h_assoc = forall(v(10), forall(v(11), forall(v(14), equal(add(add(v(10), v(11)), v(14)), add(v(10), add(v(11), v(14)))))))
        f_h_comm = forall(v(10), forall(v(14), equal(add(v(10), v(14)), add(v(14), v(10)))))
        f_h_distr = forall(v(80), forall(v(81), forall(v(82), equal(mul(v(80), add(v(81), v(82))), add(mul(v(80), v(81)), mul(v(80), v(82)))))))
        f_h_distl = forall(v(94), forall(v(95), forall(v(96), equal(mul(add(v(94), v(95)), v(96)), add(mul(v(94), v(96)), mul(v(95), v(96)))))))
        f_h_mcomm = forall(v(97), forall(v(98), equal(mul(v(97), v(98)), mul(v(98), v(97)))))
        f_h_lone = forall(v(85), equal(mul(succ(ZERO), v(85)), v(85)))
        f_eq112 = equal(add(num_t(1), num_t(1)), num_t(2))
        f_eq224 = equal(add(num_t(2), num_t(2)), num_t(4))
        f_eq145 = equal(add(num_t(1), num_t(4)), num_t(5))

        ms = [v(110 + i) for i in range(5)]
        As = [v(140 + i) for i in range(5)]
        vD, vAtot = v(150), v(151)
        sqs = [mul(m, m) for m in ms]
        rec_pairs = [(i, j) for j in range(1, 5) for i in range(j)]
        two_prods = [scale(2, mul(ms[i], ms[j])) for (i, j) in rec_pairs]
        pair_rhs = [add(sqs[i], sqs[j]) for (i, j) in rec_pairs]

        def sum5(ts):
            return add(add(add(add(ts[0], ts[1]), ts[2]), ts[3]), ts[4])

        def fold_add(ts):
            acc = ts[0]
            for t in ts[1:]:
                acc = add(acc, t)
            return acc

        # --- X1b Node 0: `x1b_lemmas` (~80 lines): universal algebraic combinators ---
        # Proves: (ring_hyps_9) -> (swap_right ∧ double_eq ∧ square_add ∧ five_copies)
        d = Deduction()
        r = RowProof(d)
        ha, hc, hd, hdl, hmc, hlo, he112, he224, he145 = (
            r.hyp(f_h_assoc), r.hyp(f_h_comm), r.hyp(f_h_distr),
            r.hyp(f_h_distl), r.hyp(f_h_mcomm), r.hyp(f_h_lone),
            r.hyp(f_eq112), r.hyp(f_eq224), r.hyp(f_eq145),
        )
        va, vb, vc = v(1), v(2), v(3)
        # 1. `swap_right_thm`: forall a, b, c: (a + b) + c = (a + c) + b
        swap_right_thm = close(
            d, [],
            d.trans(
                d.spec(ha, va, vb, vc),
                d.infer("cong", [d.spec(hc, vb, vc)], [slot, add(va, slot)]),
                d.infer("sym", [d.spec(ha, va, vc, vb)]),
            ),
            [va, vb, vc],
        )
        # 2. `double_eq_thm`: forall a: 2 * a = a + a
        double_eq_thm = close(
            d, [],
            d.trans(
                d.infer("cong", [d.infer("sym", [he112])], [slot, mul(slot, va)]),
                d.spec(hdl, num_t(1), num_t(1), va),
                d.infer("cong", [d.spec(hlo, va)], [slot, add(slot, scale(1, va))]),
                d.infer("cong", [d.spec(hlo, va)], [slot, add(va, slot)]),
            ),
            [va],
        )
        # 3. `square_add_thm`: forall a, b: (a + b)*(a + b) = (a*a + b*b) + 2*(a*b)
        aa, ab, bb = mul(va, va), mul(va, vb), mul(vb, vb)
        e_pair_swap = d.trans(
            d.spec(ha, aa, ab, add(bb, ab)),
            d.infer("cong", [d.trans(
                d.infer("sym", [d.spec(ha, ab, bb, ab)]),
                d.infer("cong", [d.spec(hc, ab, bb)], [slot, add(slot, ab)]),
                d.spec(ha, bb, ab, ab),
            )], [slot, add(aa, slot)]),
            d.infer("sym", [d.spec(ha, aa, bb, add(ab, ab))]),
        )
        square_add_thm = close(
            d, [],
            d.trans(
                d.spec(hdl, va, vb, add(va, vb)),
                d.infer("cong", [d.spec(hd, va, va, vb)], [slot, add(slot, mul(vb, add(va, vb)))]),
                d.infer("cong", [d.spec(hd, vb, va, vb)], [slot, add(add(aa, ab), slot)]),
                d.infer("cong", [d.spec(hmc, vb, va)], [slot, add(add(aa, ab), add(slot, bb))]),
                d.infer("cong", [d.spec(hc, ab, bb)], [slot, add(add(aa, ab), slot)]),
                e_pair_swap,
                d.infer("cong", [d.infer("sym", [d.spec(double_eq_thm, ab)])], [slot, add(add(aa, bb), slot)]),
            ),
            [va, vb],
        )
        # 4. `five_copies_thm`: forall a: ((((a + a) + a) + a) + a) = 5 * a
        t2 = add(va, va)
        five_copies_thm = close(
            d, [],
            d.trans(
                d.infer("cong", [d.spec(ha, t2, va, va)], [slot, add(slot, va)]),
                d.infer("cong", [d.infer("sym", [d.spec(double_eq_thm, va)])], [slot, add(add(slot, t2), va)]),
                d.infer("cong", [d.infer("sym", [d.spec(double_eq_thm, va)])], [slot, add(add(scale(2, va), slot), va)]),
                d.infer("cong", [d.infer("sym", [d.spec(hdl, num_t(2), num_t(2), va)])], [slot, add(slot, va)]),
                d.infer("cong", [he224], [slot, add(mul(slot, va), va)]),
                d.spec(hc, scale(4, va), va),
                d.infer("cong", [d.infer("sym", [d.spec(hlo, va)])], [slot, add(slot, scale(4, va))]),
                d.infer("sym", [d.spec(hdl, num_t(1), num_t(4), va)]),
                d.infer("cong", [he145], [slot, mul(slot, va)]),
            ),
            [va],
        )
        lem_pack = pack_conj(d, [swap_right_thm, double_eq_thm, square_add_thm, five_copies_thm])
        lem_line = close(d, [ha, hc, hd, hdl, hmc, hlo, he112, he224, he145], lem_pack, [])
        f_x1b_lem = d.lines[lem_line].formula
        d_x1b_lem = d

        # --- X1b Node 1: `x1b_expand` (premise [0], ~150L): `(sum5(ms))^2 = sum5(sqs) + fold_add(two_prods)` ---
        d = Deduction()
        r = RowProof(d)
        h_lem = d.infer("hyp", [], [f_x1b_lem])
        ha, hc, hd, hdl, hmc, hlo, he112, he224, he145 = (
            r.hyp(f_h_assoc), r.hyp(f_h_comm), r.hyp(f_h_distr),
            r.hyp(f_h_distl), r.hyp(f_h_mcomm), r.hyp(f_h_lone),
            r.hyp(f_eq112), r.hyp(f_eq224), r.hyp(f_eq145),
        )
        lem_inst = r.apply(h_lem, ha, hc, hd, hdl, hmc, hlo, he112, he224, he145)
        lp = unpack_subset(d, lem_inst, 4, [0, 2])
        swr_l, sqadd_l = lp[0], lp[2]

        def two_mul_fold_eq(xs, y):
            if len(xs) == 1:
                return d.infer("reflex", (), (scale(2, mul(xs[0], y)),))
            px = fold_add(xs[:-1])
            e_dl = d.infer("cong", [d.spec(hdl, px, xs[-1], y)], [slot, scale(2, slot)])
            e_d2 = d.spec(hd, num_t(2), mul(px, y), mul(xs[-1], y))
            e_rec = two_mul_fold_eq(xs[:-1], y)
            return d.trans(e_dl, e_d2, d.infer("cong", [e_rec], [slot, add(slot, scale(2, mul(xs[-1], y)))]))

        def fold_sq_expand(k):
            if k == 2:
                return d.spec(sqadd_l, ms[0], ms[1]), [scale(2, mul(ms[0], ms[1]))]
            prev_eq, prev_prods = fold_sq_expand(k - 1)
            sk_1, mk = fold_add(ms[: k - 1]), ms[k - 1]
            sq_prev, sq_k = fold_add([mul(m, m) for m in ms[: k - 1]]), mul(mk, mk)
            new_prods = [scale(2, mul(ms[i], mk)) for i in range(k - 1)]
            e_step = d.spec(sqadd_l, sk_1, mk)
            e_sub_prev = d.infer("cong", [prev_eq], [slot, add(add(slot, sq_k), scale(2, mul(sk_1, mk)))])
            e_sub_new = d.infer("cong", [two_mul_fold_eq(ms[: k - 1], mk)], [slot, add(add(add(sq_prev, fold_add(prev_prods)), sq_k), slot)])
            e_sw = d.infer("cong", [d.spec(swr_l, sq_prev, fold_add(prev_prods), sq_k)], [slot, add(slot, fold_add(new_prods))])
            e_as = d.spec(ha, add(sq_prev, sq_k), fold_add(prev_prods), fold_add(new_prods))

            def flatten_add(a_list, b_list):
                if len(b_list) == 1:
                    return d.infer("reflex", (), (add(fold_add(a_list), b_list[0]),))
                e1 = d.infer("sym", [d.spec(ha, fold_add(a_list), fold_add(b_list[:-1]), b_list[-1])])
                e2 = d.infer("cong", [flatten_add(a_list, b_list[:-1])], [slot, add(slot, b_list[-1])])
                return d.trans(e1, e2)

            e_flat = d.infer("cong", [flatten_add(prev_prods, new_prods)], [slot, add(add(sq_prev, sq_k), slot)])
            return d.trans(e_step, e_sub_prev, e_sub_new, e_sw, e_as, e_flat), [*prev_prods, *new_prods]

        e_d2, _ = fold_sq_expand(5)
        exp_body = close(d, [ha, hc, hd, hdl, hmc, hlo, he112, he224, he145], e_d2, ms)
        f_x1b_exp = d.lines[exp_body].formula
        d.infer("intro", [h_lem, exp_body])
        d_x1b_exp = d

        # Helper using 1-step `d.spec(swr_l, ...)` (7x fewer lines than inlining!)
        def make_fast_insert5(d, ha, swr_l):
            def insert5(cur, idx, t):
                p2 = add(cur[0], cur[1])
                p3 = add(p2, cur[2])
                p4 = add(p3, cur[3])
                if idx == 4:
                    eq = d.spec(ha, p4, cur[4], t)
                elif idx == 3:
                    eq = d.trans(
                        d.spec(swr_l, p4, cur[4], t),
                        d.infer("cong", [d.spec(ha, p3, cur[3], t)], [slot, add(slot, cur[4])]),
                    )
                elif idx == 2:
                    eq = d.trans(
                        d.spec(swr_l, p4, cur[4], t),
                        d.infer("cong", [d.spec(swr_l, p3, cur[3], t)], [slot, add(slot, cur[4])]),
                        d.infer("cong", [d.spec(ha, p2, cur[2], t)], [slot, add(add(slot, cur[3]), cur[4])]),
                    )
                elif idx == 1:
                    eq = d.trans(
                        d.spec(swr_l, p4, cur[4], t),
                        d.infer("cong", [d.spec(swr_l, p3, cur[3], t)], [slot, add(slot, cur[4])]),
                        d.infer("cong", [d.spec(swr_l, p2, cur[2], t)], [slot, add(add(slot, cur[3]), cur[4])]),
                        d.infer("cong", [d.spec(ha, cur[0], cur[1], t)], [slot, add(add(add(slot, cur[2]), cur[3]), cur[4])]),
                    )
                else:
                    eq = d.trans(
                        d.spec(swr_l, p4, cur[4], t),
                        d.infer("cong", [d.spec(swr_l, p3, cur[3], t)], [slot, add(slot, cur[4])]),
                        d.infer("cong", [d.spec(swr_l, p2, cur[2], t)], [slot, add(add(slot, cur[3]), cur[4])]),
                        d.infer("cong", [d.spec(swr_l, cur[0], cur[1], t)], [slot, add(add(add(slot, cur[2]), cur[3]), cur[4])]),
                    )
                nxt = list(cur)
                nxt[idx] = add(nxt[idx], t)
                return eq, nxt

            def absorb_pair(cur, i, j):
                si, sj = sqs[i], sqs[j]
                e0 = d.infer("sym", [d.spec(ha, sum5(cur), si, sj)])
                e1, cur1 = insert5(cur, i, si)
                e2, cur2 = insert5(cur1, j, sj)
                return d.trans(e0, d.infer("cong", [e1], [slot, add(slot, sj)]), e2), cur2

            return absorb_pair

        # --- X1b Node 2 (`x1b_rearr1`, premise [0], ~150L): absorbs first 5 pairs `rec_pairs[:5]` ---
        d = Deduction()
        r = RowProof(d)
        h_lem = d.infer("hyp", [], [f_x1b_lem])
        ha, hc, hd, hdl, hmc, hlo, he112, he224, he145 = (
            r.hyp(f_h_assoc), r.hyp(f_h_comm), r.hyp(f_h_distr),
            r.hyp(f_h_distl), r.hyp(f_h_mcomm), r.hyp(f_h_lone),
            r.hyp(f_eq112), r.hyp(f_eq224), r.hyp(f_eq145),
        )
        lem_inst = r.apply(h_lem, ha, hc, hd, hdl, hmc, hlo, he112, he224, he145)
        swr_l = unpack_subset(d, lem_inst, 4, [0])[0]
        absorb_pair = make_fast_insert5(d, ha, swr_l)

        def flatten_into(base_t, ps):
            if len(ps) == 1:
                return d.infer("reflex", (), (add(base_t, ps[0]),))
            e1 = d.infer("sym", [d.spec(ha, base_t, fold_add(ps[:-1]), ps[-1])])
            e2 = flatten_into(base_t, ps[:-1])
            return d.trans(e1, d.infer("cong", [e2], [slot, add(slot, ps[-1])]))

        cur_list = list(sqs)
        eq_acc = flatten_into(sum5(sqs), pair_rhs[:5])
        for k in range(5):
            i, j = rec_pairs[k]
            ep, nxt = absorb_pair(cur_list, i, j)
            tmpl = slot
            for rem_p in pair_rhs[k + 1 : 5]:
                tmpl = add(tmpl, rem_p)
            step_eq = ep if k == 4 else d.infer("cong", [ep], [slot, tmpl])
            eq_acc = d.trans(eq_acc, step_eq)
            cur_list = nxt
        mid_terms = list(cur_list)
        r1_body = close(d, [ha, hc, hd, hdl, hmc, hlo, he112, he224, he145], eq_acc, ms)
        f_x1b_r1 = d.lines[r1_body].formula
        d.infer("intro", [h_lem, r1_body])
        d_x1b_r1 = d

        # --- X1b Node 3 (`x1b_rearr2`, premises [0, 2], ~185L): absorbs last 5 pairs + packs `5 * sum5(sqs)` ---
        d = Deduction()
        r = RowProof(d)
        h_lem = d.infer("hyp", [], [f_x1b_lem])
        h_r1 = d.infer("hyp", [], [f_x1b_r1])
        ha, hc, hd, hdl, hmc, hlo, he112, he224, he145 = (
            r.hyp(f_h_assoc), r.hyp(f_h_comm), r.hyp(f_h_distr),
            r.hyp(f_h_distl), r.hyp(f_h_mcomm), r.hyp(f_h_lone),
            r.hyp(f_eq112), r.hyp(f_eq224), r.hyp(f_eq145),
        )
        lem_inst = r.apply(h_lem, ha, hc, hd, hdl, hmc, hlo, he112, he224, he145)
        lp = unpack_subset(d, lem_inst, 4, [0, 3])
        swr_l, five_l = lp[0], lp[3]
        absorb_pair = make_fast_insert5(d, ha, swr_l)

        def peel_tail(base_t, head_t, tail_ps):
            if not tail_ps:
                return d.infer("reflex", (), (add(base_t, head_t),))
            inner_rhs = head_t
            for tp in tail_ps[:-1]:
                inner_rhs = add(inner_rhs, tp)
            e1 = d.infer("sym", [d.spec(ha, base_t, inner_rhs, tail_ps[-1])])
            e2 = peel_tail(base_t, head_t, tail_ps[:-1])
            return d.trans(e1, d.infer("cong", [e2], [slot, add(slot, tail_ps[-1])]))

        eq_peel = peel_tail(sum5(sqs), fold_add(pair_rhs[:5]), pair_rhs[5:])
        eq_r1_inst = r.apply(d.spec(h_r1, *ms), ha, hc, hd, hdl, hmc, hlo, he112, he224, he145)
        tmpl_5 = slot
        for rem_p in pair_rhs[5:]:
            tmpl_5 = add(tmpl_5, rem_p)
        eq_acc = d.trans(eq_peel, d.infer("cong", [eq_r1_inst], [slot, tmpl_5]))

        cur_list = list(mid_terms)
        for k in range(5, 10):
            i, j = rec_pairs[k]
            ep, nxt = absorb_pair(cur_list, i, j)
            tmpl = slot
            for rem_p in pair_rhs[k + 1 : 10]:
                tmpl = add(tmpl, rem_p)
            step_eq = ep if k == 9 else d.infer("cong", [ep], [slot, tmpl])
            eq_acc = d.trans(eq_acc, step_eq)
            cur_list = nxt

        cur_ts = list(cur_list)
        target_5s = [scale(5, s) for s in sqs]
        for idx_s in range(5):
            tmp = list(cur_ts); tmp[idx_s] = slot
            eq_acc = d.trans(eq_acc, d.infer("cong", [d.spec(five_l, sqs[idx_s])], [slot, sum5(tmp)]))
            cur_ts[idx_s] = target_5s[idx_s]

        def sum5_dist_eq(c, ts):
            s1 = add(ts[0], ts[1]); s2 = add(s1, ts[2]); s3 = add(s2, ts[3])
            return d.trans(
                d.spec(hd, c, s3, ts[4]),
                d.infer("cong", [d.spec(hd, c, s2, ts[3])], [slot, add(slot, mul(c, ts[4]))]),
                d.infer("cong", [d.spec(hd, c, s1, ts[2])], [slot, add(add(slot, mul(c, ts[3])), mul(c, ts[4]))]),
                d.infer("cong", [d.spec(hd, c, ts[0], ts[1])], [slot, add(add(add(slot, mul(c, ts[2])), mul(c, ts[3])), mul(c, ts[4]))]),
            )

        eq_acc = d.trans(eq_acc, d.infer("sym", [sum5_dist_eq(num_t(5), sqs)]))
        r2_body = close(d, [ha, hc, hd, hdl, hmc, hlo, he112, he224, he145], eq_acc, ms)
        f_x1b_r2 = d.lines[r2_body].formula
        d.infer("intro", [h_lem, d.infer("intro", [h_r1, r2_body])])
        d_x1b_r2 = d

        # --- X1b Node 4 (`x1b_finish`, premises [1, 3], ~220L): Exact `cc8cb613...`! ---
        d = Deduction()
        r = RowProof(d)
        h_exp = d.infer("hyp", [], [f_x1b_exp])
        h_r2 = d.infer("hyp", [], [f_x1b_r2])
        h_amgm = r.hyp(f_h_amgm)
        h_srefl = r.hyp(f_h_srefl)
        h_sadd = r.hyp(f_h_sadd)
        h_strans = r.hyp(f_h_strans)
        h_sscale = r.hyp(f_h_sscale)
        h_seq = r.hyp(f_h_seq)
        h_a_assoc = r.hyp(f_h_assoc)
        h_a_comm = r.hyp(f_h_comm)
        h_m_dist = r.hyp(f_h_distr)
        h_m_distl = r.hyp(f_h_distl)
        h_m_comm = r.hyp(f_h_mcomm)
        h_m_lone = r.hyp(f_h_lone)
        eq_1_1_2 = r.hyp(f_eq112)
        eq_2_2_4 = r.hyp(f_eq224)
        eq_1_4_5 = r.hyp(f_eq145)

        def fold_slack_add_h(lhs_list, rhs_list, sl_lines):
            cur_sl, cur_l, cur_r = sl_lines[0], lhs_list[0], rhs_list[0]
            for i in range(1, len(sl_lines)):
                cur_sl = r.apply(d.spec(h_sadd, cur_l, cur_r, lhs_list[i], rhs_list[i]), cur_sl, sl_lines[i])
                cur_l, cur_r = add(cur_l, lhs_list[i]), add(cur_r, rhs_list[i])
            return cur_sl

        h_sum_mD = r.hyp(equal(sum5(ms), vD))
        h_sum_A = r.hyp(equal(sum5(As), vAtot))
        h_sq_A = [r.hyp(slack(mul(ms[i], ms[i]), As[i])) for i in range(5)]

        e_d2_inst = r.apply(d.spec(h_exp, *ms), h_a_assoc, h_a_comm, h_m_dist, h_m_distl, h_m_comm, h_m_lone, eq_1_1_2, eq_2_2_4, eq_1_4_5)
        e_rhs_5sq = r.apply(d.spec(h_r2, *ms), h_a_assoc, h_a_comm, h_m_dist, h_m_distl, h_m_comm, h_m_lone, eq_1_1_2, eq_2_2_4, eq_1_4_5)

        am_slacks = [d.spec(h_amgm, ms[i], ms[j]) for (i, j) in rec_pairs]
        sl_pairs = fold_slack_add_h(two_prods, pair_rhs, am_slacks)
        sl_with_sq = r.apply(
            d.spec(h_sadd, sum5(sqs), sum5(sqs), fold_add(two_prods), fold_add(pair_rhs)),
            d.spec(h_srefl, sum5(sqs)),
            sl_pairs,
        )
        e_lhs_d2 = d.trans(
            d.infer("sym", [e_d2_inst]),
            d.infer("cong", [h_sum_mD], [slot, mul(slot, sum5(ms))]),
            d.infer("cong", [h_sum_mD], [slot, mul(vD, slot)]),
        )
        sl_cs5 = r.apply(
            d.spec(h_seq, add(sum5(sqs), fold_add(two_prods)), mul(vD, vD), add(sum5(sqs), fold_add(pair_rhs)), scale(5, sum5(sqs))),
            e_lhs_d2, e_rhs_5sq, sl_with_sq,
        )
        sl_sq_to_A = fold_slack_add_h(sqs, As, h_sq_A)
        sl_5sq_to_5A = r.apply(d.spec(h_sscale, num_t(5), sum5(sqs), sum5(As)), sl_sq_to_A)
        sl_5sq_to_5Atot = r.apply(
            d.spec(h_seq, scale(5, sum5(sqs)), scale(5, sum5(sqs)), scale(5, sum5(As)), scale(5, vAtot)),
            d.infer("reflex", (), (scale(5, sum5(sqs)),)),
            d.infer("cong", [h_sum_A], [slot, scale(5, slot)]),
            sl_5sq_to_5A,
        )
        thm5_body = r.apply(d.spec(h_strans, mul(vD, vD), scale(5, sum5(sqs)), scale(5, vAtot)), sl_cs5, sl_5sq_to_5Atot)
        thm5_inner = close(d, [h_sum_mD, h_sum_A, *h_sq_A], thm5_body, [*ms, *As, vD, vAtot])
        x1b_body = close(
            d,
            [h_amgm, h_srefl, h_sadd, h_strans, h_sscale, h_seq, h_a_assoc, h_a_comm,
             h_m_dist, h_m_distl, h_m_comm, h_m_lone, eq_1_1_2, eq_2_2_4, eq_1_4_5],
            thm5_inner, [],
        )
        f_x1b = d.lines[x1b_body].formula
        d.infer("intro", [h_exp, d.infer("intro", [h_r2, x1b_body])])
        d_x1b_fin = d

        return [
            ("x1b_lemmas", "X1b_Algebraic_Combinators", [], f_x1b_lem, d_x1b_lem),
            ("x1b_expand", "X1b_Sum5_Square_Expand", [0], f_x1b_exp, d_x1b_exp),
            ("x1b_rearr1", "X1b_Rearrange_First5Pairs", [0], f_x1b_r1, d_x1b_r1),
            ("x1b_rearr2", "X1b_Rearrange_Last5Pairs_5Sq", [0, 2], f_x1b_r2, d_x1b_r2),
            ("x1b_finish", "X1b_Exact_cc8cb613_CauchySchwarz", [1, 3], f_x1b, d_x1b_fin),
        ]

    # =========================================================================
    # E. Modular `X1c` CutDAG (exact `bbd5b26e...`, 4 × 15-guard blocks + join!)
    #    Uses compact `vx_g = v(0)` in `gap_proof(k)` (local bound var only ->
    #    ZERO change to conclusion formula, 10x smaller maxWidth!)
    # =========================================================================
    def build_x1c_nodes():
        all_pairs = [(col, res_r) for col in DISCREPANCY_6_FACTOR_RANKS for res_r in TARGET_RANKS_10]
        assert len(all_pairs) == 60
        blocks = [all_pairs[0:15], all_pairs[15:30], all_pairs[30:45], all_pairs[45:60]]

        nodes = []
        block_fs = []
        for b_idx, b_pairs in enumerate(blocks):
            d = Deduction()
            r = RowProof(d)
            si = d.infer("succinj")
            nz = d.infer("succnonzero")
            vx_g = v(0)
            gap_cache: dict[int, int] = {}

            def add_succs(t, k):
                for _ in range(k):
                    t = succ(t)
                return t

            def gap_proof(k):
                if k in gap_cache:
                    return gap_cache[k]
                f_g = ("!", equal(vx_g, add_succs(vx_g, k)))
                h_b = r.hyp(equal(ZERO, add_succs(ZERO, k)))
                base = d.infer("notintro", [h_b, d.infer("sym", [h_b]), d.spec(nz, add_succs(ZERO, k - 1))])
                ih = r.hyp(f_g)
                h_s = r.hyp(equal(succ(vx_g), add_succs(succ(vx_g), k)))
                eq_p = r.apply(d.spec(si, vx_g, add_succs(vx_g, k)), h_s)
                step = close(d, [ih], d.infer("notintro", [h_s, eq_p, ih]), [vx_g])
                res = d.infer("ind", [base, step], [vx_g, f_g])
                gap_cache[k] = res
                return res

            def prove_neq(a, b):
                if a < b:
                    return d.spec(gap_proof(b - a), num_t(a))
                ln = d.spec(gap_proof(a - b), num_t(b))
                h_ab = r.hyp(equal(num_t(a), num_t(b)))
                return d.infer("notintro", [h_ab, d.infer("sym", [h_ab]), ln])

            neq_lines = [prove_neq(a, b) for (a, b) in b_pairs]
            out = r.together(neq_lines)
            f_blk = d.lines[out].formula
            block_fs.append(f_blk)
            nodes.append((f"x1c_g{b_idx}", f"X1c_Guards_Block{b_idx}_15Neqs", [], f_blk, d))

        # Node 4: `x1c_join` (premises [0, 1, 2, 3]): exact `bbd5b26e...`!
        d = Deduction()
        r = RowProof(d)
        hb = [d.infer("hyp", [], [fb]) for fb in block_fs]
        part_neq60 = d.infer("both", [d.infer("both", [hb[0], hb[1]]), d.infer("both", [hb[2], hb[3]])])

        S_phys, S_stab, S_2205, S_b6 = setvar(1011), setvar(1012), setvar(1013), setvar(1014)
        w_v = v(15810)
        f_phys, f_stab, f_2205, f_b6 = ("m", w_v, S_phys), ("m", w_v, S_stab), ("m", w_v, S_2205), ("m", w_v, S_b6)
        h_p_st, h_st_22, h_22_b6, h_has_p = (
            r.hyp(arrow(f_phys, f_stab)), r.hyp(arrow(f_stab, f_2205)), r.hyp(arrow(f_2205, f_b6)), r.hyp(f_phys),
        )
        law1 = close(
            d, [h_p_st, h_st_22, h_22_b6, h_has_p],
            r.apply(h_22_b6, r.apply(h_st_22, r.apply(h_p_st, h_has_p))),
            [S_phys, S_stab, S_2205, S_b6, w_v],
        )

        S23, SE = setvar(1015), setvar(1016)
        a_v = v(15812)
        four_196_199 = [v(15817), v(15818), v(15819), v(15820)]
        def iff_f(x, y):
            return ("&", arrow(x, y), arrow(y, x))
        h_4_iffs = [r.hyp(forall(a_v, iff_f(("m", pair(rk, a_v), S23), ("m", pair(rk, a_v), SE)))) for rk in four_196_199]
        fwd_4 = [close(d, [], r.project(d.spec(h_i, a_v), 2)[0], [a_v]) for h_i in h_4_iffs]
        bwd_4 = [close(d, [], r.project(d.spec(h_i, a_v), 2)[1], [a_v]) for h_i in h_4_iffs]
        law2 = close(d, h_4_iffs, r.together([*fwd_4, *bwd_4]), [S23, SE, *four_196_199])

        out = r.together([part_neq60, law1, law2])
        f_x1c = d.lines[out].formula
        d.infer("intro", [hb[0], d.infer("intro", [hb[1], d.infer("intro", [hb[2], d.infer("intro", [hb[3], out])])])])
        nodes.append(("x1c_join", "X1c_Exact_bbd5b26e_LawsAndJoin", [0, 1, 2, 3], f_x1c, d))
        return nodes

    # =========================================================================
    # F. Modular `Y1b` CutDAG (exact `16d58425...`, reuses shared [0, 1, 2]!)
    # =========================================================================
    def build_y1b_nodes():
        slot = v(199)

        # Node 3: `y1b_thms12` (premises [0, 1, 2]): `thm1_fg ∧ thm2_undil`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        ho = d.infer("hyp", [], [f_order])
        hs = d.infer("hyp", [], [f_slack])
        r_parts = unpack_subset(d, hr, 14, [0, 1, 2, 3, 4, 6, 7, 8, 10, 12, 13])
        y_assoc, y_comm, y_distr, y_distl, y_mcomm, y_lone = (
            r_parts[0], r_parts[1], r_parts[2], r_parts[3], r_parts[4], r_parts[6],
        )
        y_azl, y_asl, y_dbl, eq_2_2_4, eq_4_4_8 = r_parts[7], r_parts[8], r_parts[10], r_parts[12], r_parts[13]
        op = unpack_subset(d, ho, 6, [0, 1])
        y_cancel_l, y_cancel_r = op[0], op[1]
        sp = unpack_subset(d, hs, 8, [2, 3, 4])
        y_strans, y_sscale, y_seq = sp[2], sp[3], sp[4]
        y_az, y_ad, y_nz = d.infer("addzero"), d.infer("addsucc"), d.infer("succnonzero")
        _, _, _, _, _, num_add_eq = make_ring_helpers(d, y_az, y_ad, y_assoc, y_comm, slot)
        add_zero_l = lambda t: d.spec(y_azl, t)
        add_succ_l = lambda x, y: d.spec(y_asl, x, y)
        double_eq = lambda t: d.spec(y_dbl, t)
        eq_8_4_12 = num_add_eq(8, 4)
        # Fast `4 * 3 = 4 * (2 + 1) = (4*2) + 4 = (2*4) + 4 = (4+4) + 4 = 8 + 4 = 12`!
        eq_2_1_3 = num_add_eq(2, 1)
        eq_4_3_12 = d.trans(
            d.infer("cong", [d.infer("sym", [eq_2_1_3])], [slot, mul(num_t(4), slot)]),
            d.spec(y_distr, num_t(4), num_t(2), num_t(1)),
            d.infer("cong", [d.trans(d.spec(y_mcomm, num_t(4), num_t(2)), double_eq(num_t(4)), eq_4_4_8)], [slot, add(slot, mul(num_t(4), num_t(1)))]),
            d.infer("cong", [d.trans(d.spec(y_mcomm, num_t(4), num_t(1)), d.spec(y_lone, num_t(4)))], [slot, add(num_t(8), slot)]),
            eq_8_4_12,
        )

        vdiff, vscore, vg1, vu1 = v(111), v(112), v(113), v(115)
        h_d3 = r.hyp(slack(num_t(3), vdiff))
        h_4d = r.hyp(slack(scale(4, vdiff), add(vscore, num_t(4))))
        sl_12_4d = r.apply(
            d.spec(y_seq, scale(4, num_t(3)), num_t(12), scale(4, vdiff), scale(4, vdiff)),
            eq_4_3_12, d.infer("reflex", (), (scale(4, vdiff),)),
            r.apply(d.spec(y_sscale, num_t(4), num_t(3), vdiff), h_d3),
        )
        sl_12_s4 = r.apply(d.spec(y_strans, num_t(12), scale(4, vdiff), add(vscore, num_t(4))), sl_12_4d, h_4d)
        def open_fg(h12):
            e_s4 = d.trans(
                d.spec(y_assoc, num_t(8), vg1, num_t(4)),
                d.infer("cong", [d.spec(y_comm, vg1, num_t(4))], [slot, add(num_t(8), slot)]),
                d.infer("sym", [d.spec(y_assoc, num_t(8), num_t(4), vg1)]),
                d.infer("cong", [eq_8_4_12], [slot, add(slot, vg1)]),
                h12,
            )
            e_8 = r.apply(d.spec(y_cancel_r, num_t(4), add(num_t(8), vg1), vscore), e_s4)
            sl_8_score = d.infer("witness", [e_8], [slack_v, equal(add(num_t(8), slack_v), vscore), vg1])
            h_bad4 = r.hyp(slack(vscore, num_t(4)))
            def open_bad4(hb):
                tail = add(vg1, vu1); rem = add(num_t(3), tail)
                e_lhs = d.trans(
                    d.infer("cong", [d.infer("sym", [add_succ_l(num_t(3), tail)])], [slot, add(num_t(4), slot)]),
                    d.infer("sym", [d.spec(y_assoc, num_t(4), succ(num_t(3)), tail)]),
                    d.infer("cong", [eq_4_4_8], [slot, add(slot, tail)]),
                    d.infer("sym", [d.spec(y_assoc, num_t(8), vg1, vu1)]),
                    d.infer("cong", [e_8], [slot, add(slot, vu1)]),
                    hb, d.infer("sym", [d.spec(y_az, num_t(4))]),
                )
                e_s0 = r.apply(d.spec(y_cancel_l, num_t(4), succ(rem), ZERO), e_lhs)
                return d.infer("explode", [e_s0, d.spec(y_nz, rem)], [("!", equal(ZERO, ZERO))])
            not_le4 = d.infer("notintro", [h_bad4, d.infer("reflex", (), (ZERO,)), r.open_many(h_bad4, [vu1], open_bad4)])
            return r.together([sl_8_score, not_le4])
        thm1_fg = close(d, [h_d3, h_4d], r.open_many(sl_12_s4, [vg1], open_fg), [vdiff, vscore])

        vu, vSk, vw_u, vt_u = v(116), v(117), v(118), v(119)
        h_Sk_pos = r.hyp(slack(num_t(1), vSk))
        h_u_le2 = r.hyp(slack(vu, scale(2, vSk)))
        h_u_ge4 = r.hyp(slack(scale(4, vSk), vu))
        sl_4_2 = r.apply(d.spec(y_strans, scale(4, vSk), vu, scale(2, vSk)), h_u_ge4, h_u_le2)
        def open_u42(hw):
            e_4_22 = d.trans(d.infer("cong", [d.infer("sym", [eq_2_2_4])], [slot, mul(slot, vSk)]), d.spec(y_distl, num_t(2), num_t(2), vSk))
            e_2s = d.trans(
                d.infer("sym", [d.spec(y_assoc, scale(2, vSk), scale(2, vSk), vw_u)]),
                d.infer("cong", [d.infer("sym", [e_4_22])], [slot, add(slot, vw_u)]),
                hw, d.infer("sym", [d.spec(y_az, scale(2, vSk))]),
            )
            e_z = r.apply(d.spec(y_cancel_l, scale(2, vSk), add(scale(2, vSk), vw_u), ZERO), e_2s)
            def open_sk1(hsk):
                e_sk_s = d.trans(
                    d.infer("cong", [d.infer("sym", [add_zero_l(vt_u)])], [slot, succ(slot)]),
                    d.infer("sym", [add_succ_l(ZERO, vt_u)]), hsk,
                )
                e_s0 = d.trans(
                    d.infer("sym", [add_succ_l(add(vt_u, vSk), vw_u)]),
                    d.infer("cong", [d.infer("sym", [add_succ_l(vt_u, vSk)])], [slot, add(slot, vw_u)]),
                    d.infer("cong", [e_sk_s], [slot, add(add(slot, vSk), vw_u)]),
                    d.infer("cong", [d.infer("sym", [double_eq(vSk)])], [slot, add(slot, vw_u)]),
                    e_z,
                )
                return d.infer("explode", [e_s0, d.spec(y_nz, add(add(vt_u, vSk), vw_u))], [("!", equal(ZERO, ZERO))])
            return r.open_many(h_Sk_pos, [vt_u], open_sk1)
        thm2_undil = close(
            d, [h_Sk_pos, h_u_le2],
            d.infer("notintro", [h_u_ge4, d.infer("reflex", (), (ZERO,)), r.open_many(sl_4_2, [vw_u], open_u42)]),
            [vu, vSk],
        )
        t12_body = d.infer("both", [thm1_fg, thm2_undil])
        f_y1b_t12 = d.lines[t12_body].formula
        d.infer("intro", [hr, d.infer("intro", [ho, d.infer("intro", [hs, t12_body])])])
        d_y1b_t12 = d

        # Node 4: `y1b_thms34` (premises [0, 1, 2]): `thm3_reached ∧ thm4_strict`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        ho = d.infer("hyp", [], [f_order])
        hs = d.infer("hyp", [], [f_slack])
        r_parts = unpack_subset(d, hr, 14, [0, 1, 2, 3, 4, 6, 8, 9, 10, 12, 13])
        y_assoc, y_comm, y_distr, y_distl, y_mcomm, y_lone = (
            r_parts[0], r_parts[1], r_parts[2], r_parts[3], r_parts[4], r_parts[6],
        )
        y_asl, y_a1r, y_dbl, eq_2_2_4, eq_4_4_8 = r_parts[8], r_parts[9], r_parts[10], r_parts[12], r_parts[13]
        y_cancel_l = unpack_subset(d, ho, 6, [0])[0]
        sp = unpack_subset(d, hs, 8, [0, 1, 2, 3, 4, 5, 7])
        y_srefl, y_sadd, y_strans, y_sscale, y_seq, y_ssucc, y_mcancel = (
            sp[0], sp[1], sp[2], sp[3], sp[4], sp[5], sp[7],
        )
        y_az, y_ad, y_nz = d.infer("addzero"), d.infer("addsucc"), d.infer("succnonzero")
        _, _, _, _, _, num_add_eq = make_ring_helpers(d, y_az, y_ad, y_assoc, y_comm, slot)
        add_succ_l = lambda x, y: d.spec(y_asl, x, y)
        add_one_r = lambda t: d.spec(y_a1r, t)
        double_eq = lambda t: d.spec(y_dbl, t)
        eq_2_1_3 = num_add_eq(2, 1)
        eq_3_1_4 = num_add_eq(3, 1)

        def two_of_two_eq(t):
            return d.trans(double_eq(scale(2, t)), d.infer("sym", [d.spec(y_distl, num_t(2), num_t(2), t)]), d.infer("cong", [eq_2_2_4], [slot, mul(slot, t)]))

        def two_of_four_eq(t):
            return d.trans(double_eq(scale(4, t)), d.infer("sym", [d.spec(y_distl, num_t(4), num_t(4), t)]), d.infer("cong", [eq_4_4_8], [slot, mul(slot, t)]))

        def two_plus_one_eq(t):
            return d.trans(d.infer("cong", [d.infer("sym", [d.spec(y_lone, t)])], [slot, add(scale(2, t), slot)]), d.infer("sym", [d.spec(y_distl, num_t(2), num_t(1), t)]), d.infer("cong", [eq_2_1_3], [slot, mul(slot, t)]))

        def three_plus_one_eq(t):
            return d.trans(d.infer("cong", [d.infer("sym", [d.spec(y_lone, t)])], [slot, add(scale(3, t), slot)]), d.infer("sym", [d.spec(y_distl, num_t(3), num_t(1), t)]), d.infer("cong", [eq_3_1_4], [slot, mul(slot, t)]))

        vM, vQ, vD, vAnum, vm = v(120), v(121), v(122), v(123), v(124)
        h_D1 = r.hyp(slack(num_t(1), vD))
        h_MQ = r.hyp(slack(succ(vM), vQ))
        h_DA = r.hyp(slack(vD, vAnum))
        h_QAm = r.hyp(slack(mul(vQ, vAnum), mul(succ(vm), vD)))
        sl_QD_QA = r.apply(d.spec(y_sscale, vQ, vD, vAnum), h_DA)
        sl_MD_QD = r.apply(
            d.spec(y_seq, mul(vD, succ(vM)), mul(succ(vM), vD), mul(vD, vQ), mul(vQ, vD)),
            d.spec(y_mcomm, vD, succ(vM)), d.spec(y_mcomm, vD, vQ),
            r.apply(d.spec(y_sscale, vD, succ(vM), vQ), h_MQ),
        )
        sl_MD_QA = r.apply(d.spec(y_strans, mul(succ(vM), vD), mul(vQ, vD), mul(vQ, vAnum)), sl_MD_QD, sl_QD_QA)
        sl_MD_mD = r.apply(d.spec(y_strans, mul(succ(vM), vD), mul(vQ, vAnum), mul(succ(vm), vD)), sl_MD_QA, h_QAm)
        sl_SM_Sm = r.apply(d.spec(y_mcancel, vD, succ(vM), succ(vm)), h_D1, sl_MD_mD)
        sl_M_m = r.apply(d.spec(y_ssucc, vM, vm), sl_SM_Sm)
        thm3_reached = close(d, [h_D1, h_MQ, h_DA, h_QAm], sl_M_m, [vM, vQ, vD, vAnum, vm])

        vdeb, vCm, vL, vmBE, vw_b = v(125), v(126), v(127), v(128), v(129)
        h_mBE1 = r.hyp(slack(num_t(1), vmBE))
        h_deb = r.hyp(slack(vdeb, add(vCm, scale(4, vL))))
        h_Cm = r.hyp(slack(vCm, vmBE))
        h_8L = r.hyp(slack(scale(8, vL), vmBE))
        e_2rhs = d.trans(d.spec(y_distr, num_t(2), vCm, scale(4, vL)), d.infer("cong", [two_of_four_eq(vL)], [slot, add(scale(2, vCm), slot)]))
        sl_2deb_2C8L = r.apply(
            d.spec(y_seq, scale(2, vdeb), scale(2, vdeb), scale(2, add(vCm, scale(4, vL))), add(scale(2, vCm), scale(8, vL))),
            d.infer("reflex", (), (scale(2, vdeb),)), e_2rhs,
            r.apply(d.spec(y_sscale, num_t(2), vdeb, add(vCm, scale(4, vL))), h_deb),
        )
        sl_2Cm = r.apply(d.spec(y_sscale, num_t(2), vCm, vmBE), h_Cm)
        sl_2C8L_3 = r.apply(
            d.spec(y_seq, add(scale(2, vCm), scale(8, vL)), add(scale(2, vCm), scale(8, vL)), add(scale(2, vmBE), vmBE), scale(3, vmBE)),
            d.infer("reflex", (), (add(scale(2, vCm), scale(8, vL)),)), two_plus_one_eq(vmBE),
            r.apply(d.spec(y_sadd, scale(2, vCm), scale(2, vmBE), scale(8, vL), vmBE), sl_2Cm, h_8L),
        )
        sl_2deb_3 = r.apply(d.spec(y_strans, scale(2, vdeb), add(scale(2, vCm), scale(8, vL)), scale(3, vmBE)), sl_2deb_2C8L, sl_2C8L_3)
        sl_s2deb_4 = r.apply(
            d.spec(y_seq, add(scale(2, vdeb), num_t(1)), succ(scale(2, vdeb)), add(scale(3, vmBE), vmBE), scale(4, vmBE)),
            add_one_r(scale(2, vdeb)), three_plus_one_eq(vmBE),
            r.apply(d.spec(y_sadd, scale(2, vdeb), scale(3, vmBE), num_t(1), vmBE), sl_2deb_3, h_mBE1),
        )
        h_bad_deb = r.hyp(slack(scale(2, vmBE), vdeb))
        sl_4_2deb = r.apply(
            d.spec(y_seq, scale(2, scale(2, vmBE)), scale(4, vmBE), scale(2, vdeb), scale(2, vdeb)),
            two_of_two_eq(vmBE), d.infer("reflex", (), (scale(2, vdeb),)),
            r.apply(d.spec(y_sscale, num_t(2), scale(2, vmBE), vdeb), h_bad_deb),
        )
        sl_s4_s2deb = r.apply(
            d.spec(y_seq, add(scale(4, vmBE), num_t(1)), succ(scale(4, vmBE)), add(scale(2, vdeb), num_t(1)), succ(scale(2, vdeb))),
            add_one_r(scale(4, vmBE)), add_one_r(scale(2, vdeb)),
            r.apply(d.spec(y_sadd, scale(4, vmBE), scale(2, vdeb), num_t(1), num_t(1)), sl_4_2deb, d.spec(y_srefl, num_t(1))),
        )
        sl_s4_4 = r.apply(d.spec(y_strans, succ(scale(4, vmBE)), succ(scale(2, vdeb)), scale(4, vmBE)), sl_s4_s2deb, sl_s2deb_4)
        def open_bad_deb(hsw):
            e_sw = d.trans(
                d.spec(y_ad, scale(4, vmBE), vw_b),
                d.infer("sym", [add_succ_l(scale(4, vmBE), vw_b)]),
                hsw, d.infer("sym", [d.spec(y_az, scale(4, vmBE))]),
            )
            e_s0 = r.apply(d.spec(y_cancel_l, scale(4, vmBE), succ(vw_b), ZERO), e_sw)
            return d.infer("explode", [e_s0, d.spec(y_nz, vw_b)], [("!", equal(ZERO, ZERO))])
        not_ge_2mBE = d.infer("notintro", [h_bad_deb, d.infer("reflex", (), (ZERO,)), r.open_many(sl_s4_4, [vw_b], open_bad_deb)])
        thm4_strict = close(d, [h_mBE1, h_deb, h_Cm, h_8L], r.together([sl_s2deb_4, not_ge_2mBE]), [vdeb, vCm, vL, vmBE])

        t34_body = d.infer("both", [thm3_reached, thm4_strict])
        f_y1b_t34 = d.lines[t34_body].formula
        d.infer("intro", [hr, d.infer("intro", [ho, d.infer("intro", [hs, t34_body])])])
        d_y1b_t34 = d

        # Node 5: `y1b_join` (premises [3, 4]): exact `((t1 ∧ t2) ∧ (t3 ∧ t4))` = `16d58425...`!
        d = Deduction()
        h12 = d.infer("hyp", [], [f_y1b_t12])
        h34 = d.infer("hyp", [], [f_y1b_t34])
        out = d.infer("both", [h12, h34])
        f_y1b = d.lines[out].formula
        d.infer("intro", [h12, d.infer("intro", [h34, out])])
        d_y1b_join = d

        return [
            ("y1b_thms12", "Y1b_FixedGrade_And_UndilatedFail", [0, 1, 2], f_y1b_t12, d_y1b_t12),
            ("y1b_thms34", "Y1b_Bernstein_Reached_And_Strict", [0, 1, 2], f_y1b_t34, d_y1b_t34),
            ("y1b_join", "Y1b_Exact_16d58425_Join", [3, 4], f_y1b, d_y1b_join),
        ]

    # =========================================================================
    # G. Modular `Z1b` CutDAG (exact `5dc540ea...`, reuses shared [0, 1, 2]!)
    # =========================================================================
    def build_z1b_nodes():
        slot = v(199)

        # Node 3: `z1b_thms125` (premises [0, 1, 2]): `thm1_obj31 ∧ thm2_covers ∧ thm5_no_alias ∧ port_orig3 ∧ port_dict_sep`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        ho = d.infer("hyp", [], [f_order])
        hs = d.infer("hyp", [], [f_slack])
        r_parts = unpack_subset(d, hr, 14, [0, 1, 3, 6, 8, 9])
        z_assoc, z_comm, z_distl, z_lone, z_asl, z_a1r = (
            r_parts[0], r_parts[1], r_parts[3], r_parts[6], r_parts[8], r_parts[9],
        )
        op = unpack_subset(d, ho, 6, [0, 1])
        z_cancel_l, z_cancel_r = op[0], op[1]
        sp = unpack_subset(d, hs, 8, [0, 1, 2, 4, 6])
        z_srefl, z_sadd, z_strans, z_seq, z_santisym = sp[0], sp[1], sp[2], sp[4], sp[6]
        z_az, z_ad, z_nz = d.infer("addzero"), d.infer("addsucc"), d.infer("succnonzero")
        add_succ_l = lambda x, y: d.spec(z_asl, x, y)
        add_one_r = lambda t: d.spec(z_a1r, t)
        eq_31_1_32 = add_one_r(num_t(31))

        vg, vpen, vsc, vSk, vw1 = v(111), v(112), v(113), v(114), v(115)
        h_g32 = r.hyp(slack(scale(32, vSk), vg))
        h_pen = r.hyp(slack(vpen, vSk))
        h_spg = r.hyp(equal(add(vsc, vpen), vg))
        e_31_1_Sk = d.trans(
            d.infer("cong", [d.infer("sym", [d.spec(z_lone, vSk)])], [slot, add(scale(31, vSk), slot)]),
            d.infer("sym", [d.spec(z_distl, num_t(31), num_t(1), vSk)]),
            d.infer("cong", [eq_31_1_32], [slot, mul(slot, vSk)]),
        )
        sl_31p_32 = r.apply(
            d.spec(z_seq, add(scale(31, vSk), vpen), add(scale(31, vSk), vpen), add(scale(31, vSk), vSk), scale(32, vSk)),
            d.infer("reflex", (), (add(scale(31, vSk), vpen),)), e_31_1_Sk,
            r.apply(d.spec(z_sadd, scale(31, vSk), scale(31, vSk), vpen, vSk), d.spec(z_srefl, scale(31, vSk)), h_pen),
        )
        sl_31p_sp = r.apply(
            d.spec(z_seq, add(scale(31, vSk), vpen), add(scale(31, vSk), vpen), vg, add(vsc, vpen)),
            d.infer("reflex", (), (add(scale(31, vSk), vpen),)), d.infer("sym", [h_spg]),
            r.apply(d.spec(z_strans, add(scale(31, vSk), vpen), scale(32, vSk), vg), sl_31p_32, h_g32),
        )
        def open_t1(h1):
            e_rot = d.trans(
                d.spec(z_assoc, scale(31, vSk), vw1, vpen),
                d.infer("cong", [d.spec(z_comm, vw1, vpen)], [slot, add(scale(31, vSk), slot)]),
                d.infer("sym", [d.spec(z_assoc, scale(31, vSk), vpen, vw1)]),
                h1,
            )
            e_done = r.apply(d.spec(z_cancel_r, vpen, add(scale(31, vSk), vw1), vsc), e_rot)
            return d.infer("witness", [e_done], [slack_v, equal(add(scale(31, vSk), slack_v), vsc), vw1])
        thm1_obj31 = close(d, [h_g32, h_pen, h_spg], r.open_many(sl_31p_sp, [vw1], open_t1), [vg, vpen, vsc, vSk])

        vex, vdb, vm2B, veps, vw2 = v(116), v(117), v(118), v(119), v(120)
        h_m2B1 = r.hyp(slack(num_t(1), vm2B))
        h_ex_db = r.hyp(slack(vex, vdb))
        h_db_lt = r.hyp(slack(succ(vdb), mul(vm2B, veps)))
        sl_sex_sdb = r.apply(
            d.spec(z_seq, add(vex, num_t(1)), succ(vex), add(vdb, num_t(1)), succ(vdb)),
            add_one_r(vex), add_one_r(vdb),
            r.apply(d.spec(z_sadd, vex, vdb, num_t(1), num_t(1)), h_ex_db, d.spec(z_srefl, num_t(1))),
        )
        sl_sex_lt = r.apply(d.spec(z_strans, succ(vex), succ(vdb), mul(vm2B, veps)), sl_sex_sdb, h_db_lt)
        h_bad_ex = r.hyp(slack(mul(vm2B, veps), vex))
        sl_loop_ex = r.apply(d.spec(z_strans, succ(vex), mul(vm2B, veps), vex), sl_sex_lt, h_bad_ex)
        def open_t2(hw):
            e_sw = d.trans(
                d.spec(z_ad, vex, vw2),
                d.infer("sym", [add_succ_l(vex, vw2)]),
                hw, d.infer("sym", [d.spec(z_az, vex)]),
            )
            e_s0 = r.apply(d.spec(z_cancel_l, vex, succ(vw2), ZERO), e_sw)
            return d.infer("explode", [e_s0, d.spec(z_nz, vw2)], [("!", equal(ZERO, ZERO))])
        not_ge_ex = d.infer("notintro", [h_bad_ex, d.infer("reflex", (), (ZERO,)), r.open_many(sl_loop_ex, [vw2], open_t2)])
        thm2_covers = close(d, [h_m2B1, h_ex_db, h_db_lt], r.together([sl_sex_lt, not_ge_ex]), [vex, vdb, vm2B, veps])

        vk1, vk2, vp1, vp2 = v(132), v(133), v(134), v(135)
        h_min1 = r.hyp(arrow(equal(vp1, vp2), slack(vk1, vk2)))
        h_min2 = r.hyp(arrow(equal(vp2, vp1), slack(vk2, vk1)))
        h_peq = r.hyp(equal(vp1, vp2))
        sl_12 = r.apply(h_min1, h_peq)
        sl_21 = r.apply(h_min2, d.infer("sym", [h_peq]))
        thm5_no_alias = close(d, [h_min1, h_min2, h_peq], r.apply(d.spec(z_santisym, vk1, vk2), sl_12, sl_21), [vk1, vk2, vp1, vp2])

        S_hv_ex, S_cod_ex, S_k2_ex, S_n2_orig = setvar(1061), setvar(1062), setvar(1063), setvar(1064)
        w_orig = v(16301)
        h_hv_e, h_cod_e, h_k2_e = r.hyp(("m", w_orig, S_hv_ex)), r.hyp(("m", w_orig, S_cod_ex)), r.hyp(("m", w_orig, S_k2_ex))
        h_orig3 = r.hyp(arrow(("m", w_orig, S_hv_ex), arrow(("m", w_orig, S_cod_ex), arrow(("m", w_orig, S_k2_ex), ("m", w_orig, S_n2_orig)))))
        port_orig3 = close(d, [h_hv_e, h_cod_e, h_k2_e, h_orig3], r.apply(h_orig3, h_hv_e, h_cod_e, h_k2_e), [S_hv_ex, S_cod_ex, S_k2_ex, S_n2_orig, w_orig])

        S_sched, S_noal, S_dict, S_pack = setvar(1065), setvar(1066), setvar(1067), setvar(1068)
        w_dict = v(16302)
        h_sc_d, h_na_d, h_di_d = r.hyp(("m", w_dict, S_sched)), r.hyp(("m", w_dict, S_noal)), r.hyp(("m", w_dict, S_dict))
        h_pack_imp = r.hyp(arrow(("m", w_dict, S_sched), arrow(("m", w_dict, S_noal), arrow(("m", w_dict, S_dict), ("m", w_dict, S_pack)))))
        port_dict_sep = close(d, [h_sc_d, h_na_d, h_di_d, h_pack_imp], r.apply(h_pack_imp, h_sc_d, h_na_d, h_di_d), [S_sched, S_noal, S_dict, S_pack, w_dict])

        t125_body = pack_conj(d, [thm1_obj31, thm2_covers, thm5_no_alias, port_orig3, port_dict_sep])
        f_z1b_t125 = d.lines[t125_body].formula
        d.infer("intro", [hr, d.infer("intro", [ho, d.infer("intro", [hs, t125_body])])])
        d_z1b_t125 = d

        # Node 4: `z1b_thms34` (premises [0, 1, 2]): `thm3_mid_sq ∧ thm4_no_sep_mid`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        ho = d.infer("hyp", [], [f_order])
        hs = d.infer("hyp", [], [f_slack])
        r_parts = unpack_subset(d, hr, 14, [0, 1, 2, 3, 4, 8, 10])
        z_assoc, z_comm, z_distr, z_distl, z_mcomm, z_asl, z_dbl = (
            r_parts[0], r_parts[1], r_parts[2], r_parts[3], r_parts[4], r_parts[8], r_parts[10],
        )
        op = unpack_subset(d, ho, 6, [0, 2, 4])
        z_cancel_l, z_zos, z_le_total = op[0], op[2], op[4]
        sp = unpack_subset(d, hs, 8, [1, 2, 3, 4])
        z_sadd, z_strans, z_sscale, z_seq = sp[1], sp[2], sp[3], sp[4]
        z_az, z_ad, z_ms, z_nz = d.infer("addzero"), d.infer("addsucc"), d.infer("mulsucc"), d.infer("succnonzero")
        _, _, _, _, add_pair_swap, _ = make_ring_helpers(d, z_az, z_ad, z_assoc, z_comm, slot)
        add_succ_l = lambda x, y: d.spec(z_asl, x, y)
        double_eq = lambda t: d.spec(z_dbl, t)

        def square_add_eq(x, y):
            xx, xy, yy = mul(x, x), mul(x, y), mul(y, y)
            return d.trans(
                d.spec(z_distl, x, y, add(x, y)),
                d.infer("cong", [d.spec(z_distr, x, x, y)], [slot, add(slot, mul(y, add(x, y)))]),
                d.infer("cong", [d.spec(z_distr, y, x, y)], [slot, add(add(xx, xy), slot)]),
                d.infer("cong", [d.spec(z_mcomm, y, x)], [slot, add(add(xx, xy), add(slot, yy))]),
                d.infer("cong", [d.spec(z_comm, xy, yy)], [slot, add(add(xx, xy), slot)]),
                add_pair_swap(xx, xy, yy, xy),
                d.infer("cong", [d.infer("sym", [double_eq(xy)])], [slot, add(add(xx, yy), slot)]),
            )

        vma, vmb, vgap, vgp = v(121), v(122), v(123), v(124)
        vmd1, vmd2 = v(180), v(181)
        h_neq_d = r.hyp(("!", equal(vmd1, vmd2)))
        h_sl_d = r.hyp(slack(vmd1, vmd2))

        def open_mgap(h_eq):
            def c_g0(hg0):
                e_ab = d.trans(
                    d.infer("sym", [d.spec(z_az, vmd1)]),
                    d.infer("cong", [d.infer("sym", [hg0])], [slot, add(vmd1, slot)]),
                    h_eq,
                )
                return d.infer(
                    "explode", [e_ab, h_neq_d],
                    [slack(succ(mul(add(vmd1, vmd2), add(vmd1, vmd2))), scale(2, add(mul(vmd1, vmd1), mul(vmd2, vmd2))))],
                )

            def c_gs(hgs):
                def open_gp(hgp):
                    aa, bb, ab, gg = mul(vmd1, vmd1), mul(vmd2, vmd2), mul(vmd1, vmd2), mul(vgap, vgap)
                    ag, a_ag = mul(vmd1, vgap), mul(vmd1, add(vmd1, vgap))
                    e_2ab_gg_lhs = d.trans(
                        d.infer("cong", [d.infer("sym", [h_eq])], [slot, add(scale(2, mul(vmd1, slot)), gg)]),
                        d.infer("cong", [double_eq(a_ag)], [slot, add(slot, gg)]),
                        d.infer("cong", [d.spec(z_distr, vmd1, vmd1, vgap)], [slot, add(add(slot, a_ag), gg)]),
                        d.infer("cong", [d.spec(z_distr, vmd1, vmd1, vgap)], [slot, add(add(add(aa, ag), slot), gg)]),
                        d.infer("cong", [add_pair_swap(aa, ag, aa, ag)], [slot, add(slot, gg)]),
                        d.spec(z_assoc, add(aa, aa), add(ag, ag), gg),
                        d.spec(z_assoc, aa, aa, add(add(ag, ag), gg)),
                    )
                    e_2ab_gg_rhs = d.trans(
                        d.infer("cong", [d.infer("sym", [h_eq])], [slot, add(aa, mul(slot, vmd2))]),
                        d.infer("cong", [d.infer("sym", [h_eq])], [slot, add(aa, mul(add(vmd1, vgap), slot))]),
                        d.infer("cong", [d.spec(z_distl, vmd1, vgap, add(vmd1, vgap))], [slot, add(aa, slot)]),
                        d.infer("cong", [d.spec(z_distr, vmd1, vmd1, vgap)], [slot, add(aa, add(slot, mul(vgap, add(vmd1, vgap))))]),
                        d.infer("cong", [d.spec(z_distr, vgap, vmd1, vgap)], [slot, add(aa, add(add(aa, ag), slot))]),
                        d.infer("cong", [d.spec(z_mcomm, vgap, vmd1)], [slot, add(aa, add(add(aa, ag), add(slot, gg)))]),
                        d.infer("cong", [d.spec(z_assoc, aa, ag, add(ag, gg))], [slot, add(aa, slot)]),
                        d.infer("cong", [d.infer("sym", [d.spec(z_assoc, ag, ag, gg)])], [slot, add(aa, add(aa, slot))]),
                    )
                    e_amgm = d.trans(e_2ab_gg_lhs, d.infer("sym", [e_2ab_gg_rhs]))
                    ab_sq = mul(add(vmd1, vmd2), add(vmd1, vmd2))
                    e_main = d.trans(
                        d.infer("cong", [square_add_eq(vmd1, vmd2)], [slot, add(slot, gg)]),
                        d.spec(z_assoc, add(aa, bb), scale(2, ab), gg),
                        d.infer("cong", [e_amgm], [slot, add(add(aa, bb), slot)]),
                        d.infer("sym", [double_eq(add(aa, bb))]),
                    )
                    rem_g = add(mul(succ(vgp), vgp), vgp)
                    e_gg_s = d.trans(
                        d.infer("cong", [hgp], [slot, mul(slot, vgap)]),
                        d.infer("cong", [hgp], [slot, mul(succ(vgp), slot)]),
                        d.spec(z_ms, succ(vgp), vgp),
                        d.spec(z_ad, mul(succ(vgp), vgp), vgp),
                    )
                    e_final = d.trans(
                        add_succ_l(ab_sq, rem_g),
                        d.infer("sym", [d.spec(z_ad, ab_sq, rem_g)]),
                        d.infer("cong", [d.infer("sym", [e_gg_s])], [slot, add(ab_sq, slot)]),
                        e_main,
                    )
                    return d.infer("witness", [e_final], [slack_v, equal(add(succ(ab_sq), slack_v), scale(2, add(aa, bb))), rem_g])
                return r.open_many(hgs, [vgp], open_gp)
            return cases(d, d.spec(z_zos, vgap), c_g0, c_gs)

        mid_dir = close(d, [h_neq_d, h_sl_d], r.open_many(h_sl_d, [vgap], open_mgap), [vmd1, vmd2])
        h_neq = r.hyp(("!", equal(vma, vmb)))
        def mid_right(h_ba):
            h_eq_ba = r.hyp(equal(vmb, vma))
            not_ba = d.infer("notintro", [h_eq_ba, d.infer("sym", [h_eq_ba]), h_neq])
            sl_ba = r.apply(d.spec(mid_dir, vmb, vma), not_ba, h_ba)
            e_l = d.infer(
                "cong",
                [d.trans(
                    d.infer("cong", [d.spec(z_comm, vmb, vma)], [slot, mul(slot, add(vmb, vma))]),
                    d.infer("cong", [d.spec(z_comm, vmb, vma)], [slot, mul(add(vma, vmb), slot)]),
                )],
                [slot, succ(slot)],
            )
            e_r = d.infer("cong", [d.spec(z_comm, mul(vmb, vmb), mul(vma, vma))], [slot, scale(2, slot)])
            return r.apply(
                d.spec(
                    z_seq,
                    succ(mul(add(vmb, vma), add(vmb, vma))),
                    succ(mul(add(vma, vmb), add(vma, vmb))),
                    scale(2, add(mul(vmb, vmb), mul(vma, vma))),
                    scale(2, add(mul(vma, vma), mul(vmb, vmb))),
                ),
                e_l, e_r, sl_ba,
            )
        thm3_mid_sq = close(
            d, [h_neq],
            cases(d, d.spec(z_le_total, vma, vmb), lambda hl: r.apply(d.spec(mid_dir, vma, vmb), h_neq, hl), mid_right),
            [vma, vmb],
        )

        vfl, vst, vmu, vmx, vmy, vdg, vw4 = v(125), v(126), v(127), v(128), v(129), v(130), v(131)
        h_fl_u, h_st_d = r.hyp(slack(vfl, vmu)), r.hyp(slack(vst, vdg))
        h_gain = r.hyp(slack(scale(2, add(vmu, vdg)), add(vmx, vmy)))
        h_x_lt, h_y_lt = r.hyp(slack(succ(vmx), add(vfl, vst))), r.hyp(slack(succ(vmy), add(vfl, vst)))
        sl_fs_ud = r.apply(d.spec(z_sadd, vfl, vmu, vst, vdg), h_fl_u, h_st_d)
        sl_2fs_xy = r.apply(
            d.spec(z_strans, scale(2, add(vfl, vst)), scale(2, add(vmu, vdg)), add(vmx, vmy)),
            r.apply(d.spec(z_sscale, num_t(2), add(vfl, vst), add(vmu, vdg)), sl_fs_ud),
            h_gain,
        )
        e_sxsy = d.trans(add_succ_l(vmx, succ(vmy)), d.infer("cong", [d.spec(z_ad, vmx, vmy)], [slot, succ(slot)]))
        sl_ssxy_2fs = r.apply(
            d.spec(z_seq, add(succ(vmx), succ(vmy)), succ(succ(add(vmx, vmy))), add(add(vfl, vst), add(vfl, vst)), scale(2, add(vfl, vst))),
            e_sxsy, d.infer("sym", [double_eq(add(vfl, vst))]),
            r.apply(d.spec(z_sadd, succ(vmx), add(vfl, vst), succ(vmy), add(vfl, vst)), h_x_lt, h_y_lt),
        )
        sl_contra4 = r.apply(
            d.spec(z_strans, succ(succ(add(vmx, vmy))), scale(2, add(vfl, vst)), add(vmx, vmy)),
            sl_ssxy_2fs, sl_2fs_xy,
        )
        def open_t4(hw):
            xy = add(vmx, vmy)
            e_ss = d.trans(
                d.spec(z_ad, xy, succ(vw4)),
                d.infer("cong", [d.spec(z_ad, xy, vw4)], [slot, succ(slot)]),
                d.infer("cong", [d.infer("sym", [add_succ_l(xy, vw4)])], [slot, succ(slot)]),
                d.infer("sym", [add_succ_l(succ(xy), vw4)]),
                hw, d.infer("sym", [d.spec(z_az, xy)]),
            )
            e_s0 = r.apply(d.spec(z_cancel_l, xy, succ(succ(vw4)), ZERO), e_ss)
            return d.infer("explode", [e_s0, d.spec(z_nz, succ(vw4))], [("!", equal(ZERO, ZERO))])
        thm4_no_sep_mid = close(d, [h_fl_u, h_st_d, h_gain, h_x_lt, h_y_lt], r.open_many(sl_contra4, [vw4], open_t4), [vfl, vst, vmu, vmx, vmy, vdg])

        t34_body = d.infer("both", [thm3_mid_sq, thm4_no_sep_mid])
        f_z1b_t34 = d.lines[t34_body].formula
        d.infer("intro", [hr, d.infer("intro", [ho, d.infer("intro", [hs, t34_body])])])
        d_z1b_t34 = d

        # Node 5: `z1b_join` (premises [3, 4]): exact 7-item `r.together` = `5dc540ea...`!
        d = Deduction()
        r = RowProof(d)
        h125 = d.infer("hyp", [], [f_z1b_t125])
        h34 = d.infer("hyp", [], [f_z1b_t34])
        j_t1, j_t2, j_t5, j_p1, j_p2 = unpack_conj(d, h125, 5)
        j_t3, j_t4 = d.infer("left", [h34]), d.infer("right", [h34])
        out = r.together([j_t1, j_t2, j_t3, j_t4, j_t5, j_p1, j_p2])
        f_z1b = d.lines[out].formula
        d.infer("intro", [h125, d.infer("intro", [h34, out])])
        d_z1b_join = d

        return [
            ("z1b_thms125", "Z1b_Obj31_Covers_NoAlias_Ports", [0, 1, 2], f_z1b_t125, d_z1b_t125),
            ("z1b_thms34", "Z1b_MidpointStrictGain_And_NoSep", [0, 1, 2], f_z1b_t34, d_z1b_t34),
            ("z1b_join", "Z1b_Exact_5dc540ea_Join", [3, 4], f_z1b, d_z1b_join),
        ]

    return {
        "y1a_ded": build_y1a(),
        "shared_lib": shared_lib,
        "x1a_nodes": build_x1a_nodes(),
        "x1b_nodes": build_x1b_nodes(),
        "x1c_nodes": build_x1c_nodes(),
        "y1b_nodes": build_y1b_nodes(),
        "z1b_nodes": build_z1b_nodes(),
    }


# ---------------------------------------------------------------------------
# 3. Compact DAG-Interning Lean 4 AST Emitter (16-step pure-constructor `.succ`)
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


def load_expected_receipt_hashes(r2_dir: Path) -> dict[str, tuple[str, int]]:
    expected: dict[str, tuple[str, int]] = {}
    for fn, list_key in [
        ("r2_b6_phase24_n2_eff5a00a_and_a920b18d_splice_receipt.json", "pure_pa_noshadow_cores_X1a_X1b_X1c"),
        ("r2_b6_phase25_n2_four_remaining_and_3ccc1052_splice_receipt.json", "pure_pa_noshadow_cores_Y1a_Y1b"),
        ("r2_b6_phase26_hv_ffa90243_and_727e30b6_splice_receipt.json", "pure_pa_noshadow_cores_Z1a_Z1b"),
    ]:
        data = json.loads((r2_dir / fn).read_text(encoding="utf-8"))
        entries = data.get(list_key)
        if entries is None:
            for v in data.values():
                if isinstance(v, list) and v and isinstance(v[0], dict) and "formula_sha256" in v[0]:
                    entries = v
                    break
        assert entries is not None, f"Could not find core list in {fn}"
        for e in entries:
            expected[e["name"]] = (e["formula_sha256"], int(e["formula_ascii_len"]))
    return expected


SECTION0_FAST_ANALYZER = r'''/-! ## Section 0. Zero-Allocation `analyzeDedFast` Equivalence & Single-Pass Bridges -/

private def vrTermLen : ProtocolC.VerifiedReplay.Term → Nat
  | .zero => 1
  | .var i => i + 2
  | .succ t => 1 + vrTermLen t
  | .add a b => 1 + vrTermLen a + vrTermLen b
  | .mul a b => 1 + vrTermLen a + vrTermLen b

private theorem vrTermLen_eq (t : ProtocolC.VerifiedReplay.Term) :
    vrTermLen t = termLen (vrTermToTC t) := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ _ ih => simp [vrTermLen, vrTermToTC, termLen, ih]
  | add _ _ iha ihb | mul _ _ iha ihb => simp [vrTermLen, vrTermToTC, termLen, iha, ihb]

private def vrAsciiLen : ProtocolC.VerifiedReplay.Formula → Nat
  | .eq a b => 1 + vrTermLen a + vrTermLen b
  | .mem a X => 1 + vrTermLen a + (X + 2)
  | .not p => 1 + vrAsciiLen p
  | .and p q => 1 + vrAsciiLen p + vrAsciiLen q
  | .or p q => 1 + vrAsciiLen p + vrAsciiLen q
  | .imp p q => 1 + vrAsciiLen p + vrAsciiLen q
  | .allN x p => 1 + (x + 2) + vrAsciiLen p
  | .exN x p => 1 + (x + 2) + vrAsciiLen p
  | .allS X p => 1 + (X + 2) + vrAsciiLen p
  | .exS X p => 1 + (X + 2) + vrAsciiLen p

private theorem vrAsciiLen_eq (f : ProtocolC.VerifiedReplay.Formula) :
    vrAsciiLen f = asciiLen (vrFormToTC f) := by
  induction f with
  | eq _ _ | mem _ _ => simp [vrAsciiLen, vrFormToTC, asciiLen, vrTermLen_eq]
  | not _ ih => simp [vrAsciiLen, vrFormToTC, asciiLen, ih]
  | and _ _ iha ihb | or _ _ iha ihb | imp _ _ iha ihb =>
      simp [vrAsciiLen, vrFormToTC, asciiLen, iha, ihb]
  | allN _ _ ih | exN _ _ ih | allS _ _ ih | exS _ _ ih =>
      simp [vrAsciiLen, vrFormToTC, asciiLen, ih]

private def vrNnfLen : ProtocolC.VerifiedReplay.Formula → Polarity → Nat
  | .eq a b, .pos => 1 + vrTermLen a + vrTermLen b
  | .eq a b, .neg => 2 + vrTermLen a + vrTermLen b
  | .mem a X, .pos => 1 + vrTermLen a + (X + 2)
  | .mem a X, .neg => 2 + vrTermLen a + (X + 2)
  | .not f, p => vrNnfLen f p.flip
  | .and a b, p => 1 + vrNnfLen a p + vrNnfLen b p
  | .or a b, p => 1 + vrNnfLen a p + vrNnfLen b p
  | .imp a b, p => 1 + vrNnfLen a p.flip + vrNnfLen b p
  | .allN x a, p => 1 + (x + 2) + vrNnfLen a p
  | .exN x a, p => 1 + (x + 2) + vrNnfLen a p
  | .allS X a, p => 1 + (X + 2) + vrNnfLen a p
  | .exS X a, p => 1 + (X + 2) + vrNnfLen a p

private theorem vrNnfLen_eq (f : ProtocolC.VerifiedReplay.Formula) (p : Polarity) :
    vrNnfLen f p = nnfLen (nnf (vrFormToTC f) p) := by
  induction f generalizing p with
  | eq _ _ | mem _ _ => cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, vrTermLen_eq]
  | not _ ih => exact ih p.flip
  | and _ _ iha ihb | or _ _ iha ihb =>
      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, iha, ihb]
  | imp _ _ iha ihb =>
      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, Polarity.flip, iha, ihb]
  | allN _ _ ih | exN _ _ ih | allS _ _ ih | exS _ _ ih =>
      cases p <;> simp [vrNnfLen, vrFormToTC, nnf, nnfLen, ih]

private def vrTermLenSubst (x valLen : Nat) : ProtocolC.VerifiedReplay.Term → Nat
  | .zero => 1
  | .var y => if y == x then valLen else y + 2
  | .succ t => 1 + vrTermLenSubst x valLen t
  | .add a b => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b
  | .mul a b => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b

private theorem vrTermLenSubst_eq (x : Nat) (val : ProtocolC.TargetCalculus.Term)
    (t : ProtocolC.VerifiedReplay.Term) :
    vrTermLenSubst x (termLen val) t = termLen (substTerm x val (vrTermToTC t)) := by
  induction t with
  | zero => rfl
  | var y =>
      simp only [vrTermLenSubst, vrTermToTC, substTerm]
      by_cases h : y = x
      · subst h; simp
      · simp [h, termLen]
  | succ _ ih => simp [vrTermLenSubst, vrTermToTC, substTerm, termLen, ih]
  | add _ _ iha ihb | mul _ _ iha ihb =>
      simp [vrTermLenSubst, vrTermToTC, substTerm, termLen, iha, ihb]

private def vrNnfLenSubst (x valLen : Nat) : ProtocolC.VerifiedReplay.Formula → Polarity → Nat
  | .eq a b, .pos => 1 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b
  | .eq a b, .neg => 2 + vrTermLenSubst x valLen a + vrTermLenSubst x valLen b
  | .mem a X, .pos => 1 + vrTermLenSubst x valLen a + (X + 2)
  | .mem a X, .neg => 2 + vrTermLenSubst x valLen a + (X + 2)
  | .not f, p => vrNnfLenSubst x valLen f p.flip
  | .and a b, p => 1 + vrNnfLenSubst x valLen a p + vrNnfLenSubst x valLen b p
  | .or a b, p => 1 + vrNnfLenSubst x valLen a p + vrNnfLenSubst x valLen b p
  | .imp a b, p => 1 + vrNnfLenSubst x valLen a p.flip + vrNnfLenSubst x valLen b p
  | .allN y a, p => 1 + (y + 2) + (if y == x then vrNnfLen a p else vrNnfLenSubst x valLen a p)
  | .exN y a, p => 1 + (y + 2) + (if y == x then vrNnfLen a p else vrNnfLenSubst x valLen a p)
  | .allS X a, p => 1 + (X + 2) + vrNnfLenSubst x valLen a p
  | .exS X a, p => 1 + (X + 2) + vrNnfLenSubst x valLen a p

private theorem vrNnfLenSubst_eq (x : Nat) (val : ProtocolC.TargetCalculus.Term)
    (f : ProtocolC.VerifiedReplay.Formula) (p : Polarity) :
    vrNnfLenSubst x (termLen val) f p = nnfLen (substNNF x val (nnf (vrFormToTC f) p)) := by
  induction f generalizing p with
  | eq _ _ | mem _ _ =>
      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, vrTermLenSubst_eq]
  | not _ ih => exact ih p.flip
  | and _ _ iha ihb | or _ _ iha ihb =>
      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, iha, ihb]
  | imp _ _ iha ihb =>
      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, Polarity.flip, iha, ihb]
  | allN y _ ih | exN y _ ih =>
      cases p <;> (
        simp only [vrNnfLenSubst, vrFormToTC, nnf, substNNF]
        by_cases h : y = x
        · subst h; simp [vrNnfLen_eq, nnfLen]
        · simp [h, ih, nnfLen])
  | allS _ _ ih | exS _ _ ih =>
      cases p <;> simp [vrNnfLenSubst, vrFormToTC, nnf, substNNF, nnfLen, ih]

private def getStatsFast (stats : ProtocolC.VerifiedReplay.PTree LineStats) (i : Nat) : LineStats :=
  match stats.get i with
  | some st => st
  | none => ⟨1, 0, 0, true⟩

private def stepExtraNoShadowFast : ProtocolC.VerifiedReplay.DedStep → Bool
  | .subst _ _ _ tmpl => vrFormNoShadow tmpl
  | _ => true

private def analyzeStepFast
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (s : ProtocolC.VerifiedReplay.DedStep)
    (cl : ProtocolC.VerifiedReplay.CheckedLine)
    (allNS : Bool) : LineStats :=
  let fLen := vrAsciiLen cl.formula
  let ns' := allNS && vrFormNoShadow cl.formula && stepExtraNoShadowFast s
  let mk (nodes ctxW extraW : Nat) : LineStats :=
    ⟨nodes, ctxW, max ctxW (max fLen extraW), ns'⟩
  match s with
  | .hyp f => mk 1 (vrNnfLen f .neg + 2) 0
  | .reflex t => mk 1 2 (vrTermLen t)
  | .barNatPi11 _ _ _ _ _ => mk 1 2 0
  | .comp x m U => mk 1 2 (max x (max (vrAsciiLen m) U))
  | .addzero | .addsucc | .mulzero | .mulsucc | .succinj | .succnonzero | .em _ => mk 1 2 0
  | .specN p t =>
      let sp := getStatsFast stats p
      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0
      mk (1 + sp.nodes) sp.ctxWidth (max pLen (max (vrTermLen t) sp.maxWidth))
  | .specS p Y =>
      let sp := getStatsFast stats p
      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0
      mk (1 + sp.nodes) sp.ctxWidth (max pLen (max Y sp.maxWidth))
  | .genN p x =>
      let sp := getStatsFast stats p
      mk (1 + sp.nodes) sp.ctxWidth (max x sp.maxWidth)
  | .genS p X =>
      let sp := getStatsFast stats p
      mk (1 + sp.nodes) sp.ctxWidth (max X sp.maxWidth)
  | .intro _ pB =>
      let sB := getStatsFast stats pB
      mk (1 + sB.nodes) sB.ctxWidth sB.maxWidth
  | .both pA pB =>
      let sA := getStatsFast stats pA; let sB := getStatsFast stats pB
      mk (1 + sA.nodes + sB.nodes) (sA.ctxWidth + sB.ctxWidth) (max sA.maxWidth sB.maxWidth)
  | .left p | .right p =>
      let sp := getStatsFast stats p
      let pLen := match store.get p with | some lp => vrAsciiLen lp.formula | none => 0
      mk (1 + sp.nodes) sp.ctxWidth (max pLen sp.maxWidth)
  | .apply pI pP =>
      let sI := getStatsFast stats pI; let sP := getStatsFast stats pP
      let iLen := match store.get pI with | some lI => vrAsciiLen lI.formula | none => 0
      mk (1 + sI.nodes + sP.nodes) (sI.ctxWidth + sP.ctxWidth) (max iLen (max sI.maxWidth sP.maxWidth))
  | .orleft p _ | .orright p _ =>
      let sp := getStatsFast stats p
      mk (1 + sp.nodes) sp.ctxWidth sp.maxWidth
  | .cases pOr _ pRL _ pRR =>
      let s0 := getStatsFast stats pOr; let s1 := getStatsFast stats pRL; let s2 := getStatsFast stats pRR
      let oLen := match store.get pOr with | some l0 => vrAsciiLen l0.formula | none => 0
      mk (1 + s0.nodes + s1.nodes + s2.nodes) (s0.ctxWidth + s1.ctxWidth + s2.ctxWidth)
         (max oLen (max s0.maxWidth (max s1.maxWidth s2.maxWidth)))
  | .notintro _ pP pN | .explode pP pN _ =>
      let s1 := getStatsFast stats pP; let s2 := getStatsFast stats pN
      let pLen := match store.get pP with | some lP => vrAsciiLen lP.formula | none => 0
      mk (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) (max pLen (max s1.maxWidth s2.maxWidth))
  | .sym p =>
      let sp := getStatsFast stats p
      mk (1 + sp.nodes) sp.ctxWidth
        (match store.get p with
         | some lp => match lp.formula with
             | .eq a b => max (vrTermLen a) (max (vrTermLen b) sp.maxWidth)
             | _ => sp.maxWidth
         | none => sp.maxWidth)
  | .trans pA pB =>
      let sA := getStatsFast stats pA; let sB := getStatsFast stats pB
      mk (1 + sA.nodes + sB.nodes) (sA.ctxWidth + sB.ctxWidth)
        (match store.get pA, store.get pB with
         | some lA, some lB => match lA.formula, lB.formula with
             | .eq r s, .eq _ t =>
                 max (vrTermLen r) (max (vrTermLen s) (max (vrTermLen t) (max sA.maxWidth sB.maxWidth)))
             | _, _ => max sA.maxWidth sB.maxWidth
         | _, _ => max sA.maxWidth sB.maxWidth)
  | .cong pEq x tmpl =>
      let sE := getStatsFast stats pEq
      mk (1 + sE.nodes) sE.ctxWidth
        (match store.get pEq with
         | some lE => match lE.formula with
             | .eq s t => max x (max (vrTermLen s) (max (vrTermLen t) (max (vrTermLen tmpl) sE.maxWidth)))
             | _ => sE.maxWidth
         | none => sE.maxWidth)
  | .subst pEq pP x tmpl =>
      let sE := getStatsFast stats pEq; let sP := getStatsFast stats pP
      mk (1 + sE.nodes + sP.nodes) (sE.ctxWidth + sP.ctxWidth)
        (match store.get pEq, store.get pP with
         | some lE, some lP => match lE.formula with
             | .eq s t =>
                 max x (max (vrTermLen s) (max (vrTermLen t)
                   (max (vrAsciiLen tmpl) (max (vrAsciiLen lP.formula) (max sE.maxWidth sP.maxWidth)))))
             | _ => max sE.maxWidth sP.maxWidth
         | _, _ => max sE.maxWidth sP.maxWidth)
  | .ind pB pS x matrix =>
      let sB := getStatsFast stats pB; let sS := getStatsFast stats pS
      let extra := max x (max (vrAsciiLen matrix)
        (max (vrNnfLenSubst x 1 matrix .pos)
          (max (vrNnfLenSubst x (x + 3) matrix .pos) (max sB.maxWidth sS.maxWidth))))
      mk (1 + sB.nodes + sS.nodes) (sB.ctxWidth + sS.ctxWidth) extra
  | .witnessN p _ _ t =>
      let sp := getStatsFast stats p
      mk (1 + sp.nodes) sp.ctxWidth (max (vrTermLen t) sp.maxWidth)
  | .witnessS p _ _ Y =>
      let sp := getStatsFast stats p
      mk (1 + sp.nodes) sp.ctxWidth (max Y sp.maxWidth)
  | .openN pEx _ pC eigen | .openS pEx _ pC eigen =>
      let s1 := getStatsFast stats pEx; let s2 := getStatsFast stats pC
      let eLen := match store.get pEx with | some lEx => vrAsciiLen lEx.formula | none => 0
      mk (1 + s1.nodes + s2.nodes) (s1.ctxWidth + s2.ctxWidth) (max eigen (max eLen (max s1.maxWidth s2.maxWidth)))

private theorem analyzeStepFast_eq
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (s : ProtocolC.VerifiedReplay.DedStep)
    (cl : ProtocolC.VerifiedReplay.CheckedLine) (allNS : Bool) :
    analyzeStepFast store stats s cl allNS = analyzeStep store stats s cl allNS := by
  cases s with
  | hyp f =>
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrNnfLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl
  | reflex t =>
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl
  | comp x m U =>
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl
  | barNatPi11 _ _ _ _ _ | addzero | addsucc | mulzero | mulsucc | succinj | succnonzero | em _
  | genN _ _ | genS _ _ | intro _ _ | both _ _ | orleft _ _ | orright _ _ | witnessS _ _ _ _ =>
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl
  | specN p t =>
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]
      cases store.get p <;> rfl
  | specS p Y | left p | right p | apply p _ | cases p _ _ _ _ | notintro _ p _ | explode p _ _
  | openN p _ _ _ | openS p _ _ _ =>
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]
      cases store.get p <;> rfl
  | sym p =>
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]
      cases store.get p with
      | none => rfl
      | some lp => dsimp only; cases lp.formula with
        | eq a b => dsimp only; simp only [vrTermLen_eq]; rfl
        | _ => rfl
  | trans pA pB =>
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]
      cases store.get pA with
      | none => rfl
      | some lA =>
          cases store.get pB with
          | none => rfl
          | some lB =>
              dsimp only
              cases lA.formula with
              | eq r s => cases lB.formula with
                | eq _ t => dsimp only; simp only [vrTermLen_eq]; rfl
                | _ => rfl
              | _ => rfl
  | cong pEq x tmpl =>
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]
      cases store.get pEq with
      | none => rfl
      | some lE => dsimp only; cases lE.formula with
        | eq s t => rfl
        | _ => rfl
  | subst pEq pP x tmpl =>
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos,
                 vrFormNoShadow_eq_noShadowingNNF tmpl .pos]
      cases store.get pEq with
      | none => rfl
      | some lE =>
          cases store.get pP with
          | none => rfl
          | some lP => dsimp only; cases lE.formula with
            | eq s t => dsimp only; simp only [vrTermLen_eq]; rfl
            | _ => rfl
  | ind pB pS x matrix =>
      have h0 : vrNnfLenSubst x 1 matrix .pos = nnfLen (substNNF x .zero (nnf (vrFormToTC matrix) .pos)) :=
        vrNnfLenSubst_eq x .zero matrix .pos
      have hs : vrNnfLenSubst x (x + 3) matrix .pos =
          nnfLen (substNNF x (.succ (.var x)) (nnf (vrFormToTC matrix) .pos)) := by
        have htl : termLen (ProtocolC.TargetCalculus.Term.succ (.var x)) = x + 3 := by simp [termLen]; omega
        rw [← htl]; exact vrNnfLenSubst_eq x (.succ (.var x)) matrix .pos
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos, h0, hs]; rfl
  | witnessN p _ _ t =>
      simp only [analyzeStepFast, analyzeStep, stepExtraNoShadowFast,
                 vrAsciiLen_eq, vrTermLen_eq, vrFormNoShadow_eq_noShadowingNNF cl.formula .pos]; rfl

private def analyzeDedAuxFast
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (idx : Nat) (allNS : Bool) :
    List ProtocolC.VerifiedReplay.DedStep → Option (ProtocolC.VerifiedReplay.CheckedLine × LineStats)
  | [] => none
  | [s] =>
      if idx < ProtocolC.VerifiedReplay.PTree.maxCap && stepArithInd s then
        match ProtocolC.VerifiedReplay.checkStep store idx s with
        | none => none
        | some cl => some (cl, analyzeStepFast store stats s cl allNS)
      else none
  | s :: rest =>
      if idx < ProtocolC.VerifiedReplay.PTree.maxCap && stepArithInd s then
        match ProtocolC.VerifiedReplay.checkStep store idx s with
        | none => none
        | some cl =>
            let st := analyzeStepFast store stats s cl allNS
            analyzeDedAuxFast (store.set idx cl) (stats.set idx st) (idx + 1) st.noShadow rest
      else none

private theorem analyzeDedAuxFast_eq
    (dag : List ProtocolC.VerifiedReplay.DedStep)
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (idx : Nat) (allNS : Bool) :
    analyzeDedAuxFast store stats idx allNS dag = analyzeDedAux store stats idx allNS dag := by
  induction dag generalizing store stats idx allNS with
  | nil => rfl
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [analyzeDedAuxFast, analyzeDedAux]
          split
          · cases ProtocolC.VerifiedReplay.checkStep store idx s with
            | none => rfl
            | some cl => simp [analyzeStepFast_eq]
          · rfl
      | cons s2 rest' =>
          simp only [analyzeDedAuxFast, analyzeDedAux]
          split
          · cases ProtocolC.VerifiedReplay.checkStep store idx s with
            | none => rfl
            | some cl => simp only [analyzeStepFast_eq]; exact ih _ _ _ _
          · rfl

private def analyzeDedFast (dag : ProtocolC.VerifiedReplay.DedDAG) :
    Option (ProtocolC.VerifiedReplay.Formula × LineStats) :=
  match analyzeDedAuxFast .empty .empty 0 true dag with
  | some (cl, st) => if cl.assumps.isEmpty then some (cl.formula, st) else none
  | none => none

private theorem analyzeDedFast_eq (dag : ProtocolC.VerifiedReplay.DedDAG) :
    analyzeDedFast dag = analyzeDed dag := by
  simp only [analyzeDedFast, analyzeDed, analyzeDedAuxFast_eq]; rfl

private theorem analyzeDedAux_implies_checkDedAux_and_arith
    (dag : List ProtocolC.VerifiedReplay.DedStep)
    (store : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (stats : ProtocolC.VerifiedReplay.PTree LineStats)
    (idx : Nat) (allNS : Bool)
    {cl : ProtocolC.VerifiedReplay.CheckedLine} {st : LineStats}
    (h : analyzeDedAux store stats idx allNS dag = some (cl, st)) :
    ProtocolC.VerifiedReplay.checkDedAux store idx dag = some cl ∧ dag.all stepArithInd = true := by
  induction dag generalizing store stats idx allNS with
  | nil => simp [analyzeDedAux] at h
  | cons s rest ih =>
      cases rest with
      | nil =>
          simp only [analyzeDedAux] at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            cases hs : ProtocolC.VerifiedReplay.checkStep store idx s with
            | none => rw [hs] at h; cases h
            | some cl0 =>
                rw [hs] at h; injection h with hpair
                have hcl : cl0 = cl := congrArg Prod.fst hpair
                subst hcl
                simp [ProtocolC.VerifiedReplay.checkDedAux, hcond.1, hcond.2, hs]
          · cases h
      | cons s2 rest' =>
          simp only [analyzeDedAux] at h
          split at h
          · rename_i hcond
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            cases hs : ProtocolC.VerifiedReplay.checkStep store idx s with
            | none => rw [hs] at h; cases h
            | some cl0 =>
                rw [hs] at h
                have ⟨hcd, har⟩ := ih (store.set idx cl0) _ (idx + 1) _ h
                refine ⟨?_, ?_⟩
                · simp [ProtocolC.VerifiedReplay.checkDedAux, hcond.1, hs, hcd]
                · simp [hcond.2, har]
          · cases h

theorem analyzeDed_implies_checkDed
    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}
    (h : analyzeDed dag = some (f, st)) :
    ProtocolC.VerifiedReplay.checkDed dag = some f := by
  unfold analyzeDed at h
  cases haux : analyzeDedAux .empty .empty 0 true dag with
  | none => rw [haux] at h; cases h
  | some p =>
      rcases p with ⟨cl, st0⟩
      rw [haux] at h
      dsimp only at h
      have hcd := (analyzeDedAux_implies_checkDedAux_and_arith dag .empty .empty 0 true haux).1
      simp only [ProtocolC.VerifiedReplay.checkDed, hcd]
      cases hemp : cl.assumps.isEmpty with
      | false => simp [hemp] at h
      | true =>
          simp only [hemp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
          exact h.1

theorem analyzeDed_implies_dagArithInd
    {dag : ProtocolC.VerifiedReplay.DedDAG} {f : ProtocolC.VerifiedReplay.Formula} {st : LineStats}
    (h : analyzeDed dag = some (f, st)) :
    dagArithInd dag = true := by
  unfold analyzeDed at h
  cases haux : analyzeDedAux .empty .empty 0 true dag with
  | none => rw [haux] at h; cases h
  | some p =>
      exact (analyzeDedAux_implies_checkDedAux_and_arith dag .empty .empty 0 true haux).2

private def cutChainOverheadFast : List ProtocolC.VerifiedReplay.Formula → ProtocolC.VerifiedReplay.Formula → Nat
  | [], _ => 0
  | a :: as, target =>
      let b := ProtocolC.VerifiedReplay.impChain as target
      32 * (vrNnfLen a .pos + vrNnfLen b .pos + 4) ^ 2 + cutChainOverheadFast as target

private theorem vrFormToTC_impChain (ps : List ProtocolC.VerifiedReplay.Formula)
    (t : ProtocolC.VerifiedReplay.Formula) :
    vrFormToTC (ProtocolC.VerifiedReplay.impChain ps t) =
      impChainForm (ps.map vrFormToTC) (vrFormToTC t) := by
  induction ps with
  | nil => rfl
  | cons a rest ih => simp [ProtocolC.VerifiedReplay.impChain, impChainForm, vrFormToTC, ih]

private theorem cutChainOverheadFast_eq (ps : List ProtocolC.VerifiedReplay.Formula)
    (t : ProtocolC.VerifiedReplay.Formula) :
    cutChainOverheadFast ps t = cutChainOverhead (ps.map vrFormToTC) (vrFormToTC t) := by
  induction ps with
  | nil => rfl
  | cons a rest ih =>
      simp only [cutChainOverheadFast, List.map_cons, cutChainOverhead, cutMPOverhead,
                 vrNnfLen_eq, vrFormToTC_impChain, ih]

private theorem cutChainOverhead_map_vrFormToTC
    (prems : List (ProtocolC.VerifiedReplay.Formula × Nat))
    (t : ProtocolC.VerifiedReplay.Formula) :
    cutChainOverhead (prems.map (fun pr => vrFormToTC pr.1)) (vrFormToTC t) =
      cutChainOverheadFast (prems.map Prod.fst) t := by
  have hmap : prems.map (fun pr => vrFormToTC pr.1) = (prems.map Prod.fst).map vrFormToTC := by
    rw [List.map_map]; rfl
  rw [hmap, ← cutChainOverheadFast_eq]
'''


def export_all(
    selected: list[str],
    out_path: Path,
    dry_run: bool = False,
    namespace: str = "ProtocolC.CompiledR2Phase24To26CoresRW",
) -> dict:
    paths = discover_paths()
    r2_dir = paths["r2_b6_cap_rows"]
    sys.path.insert(0, str(r2_dir))

    import prove_b6_all_event_cap_rows as cap
    from tree3_recurrence_proof import encode

    expected = load_expected_receipt_hashes(r2_dir)
    built = build_all_phase24_26_cores(cap)

    # Validate all 6 cores against receipt JSONs BIT-FOR-BIT!
    core_meta = {
        "y1a": ("Y1a_noshadow_n2_four_remaining_and_dilated_law_ports", "monolithic", built["y1a_ded"]),
        "x1a": ("X1a_noshadow_sharp_half_radius_and_constant_atom", "cutdag_shared", built["x1a_nodes"]),
        "x1b": ("X1b_noshadow_constant_atom_cauchy_schwarz", "cutdag_indep", built["x1b_nodes"]),
        "x1c": ("X1c_noshadow_a920b18d_physical_word_and_ground_discrepancy_ports", "cutdag_indep", built["x1c_nodes"]),
        "y1b": ("Y1b_noshadow_fixed_grade_and_bernstein_penalty_arith", "cutdag_shared", built["y1b_nodes"]),
        "z1b": ("Z1b_noshadow_first_penalty_31_and_extreme_wild_arith", "cutdag_shared", built["z1b_nodes"]),
    }

    shared_lib = built["shared_lib"]
    needs_shared = any(core_meta[k][1] == "cutdag_shared" for k in selected)

    # Validate shared lib
    shared_stats = []
    shared_caps = []
    for idx, (nkey, nlabel, prems, ntgt, nded) in enumerate(shared_lib):
        assert audit_ded_noshadow(nded), f"Shadowing in shared node {nkey}"
        assert not nded.lines[-1].assumptions, f"Open assumptions in {nkey}"
        prem_fs = [shared_lib[j][3] for j in prems]
        assert nded.lines[-1].formula == imp_chain_py(prem_fs, ntgt), f"Cut formula mismatch on {nkey}"
        nst = predict_line_stats(nded)
        ncap = nst["cap"] + sum(shared_caps[j] for j in prems) + cut_chain_overhead(prem_fs, ntgt)
        shared_stats.append(nst)
        shared_caps.append(ncap)

    summary = {"selected": selected, "shared_nodes": [], "cores": {}}
    if needs_shared:
        for idx, (nkey, nlabel, prems, ntgt, nded) in enumerate(shared_lib):
            summary["shared_nodes"].append({
                "key": nkey, "label": nlabel, "lines": len(nded.lines),
                "premises": prems, "stats": shared_stats[idx], "cum_cap": shared_caps[idx],
            })

    validated_cores = {}
    for key in selected:
        full_name, kind, payload = core_meta[key]
        exp_sha, exp_len = expected[full_name]
        if kind == "monolithic":
            ded = payload
            assert audit_ded_noshadow(ded), f"Shadowing in {key}"
            assert not ded.lines[-1].assumptions, f"Open assumptions in {key}"
            concl = ded.lines[-1].formula
            enc = encode(concl)
            sha = hashlib.sha256(enc.encode("ascii")).hexdigest()
            assert sha == exp_sha, f"SHA mismatch on {full_name}: {sha} != {exp_sha}"
            assert len(enc) == exp_len, f"Len mismatch on {full_name}: {len(enc)} != {exp_len}"
            assert tc_ascii_len(concl) == exp_len, f"tc_ascii_len mismatch on {full_name}"
            st = predict_line_stats(ded)
            validated_cores[key] = {
                "kind": "monolithic", "full_name": full_name, "sha": sha, "ascii_len": exp_len,
                "ded": ded, "concl": concl, "stats": st,
            }
            summary["cores"][key] = {
                "name": full_name, "kind": "monolithic", "lines": len(ded.lines),
                "sha256": sha, "ascii_len": exp_len, "cap": st["cap"], "cap_exp": st["cap_exp"],
                "stats": st,
            }
        else:
            nodes = payload
            all_nodes = (shared_lib + nodes) if kind == "cutdag_shared" else nodes
            concl = all_nodes[-1][3]
            enc = encode(concl)
            sha = hashlib.sha256(enc.encode("ascii")).hexdigest()
            assert sha == exp_sha, f"SHA mismatch on {full_name}: {sha} != {exp_sha}"
            assert len(enc) == exp_len, f"Len mismatch on {full_name}: {len(enc)} != {exp_len}"
            assert tc_ascii_len(concl) == exp_len, f"tc_ascii_len mismatch on {full_name}"

            node_stats = list(shared_stats) if kind == "cutdag_shared" else []
            cum_caps = list(shared_caps) if kind == "cutdag_shared" else []
            start_idx = len(shared_lib) if kind == "cutdag_shared" else 0
            own_records = []
            for local_i, (nkey, nlabel, prems, ntgt, nded) in enumerate(nodes):
                assert audit_ded_noshadow(nded), f"Shadowing in {nkey}"
                assert not nded.lines[-1].assumptions, f"Open assumptions in {nkey}"
                prem_fs = [all_nodes[j][3] for j in prems]
                assert nded.lines[-1].formula == imp_chain_py(prem_fs, ntgt), f"Cut formula mismatch on {nkey}"
                nst = predict_line_stats(nded)
                ncap = nst["cap"] + sum(cum_caps[j] for j in prems) + cut_chain_overhead(prem_fs, ntgt)
                node_stats.append(nst)
                cum_caps.append(ncap)
                own_records.append({
                    "key": nkey, "label": nlabel, "lines": len(nded.lines),
                    "premises": prems, "stats": nst, "cum_cap": ncap,
                })
            total_cap = cum_caps[-1]
            total_exp = total_cap.bit_length()
            validated_cores[key] = {
                "kind": kind, "full_name": full_name, "sha": sha, "ascii_len": exp_len,
                "all_nodes": all_nodes, "own_nodes": nodes, "start_idx": start_idx,
                "concl": concl, "node_stats": node_stats, "cum_caps": cum_caps,
                "total_cap": total_cap, "total_exp": total_exp,
            }
            summary["cores"][key] = {
                "name": full_name, "kind": kind,
                "own_lines": sum(len(n[4].lines) for n in nodes),
                "total_cutdag_lines": sum(len(n[4].lines) for n in all_nodes),
                "node_count": len(all_nodes),
                "max_node_lines": max(len(n[4].lines) for n in all_nodes),
                "sha256": sha, "ascii_len": exp_len, "cap": total_cap, "cap_exp": total_exp,
                "own_nodes": own_records,
            }

    if dry_run:
        return summary

    # Count ASTs across all selected nodes
    pool = LeanAstPool(prefix="r2p24")

    def count_node(ntgt, nded):
        for ln in nded.lines:
            pool.count_step(ln.rule, ln.data)
        pool.count_formula(ntgt)
        pool.count_formula(nded.lines[-1].formula)

    if needs_shared:
        for _, _, _, ntgt, nded in shared_lib:
            count_node(ntgt, nded)
    for key in selected:
        vc = validated_cores[key]
        if vc["kind"] == "monolithic":
            count_node(vc["concl"], vc["ded"])
        else:
            for _, _, _, ntgt, nded in vc["own_nodes"]:
                count_node(ntgt, nded)

    def render_node(nkey, nlabel, prems, ntgt, nded, nst):
        return (
            nkey, nlabel, prems,
            [pool.emit_step(ln.rule, ln.parents, ln.data) for ln in nded.lines],
            pool.emit_formula(ntgt),
            pool.emit_formula(nded.lines[-1].formula),
            nst,
        )

    rendered_shared = []
    if needs_shared:
        for idx, (nkey, nlabel, prems, ntgt, nded) in enumerate(shared_lib):
            rendered_shared.append(render_node(nkey, nlabel, prems, ntgt, nded, shared_stats[idx]))

    rendered_cores = {}
    for key in selected:
        vc = validated_cores[key]
        if vc["kind"] == "monolithic":
            rendered_cores[key] = render_node(key, vc["full_name"], [], vc["concl"], vc["ded"], vc["stats"])
        else:
            rnodes = []
            for local_i, (nkey, nlabel, prems, ntgt, nded) in enumerate(vc["own_nodes"]):
                g_idx = vc["start_idx"] + local_i
                rnodes.append(render_node(nkey, nlabel, prems, ntgt, nded, vc["node_stats"][g_idx]))
            rendered_cores[key] = rnodes

    # Emit Lean module
    out: list[str] = [
        "/-",
        "  Protocol C (`CP-R2-P24-26-LEAN-COMPILE`): Kernel-Compiled Real R2 Phase 24-26",
        "  Pure Counted-PA Cores (`Y1a`, `X1a`, `X1b`, `X1c`, `Y1b`, `Z1b`) into Literal",
        "  `checkDomain`-Certified `TargetCalculus.RWProof`s Below `tower 5 < tower 1000`",
        "  ===============================================================================",
        "  Generated by `export_r2_phase24_26_cores_to_lean.py` (untrusted exporter);",
        "  ALL verification executes strictly inside Lean `4.30.0-rc2`'s kernel",
        "  (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`,",
        "  ZERO custom axioms, ZERO hardcoded paths).",
        "",
        "  Every embedded Phase 24-26 core matches its published receipt JSON SHA-256 and",
        "  canonical `asciiLen` bit-for-bit, and is certified inside Lean's kernel through",
        "  BOTH `ProtocolC.CheckDedNoShadowBridge` (`checkDed`, `dagArithInd`,",
        "  `checkLinesNoShadow`, `HoldsNoShadowDed`, `compileCheckDed_certified_of_noShadow`)",
        "  AND `ProtocolC.CertifiedShardCompilation` (`analyzeDed` / `analyzeCutDAG`,",
        "  literal `TargetCalculus.RWProof` with `checkDomain = true`, explicit `rwLen`",
        "  ceiling `< tower 5 < tower 1000`, and `rwProof_sound`).",
        "",
        f"  Selected cores compiled in this module: {', '.join(k.upper() for k in selected)}.",
        "  (Use `export_r2_phase24_26_cores_to_lean.py --cores <list>` to build any subset",
        "  including standalone `X1a`, `X1c`, or `X1b`.)",
        "-/",
        "",
        "import ProtocolC.TargetCalculus",
        "import ProtocolC.VerifiedReplay",
        "import ProtocolC.NatDedToRWCompiler",
        "import ProtocolC.ReceiptComposition",
        "import ProtocolC.CheckDedNoShadowBridge",
        "import ProtocolC.CertifiedShardCompilation",
        "",
        f"namespace {namespace}",
        "",
        "open ProtocolC.TargetCalculus",
        "open ProtocolC.VerifiedReplay",
        "open ProtocolC.NatDedToRWCompiler",
        "open ProtocolC.ReceiptComposition",
        "open ProtocolC.CheckDedNoShadowBridge",
        "open ProtocolC.CertifiedShardCompilation",
        "",
        SECTION0_FAST_ANALYZER,
        "/-! ## Section 1. Shared Interned AST Pool (`Term` and `Formula`) -/",
        "",
    ]

    for name, expr in pool.term_defs:
        out.append(f"private noncomputable def {name} : ProtocolC.VerifiedReplay.Term := {expr}")
    if pool.term_defs:
        out.append("")
    for name, expr in pool.form_defs:
        out.append(f"private noncomputable def {name} : ProtocolC.VerifiedReplay.Formula := {expr}")
    if pool.form_defs:
        out.append("")

    axiom_exports: list[str] = []

    def emit_node_block(
        nkey, nlabel, prems, steps_s, tgt_s, concl_s, nst,
        emit_full_standalone=False, exp_len=None, emit_noshadow_bridge=True,
    ):
        out.append(f"/-! ### Node `{nlabel}` (`{len(steps_s)}` native lines, premises `{prems}`) -/")
        out.append(f"noncomputable def {nkey}_dag : ProtocolC.VerifiedReplay.DedDAG := [")
        for idx, s in enumerate(steps_s):
            out.append(f"  {s}{',' if idx + 1 < len(steps_s) else ''}")
        out.append("]")
        out.append(f"noncomputable def {nkey}_target : ProtocolC.VerifiedReplay.Formula := {tgt_s}")
        if not emit_full_standalone:
            out.append(f"noncomputable def {nkey}_concl : ProtocolC.VerifiedReplay.Formula := {concl_s}")
        concl_ref = f"{nkey}_target" if emit_full_standalone else f"{nkey}_concl"
        out.append(f"noncomputable def {nkey}_stats : LineStats := ⟨{nst['nodes']}, {nst['ctxWidth']}, {nst['maxWidth']}, true⟩")
        out.append("")
        out.append("set_option maxRecDepth 32768 in")
        out.append(f"theorem {nkey}_analyzeDed : analyzeDed {nkey}_dag = some ({concl_ref}, {nkey}_stats) := by")
        out.append("  rw [← analyzeDedFast_eq]; rfl")
        out.append(f"theorem {nkey}_checkDed : ProtocolC.VerifiedReplay.checkDed {nkey}_dag = some {concl_ref} :=")
        out.append(f"  analyzeDed_implies_checkDed {nkey}_analyzeDed")
        out.append(f"theorem {nkey}_dagArithInd : dagArithInd {nkey}_dag = true :=")
        out.append(f"  analyzeDed_implies_dagArithInd {nkey}_analyzeDed")
        axiom_exports.extend([f"{nkey}_analyzeDed", f"{nkey}_checkDed", f"{nkey}_dagArithInd"])
        if emit_noshadow_bridge:
            out.append("set_option maxRecDepth 32768 in")
            out.append(f"theorem {nkey}_noShadow_check : checkLinesNoShadow {nkey}_dag = true := rfl")
            out.append(f"theorem {nkey}_noShadowDed :")
            out.append(f"    HoldsNoShadowDed (checkDed_to_NatDed_public {nkey}_dag {concl_ref} {nkey}_checkDed {nkey}_dagArithInd) :=")
            out.append(f"  checkLinesNoShadow_implies_HoldsNoShadowDed {nkey}_dag {concl_ref} {nkey}_checkDed {nkey}_dagArithInd {nkey}_noShadow_check")
            out.append(f"noncomputable def {nkey}_rwProof_via_noShadowBridge :=")
            out.append(f"  compileCheckDed_certified_of_noShadow {nkey}_dag {concl_ref} {nkey}_checkDed {nkey}_dagArithInd {nkey}_noShadow_check")
            axiom_exports.extend([f"{nkey}_noShadow_check", f"{nkey}_noShadowDed", f"{nkey}_rwProof_via_noShadowBridge"])
        if emit_full_standalone:
            out.append("set_option maxRecDepth 32768 in")
            out.append(f"theorem {nkey}_target_closed : {nkey}_target.isClosed = true := rfl")
            out.append("set_option maxRecDepth 32768 in")
            out.append(f"theorem {nkey}_target_asciiLen : asciiLen (vrFormToTC {nkey}_target) = {exp_len} := by")
            out.append("  rw [← vrAsciiLen_eq]; rfl")
            out.append(f"noncomputable def {nkey}_certified_rwProof_below_tower_1000 :=")
            out.append(f"  compileAnalyzedDed_certified_below_tower_1000 {nkey}_dag {nkey}_target {nkey}_stats {nkey}_analyzeDed rfl")
            out.append(f"    (s := {nst['s_exp']}) (w := {nst['w_exp']}) (by decide) (by decide) (by decide)")
            out.append(f"theorem {nkey}_rwLen_lt_pow2 : rwLen {nkey}_certified_rwProof_below_tower_1000.1 < 2 ^ {nst['cap_exp']} :=")
            out.append(f"  Nat.lt_of_le_of_lt {nkey}_certified_rwProof_below_tower_1000.2.2.1 (by decide)")
            out.append(f"theorem {nkey}_rwLen_lt_tower_1000 : rwLen {nkey}_certified_rwProof_below_tower_1000.1 < ProtocolC.ReceiptComposition.tower 1000 :=")
            out.append(f"  Nat.lt_of_le_of_lt {nkey}_certified_rwProof_below_tower_1000.2.2.2.1 tower_5_lt_tower_1000")
            out.append(f"theorem {nkey}_sound : ∀ env : Env, holds env (vrFormToTC {nkey}_target) :=")
            out.append(f"  rwProof_sound {nkey}_certified_rwProof_below_tower_1000.1")
            axiom_exports.extend([
                f"{nkey}_target_closed", f"{nkey}_target_asciiLen",
                f"{nkey}_certified_rwProof_below_tower_1000", f"{nkey}_rwLen_lt_pow2",
                f"{nkey}_rwLen_lt_tower_1000", f"{nkey}_sound",
            ])
        out.append("")

    # Emit shared PA library section
    if needs_shared:
        out.append("/-! ## Section 2. Shared Zero-Shadowing Pure-PA Semiring, Order & Slack Library -/")
        out.append("")
        for s_idx, node_tuple in enumerate(rendered_shared):
            emit_node_block(*node_tuple, emit_noshadow_bridge=(s_idx == 0))

    # Emit each selected core
    sec_num = 3 if needs_shared else 2
    for key in selected:
        vc = validated_cores[key]
        out.append(f"/-! ## Section {sec_num}. Live Kernel-Compiled Phase 24-26 Core `{key.upper()}` (`{vc['full_name']}`, SHA-256 `{vc['sha'][:16]}...`) -/")
        out.append("")
        sec_num += 1
        if vc["kind"] == "monolithic":
            emit_node_block(*rendered_cores[key], emit_full_standalone=True, exp_len=vc["ascii_len"], emit_noshadow_bridge=True)
        else:
            rnodes = rendered_cores[key]
            for r_idx, node_tuple in enumerate(rnodes):
                # Run full `CheckDedNoShadowBridge` on every core's conclusion/join node (plus `pa_ring` & `Y1a`);
                # intermediate CutDAG nodes are certified via `analyzeDed` (`st.noShadow = true` on every line & operand)!
                emit_node_block(*node_tuple, emit_noshadow_bridge=(r_idx + 1 == len(rnodes)))

            full_rendered = (rendered_shared + rnodes) if vc["kind"] == "cutdag_shared" else rnodes
            last_nkey = full_rendered[-1][0]
            total_cap = vc["total_cap"]
            total_exp = vc["total_exp"]
            out.extend([
                f"noncomputable def {key}_target : ProtocolC.VerifiedReplay.Formula := {last_nkey}_target",
                "set_option maxRecDepth 32768 in",
                f"theorem {key}_target_closed : {key}_target.isClosed = true := rfl",
                "set_option maxRecDepth 32768 in",
                f"theorem {key}_target_asciiLen : asciiLen (vrFormToTC {key}_target) = {vc['ascii_len']} := by",
                "  rw [← vrAsciiLen_eq]; rfl",
                "",
                f"noncomputable def {key}_cut_dag : ProtocolC.VerifiedReplay.CutDAG := [",
            ])
            for idx, (nkey, nlabel, prems, _, _, _, _) in enumerate(full_rendered):
                prem_str = "[" + ", ".join(str(j) for j in prems) + "]"
                comma = "," if idx + 1 < len(full_rendered) else ""
                out.append(f'  {{ label := "{nlabel}", premises := {prem_str}, target := {nkey}_target, dag := {nkey}_dag, claimedCap := 100000000 }}{comma}')
            out.extend([
                "]",
                "",
                "set_option maxRecDepth 32768 in",
                f"theorem {key}_cut_analyzed :",
                f"    analyzeCutDAG {key}_cut_dag = some ({key}_target, {total_cap}) := by",
                f"  unfold {key}_cut_dag analyzeCutDAG",
            ])
            for idx in range(len(full_rendered)):
                nkey = full_rendered[idx][0]
                out.append("  unfold analyzeCutDAGAux")
                out.append(f"  rw [{nkey}_analyzeDed]; dsimp only")
                if idx + 1 < len(full_rendered):
                    out.append(f"  simp only [show ({idx} : Nat) < PTree.maxCap by decide, ↓reduceIte]")
            out.extend([
                "  simp only [cutChainOverhead_map_vrFormToTC]",
                "  rfl",
                "",
                f"noncomputable def {key}_certified_rwProof_below_tower_1000 :",
                f"    {{ p : RWProof [nnf (vrFormToTC {key}_target) .pos] //",
                "        checkDomain p ∧",
                f"        rwLen p ≤ {total_cap} ∧",
                "        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧",
                "        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=",
                f"  let hT5 : {total_cap} ≤ ProtocolC.ReceiptComposition.tower 5 :=",
                f"    le_tower_5_of_le_pow2 (e := {total_exp}) (by decide) (by decide)",
                f"  let hT1000 : {total_cap} ≤ ProtocolC.ReceiptComposition.tower 1000 :=",
                "    Nat.le_trans hT5 (Nat.le_of_lt tower_5_lt_tower_1000)",
                f"  match compileCutDAG_certified_below_tower_1000 {key}_cut_dag {key}_target",
                f"      {total_cap} {key}_cut_analyzed hT1000 with",
                "  | ⟨p, hDom, hLen, hT1000'⟩ => ⟨p, hDom, hLen, Nat.le_trans hLen hT5, hT1000'⟩",
                "",
                f"theorem {key}_rwLen_lt_pow2 : rwLen {key}_certified_rwProof_below_tower_1000.1 < 2 ^ {total_exp} :=",
                f"  Nat.lt_of_le_of_lt {key}_certified_rwProof_below_tower_1000.2.2.1 (by decide)",
                "",
                f"theorem {key}_rwLen_lt_tower_1000 : rwLen {key}_certified_rwProof_below_tower_1000.1 < ProtocolC.ReceiptComposition.tower 1000 :=",
                f"  Nat.lt_of_le_of_lt {key}_certified_rwProof_below_tower_1000.2.2.2.1 tower_5_lt_tower_1000",
                "",
                f"theorem {key}_sound : ∀ env : Env, holds env (vrFormToTC {key}_target) :=",
                f"  rwProof_sound {key}_certified_rwProof_below_tower_1000.1",
                "",
            ])
            axiom_exports.extend([
                f"{key}_target_closed", f"{key}_target_asciiLen", f"{key}_cut_analyzed",
                f"{key}_certified_rwProof_below_tower_1000", f"{key}_rwLen_lt_pow2",
                f"{key}_rwLen_lt_tower_1000", f"{key}_sound",
            ])

    out.extend([
        f"end {namespace}",
        "",
        "/-! ## Axiom Footprint Audit (Standard Lean 4 Axioms ONLY; ZERO `sorry`, ZERO `native_decide`) -/",
        "",
    ])
    for name in axiom_exports:
        out.append(f"#print axioms {namespace}.{name}")
    out.append("")

    content = "\n".join(out)
    out_path.write_text(content, encoding="utf-8", newline="\n")
    summary["lean_file"] = str(out_path.name)
    summary["lean_lines"] = len(out)
    summary["lean_bytes"] = len(content.encode("utf-8"))
    summary["term_defs"] = len(pool.term_defs)
    summary["form_defs"] = len(pool.form_defs)
    summary["axiom_exports_count"] = len(axiom_exports)
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Export R2 Phase 24-26 pure-PA cores (Y1a, X1a, X1b, X1c, Y1b, Z1b) to kernel-checked Lean 4."
    )
    parser.add_argument(
        "--cores",
        nargs="+",
        default=["y1a", "y1b", "z1b"],
        choices=["y1a", "x1a", "x1b", "x1c", "y1b", "z1b"],
        help="Subset of Phase 24-26 cores to export (default: y1a y1b z1b for <90s / <1.2GB build; also supports x1a, x1c, x1b).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Output Lean file path (default: ProtocolC/CompiledR2Phase24To26CoresRW.lean).",
    )
    parser.add_argument(
        "--namespace",
        type=str,
        default="ProtocolC.CompiledR2Phase24To26CoresRW",
        help="Target Lean namespace (default: ProtocolC.CompiledR2Phase24To26CoresRW).",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Build and verify all SHA-256s/stats in Python without writing Lean output.",
    )
    args = parser.parse_args()
    paths = discover_paths()
    out_path = args.out or (paths["protocol_c_lean"] / "ProtocolC" / "CompiledR2Phase24To26CoresRW.lean")
    summary = export_all(args.cores, out_path, dry_run=args.dry_run, namespace=args.namespace)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
