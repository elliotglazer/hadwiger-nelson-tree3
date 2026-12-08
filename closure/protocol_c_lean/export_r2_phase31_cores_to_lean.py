"""Repo-portable untrusted exporter compiling real R2 Phase 31 pure-PA
zero-shadowing proof cores (`AE1a`, `AE1b`) into kernel-checked Lean 4
certificates (`ProtocolC/CompiledR2Phase31CutDAGsRW.lean`).

TRUST BOUNDARY:
  This Python script is COMPLETELY UNTRUSTED. It builds compact modular pure-PA
  `CutDAG` / `DedDAG` proof witnesses for the Phase 31 pure-PA cores, verifies
  their canonical conclusion SHA-256 digests and ASCII lengths bit-for-bit against
  the Phase 31 receipt JSON, and emits pure Lean 4 data (`VerifiedReplay.DedDAG`,
  `Formula`, `LineStats`, `CutDAG`) plus pure-kernel `rfl` / `decide` theorems.
  ALL verification executes strictly inside Lean `4.30.0-rc2`'s kernel via
  `ProtocolC.CheckDedNoShadowBridge` and `ProtocolC.CertifiedShardCompilation`
  (`Init` + `ProtocolC.*` ONLY, 0 Mathlib, 0 custom axioms).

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
# 2. Pure-PA Modular Proof Builders (Exact Bit-for-Bit Phase 31 Cores)
# ---------------------------------------------------------------------------

def build_all_phase31_cores(cap):
    from tree3_spindle_cover import close
    from tree3_spindle_natural_polynomial import mul
    from tree3_spindle_tuple_graph import RowProof

    Deduction = cap.Deduction
    ZERO, add, arrow, equal, forall, free, setvar, slack, succ, v = (
        cap.ZERO, cap.add, cap.arrow, cap.equal, cap.forall,
        cap.free, cap.setvar, cap.slack, cap.succ, cap.v,
    )
    slack_v = slack(ZERO, ZERO)[1]

    @cache
    def num_t(n: int) -> tuple:
        t = ZERO
        for _ in range(n):
            t = succ(t)
        return t

    def pack_conj(d, lines: list[int]) -> int:
        return RowProof(d).together(lines)

    def unpack_subset(d, line: int, n: int, indices: list[int]) -> dict[int, int]:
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

    # =========================================================================
    # A. Monolithic Core `AE1a` (62 lines, exact `70024425...`)
    # =========================================================================
    def build_ae1a():
        d = Deduction()
        r = RowProof(d)

        S_c9, S_sw3, S_c6t, S_c6a, S_ok1 = setvar(1161), setvar(1162), setvar(1163), setvar(1164), setvar(1165)
        w1 = v(16901)
        fc9, fsw3, fc6t, fc6a, fok1 = ("m", w1, S_c9), ("m", w1, S_sw3), ("m", w1, S_c6t), ("m", w1, S_c6a), ("m", w1, S_ok1)
        hc9, hsw3, hc6t, hc6a = r.hyp(fc9), r.hyp(fsw3), r.hyp(fc6t), r.hyp(fc6a)
        h_l1 = r.hyp(arrow(fc9, arrow(fsw3, arrow(fc6t, arrow(fc6a, fok1)))))
        law1 = close(
            d, [hc9, hsw3, hc6t, hc6a, h_l1],
            r.apply(h_l1, hc9, hsw3, hc6t, hc6a),
            [S_c9, S_sw3, S_c6t, S_c6a, S_ok1, w1],
        )

        S_c1, S_sp, S_fgp, S_tfb, S_ok2 = setvar(1166), setvar(1167), setvar(1168), setvar(1169), setvar(1170)
        w2 = v(16902)
        fc1, fsp, ffgp, ftfb, fok2 = ("m", w2, S_c1), ("m", w2, S_sp), ("m", w2, S_fgp), ("m", w2, S_tfb), ("m", w2, S_ok2)
        hc1, hsp, hfgp, htfb = r.hyp(fc1), r.hyp(fsp), r.hyp(ffgp), r.hyp(ftfb)
        h_l2 = r.hyp(arrow(fc1, arrow(fsp, arrow(ffgp, arrow(ftfb, fok2)))))
        law2 = close(
            d, [hc1, hsp, hfgp, htfb, h_l2],
            r.apply(h_l2, hc1, hsp, hfgp, htfb),
            [S_c1, S_sp, S_fgp, S_tfb, S_ok2, w2],
        )

        S_x1ab, S_x1c, S_s2a, S_n451, S_reg64 = setvar(1171), setvar(1172), setvar(1173), setvar(1174), setvar(1175)
        w3 = v(16903)
        fx1ab, fx1c, fs2a, fn451, freg64 = ("m", w3, S_x1ab), ("m", w3, S_x1c), ("m", w3, S_s2a), ("m", w3, S_n451), ("m", w3, S_reg64)
        hx1ab, hx1c, hs2a, hn451 = r.hyp(fx1ab), r.hyp(fx1c), r.hyp(fs2a), r.hyp(fn451)
        h_l3 = r.hyp(arrow(fx1ab, arrow(fx1c, arrow(fs2a, arrow(fn451, freg64)))))
        law3 = close(
            d, [hx1ab, hx1c, hs2a, hn451, h_l3],
            r.apply(h_l3, hx1ab, hx1c, hs2a, hn451),
            [S_x1ab, S_x1c, S_s2a, S_n451, S_reg64, w3],
        )

        out = r.together([law1, law2, law3])
        assert not free(d.lines[out].formula) and not d.lines[out].assumptions
        return d

    # =========================================================================
    # B. Modular 4-Node CutDAG for `AE1b` (exact `a0eb50a2...`, `2,159`L -> ~650L!)
    # =========================================================================
    def build_ae1b_nodes():
        t1 = num_t(1)
        t2 = num_t(2)
        t3 = num_t(3)
        t4 = num_t(4)
        t16 = mul(t4, t4)

        # --- Node 0: `ae1b_ring` (9 PA semiring laws) ---
        d = Deduction()
        az = d.infer("addzero")
        ad = d.infer("addsucc")
        mz = d.infer("mulzero")
        ms = d.infer("mulsucc")
        sl = v(19)

        def rcong(eq_l, tmpl):
            return d.infer("cong", [eq_l], [sl, tmpl])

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

        vro = v(86)
        mul_right_one = close(
            d, [],
            d.trans(
                d.spec(ms, vro, ZERO),
                rcong(d.spec(mz, vro), add(sl, vro)),
                d.spec(add_zero_l, vro),
            ),
            [vro],
        )

        # 9 ring laws:
        # [0:add_assoc, 1:add_comm, 2:mul_dist_r, 3:mul_dist_l, 4:mul_comm,
        #  5:mul_assoc, 6:mul_right_one, 7:add_zero_l, 8:add_succ_l]
        pack_conj(d, [
            add_assoc, add_comm, mul_dist_r, mul_dist_l, mul_comm,
            mul_assoc, mul_right_one, add_zero_l, add_succ_l,
        ])
        f_ring = d.lines[-1].formula
        d_ring = d

        # --- Node 1: `ae1b_helpers` (prem [0]):
        #     [0:add_cancel_left, 1:add_swap4, 2:mul_swap4, 3:two_mul_eq_add, 4:three_mul_eq_add]
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        rp = unpack_subset(d, hr, 9, [0, 1, 4, 5, 6, 7, 8])
        h_assoc, h_comm, h_mc, h_ma, h_r1, h_azl, h_asl = (
            rp[0], rp[1], rp[4], rp[5], rp[6], rp[7], rp[8]
        )
        h_ms = d.infer("mulsucc")
        h_si = d.infer("succinj")
        slot = v(70)

        vc, vx, vy = v(51), v(52), v(53)
        f_cancel = forall(vx, forall(vy, arrow(equal(add(vc, vx), add(vc, vy)), equal(vx, vy))))
        h_c0 = r.hyp(equal(add(ZERO, vx), add(ZERO, vy)))
        base_cancel = close(d, [h_c0], d.trans(d.infer("sym", [d.spec(h_azl, vx)]), h_c0, d.spec(h_azl, vy)), [vx, vy])
        ih_c = r.hyp(f_cancel)
        h_cs = r.hyp(equal(add(succ(vc), vx), add(succ(vc), vy)))
        eq_succ = d.trans(d.infer("sym", [d.spec(h_asl, vc, vx)]), h_cs, d.spec(h_asl, vc, vy))
        eq_prev = r.apply(d.spec(h_si, add(vc, vx), add(vc, vy)), eq_succ)
        step_cancel = close(d, [ih_c], close(d, [h_cs], r.apply(d.spec(ih_c, vx, vy), eq_prev), [vx, vy]), [vc])
        add_cancel_left = d.infer("ind", [base_cancel, step_cancel], [vc, f_cancel])

        va, vb, vc2, ve = v(54), v(55), v(56), v(57)
        e_as4 = d.trans(
            d.spec(h_assoc, va, vb, add(vc2, ve)),
            d.infer("cong", [d.infer("sym", [d.spec(h_assoc, vb, vc2, ve)])], [slot, add(va, slot)]),
            d.infer("cong", [d.spec(h_comm, vb, vc2)], [slot, add(va, add(slot, ve))]),
            d.infer("cong", [d.spec(h_assoc, vc2, vb, ve)], [slot, add(va, slot)]),
            d.infer("sym", [d.spec(h_assoc, va, vc2, add(vb, ve))]),
        )
        add_swap4 = close(d, [], e_as4, [va, vb, vc2, ve])

        e_ms4 = d.trans(
            d.spec(h_ma, va, vb, mul(vc2, ve)),
            d.infer("cong", [d.infer("sym", [d.spec(h_ma, vb, vc2, ve)])], [slot, mul(va, slot)]),
            d.infer("cong", [d.spec(h_mc, vb, vc2)], [slot, mul(va, mul(slot, ve))]),
            d.infer("cong", [d.spec(h_ma, vc2, vb, ve)], [slot, mul(va, slot)]),
            d.infer("sym", [d.spec(h_ma, va, vc2, mul(vb, ve))]),
        )
        mul_swap4 = close(d, [], e_ms4, [va, vb, vc2, ve])

        v2x = v(58)
        e_2x = d.trans(
            d.spec(h_mc, t2, v2x),
            d.spec(h_ms, v2x, t1),
            d.infer("cong", [d.spec(h_r1, v2x)], [slot, add(slot, v2x)]),
        )
        two_mul_eq_add = close(d, [], e_2x, [v2x])

        v3x = v(59)
        e_3x = d.trans(
            d.spec(h_mc, t3, v3x),
            d.spec(h_ms, v3x, t2),
            d.infer("cong", [d.trans(d.spec(h_mc, v3x, t2), d.spec(two_mul_eq_add, v3x))], [slot, add(slot, v3x)]),
        )
        three_mul_eq_add = close(d, [], e_3x, [v3x])

        body_hlp = pack_conj(d, [add_cancel_left, add_swap4, mul_swap4, two_mul_eq_add, three_mul_eq_add])
        f_helpers = d.lines[body_hlp].formula
        d.infer("intro", [hr, body_hlp])
        d_helpers = d

        # --- Node 2: `ae1b_part1` (prems [0, 1]): `law1a, law1b, law2, law3` ---
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hh = d.infer("hyp", [], [f_helpers])
        rp = unpack_subset(d, hr, 9, [0, 2, 3, 8])
        r_assoc, r_dr, r_dl, r_asl = rp[0], rp[2], rp[3], rp[8]
        hp = unpack_subset(d, hh, 5, [1, 2, 3, 4])
        h_as4, h_ms4, h_2x, h_3x = hp[1], hp[2], hp[3], hp[4]
        r_ad = d.infer("addsucc")
        slot = v(599)

        # Law 1a: `c1_rotation_cover_size_lt_2B`
        vB1, vk1, vl1, vu1a, vu1b = v(511), v(512), v(513), v(514), v(515)
        h1a_k = r.hyp(slack(vk1, vB1))
        h1a_l = r.hyp(slack(succ(vl1), vB1))

        def _open_1ak(ek):
            def _open_1al(el):
                wit1a = add(vu1a, vu1b)
                e_1a = d.trans(
                    d.spec(r_asl, add(vk1, vl1), wit1a),
                    d.infer("cong", [d.spec(h_as4, vk1, vl1, vu1a, vu1b)], [slot, succ(slot)]),
                    d.infer("sym", [d.spec(r_ad, add(vk1, vu1a), add(vl1, vu1b))]),
                    d.infer("cong", [d.infer("sym", [d.spec(r_asl, vl1, vu1b)])], [slot, add(add(vk1, vu1a), slot)]),
                    d.infer("cong", [ek], [slot, add(slot, add(succ(vl1), vu1b))]),
                    d.infer("cong", [el], [slot, add(vB1, slot)]),
                    d.infer("sym", [d.spec(h_2x, vB1)]),
                )
                return d.infer("witness", [e_1a], [slack_v, equal(add(succ(add(vk1, vl1)), slack_v), mul(t2, vB1)), wit1a])

            return r.open_many(h1a_l, [vu1b], _open_1al)

        law1a = close(d, [h1a_k, h1a_l], r.open_many(h1a_k, [vu1a], _open_1ak), [vB1, vk1, vl1])

        # Law 1b: `c1_rotation_cover_gap_16B2`
        vB1b, vm1b, vnum, vu1c = v(516), v(517), v(518), v(519)
        rhs_base = mul(vm1b, mul(t4, vB1b))
        h1b = r.hyp(slack(vnum, rhs_base))

        def _open_1b(e1b):
            wit1b = add(mul(vnum, vu1c), mul(vu1c, rhs_base))
            e_sq = d.trans(
                d.infer("sym", [d.spec(r_assoc, mul(vnum, vnum), mul(vnum, vu1c), mul(vu1c, rhs_base))]),
                d.infer(
                    "cong",
                    [d.trans(d.infer("sym", [d.spec(r_dr, vnum, vnum, vu1c)]), d.infer("cong", [e1b], [slot, mul(vnum, slot)]))],
                    [slot, add(slot, mul(vu1c, rhs_base))],
                ),
                d.infer("sym", [d.spec(r_dl, vnum, vu1c, rhs_base)]),
                d.infer("cong", [e1b], [slot, mul(slot, rhs_base)]),
                d.spec(h_ms4, vm1b, mul(t4, vB1b), vm1b, mul(t4, vB1b)),
                d.infer("cong", [d.spec(h_ms4, t4, vB1b, t4, vB1b)], [slot, mul(mul(vm1b, vm1b), slot)]),
            )
            return d.infer(
                "witness", [e_sq],
                [slack_v, equal(add(mul(vnum, vnum), slack_v), mul(mul(vm1b, vm1b), mul(t16, mul(vB1b, vB1b)))), wit1b],
            )

        law1b = close(d, [h1b], r.open_many(h1b, [vu1c], _open_1b), [vB1b, vm1b, vnum])

        # Law 2: `c6_exact_winning_address_two_col_discrepancy`
        vt1, vt2, vr1, vr2, verr = v(521), v(522), v(523), v(524), v(525)
        vu2a, vu2b = v(526), v(527)
        h2_1 = r.hyp(slack(vr1, add(vt1, verr)))
        h2_2 = r.hyp(slack(vr2, add(vt2, verr)))

        def _open_2a(e2a):
            def _open_2b(e2b):
                wit2 = add(vu2a, vu2b)
                e_2 = d.trans(
                    d.spec(h_as4, vr1, vr2, vu2a, vu2b),
                    d.infer("cong", [e2a], [slot, add(slot, add(vr2, vu2b))]),
                    d.infer("cong", [e2b], [slot, add(add(vt1, verr), slot)]),
                    d.spec(h_as4, vt1, verr, vt2, verr),
                    d.infer("cong", [d.infer("sym", [d.spec(h_2x, verr)])], [slot, add(add(vt1, vt2), slot)]),
                )
                return d.infer(
                    "witness", [e_2],
                    [slack_v, equal(add(add(vr1, vr2), slack_v), add(add(vt1, vt2), mul(t2, verr))), wit2],
                )

            return r.open_many(h2_2, [vu2b], _open_2b)

        law2 = close(d, [h2_1, h2_2], r.open_many(h2_1, [vu2a], _open_2a), [vt1, vt2, vr1, vr2, verr])

        # Law 3: `sperner_spatial_triple_mass_reserve_and_3colour_sum`
        vrM, vm1, vm2, vm3 = v(531), v(532), v(533), v(534)
        vu3a, vu3b, vu3c = v(535), v(536), v(537)
        rSq = mul(vrM, vrM)
        h3_1 = r.hyp(slack(rSq, mul(t2, vm1)))
        h3_2 = r.hyp(slack(rSq, mul(t2, vm2)))
        h3_3 = r.hyp(slack(rSq, mul(t2, vm3)))

        def _open_3a(e3a):
            def _open_3b(e3b):
                def _open_3c(e3c):
                    wit3 = add(add(vu3a, vu3b), vu3c)
                    e_3 = d.trans(
                        d.infer("cong", [d.spec(h_3x, rSq)], [slot, add(slot, wit3)]),
                        d.spec(h_as4, add(rSq, rSq), rSq, add(vu3a, vu3b), vu3c),
                        d.infer("cong", [d.spec(h_as4, rSq, rSq, vu3a, vu3b)], [slot, add(slot, add(rSq, vu3c))]),
                        d.infer("cong", [e3a], [slot, add(add(slot, add(rSq, vu3b)), add(rSq, vu3c))]),
                        d.infer("cong", [e3b], [slot, add(add(mul(t2, vm1), slot), add(rSq, vu3c))]),
                        d.infer("cong", [e3c], [slot, add(add(mul(t2, vm1), mul(t2, vm2)), slot)]),
                        d.infer("cong", [d.infer("sym", [d.spec(r_dr, t2, vm1, vm2)])], [slot, add(slot, mul(t2, vm3))]),
                        d.infer("sym", [d.spec(r_dr, t2, add(vm1, vm2), vm3)]),
                    )
                    return d.infer(
                        "witness", [e_3],
                        [slack_v, equal(add(mul(t3, rSq), slack_v), mul(t2, add(add(vm1, vm2), vm3))), wit3],
                    )

                return r.open_many(h3_3, [vu3c], _open_3c)

            return r.open_many(h3_2, [vu3b], _open_3b)

        law3 = close(d, [h3_1, h3_2, h3_3], r.open_many(h3_1, [vu3a], _open_3a), [vrM, vm1, vm2, vm3])

        body_p1 = pack_conj(d, [law1a, law1b, law2, law3])
        f_p1 = d.lines[body_p1].formula
        c1 = d.infer("intro", [hh, body_p1])
        d.infer("intro", [hr, c1])
        d_p1 = d

        # --- Node 3: `ae1b_join` (prems [0, 1, 2]): `law4a, law4b, law5` + exact 7-way join `a0eb50a2...` ---
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hh = d.infer("hyp", [], [f_helpers])
        hp1 = d.infer("hyp", [], [f_p1])
        rp = unpack_subset(d, hr, 9, [0, 8])
        r_assoc, r_asl = rp[0], rp[8]
        hp = unpack_subset(d, hh, 5, [0, 1])
        h_cl, h_as4 = hp[0], hp[1]
        p1_u = unpack_subset(d, hp1, 4, [0, 1, 2, 3])
        j_1a, j_1b, j_2, j_3 = p1_u[0], p1_u[1], p1_u[2], p1_u[3]
        r_az = d.infer("addzero")
        r_ad = d.infer("addsucc")
        r_nz = d.infer("succnonzero")
        slot = v(599)

        # Law 4a: `node451_cover_union_monotone`
        vg1, vg2, vb1, vb2, vtot = v(541), v(542), v(543), v(544), v(545)
        vu4a, vu4b, vu4c = v(546), v(547), v(548)
        h4_1 = r.hyp(slack(vg1, vb1))
        h4_2 = r.hyp(slack(vg2, vb2))
        h4_t = r.hyp(slack(succ(add(vb1, vb2)), vtot))

        def _open_4a(e4a):
            def _open_4b(e4b):
                def _open_4c(e4c):
                    wit4 = add(add(vu4a, vu4b), vu4c)
                    e_4 = d.trans(
                        d.spec(r_asl, add(vg1, vg2), wit4),
                        d.infer("cong", [d.infer("sym", [d.spec(r_assoc, add(vg1, vg2), add(vu4a, vu4b), vu4c)])], [slot, succ(slot)]),
                        d.infer("cong", [d.spec(h_as4, vg1, vg2, vu4a, vu4b)], [slot, succ(add(slot, vu4c))]),
                        d.infer("cong", [e4a], [slot, succ(add(add(slot, add(vg2, vu4b)), vu4c))]),
                        d.infer("cong", [e4b], [slot, succ(add(add(vb1, slot), vu4c))]),
                        d.infer("sym", [d.spec(r_asl, add(vb1, vb2), vu4c)]),
                        e4c,
                    )
                    return d.infer("witness", [e_4], [slack_v, equal(add(succ(add(vg1, vg2)), slack_v), vtot), wit4])

                return r.open_many(h4_t, [vu4c], _open_4c)

            return r.open_many(h4_2, [vu4b], _open_4b)

        law4a = close(d, [h4_1, h4_2, h4_t], r.open_many(h4_1, [vu4a], _open_4a), [vg1, vg2, vb1, vb2, vtot])

        # Law 4b: `node451_strict_noncover_exclusion`
        vcov, vtotb, vw41, vw42 = v(551), v(552), v(553), v(554)
        h4b_lt = r.hyp(slack(succ(vcov), vtotb))
        h4b_le = r.hyp(slack(vtotb, vcov))

        def _open_4blt(elt):
            def _open_4ble(ele):
                rem4 = add(vw41, vw42)
                e_c4 = d.trans(
                    d.spec(r_ad, vcov, rem4),
                    d.infer("sym", [d.spec(r_asl, vcov, rem4)]),
                    d.infer("sym", [d.spec(r_assoc, succ(vcov), vw41, vw42)]),
                    d.infer("cong", [elt], [slot, add(slot, vw42)]),
                    ele,
                    d.infer("sym", [d.spec(r_az, vcov)]),
                )
                e_s0 = r.apply(d.spec(h_cl, vcov, succ(rem4), ZERO), e_c4)
                return d.infer("explode", [e_s0, d.spec(r_nz, rem4)], [("!", equal(ZERO, ZERO))])

            return r.open_many(h4b_le, [vw42], _open_4ble)

        law4b = close(
            d, [h4b_lt],
            d.infer("notintro", [h4b_le, d.infer("reflex", (), (ZERO,)), r.open_many(h4b_lt, [vw41], _open_4blt)]),
            [vcov, vtotb],
        )

        # Law 5: `seed_frame_group_3part_budget_exact`
        va5, vs5, vc5, vcA, vcS, vcC, vcap = v(561), v(562), v(563), v(564), v(565), v(566), v(567)
        vu50, vu51, vu52, vu53 = v(570), v(571), v(572), v(573)
        h5_a = r.hyp(slack(va5, vcA))
        h5_s = r.hyp(slack(vs5, vcS))
        h5_c = r.hyp(slack(vc5, vcC))
        h5_cap = r.hyp(slack(add(add(vcA, vcS), vcC), vcap))

        def _open_5a(ea):
            def _open_5s(es):
                def _open_5c(ec):
                    def _open_5cap(ecap):
                        wit5 = add(add(add(vu50, vu51), vu52), vu53)
                        e_tot5 = d.trans(
                            d.infer("sym", [d.spec(r_assoc, add(add(va5, vs5), vc5), add(add(vu50, vu51), vu52), vu53)]),
                            d.infer("cong", [d.spec(h_as4, add(va5, vs5), vc5, add(vu50, vu51), vu52)], [slot, add(slot, vu53)]),
                            d.infer("cong", [d.spec(h_as4, va5, vs5, vu50, vu51)], [slot, add(add(slot, add(vc5, vu52)), vu53)]),
                            d.infer("cong", [ea], [slot, add(add(add(slot, add(vs5, vu51)), add(vc5, vu52)), vu53)]),
                            d.infer("cong", [es], [slot, add(add(add(vcA, slot), add(vc5, vu52)), vu53)]),
                            d.infer("cong", [ec], [slot, add(add(add(vcA, vcS), slot), vu53)]),
                            ecap,
                        )
                        return d.infer("witness", [e_tot5], [slack_v, equal(add(add(add(va5, vs5), vc5), slack_v), vcap), wit5])

                    return r.open_many(h5_cap, [vu53], _open_5cap)

                return r.open_many(h5_c, [vu52], _open_5c)

            return r.open_many(h5_s, [vu51], _open_5s)

        law5 = close(d, [h5_a, h5_s, h5_c, h5_cap], r.open_many(h5_a, [vu50], _open_5a), [va5, vs5, vc5, vcA, vcS, vcC, vcap])

        out = r.together([j_1a, j_1b, j_2, j_3, law4a, law4b, law5])
        f_ae1b = d.lines[out].formula
        c1 = d.infer("intro", [hp1, out])
        c2 = d.infer("intro", [hh, c1])
        d.infer("intro", [hr, c2])
        d_join = d

        return [
            ("ae1b_ring", "AE1b_PA_Semiring_Library", [], f_ring, d_ring),
            ("ae1b_helpers", "AE1b_Cancel_Swap4_Mul23_Helpers", [0], f_helpers, d_helpers),
            ("ae1b_part1", "AE1b_C1Cover_C6Addr_Sperner", [0, 1], f_p1, d_p1),
            ("ae1b_join", "AE1b_Node451_FrameBudget_Exact_a0eb50a2_Join", [0, 1, 2], f_ae1b, d_join),
        ]

    return {
        "ae1a_ded": build_ae1a(),
        "ae1b_nodes": build_ae1b_nodes(),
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
    fn = "r2_b6_phase31_a889fab7_to_b3d7ff44_c1_cover_and_sperner_splice_receipt.json"
    data = json.loads((r2_dir / fn).read_text(encoding="utf-8"))
    for e in data["pure_pa_noshadow_cores_AE1a_AE1b"]:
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
    namespace: str = "ProtocolC.CompiledR2Phase31CutDAGsRW",
) -> dict:
    paths = discover_paths()
    r2_dir = paths["r2_b6_cap_rows"]
    sys.path.insert(0, str(r2_dir))

    import prove_b6_all_event_cap_rows as cap
    from tree3_recurrence_proof import encode

    expected = load_expected_receipt_hashes(r2_dir)
    built = build_all_phase31_cores(cap)

    core_meta = {
        "ae1a": ("AE1a_noshadow_a889fab7_to_b3d7ff44_c1_c6_sperner_and_7new_ports", "monolithic", built["ae1a_ded"]),
        "ae1b": ("AE1b_noshadow_c1_cover_c6_addresses_sperner_node451_arith", "cutdag_indep", built["ae1b_nodes"]),
    }

    summary: dict = {"selected": selected, "cores": {}}
    validated_cores: dict = {}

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
            concl = nodes[-1][3]
            enc = encode(concl)
            sha = hashlib.sha256(enc.encode("ascii")).hexdigest()
            assert sha == exp_sha, f"SHA mismatch on {full_name}: {sha} != {exp_sha}"
            assert len(enc) == exp_len, f"Len mismatch on {full_name}: {len(enc)} != {exp_len}"
            assert tc_ascii_len(concl) == exp_len, f"tc_ascii_len mismatch on {full_name}"

            node_stats = []
            cum_caps = []
            own_records = []
            for nkey, nlabel, prems, ntgt, nded in nodes:
                assert audit_ded_noshadow(nded), f"Shadowing in {nkey}"
                assert not nded.lines[-1].assumptions, f"Open assumptions in {nkey}"
                prem_fs = [nodes[j][3] for j in prems]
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
                "own_nodes": nodes, "concl": concl, "node_stats": node_stats,
                "cum_caps": cum_caps, "total_cap": total_cap, "total_exp": total_exp,
            }
            summary["cores"][key] = {
                "name": full_name, "kind": kind,
                "total_cutdag_lines": sum(len(n[4].lines) for n in nodes),
                "node_count": len(nodes),
                "max_node_lines": max(len(n[4].lines) for n in nodes),
                "sha256": sha, "ascii_len": exp_len, "cap": total_cap, "cap_exp": total_exp,
                "own_nodes": own_records,
            }

    if dry_run:
        return summary

    pool = LeanAstPool(prefix="r2p31")

    def count_node(ntgt, nded):
        for ln in nded.lines:
            pool.count_step(ln.rule, ln.data)
        pool.count_formula(ntgt)
        pool.count_formula(nded.lines[-1].formula)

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

    rendered_cores = {}
    for key in selected:
        vc = validated_cores[key]
        if vc["kind"] == "monolithic":
            rendered_cores[key] = render_node(key, vc["full_name"], [], vc["concl"], vc["ded"], vc["stats"])
        else:
            rendered_cores[key] = [
                render_node(nkey, nlabel, prems, ntgt, nded, vc["node_stats"][idx])
                for idx, (nkey, nlabel, prems, ntgt, nded) in enumerate(vc["own_nodes"])
            ]

    out: list[str] = [
        "/-",
        "  Protocol C: Kernel-Compiled Real R2 Phase 31 Pure Counted-PA Cores",
        "  (`AE1a`, `AE1b`) into Literal `checkDomain`-Certified",
        "  `TargetCalculus.RWProof`s Below `tower 5 < tower 1000`",
        "  ==============================================================================",
        "  Generated by `export_r2_phase31_cores_to_lean.py` (untrusted exporter);",
        "  ALL verification executes strictly inside Lean `4.30.0-rc2`'s kernel",
        "  (`Init` + `ProtocolC.*` ONLY — zero Mathlib, zero custom axioms,",
        "  zero hardcoded paths).",
        "",
        "  Every embedded Phase 31 core matches its published receipt JSON SHA-256",
        "  and canonical `asciiLen` bit-for-bit, and is certified inside Lean's kernel",
        "  through BOTH `ProtocolC.CheckDedNoShadowBridge` (`checkDed`, `dagArithInd`,",
        "  `checkLinesNoShadow`, `HoldsNoShadowDed`, `compileCheckDed_certified_of_noShadow`)",
        "  AND `ProtocolC.CertifiedShardCompilation` (`analyzeDed` / `analyzeCutDAG`,",
        "  literal `TargetCalculus.RWProof` with `checkDomain = true`, explicit `rwLen`",
        "  ceiling `< tower 5 < tower 1000`, and `rwProof_sound`).",
        "",
        f"  Selected cores compiled in this module: {', '.join(k.upper() for k in selected)}.",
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

    sec_num = 2
    for key in selected:
        vc = validated_cores[key]
        out.append(f"/-! ## Section {sec_num}. Live Kernel-Compiled Phase 31 Core `{key.upper()}` (`{vc['full_name']}`, SHA-256 `{vc['sha'][:16]}...`) -/")
        out.append("")
        sec_num += 1
        if vc["kind"] == "monolithic":
            emit_node_block(*rendered_cores[key], emit_full_standalone=True, exp_len=vc["ascii_len"], emit_noshadow_bridge=True)
        else:
            rnodes = rendered_cores[key]
            for r_idx, node_tuple in enumerate(rnodes):
                emit_node_block(*node_tuple, emit_noshadow_bridge=(r_idx == 0 or r_idx + 1 == len(rnodes)))

            last_nkey = rnodes[-1][0]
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
            for idx, (nkey, nlabel, prems, _, _, _, _) in enumerate(rnodes):
                prem_str = "[" + ", ".join(str(j) for j in prems) + "]"
                comma = "," if idx + 1 < len(rnodes) else ""
                out.append(f'  {{ label := "{nlabel}", premises := {prem_str}, target := {nkey}_target, dag := {nkey}_dag, claimedCap := 100000000 }}{comma}')
            out.extend([
                "]",
                "",
                "set_option maxRecDepth 32768 in",
                f"theorem {key}_cut_analyzed :",
                f"    analyzeCutDAG {key}_cut_dag = some ({key}_target, {total_cap}) := by",
                f"  unfold {key}_cut_dag analyzeCutDAG",
            ])
            for idx in range(len(rnodes)):
                nkey = rnodes[idx][0]
                out.append("  unfold analyzeCutDAGAux")
                out.append(f"  rw [{nkey}_analyzeDed]; dsimp only")
                if idx + 1 < len(rnodes):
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
    ])

    content = "\n".join(out)
    out_path.write_text(content, encoding="utf-8", newline="\n")
    summary["lean_file"] = str(out_path.name)
    summary["lean_lines"] = len(out)
    summary["lean_bytes"] = len(content.encode("utf-8"))
    summary["term_defs"] = len(pool.term_defs)
    summary["form_defs"] = len(pool.form_defs)
    summary["axiom_exports"] = axiom_exports
    summary["axiom_exports_count"] = len(axiom_exports)
    return summary


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Export R2 Phase 31 pure-PA cores (AE1a, AE1b) to kernel-checked Lean 4."
    )
    parser.add_argument(
        "--cores",
        nargs="+",
        default=["ae1a", "ae1b"],
        choices=["ae1a", "ae1b"],
        help="Subset of Phase 31 cores to export (default: ae1a ae1b).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Output Lean file path (default: ProtocolC/CompiledR2Phase31CutDAGsRW.lean).",
    )
    parser.add_argument(
        "--namespace",
        type=str,
        default="ProtocolC.CompiledR2Phase31CutDAGsRW",
        help="Target Lean namespace (default: ProtocolC.CompiledR2Phase31CutDAGsRW).",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Build and verify all SHA-256s/stats in Python without writing Lean output.",
    )
    args = parser.parse_args()
    paths = discover_paths()
    out_path = args.out or (paths["protocol_c_lean"] / "ProtocolC" / "CompiledR2Phase31CutDAGsRW.lean")
    summary = export_all(args.cores, out_path, dry_run=args.dry_run, namespace=args.namespace)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
