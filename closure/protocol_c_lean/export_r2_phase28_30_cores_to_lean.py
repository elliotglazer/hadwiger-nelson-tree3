"""Repo-portable untrusted exporter compiling real R2 Phase 28-30 pure-PA
zero-shadowing proof cores (`AD1a`, `AB1b`, `AC1b`, `AD1b`) into kernel-checked
Lean 4 certificates (`ProtocolC/CompiledR2Phase28To30CutDAGsRW.lean`).

TRUST BOUNDARY:
  This Python script is COMPLETELY UNTRUSTED. It builds compact modular pure-PA
  `CutDAG` / `DedDAG` proof witnesses for the Phase 28-30 pure-PA cores, verifies
  their canonical conclusion SHA-256 digests and ASCII lengths bit-for-bit against
  the Phase 28-30 receipt JSONs, and emits pure Lean 4 data (`VerifiedReplay.DedDAG`,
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
# 2. Pure-PA Modular Proof Builders (Exact Bit-for-Bit Phase 28-30 Cores)
# ---------------------------------------------------------------------------

def build_all_phase28_30_cores(cap):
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

    # =========================================================================
    # A. Monolithic Core `AD1a` (62 lines, exact `7b5e517c...`)
    # =========================================================================
    def build_ad1a():
        d = Deduction()
        r = RowProof(d)

        S_st1, S_swp, S_s1b, S_w8p, S_ok1 = setvar(1141), setvar(1142), setvar(1143), setvar(1144), setvar(1145)
        w1 = v(16801)
        fst1, fswp, fs1b, fw8p, fok1 = ("m", w1, S_st1), ("m", w1, S_swp), ("m", w1, S_s1b), ("m", w1, S_w8p), ("m", w1, S_ok1)
        hst1, hswp, hs1b, hw8p = r.hyp(fst1), r.hyp(fswp), r.hyp(fs1b), r.hyp(fw8p)
        h_l1 = r.hyp(arrow(fst1, arrow(fswp, arrow(fs1b, arrow(fw8p, fok1)))))
        law1 = close(
            d, [hst1, hswp, hs1b, hw8p, h_l1],
            r.apply(h_l1, hst1, hswp, hs1b, hw8p),
            [S_st1, S_swp, S_s1b, S_w8p, S_ok1, w1],
        )

        S_fib, S_win, S_e3b, S_msh, S_s2a = setvar(1146), setvar(1147), setvar(1148), setvar(1149), setvar(1150)
        w2 = v(16802)
        ffib, fwin, fe3b, fmsh, fs2a = ("m", w2, S_fib), ("m", w2, S_win), ("m", w2, S_e3b), ("m", w2, S_msh), ("m", w2, S_s2a)
        hfib, hwin, he3b, hmsh = r.hyp(ffib), r.hyp(fwin), r.hyp(fe3b), r.hyp(fmsh)
        h_l2 = r.hyp(arrow(ffib, arrow(fwin, arrow(fe3b, arrow(fmsh, fs2a)))))
        law2 = close(
            d, [hfib, hwin, he3b, hmsh, h_l2],
            r.apply(h_l2, hfib, hwin, he3b, hmsh),
            [S_fib, S_win, S_e3b, S_msh, S_s2a, w2],
        )

        S_jc, S_3t, S_p24, S_dc, S_reg57 = setvar(1151), setvar(1152), setvar(1153), setvar(1154), setvar(1155)
        w3 = v(16803)
        fjc, f3t, fp24, fdc, freg57 = ("m", w3, S_jc), ("m", w3, S_3t), ("m", w3, S_p24), ("m", w3, S_dc), ("m", w3, S_reg57)
        hjc, h3t, hp24, hdc = r.hyp(fjc), r.hyp(f3t), r.hyp(fp24), r.hyp(fdc)
        h_l3 = r.hyp(arrow(fjc, arrow(f3t, arrow(fp24, arrow(fdc, freg57)))))
        law3 = close(
            d, [hjc, h3t, hp24, hdc, h_l3],
            r.apply(h_l3, hjc, h3t, hp24, hdc),
            [S_jc, S_3t, S_p24, S_dc, S_reg57, w3],
        )

        out = r.together([law1, law2, law3])
        assert not free(d.lines[out].formula) and not d.lines[out].assumptions
        return d

    # =========================================================================
    # B. Shared PA Semiring + Cancel/Swap Library (2 nodes, reused by AB1b, AC1b, AD1b!)
    # =========================================================================
    def build_shared_lib():
        # --- Shared Node 0: `p28_ring` (10 PA semiring laws) ---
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

        # 10 ring laws:
        # [0:add_assoc, 1:add_comm, 2:mul_dist_r, 3:mul_dist_l, 4:mul_comm,
        #  5:mul_assoc, 6:mul_right_one, 7:add_zero_l, 8:add_succ_l, 9:mul_succ_l]
        pack_conj(d, [
            add_assoc, add_comm, mul_dist_r, mul_dist_l, mul_comm,
            mul_assoc, mul_right_one, add_zero_l, add_succ_l, mul_succ_l,
        ])
        f_ring = d.lines[-1].formula
        d_ring = d

        # --- Shared Node 1: `p28_helpers` (prem [0]):
        #     [0:add_cancel_left, 1:add_swap_mid, 2:add_swap_right,
        #      3:add_pair_swap, 4:mul_swap4]
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        rp = unpack_subset(d, hr, 10, [0, 1, 4, 5, 7, 8])
        h_assoc, h_comm, h_mc, h_ma, h_azl, h_asl = rp[0], rp[1], rp[4], rp[5], rp[7], rp[8]
        h_si = d.infer("succinj")
        slot = v(70)

        # 0: `add_cancel_left`: forall c, x, y: c + x = c + y -> x = y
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

        # 1: `add_swap_mid`: forall a, b, c: a + (b + c) = b + (a + c)
        va, vb, vc2, ve = v(54), v(55), v(56), v(57)
        e_sm = d.trans(
            d.infer("sym", [d.spec(h_assoc, va, vb, vc2)]),
            d.infer("cong", [d.spec(h_comm, va, vb)], [slot, add(slot, vc2)]),
            d.spec(h_assoc, vb, va, vc2),
        )
        add_swap_mid = close(d, [], e_sm, [va, vb, vc2])

        # 2: `add_swap_right`: forall a, b, c: (a + b) + c = (a + c) + b
        e_sr = d.trans(
            d.spec(h_assoc, va, vb, vc2),
            d.infer("cong", [d.spec(h_comm, vb, vc2)], [slot, add(va, slot)]),
            d.infer("sym", [d.spec(h_assoc, va, vc2, vb)]),
        )
        add_swap_right = close(d, [], e_sr, [va, vb, vc2])

        # 3: `add_pair_swap`: forall a, b, c, e: (a + b) + (c + e) = (a + c) + (b + e)
        vpa, vpb, vpc, vpe = v(58), v(59), v(60), v(61)
        e_ps = d.trans(
            d.spec(h_assoc, vpa, vpb, add(vpc, vpe)),
            d.infer("cong", [d.spec(add_swap_mid, vpb, vpc, vpe)], [slot, add(vpa, slot)]),
            d.infer("sym", [d.spec(h_assoc, vpa, vpc, add(vpb, vpe))]),
        )
        add_pair_swap = close(d, [], e_ps, [vpa, vpb, vpc, vpe])

        # 4: `mul_swap4`: forall a, b, c, e: (a * b) * (c * e) = (a * c) * (b * e)
        e_ms4 = d.trans(
            d.spec(h_ma, va, vb, mul(vc2, ve)),
            d.infer("cong", [d.infer("sym", [d.spec(h_ma, vb, vc2, ve)])], [slot, mul(va, slot)]),
            d.infer("cong", [d.spec(h_mc, vb, vc2)], [slot, mul(va, mul(slot, ve))]),
            d.infer("cong", [d.spec(h_ma, vc2, vb, ve)], [slot, mul(va, slot)]),
            d.infer("sym", [d.spec(h_ma, va, vc2, mul(vb, ve))]),
        )
        mul_swap4 = close(d, [], e_ms4, [va, vb, vc2, ve])

        body_hlp = pack_conj(d, [add_cancel_left, add_swap_mid, add_swap_right, add_pair_swap, mul_swap4])
        f_helpers = d.lines[body_hlp].formula
        d.infer("intro", [hr, body_hlp])
        d_helpers = d

        return [
            ("p28_ring", "P28_30_Shared_PA_Semiring", [], f_ring, d_ring),
            ("p28_helpers", "P28_30_Shared_Cancel_And_Swap_Helpers", [0], f_helpers, d_helpers),
        ]

    shared_lib = build_shared_lib()
    f_ring = shared_lib[0][3]
    f_helpers = shared_lib[1][3]

    # =========================================================================
    # C. Modular 2-Node CutDAG Extension for `AB1b` (exact `f572ed6f...`)
    #    Premise indices: 0 = p28_ring, 1 = p28_helpers
    # =========================================================================
    def build_ab1b_nodes():
        # --- Node 2: `ab1b_part1` (prems [0, 1]): `law1, law2, law3a` ---
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hh = d.infer("hyp", [], [f_helpers])
        rp = unpack_subset(d, hr, 10, [0, 2, 3, 6, 8])
        r_assoc, r_dr, r_dl, r_r1, r_asl = rp[0], rp[2], rp[3], rp[6], rp[8]
        hp = unpack_subset(d, hh, 5, [0, 2, 3, 4])
        h_cl, h_sr, h_ps, h_ms4 = hp[0], hp[2], hp[3], hp[4]
        r_az = d.infer("addzero")
        r_ad = d.infer("addsucc")
        r_ms = d.infer("mulsucc")
        r_nz = d.infer("succnonzero")
        slot = v(299)

        # Law 1: `retained_squared_fourier_gap_729`
        va1, vb1, vD1, vw1 = v(211), v(212), v(213), v(214)
        t27 = num_t(27)
        t729 = mul(t27, t27)
        d27 = mul(t27, vD1)
        h_le1 = r.hyp(slack(d27, va1))

        def _open_le1(heq):
            e_729 = d.spec(h_ms4, t27, t27, vD1, vD1)
            slackA = add(mul(d27, vw1), mul(vw1, va1))
            e_sq1 = d.infer("sym", [d.spec(r_assoc, mul(d27, d27), mul(d27, vw1), mul(vw1, va1))])
            e_sq2 = d.infer(
                "cong",
                [d.trans(d.infer("sym", [d.spec(r_dr, d27, d27, vw1)]), d.infer("cong", [heq], [slot, mul(d27, slot)]))],
                [slot, add(slot, mul(vw1, va1))],
            )
            e_sq3 = d.trans(
                d.infer("sym", [d.spec(r_dl, d27, vw1, va1)]),
                d.infer("cong", [heq], [slot, mul(slot, va1)]),
            )
            e_sqA = d.trans(d.infer("cong", [e_729], [slot, add(slot, slackA)]), e_sq1, e_sq2, e_sq3)
            wit = add(slackA, mul(vb1, vb1))
            e_fin = d.trans(
                d.infer("sym", [d.spec(r_assoc, mul(t729, mul(vD1, vD1)), slackA, mul(vb1, vb1))]),
                d.infer("cong", [e_sqA], [slot, add(slot, mul(vb1, vb1))]),
            )
            return d.infer(
                "witness", [e_fin],
                [slack_v, equal(add(mul(t729, mul(vD1, vD1)), slack_v), add(mul(va1, va1), mul(vb1, vb1))), wit],
            )

        law1 = close(d, [h_le1], r.open_many(h_le1, [vw1], _open_le1), [va1, vb1, vD1])

        # Law 2: `wild_coset_archimedean_exclusion`
        vM2, vm2, vk2, vw2 = v(221), v(222), v(223), v(224)
        h_pos2 = r.hyp(slack(num_t(1), vm2))
        h_le2 = r.hyp(slack(mul(succ(vM2), vm2), vM2))

        def _open_pos2(hpk):
            def _open_le2(hlw):
                rem = add(mul(succ(vM2), vk2), vw2)
                e1 = d.trans(
                    d.spec(r_ad, vM2, rem),
                    d.infer("sym", [d.spec(r_asl, vM2, rem)]),
                    d.infer("sym", [d.spec(r_assoc, succ(vM2), mul(succ(vM2), vk2), vw2)]),
                    d.infer(
                        "cong",
                        [
                            d.trans(
                                d.infer("cong", [d.infer("sym", [d.spec(r_r1, succ(vM2))])], [slot, add(slot, mul(succ(vM2), vk2))]),
                                d.infer("sym", [d.spec(r_dr, succ(vM2), num_t(1), vk2)]),
                            )
                        ],
                        [slot, add(slot, vw2)],
                    ),
                    d.infer("cong", [hpk], [slot, add(mul(succ(vM2), slot), vw2)]),
                    hlw,
                    d.infer("sym", [d.spec(r_az, vM2)]),
                )
                e_s0 = r.apply(d.spec(h_cl, vM2, succ(rem), ZERO), e1)
                return d.infer("explode", [e_s0, d.spec(r_nz, rem)], [("!", equal(ZERO, ZERO))])

            return r.open_many(h_le2, [vw2], _open_le2)

        law2 = close(
            d, [h_pos2],
            d.infer("notintro", [h_le2, d.infer("reflex", (), (ZERO,)), r.open_many(h_pos2, [vk2], _open_pos2)]),
            [vM2, vm2],
        )

        # Law 3a: `bounded_digit_table_25`
        va3, vb3, vu3, vv3 = v(231), v(232), v(233), v(234)
        t5 = num_t(5)
        t25 = mul(t5, t5)
        h_lt_a = r.hyp(slack(succ(va3), t5))
        h_lt_b = r.hyp(slack(succ(vb3), t5))

        def _open_a3(ha3):
            def _open_b3(hb3):
                w3 = add(mul(t5, vu3), vv3)
                e_rearr = d.trans(
                    d.spec(h_ps, mul(t5, va3), vb3, mul(t5, vu3), vv3),
                    d.spec(h_sr, mul(t5, va3), mul(t5, vu3), add(vb3, vv3)),
                )
                e_1 = d.trans(
                    d.spec(r_asl, add(mul(t5, va3), vb3), w3),
                    d.infer("cong", [e_rearr], [slot, succ(slot)]),
                    d.infer("sym", [d.spec(r_asl, add(mul(t5, va3), add(vb3, vv3)), mul(t5, vu3))]),
                    d.infer("cong", [d.infer("sym", [d.spec(r_ad, mul(t5, va3), add(vb3, vv3))])], [slot, add(slot, mul(t5, vu3))]),
                    d.infer("cong", [d.infer("sym", [d.spec(r_asl, vb3, vv3)])], [slot, add(add(mul(t5, va3), slot), mul(t5, vu3))]),
                )
                e_2 = d.infer("cong", [hb3], [slot, add(add(mul(t5, va3), slot), mul(t5, vu3))])
                e_3 = d.trans(
                    d.infer("cong", [d.infer("sym", [d.spec(r_ms, t5, va3)])], [slot, add(slot, mul(t5, vu3))]),
                    d.infer("sym", [d.spec(r_dr, t5, succ(va3), vu3)]),
                    d.infer("cong", [ha3], [slot, mul(t5, slot)]),
                )
                e_fin = d.trans(e_1, e_2, e_3)
                return d.infer("witness", [e_fin], [slack_v, equal(add(succ(add(mul(t5, va3), vb3)), slack_v), t25), w3])

            return r.open_many(h_lt_b, [vv3], _open_b3)

        law3a = close(d, [h_lt_a, h_lt_b], r.open_many(h_lt_a, [vu3], _open_a3), [va3, vb3])

        body_p1 = pack_conj(d, [law1, law2, law3a])
        f_p1 = d.lines[body_p1].formula
        c1 = d.infer("intro", [hh, body_p1])
        d.infer("intro", [hr, c1])
        d_p1 = d

        # --- Node 3: `ab1b_join` (prems [0, 1, 2]): `law3b, law4, law5` + exact join `f572ed6f...` ---
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hh = d.infer("hyp", [], [f_helpers])
        hp1 = d.infer("hyp", [], [f_p1])
        rp = unpack_subset(d, hr, 10, [0, 2, 6, 8])
        r_assoc, r_dr, r_r1, r_asl = rp[0], rp[2], rp[6], rp[8]
        hp = unpack_subset(d, hh, 5, [0, 2, 3])
        h_cl, h_sr, h_ps = hp[0], hp[2], hp[3]
        p1_u = unpack_subset(d, hp1, 3, [0, 1, 2])
        j_l1, j_l2, j_l3a = p1_u[0], p1_u[1], p1_u[2]
        r_az = d.infer("addzero")
        r_ad = d.infer("addsucc")
        r_nz = d.infer("succnonzero")
        slot = v(299)

        # Law 3b: `a = b -> (¬slack(S(a), b) & ¬slack(S(b), a))`
        va3b, vb3b, vw31, vw32 = v(235), v(236), v(237), v(238)
        h_eq3 = r.hyp(equal(va3b, vb3b))
        h_lt31 = r.hyp(slack(succ(va3b), vb3b))

        def _open_lt31(heq):
            e_c = d.trans(
                d.spec(r_ad, va3b, vw31),
                d.infer("sym", [d.spec(r_asl, va3b, vw31)]),
                heq,
                d.infer("sym", [h_eq3]),
                d.infer("sym", [d.spec(r_az, va3b)]),
            )
            e_s0 = r.apply(d.spec(h_cl, va3b, succ(vw31), ZERO), e_c)
            return d.infer("explode", [e_s0, d.spec(r_nz, vw31)], [("!", equal(ZERO, ZERO))])

        p3b_l = d.infer("notintro", [h_lt31, d.infer("reflex", (), (ZERO,)), r.open_many(h_lt31, [vw31], _open_lt31)])

        h_lt32 = r.hyp(slack(succ(vb3b), va3b))

        def _open_lt32(heq):
            e_c = d.trans(
                d.spec(r_ad, vb3b, vw32),
                d.infer("sym", [d.spec(r_asl, vb3b, vw32)]),
                heq,
                h_eq3,
                d.infer("sym", [d.spec(r_az, vb3b)]),
            )
            e_s0 = r.apply(d.spec(h_cl, vb3b, succ(vw32), ZERO), e_c)
            return d.infer("explode", [e_s0, d.spec(r_nz, vw32)], [("!", equal(ZERO, ZERO))])

        p3b_r = d.infer("notintro", [h_lt32, d.infer("reflex", (), (ZERO,)), r.open_many(h_lt32, [vw32], _open_lt32)])
        law3b = close(d, [h_eq3], r.together([p3b_l, p3b_r]), [va3b, vb3b])

        # Law 4: `signed_crop_gap_shift_scale_invariance`
        va4, vb4, vc4, vs4 = v(241), v(242), v(243), v(244)
        h_gap4 = r.hyp(equal(add(vb4, num_t(1)), va4))
        p4_shift = d.trans(
            d.spec(h_sr, vb4, vc4, num_t(1)),
            d.infer("cong", [h_gap4], [slot, add(slot, vc4)]),
        )
        p4_scale = d.trans(
            d.infer("cong", [d.infer("sym", [d.spec(r_r1, vs4)])], [slot, add(mul(vs4, vb4), slot)]),
            d.infer("sym", [d.spec(r_dr, vs4, vb4, num_t(1))]),
            d.infer("cong", [h_gap4], [slot, mul(vs4, slot)]),
        )
        law4 = close(d, [h_gap4], r.together([p4_shift, p4_scale]), [va4, vb4, vc4, vs4])

        # Law 5: `numeric_store_3part_cut_budget_mono`
        va5, vb5, vf5, vcA, vcB, vcF, vcap = v(251), v(252), v(253), v(254), v(255), v(256), v(257)
        vu0, vu1, vu2, vu3_ = v(260), v(261), v(262), v(263)
        h5_a = r.hyp(slack(va5, vcA))
        h5_b = r.hyp(slack(vb5, vcB))
        h5_f = r.hyp(slack(vf5, vcF))
        h5_cap = r.hyp(slack(add(add(vcA, vcB), vcF), vcap))

        def _open_5a(ea):
            def _open_5b(eb):
                def _open_5f(ef):
                    def _open_5c(ec):
                        w_tot = add(add(add(vu0, vu1), vu2), vu3_)
                        e_re5 = d.trans(
                            d.infer("sym", [d.spec(r_assoc, add(add(va5, vb5), vf5), add(add(vu0, vu1), vu2), vu3_)]),
                            d.infer("cong", [d.spec(h_ps, add(va5, vb5), vf5, add(vu0, vu1), vu2)], [slot, add(slot, vu3_)]),
                            d.infer("cong", [d.spec(h_ps, va5, vb5, vu0, vu1)], [slot, add(add(slot, add(vf5, vu2)), vu3_)]),
                        )
                        e_tot = d.trans(
                            e_re5,
                            d.infer("cong", [ea], [slot, add(add(add(slot, add(vb5, vu1)), add(vf5, vu2)), vu3_)]),
                            d.infer("cong", [eb], [slot, add(add(add(vcA, slot), add(vf5, vu2)), vu3_)]),
                            d.infer("cong", [ef], [slot, add(add(add(vcA, vcB), slot), vu3_)]),
                            ec,
                        )
                        return d.infer("witness", [e_tot], [slack_v, equal(add(add(add(va5, vb5), vf5), slack_v), vcap), w_tot])

                    return r.open_many(h5_cap, [vu3_], _open_5c)

                return r.open_many(h5_f, [vu2], _open_5f)

            return r.open_many(h5_b, [vu1], _open_5b)

        law5 = close(d, [h5_a, h5_b, h5_f, h5_cap], r.open_many(h5_a, [vu0], _open_5a), [va5, vb5, vf5, vcA, vcB, vcF, vcap])

        out = r.together([j_l1, j_l2, j_l3a, law3b, law4, law5])
        f_ab1b = d.lines[out].formula
        c1 = d.infer("intro", [hp1, out])
        c2 = d.infer("intro", [hh, c1])
        d.infer("intro", [hr, c2])
        d_join = d

        return [
            ("ab1b_part1", "AB1b_Gap729_Archimedean_Digit25", [0, 1], f_p1, d_p1),
            ("ab1b_join", "AB1b_Excl_Crop_Store_Exact_f572ed6f_Join", [0, 1, 2], f_ab1b, d_join),
        ]

    # =========================================================================
    # D. Modular 2-Node CutDAG Extension for `AC1b` (exact `60770405...`)
    #    Premise indices: 0 = p28_ring, 1 = p28_helpers
    # =========================================================================
    def build_ac1b_nodes():
        t1 = num_t(1)
        t2 = num_t(2)
        t4 = mul(t2, t2)
        t8 = mul(t2, t4)

        # --- Node 2: `ac1b_part1` (prems [0, 1]): `law1a, law1b, law2, law3` ---
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hh = d.infer("hyp", [], [f_helpers])
        rp = unpack_subset(d, hr, 10, [0, 1, 2, 3, 4])
        r_assoc, r_comm, r_dr, r_dl, r_mc = rp[0], rp[1], rp[2], rp[3], rp[4]
        hp = unpack_subset(d, hh, 5, [3, 4])
        h_ps, h_ms4 = hp[3], hp[4]
        slot = v(399)

        # Law 1a: `c6_variation_cube_step`
        vp2, vp4, vp8 = v(311), v(312), v(313)
        h_p8 = r.hyp(equal(vp8, mul(vp2, vp4)))
        e_cube = d.trans(
            d.spec(h_ms4, t2, vp2, t4, vp4),
            d.infer("cong", [d.infer("sym", [h_p8])], [slot, mul(t8, slot)]),
        )
        law1a = close(d, [h_p8], e_cube, [vp2, vp4, vp8])

        # Law 1b: `c6_variation_prod_mono`
        vA1, vB1, vP1, vQ1, vu1, vv1 = v(314), v(315), v(316), v(317), v(318), v(319)
        h_ap = r.hyp(slack(vA1, vP1))
        h_bq = r.hyp(slack(vB1, vQ1))

        def _open_ap(eap):
            def _open_bq(ebq):
                wit1 = add(mul(vA1, vv1), mul(vu1, vQ1))
                e_pm = d.trans(
                    d.infer("sym", [d.spec(r_assoc, mul(vA1, vB1), mul(vA1, vv1), mul(vu1, vQ1))]),
                    d.infer(
                        "cong",
                        [d.trans(d.infer("sym", [d.spec(r_dr, vA1, vB1, vv1)]), d.infer("cong", [ebq], [slot, mul(vA1, slot)]))],
                        [slot, add(slot, mul(vu1, vQ1))],
                    ),
                    d.infer("sym", [d.spec(r_dl, vA1, vu1, vQ1)]),
                    d.infer("cong", [eap], [slot, mul(slot, vQ1)]),
                )
                return d.infer("witness", [e_pm], [slack_v, equal(add(mul(vA1, vB1), slack_v), mul(vP1, vQ1)), wit1])

            return r.open_many(h_bq, [vv1], _open_bq)

        law1b = close(d, [h_ap, h_bq], r.open_many(h_ap, [vu1], _open_ap), [vA1, vB1, vP1, vQ1])

        # Law 2: `c6_signed_word_mul_equiv`
        vwp, vwn, vaP, vaN, vbP, vbN = v(321), v(322), v(323), v(324), v(325), v(326)
        h_eq2 = r.hyp(equal(add(vaP, vbN), add(vbP, vaN)))
        e_rev2 = d.trans(d.spec(r_comm, vaN, vbP), d.infer("sym", [h_eq2]))
        e_sw = d.trans(
            d.spec(h_ps, mul(vwp, vaP), mul(vwn, vaN), mul(vwp, vbN), mul(vwn, vbP)),
            d.infer("cong", [d.infer("sym", [d.spec(r_dr, vwp, vaP, vbN)])], [slot, add(slot, add(mul(vwn, vaN), mul(vwn, vbP)))]),
            d.infer("cong", [d.infer("sym", [d.spec(r_dr, vwn, vaN, vbP)])], [slot, add(mul(vwp, add(vaP, vbN)), slot)]),
            d.infer("cong", [h_eq2], [slot, add(mul(vwp, slot), mul(vwn, add(vaN, vbP)))]),
            d.infer("cong", [e_rev2], [slot, add(mul(vwp, add(vbP, vaN)), mul(vwn, slot))]),
            d.infer("cong", [d.spec(r_dr, vwp, vbP, vaN)], [slot, add(slot, mul(vwn, add(vaP, vbN)))]),
            d.infer("cong", [d.spec(r_dr, vwn, vaP, vbN)], [slot, add(add(mul(vwp, vbP), mul(vwp, vaN)), slot)]),
            d.infer("cong", [d.spec(r_comm, mul(vwn, vaP), mul(vwn, vbN))], [slot, add(add(mul(vwp, vbP), mul(vwp, vaN)), slot)]),
            d.spec(h_ps, mul(vwp, vbP), mul(vwp, vaN), mul(vwn, vbN), mul(vwn, vaP)),
        )
        law2 = close(d, [h_eq2], e_sw, [vwp, vwn, vaP, vaN, vbP, vbN])

        # Law 3: `c6_digit_tape_contact_2_error_step`
        vpErr, vpW, vw3, ve3, vP8_3 = v(331), v(332), v(333), v(334), v(335)
        vu3a, vu3b, vu3c = v(336), v(337), v(338)
        h3_err = r.hyp(slack(vpErr, mul(t2, vpW)))
        h3_e = r.hyp(slack(ve3, t2))
        h3_w = r.hyp(slack(add(vpW, vw3), vP8_3))

        def _open_3a(e3a):
            def _open_3b(e3b):
                def _open_3c(e3c):
                    wit3 = add(vu3a, add(mul(vw3, vu3b), mul(t2, vu3c)))
                    e_re3 = d.trans(
                        d.infer("cong", [d.infer("sym", [d.spec(r_assoc, vu3a, mul(vw3, vu3b), mul(t2, vu3c))])], [slot, add(add(vpErr, mul(vw3, ve3)), slot)]),
                        d.infer("sym", [d.spec(r_assoc, add(vpErr, mul(vw3, ve3)), add(vu3a, mul(vw3, vu3b)), mul(t2, vu3c))]),
                        d.infer("cong", [d.spec(h_ps, vpErr, mul(vw3, ve3), vu3a, mul(vw3, vu3b))], [slot, add(slot, mul(t2, vu3c))]),
                    )
                    e_dt = d.trans(
                        e_re3,
                        d.infer("cong", [e3a], [slot, add(add(slot, add(mul(vw3, ve3), mul(vw3, vu3b))), mul(t2, vu3c))]),
                        d.infer(
                            "cong",
                            [
                                d.trans(
                                    d.infer("sym", [d.spec(r_dr, vw3, ve3, vu3b)]),
                                    d.infer("cong", [e3b], [slot, mul(vw3, slot)]),
                                    d.spec(r_mc, vw3, t2),
                                )
                            ],
                            [slot, add(add(mul(t2, vpW), slot), mul(t2, vu3c))],
                        ),
                        d.infer("cong", [d.infer("sym", [d.spec(r_dr, t2, vpW, vw3)])], [slot, add(slot, mul(t2, vu3c))]),
                        d.infer("sym", [d.spec(r_dr, t2, add(vpW, vw3), vu3c)]),
                        d.infer("cong", [e3c], [slot, mul(t2, slot)]),
                    )
                    return d.infer("witness", [e_dt], [slack_v, equal(add(add(vpErr, mul(vw3, ve3)), slack_v), mul(t2, vP8_3)), wit3])

                return r.open_many(h3_w, [vu3c], _open_3c)

            return r.open_many(h3_e, [vu3b], _open_3b)

        law3 = close(d, [h3_err, h3_e, h3_w], r.open_many(h3_err, [vu3a], _open_3a), [vpErr, vpW, vw3, ve3, vP8_3])

        body_p1 = pack_conj(d, [law1a, law1b, law2, law3])
        f_p1 = d.lines[body_p1].formula
        c1 = d.infer("intro", [hh, body_p1])
        d.infer("intro", [hr, c1])
        d_p1 = d

        # --- Node 3: `ac1b_join` (prems [0, 1, 2]): `law4, law5` + exact join `60770405...` ---
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hh = d.infer("hyp", [], [f_helpers])
        hp1 = d.infer("hyp", [], [f_p1])
        rp = unpack_subset(d, hr, 10, [0, 1, 2, 4, 5, 6, 8])
        r_assoc, r_comm, r_dr, r_mc, r_ma, r_r1, r_asl = rp[0], rp[1], rp[2], rp[4], rp[5], rp[6], rp[8]
        hp = unpack_subset(d, hh, 5, [0, 1, 3, 4])
        h_cl, h_sm, h_ps, h_ms4 = hp[0], hp[1], hp[3], hp[4]
        p1_u = unpack_subset(d, hp1, 4, [0, 1, 2, 3])
        j_1a, j_1b, j_2, j_3 = p1_u[0], p1_u[1], p1_u[2], p1_u[3]
        r_az = d.infer("addzero")
        r_ad = d.infer("addsucc")
        r_ms = d.infer("mulsucc")
        r_nz = d.infer("succnonzero")
        slot = v(399)

        # Law 4: `c6_end_to_end_strict_scan_to_ordinary_mass`
        vFk, vP2md, vP2p, vP4, vsPos, vsNeg, vTrue, vMass = (
            v(341), v(342), v(343), v(344), v(345), v(346), v(347), v(348),
        )
        vu4a, vu4b, vu4c, vu4d = v(351), v(352), v(353), v(354)
        twoFk = mul(t2, vFk)
        p4p2p = mul(vP4, vP2p)
        p4p2md = mul(vP4, vP2md)
        negTerm = mul(twoFk, vsNeg)
        h4_1 = r.hyp(slack(mul(t4, mul(vFk, vP2md)), vP2p))
        h4_2 = r.hyp(slack(succ(mul(twoFk, vsPos)), add(p4p2p, negTerm)))
        h4_3 = r.hyp(slack(add(vTrue, vsNeg), add(vsPos, mul(t2, p4p2md))))
        h4_4 = r.hyp(slack(vMass, mul(t2, vTrue)))

        def _open_4a(e4a):
            def _open_4b(e4b):
                def _open_4c(e4c):
                    def _open_4d(e4d):
                        wit4 = add(add(mul(vFk, vu4d), mul(twoFk, vu4c)), add(vu4b, mul(vP4, vu4a)))
                        e_4id = d.trans(
                            d.spec(h_ms4, t2, vFk, t2, p4p2md),
                            d.infer("cong", [d.infer("sym", [d.spec(r_ma, vFk, vP4, vP2md)])], [slot, mul(t4, slot)]),
                            d.infer("cong", [d.spec(r_mc, vFk, vP4)], [slot, mul(t4, mul(slot, vP2md))]),
                            d.infer("cong", [d.spec(r_ma, vP4, vFk, vP2md)], [slot, mul(t4, slot)]),
                            d.infer("sym", [d.spec(r_ma, t4, vP4, mul(vFk, vP2md))]),
                            d.infer("cong", [d.spec(r_mc, t4, vP4)], [slot, mul(slot, mul(vFk, vP2md))]),
                            d.spec(r_ma, vP4, t4, mul(vFk, vP2md)),
                        )
                        e_m2t = d.trans(
                            d.infer("sym", [d.spec(r_dr, vFk, vMass, vu4d)]),
                            d.infer("cong", [e4d], [slot, mul(vFk, slot)]),
                            d.infer("sym", [d.spec(r_ma, vFk, t2, vTrue)]),
                            d.infer("cong", [d.spec(r_mc, vFk, t2)], [slot, mul(slot, vTrue)]),
                        )
                        e_true_step = d.trans(
                            d.infer("cong", [d.infer("sym", [d.spec(r_dr, twoFk, vTrue, vsNeg)])], [slot, add(slot, mul(twoFk, vu4c))]),
                            d.infer("sym", [d.spec(r_dr, twoFk, add(vTrue, vsNeg), vu4c)]),
                            d.infer("cong", [e4c], [slot, mul(twoFk, slot)]),
                            d.spec(r_dr, twoFk, vsPos, mul(t2, p4p2md)),
                        )
                        e_p4p2p = d.trans(
                            d.infer("sym", [d.spec(r_dr, vP4, mul(t4, mul(vFk, vP2md)), vu4a)]),
                            d.infer("cong", [e4a], [slot, mul(vP4, slot)]),
                        )
                        tail4 = add(vu4b, mul(vP4, vu4a))
                        fkM = mul(vFk, vMass)
                        fkD = mul(vFk, vu4d)
                        t2c = mul(twoFk, vu4c)
                        # `negTerm + (fkM + ((fkD + t2c) + tail4))`
                        #   -> `negTerm + ((fkM + (fkD + t2c)) + tail4)`
                        #   -> `(negTerm + (fkM + (fkD + t2c))) + tail4`
                        #   -> `(negTerm + ((fkM + fkD) + t2c)) + tail4`
                        #   -> `((negTerm + (fkM + fkD)) + t2c) + tail4`
                        #   -> `(((fkM + fkD) + negTerm) + t2c) + tail4`
                        e_re_big = d.trans(
                            d.infer("cong", [d.infer("sym", [d.spec(r_assoc, fkM, add(fkD, t2c), tail4)])], [slot, add(negTerm, slot)]),
                            d.infer("sym", [d.spec(r_assoc, negTerm, add(fkM, add(fkD, t2c)), tail4)]),
                            d.infer("cong", [d.infer("sym", [d.spec(r_assoc, fkM, fkD, t2c)])], [slot, add(add(negTerm, slot), tail4)]),
                            d.infer("cong", [d.infer("sym", [d.spec(r_assoc, negTerm, add(fkM, fkD), t2c)])], [slot, add(slot, tail4)]),
                            d.infer("cong", [d.spec(r_comm, negTerm, add(fkM, fkD))], [slot, add(add(slot, t2c), tail4)]),
                        )
                        e_pull_s = d.trans(
                            d.infer("cong", [d.spec(r_asl, fkM, wit4)], [slot, add(negTerm, slot)]),
                            d.spec(r_ad, negTerm, add(fkM, wit4)),
                            d.infer("cong", [e_re_big], [slot, succ(slot)]),
                            d.infer("cong", [e_m2t], [slot, succ(add(add(add(slot, negTerm), t2c), tail4))]),
                            d.infer("cong", [e_true_step], [slot, succ(add(slot, tail4))]),
                        )
                        e_fin_sum = d.trans(
                            e_pull_s,
                            d.infer("cong", [d.spec(h_ps, mul(twoFk, vsPos), mul(twoFk, mul(t2, p4p2md)), vu4b, mul(vP4, vu4a))], [slot, succ(slot)]),
                            d.infer("sym", [d.spec(r_asl, add(mul(twoFk, vsPos), vu4b), add(mul(twoFk, mul(t2, p4p2md)), mul(vP4, vu4a)))]),
                            d.infer("cong", [d.infer("sym", [d.spec(r_asl, mul(twoFk, vsPos), vu4b)])], [slot, add(slot, add(mul(twoFk, mul(t2, p4p2md)), mul(vP4, vu4a)))]),
                            d.infer("cong", [e4b], [slot, add(slot, add(mul(twoFk, mul(t2, p4p2md)), mul(vP4, vu4a)))]),
                            d.infer("cong", [e_4id], [slot, add(add(p4p2p, negTerm), add(slot, mul(vP4, vu4a)))]),
                            d.infer("cong", [e_p4p2p], [slot, add(add(p4p2p, negTerm), slot)]),
                            d.infer("cong", [d.spec(r_comm, p4p2p, negTerm)], [slot, add(slot, p4p2p)]),
                            d.spec(r_assoc, negTerm, p4p2p, p4p2p),
                        )
                        e_2x = d.trans(
                            d.spec(r_mc, t2, p4p2p),
                            d.spec(r_ms, p4p2p, t1),
                            d.infer("cong", [d.spec(r_r1, p4p2p)], [slot, add(slot, p4p2p)]),
                        )
                        e_both = d.trans(
                            e_fin_sum,
                            d.infer("cong", [d.infer("sym", [e_2x])], [slot, add(negTerm, slot)]),
                        )
                        e_cancelled = r.apply(
                            d.spec(h_cl, negTerm, add(succ(mul(vFk, vMass)), wit4), mul(t2, p4p2p)),
                            e_both,
                        )
                        return d.infer("witness", [e_cancelled], [slack_v, equal(add(succ(mul(vFk, vMass)), slack_v), mul(t2, p4p2p)), wit4])

                    return r.open_many(h4_4, [vu4d], _open_4d)

                return r.open_many(h4_3, [vu4c], _open_4c)

            return r.open_many(h4_2, [vu4b], _open_4b)

        law4 = close(d, [h4_1, h4_2, h4_3, h4_4], r.open_many(h4_1, [vu4a], _open_4a), [vFk, vP2md, vP2p, vP4, vsPos, vsNeg, vTrue, vMass])

        # Law 5: `c6_ordinary_guard_zero_collapse`
        vFk5, vU5, vM5, vu5a, vu5b, vu5c = v(361), v(362), v(363), v(364), v(365), v(366)
        twoU5 = mul(t2, vU5)
        h5_pos = r.hyp(slack(t1, vM5))
        h5_le = r.hyp(slack(twoU5, vFk5))
        h5_lt = r.hyp(slack(succ(mul(vFk5, vM5)), twoU5))

        def _open_5a(e5a):
            def _open_5b(e5b):
                def _open_5c(e5c):
                    rem5 = add(add(vu5b, mul(vFk5, vu5a)), vu5c)
                    e_re5 = d.trans(
                        d.infer("sym", [d.spec(r_assoc, twoU5, add(vu5b, mul(vFk5, vu5a)), vu5c)]),
                        d.infer("cong", [d.infer("sym", [d.spec(r_assoc, twoU5, vu5b, mul(vFk5, vu5a))])], [slot, add(slot, vu5c)]),
                    )
                    e_c5 = d.trans(
                        d.spec(r_ad, twoU5, rem5),
                        d.infer("cong", [e_re5], [slot, succ(slot)]),
                        d.infer("cong", [e5b], [slot, succ(add(add(slot, mul(vFk5, vu5a)), vu5c))]),
                        d.infer(
                            "cong",
                            [
                                d.trans(
                                    d.infer("cong", [d.infer("sym", [d.spec(r_r1, vFk5)])], [slot, add(slot, mul(vFk5, vu5a))]),
                                    d.infer("sym", [d.spec(r_dr, vFk5, t1, vu5a)]),
                                    d.infer("cong", [e5a], [slot, mul(vFk5, slot)]),
                                )
                            ],
                            [slot, succ(add(slot, vu5c))],
                        ),
                        d.infer("sym", [d.spec(r_asl, mul(vFk5, vM5), vu5c)]),
                        e5c,
                        d.infer("sym", [d.spec(r_az, twoU5)]),
                    )
                    e_s0 = r.apply(d.spec(h_cl, twoU5, succ(rem5), ZERO), e_c5)
                    return d.infer("explode", [e_s0, d.spec(r_nz, rem5)], [("!", equal(ZERO, ZERO))])

                return r.open_many(h5_lt, [vu5c], _open_5c)

            return r.open_many(h5_le, [vu5b], _open_5b)

        law5 = close(
            d, [h5_pos, h5_le],
            d.infer("notintro", [h5_lt, d.infer("reflex", (), (ZERO,)), r.open_many(h5_pos, [vu5a], _open_5a)]),
            [vFk5, vU5, vM5],
        )

        out = r.together([j_1a, j_1b, j_2, j_3, law4, law5])
        f_ac1b = d.lines[out].formula
        c1 = d.infer("intro", [hp1, out])
        c2 = d.infer("intro", [hh, c1])
        d.infer("intro", [hr, c2])
        d_join = d

        return [
            ("ac1b_part1", "AC1b_VarCube_ProdMono_WordEquiv_TapeErr", [0, 1], f_p1, d_p1),
            ("ac1b_join", "AC1b_ScanToMass_Guard_Exact_60770405_Join", [0, 1, 2], f_ac1b, d_join),
        ]

    # =========================================================================
    # E. Modular 2-Node CutDAG Extension for `AD1b` (exact `5c7ebd17...`)
    #    Premise indices: 0 = p28_ring, 1 = p28_helpers
    # =========================================================================
    def build_ad1b_nodes():
        t1 = num_t(1)
        t2 = num_t(2)
        t3 = num_t(3)
        t4 = num_t(4)
        t7 = num_t(7)
        t8 = num_t(8)
        t20 = num_t(20)
        t22 = num_t(22)
        t27 = num_t(27)
        t729 = mul(t27, t27)

        # --- Node 2: `ad1b_part1` (prems [0, 1]): `law1, law2a, law2b, law3` ---
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hh = d.infer("hyp", [], [f_helpers])
        rp = unpack_subset(d, hr, 10, [0, 1, 2, 3, 8, 9])
        r_assoc, r_comm, r_dr, r_dl, r_asl, r_msl = rp[0], rp[1], rp[2], rp[3], rp[8], rp[9]
        hp = unpack_subset(d, hh, 5, [0, 1, 2, 4])
        h_cl, h_sm, h_sr, h_ms4 = hp[0], hp[1], hp[2], hp[4]
        r_ad = d.infer("addsucc")
        slot = v(499)

        # Law 1: `w8_pair_energy_dominates_retained_gap_729`
        veRe, veIm, va1, vb1, vD1 = v(411), v(412), v(413), v(414), v(415)
        vu1a, vu1b, vu1c = v(416), v(417), v(418)
        d27 = mul(t27, vD1)
        h1_re = r.hyp(slack(mul(va1, va1), veRe))
        h1_im = r.hyp(slack(mul(vb1, vb1), veIm))
        h1_27 = r.hyp(slack(d27, va1))

        def _open_1re(ere):
            def _open_1im(eim):
                def _open_127(e27):
                    e_729 = d.spec(h_ms4, t27, t27, vD1, vD1)
                    slackA = add(mul(d27, vu1c), mul(vu1c, va1))
                    e_sqA = d.trans(
                        d.infer("cong", [e_729], [slot, add(slot, slackA)]),
                        d.infer("sym", [d.spec(r_assoc, mul(d27, d27), mul(d27, vu1c), mul(vu1c, va1))]),
                        d.infer(
                            "cong",
                            [d.trans(d.infer("sym", [d.spec(r_dr, d27, d27, vu1c)]), d.infer("cong", [e27], [slot, mul(d27, slot)]))],
                            [slot, add(slot, mul(vu1c, va1))],
                        ),
                        d.infer("sym", [d.spec(r_dl, d27, vu1c, va1)]),
                        d.infer("cong", [e27], [slot, mul(slot, va1)]),
                    )
                    wit1 = add(add(slackA, vu1a), add(mul(vb1, vb1), vu1b))
                    e_tot1 = d.trans(
                        d.infer("sym", [d.spec(r_assoc, mul(t729, mul(vD1, vD1)), add(slackA, vu1a), add(mul(vb1, vb1), vu1b))]),
                        d.infer(
                            "cong",
                            [
                                d.trans(
                                    d.infer("sym", [d.spec(r_assoc, mul(t729, mul(vD1, vD1)), slackA, vu1a)]),
                                    d.infer("cong", [e_sqA], [slot, add(slot, vu1a)]),
                                    ere,
                                )
                            ],
                            [slot, add(slot, add(mul(vb1, vb1), vu1b))],
                        ),
                        d.infer("cong", [eim], [slot, add(veRe, slot)]),
                    )
                    return d.infer("witness", [e_tot1], [slack_v, equal(add(mul(t729, mul(vD1, vD1)), slack_v), add(veRe, veIm)), wit1])

                return r.open_many(h1_27, [vu1c], _open_127)

            return r.open_many(h1_im, [vu1b], _open_1im)

        law1 = close(d, [h1_re, h1_im, h1_27], r.open_many(h1_re, [vu1a], _open_1re), [veRe, veIm, va1, vb1, vD1])

        # Law 2a: `s2a_exponent_schedule`
        ve2, vn2, vq2 = v(421), v(422), v(423)
        h2a = r.hyp(equal(vq2, add(ve2, add(mul(t3, vn2), t22))))
        e_4n = d.infer("sym", [d.spec(r_msl, t3, vn2)])
        e_2a = d.trans(
            d.infer("cong", [h2a], [slot, add(vn2, slot)]),
            d.spec(h_sm, vn2, ve2, add(mul(t3, vn2), t22)),
            d.infer("cong", [d.infer("sym", [d.spec(r_assoc, vn2, mul(t3, vn2), t22)])], [slot, add(ve2, slot)]),
            d.infer("cong", [d.spec(r_comm, vn2, mul(t3, vn2))], [slot, add(ve2, add(slot, t22))]),
            d.infer("cong", [e_4n], [slot, add(ve2, add(slot, t22))]),
        )
        law2a = close(d, [h2a], e_2a, [ve2, vn2, vq2])

        # Law 2b: `s2a_early_floor_44`
        vn2b, vu2b = v(424), v(425)
        h2b = r.hyp(slack(t8, vn2b))

        def _open_2b(e8n):
            wit2b = mul(t3, vu2b)
            e_2b = d.trans(
                d.spec(h_sr, mul(t3, t8), t20, wit2b),
                d.infer("cong", [d.infer("sym", [d.spec(r_dr, t3, t8, vu2b)])], [slot, add(slot, t20)]),
                d.infer("cong", [e8n], [slot, add(mul(t3, slot), t20)]),
            )
            return d.infer("witness", [e_2b], [slack_v, equal(add(add(mul(t3, t8), t20), slack_v), add(mul(t3, vn2b), t20)), wit2b])

        law2b = close(d, [h2b], r.open_many(h2b, [vu2b], _open_2b), [vn2b])

        # Law 3: `s2a_fubini_bin_high_set_7_eighths`
        vdL, vdH, vu3 = v(431), v(432), v(433)
        h3 = r.hyp(slack(succ(mul(t8, vdL)), add(mul(t8, vdH), vdL)))

        def _open_3(e3):
            e_8dL = d.infer("sym", [d.spec(r_msl, t7, vdL)])
            e_re3 = d.trans(
                d.infer("sym", [d.spec(r_assoc, vdL, mul(t7, vdL), vu3)]),
                d.infer("cong", [d.spec(r_comm, vdL, mul(t7, vdL))], [slot, add(slot, vu3)]),
            )
            e_both3 = d.trans(
                d.infer("cong", [d.spec(r_asl, mul(t7, vdL), vu3)], [slot, add(vdL, slot)]),
                d.spec(r_ad, vdL, add(mul(t7, vdL), vu3)),
                d.infer("cong", [e_re3], [slot, succ(slot)]),
                d.infer("cong", [e_8dL], [slot, succ(add(slot, vu3))]),
                d.infer("sym", [d.spec(r_asl, mul(t8, vdL), vu3)]),
                e3,
                d.spec(r_comm, mul(t8, vdH), vdL),
            )
            e_can3 = r.apply(d.spec(h_cl, vdL, add(succ(mul(t7, vdL)), vu3), mul(t8, vdH)), e_both3)
            return d.infer("witness", [e_can3], [slack_v, equal(add(succ(mul(t7, vdL)), slack_v), mul(t8, vdH)), vu3])

        law3 = close(d, [h3], r.open_many(h3, [vu3], _open_3), [vdL, vdH])

        body_p1 = pack_conj(d, [law1, law2a, law2b, law3])
        f_p1 = d.lines[body_p1].formula
        c1 = d.infer("intro", [hh, body_p1])
        d.infer("intro", [hr, c1])
        d_p1 = d

        # --- Node 3: `ad1b_join` (prems [0, 1, 2]): `law4, law5` + exact join `5c7ebd17...` ---
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hh = d.infer("hyp", [], [f_helpers])
        hp1 = d.infer("hyp", [], [f_p1])
        rp = unpack_subset(d, hr, 10, [0, 1, 2, 3, 8])
        r_assoc, r_comm, r_dr, r_dl, r_asl = rp[0], rp[1], rp[2], rp[3], rp[8]
        hp = unpack_subset(d, hh, 5, [0, 3])
        h_cl, h_ps = hp[0], hp[3]
        p1_u = unpack_subset(d, hp1, 4, [0, 1, 2, 3])
        j_1, j_2a, j_2b, j_3 = p1_u[0], p1_u[1], p1_u[2], p1_u[3]
        r_az = d.infer("addzero")
        r_ad = d.infer("addsucc")
        slot = v(499)

        # Law 4: `s2a_two_centre_markov_surviving_area_3_eighths`
        vL4, vH8, vG8, vB8 = v(441), v(442), v(443), v(444)
        vu4a, vu4b, vu4c = v(445), v(446), v(447)
        h4_h = r.hyp(slack(succ(mul(t7, vL4)), vH8))
        h4_b = r.hyp(slack(vB8, mul(t4, vL4)))
        h4_u = r.hyp(slack(vH8, add(vG8, vB8)))

        def _open_4a(e4a):
            def _open_4b(e4b):
                def _open_4c(e4c):
                    wit4 = add(add(vu4a, vu4c), vu4b)
                    e_4plus3 = d.trans(
                        d.spec(r_ad, t4, t2),
                        d.infer("cong", [d.spec(r_ad, t4, t1)], [slot, succ(slot)]),
                        d.infer("cong", [d.spec(r_ad, t4, ZERO)], [slot, succ(succ(slot))]),
                        d.infer("cong", [d.spec(r_az, t4)], [slot, succ(succ(succ(slot)))]),
                    )
                    e_4p3 = d.trans(
                        d.infer("sym", [d.spec(r_dl, t4, t3, vL4)]),
                        d.infer("cong", [e_4plus3], [slot, mul(slot, vL4)]),
                    )
                    e_both4 = d.trans(
                        d.infer("cong", [d.spec(r_asl, mul(t3, vL4), wit4)], [slot, add(mul(t4, vL4), slot)]),
                        d.spec(r_ad, mul(t4, vL4), add(mul(t3, vL4), wit4)),
                        d.infer(
                            "cong",
                            [
                                d.trans(
                                    d.infer("sym", [d.spec(r_assoc, mul(t4, vL4), mul(t3, vL4), wit4)]),
                                    d.infer("cong", [e_4p3], [slot, add(slot, wit4)]),
                                    d.infer("sym", [d.spec(r_assoc, mul(t7, vL4), add(vu4a, vu4c), vu4b)]),
                                    d.infer("cong", [d.infer("sym", [d.spec(r_assoc, mul(t7, vL4), vu4a, vu4c)])], [slot, add(slot, vu4b)]),
                                )
                            ],
                            [slot, succ(slot)],
                        ),
                        d.infer("sym", [d.spec(r_asl, add(add(mul(t7, vL4), vu4a), vu4c), vu4b)]),
                        d.infer("cong", [d.infer("sym", [d.spec(r_asl, add(mul(t7, vL4), vu4a), vu4c)])], [slot, add(slot, vu4b)]),
                        d.infer("cong", [d.infer("sym", [d.spec(r_asl, mul(t7, vL4), vu4a)])], [slot, add(add(slot, vu4c), vu4b)]),
                        d.infer("cong", [e4a], [slot, add(add(slot, vu4c), vu4b)]),
                        d.infer("cong", [e4c], [slot, add(slot, vu4b)]),
                        d.spec(r_assoc, vG8, vB8, vu4b),
                        d.infer("cong", [e4b], [slot, add(vG8, slot)]),
                        d.spec(r_comm, vG8, mul(t4, vL4)),
                    )
                    e_can4 = r.apply(d.spec(h_cl, mul(t4, vL4), add(succ(mul(t3, vL4)), wit4), vG8), e_both4)
                    return d.infer("witness", [e_can4], [slack_v, equal(add(succ(mul(t3, vL4)), slack_v), vG8), wit4])

                return r.open_many(h4_u, [vu4c], _open_4c)

            return r.open_many(h4_b, [vu4b], _open_4b)

        law4 = close(d, [h4_h, h4_b, h4_u], r.open_many(h4_h, [vu4a], _open_4a), [vL4, vH8, vG8, vB8])

        # Law 5: `s2a_two_centre_bad_markov_union`
        vb51, vb52, veps, vL5 = v(451), v(452), v(453), v(454)
        vu5a, vu5b, vu5c = v(455), v(456), v(457)
        h5_1 = r.hyp(slack(vb51, veps))
        h5_2 = r.hyp(slack(vb52, veps))
        h5_4 = r.hyp(slack(mul(t4, veps), vL5))

        def _open_5a(e5a):
            def _open_5b(e5b):
                def _open_5c(e5c):
                    wit5 = add(mul(t2, add(vu5a, vu5b)), vu5c)
                    e_2plus2 = d.trans(
                        d.spec(r_ad, t2, t1),
                        d.infer("cong", [d.spec(r_ad, t2, ZERO)], [slot, succ(slot)]),
                        d.infer("cong", [d.spec(r_az, t2)], [slot, succ(succ(slot))]),
                    )
                    e_2x2e = d.trans(
                        d.spec(r_dr, t2, veps, veps),
                        d.infer("sym", [d.spec(r_dl, t2, t2, veps)]),
                        d.infer("cong", [e_2plus2], [slot, mul(slot, veps)]),
                    )
                    e_5 = d.trans(
                        d.infer("sym", [d.spec(r_assoc, mul(t2, add(vb51, vb52)), mul(t2, add(vu5a, vu5b)), vu5c)]),
                        d.infer(
                            "cong",
                            [
                                d.trans(
                                    d.infer("sym", [d.spec(r_dr, t2, add(vb51, vb52), add(vu5a, vu5b))]),
                                    d.infer("cong", [d.spec(h_ps, vb51, vb52, vu5a, vu5b)], [slot, mul(t2, slot)]),
                                    d.infer("cong", [e5a], [slot, mul(t2, add(slot, add(vb52, vu5b)))]),
                                    d.infer("cong", [e5b], [slot, mul(t2, add(veps, slot))]),
                                    e_2x2e,
                                )
                            ],
                            [slot, add(slot, vu5c)],
                        ),
                        e5c,
                    )
                    return d.infer("witness", [e_5], [slack_v, equal(add(mul(t2, add(vb51, vb52)), slack_v), vL5), wit5])

                return r.open_many(h5_4, [vu5c], _open_5c)

            return r.open_many(h5_2, [vu5b], _open_5b)

        law5 = close(d, [h5_1, h5_2, h5_4], r.open_many(h5_1, [vu5a], _open_5a), [vb51, vb52, veps, vL5])

        out = r.together([j_1, j_2a, j_2b, j_3, law4, law5])
        f_ad1b = d.lines[out].formula
        c1 = d.infer("intro", [hp1, out])
        c2 = d.infer("intro", [hh, c1])
        d.infer("intro", [hr, c2])
        d_join = d

        return [
            ("ad1b_part1", "AD1b_PairEnergy729_ExpSched_Fubini78", [0, 1], f_p1, d_p1),
            ("ad1b_join", "AD1b_Markov38_Union_Exact_5c7ebd17_Join", [0, 1, 2], f_ad1b, d_join),
        ]

    return {
        "ad1a_ded": build_ad1a(),
        "shared_lib": shared_lib,
        "ab1b_nodes": build_ab1b_nodes(),
        "ac1b_nodes": build_ac1b_nodes(),
        "ad1b_nodes": build_ad1b_nodes(),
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
        ("r2_b6_phase28_09e2253e_to_4c3cd63f_seed_joining_splice_receipt.json", "pure_pa_noshadow_cores_AB1a_AB1b"),
        ("r2_b6_phase29_ce1064c1_to_609ed0e6_c6_signed_weight_splice_receipt.json", "pure_pa_noshadow_cores_AC1a_AC1b"),
        ("r2_b6_phase30_9b5a594b_to_8ed4f3ad_s1_barrier_and_s2a_splice_receipt.json", "pure_pa_noshadow_cores_AD1a_AD1b"),
    ]:
        data = json.loads((r2_dir / fn).read_text(encoding="utf-8"))
        for e in data[list_key]:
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
    namespace: str = "ProtocolC.CompiledR2Phase28To30CutDAGsRW",
) -> dict:
    paths = discover_paths()
    r2_dir = paths["r2_b6_cap_rows"]
    sys.path.insert(0, str(r2_dir))

    import prove_b6_all_event_cap_rows as cap
    from tree3_recurrence_proof import encode

    expected = load_expected_receipt_hashes(r2_dir)
    built = build_all_phase28_30_cores(cap)

    core_meta = {
        "ad1a": ("AD1a_noshadow_9b5a594b_to_8ed4f3ad_s1_s2a_and_5new_ports", "monolithic", built["ad1a_ded"]),
        "ab1b": ("AB1b_noshadow_seed_joining_fourier_pixel_store_arith", "cutdag_shared", built["ab1b_nodes"]),
        "ac1b": ("AC1b_noshadow_c6_variation_digit_tape_and_ordinary_mass_arith", "cutdag_shared", built["ac1b_nodes"]),
        "ad1b": ("AD1b_noshadow_w8_pair_energy_and_s2a_fixed_depth_arith", "cutdag_shared", built["ad1b_nodes"]),
    }

    shared_lib = built["shared_lib"]
    needs_shared = any(core_meta[k][1] == "cutdag_shared" for k in selected)

    shared_stats = []
    shared_caps = []
    for nkey, nlabel, prems, ntgt, nded in shared_lib:
        assert audit_ded_noshadow(nded), f"Shadowing in shared node {nkey}"
        assert not nded.lines[-1].assumptions, f"Open assumptions in {nkey}"
        prem_fs = [shared_lib[j][3] for j in prems]
        assert nded.lines[-1].formula == imp_chain_py(prem_fs, ntgt), f"Cut formula mismatch on {nkey}"
        nst = predict_line_stats(nded)
        ncap = nst["cap"] + sum(shared_caps[j] for j in prems) + cut_chain_overhead(prem_fs, ntgt)
        shared_stats.append(nst)
        shared_caps.append(ncap)

    summary: dict = {"selected": selected, "shared_nodes": [], "cores": {}}
    if needs_shared:
        for idx, (nkey, nlabel, prems, ntgt, nded) in enumerate(shared_lib):
            summary["shared_nodes"].append({
                "key": nkey, "label": nlabel, "lines": len(nded.lines),
                "premises": prems, "stats": shared_stats[idx], "cum_cap": shared_caps[idx],
            })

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
            all_nodes = shared_lib + nodes
            concl = all_nodes[-1][3]
            enc = encode(concl)
            sha = hashlib.sha256(enc.encode("ascii")).hexdigest()
            assert sha == exp_sha, f"SHA mismatch on {full_name}: {sha} != {exp_sha}"
            assert len(enc) == exp_len, f"Len mismatch on {full_name}: {len(enc)} != {exp_len}"
            assert tc_ascii_len(concl) == exp_len, f"tc_ascii_len mismatch on {full_name}"

            node_stats = list(shared_stats)
            cum_caps = list(shared_caps)
            start_idx = len(shared_lib)
            own_records = []
            for nkey, nlabel, prems, ntgt, nded in nodes:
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

    pool = LeanAstPool(prefix="r2p28")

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

    out: list[str] = [
        "/-",
        "  Protocol C: Kernel-Compiled Real R2 Phase 28-30 Pure Counted-PA Cores",
        "  (`AD1a`, `AB1b`, `AC1b`, `AD1b`) into Literal `checkDomain`-Certified",
        "  `TargetCalculus.RWProof`s Below `tower 5 < tower 1000`",
        "  ==============================================================================",
        "  Generated by `export_r2_phase28_30_cores_to_lean.py` (untrusted exporter);",
        "  ALL verification executes strictly inside Lean `4.30.0-rc2`'s kernel",
        "  (`Init` + `ProtocolC.*` ONLY — zero Mathlib, zero custom axioms,",
        "  zero hardcoded paths).",
        "",
        "  Every embedded Phase 28-30 core matches its published receipt JSON SHA-256",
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

    if needs_shared:
        out.append("/-! ## Section 2. Shared Zero-Shadowing Pure-PA Semiring & Swap Library -/")
        out.append("")
        for s_idx, node_tuple in enumerate(rendered_shared):
            emit_node_block(*node_tuple, emit_noshadow_bridge=(s_idx == 0))

    sec_num = 3 if needs_shared else 2
    for key in selected:
        vc = validated_cores[key]
        out.append(f"/-! ## Section {sec_num}. Live Kernel-Compiled Phase 28-30 Core `{key.upper()}` (`{vc['full_name']}`, SHA-256 `{vc['sha'][:16]}...`) -/")
        out.append("")
        sec_num += 1
        if vc["kind"] == "monolithic":
            emit_node_block(*rendered_cores[key], emit_full_standalone=True, exp_len=vc["ascii_len"], emit_noshadow_bridge=True)
        else:
            rnodes = rendered_cores[key]
            for r_idx, node_tuple in enumerate(rnodes):
                emit_node_block(*node_tuple, emit_noshadow_bridge=(r_idx + 1 == len(rnodes)))

            full_rendered = rendered_shared + rnodes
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
        description="Export R2 Phase 28-30 pure-PA cores (AD1a, AB1b, AC1b, AD1b) to kernel-checked Lean 4."
    )
    parser.add_argument(
        "--cores",
        nargs="+",
        default=["ad1a", "ab1b", "ac1b", "ad1b"],
        choices=["ad1a", "ab1b", "ac1b", "ad1b"],
        help="Subset of Phase 28-30 cores to export (default: ad1a ab1b ac1b ad1b).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Output Lean file path (default: ProtocolC/CompiledR2Phase28To30CutDAGsRW.lean).",
    )
    parser.add_argument(
        "--namespace",
        type=str,
        default="ProtocolC.CompiledR2Phase28To30CutDAGsRW",
        help="Target Lean namespace (default: ProtocolC.CompiledR2Phase28To30CutDAGsRW).",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Build and verify all SHA-256s/stats in Python without writing Lean output.",
    )
    args = parser.parse_args()
    paths = discover_paths()
    out_path = args.out or (paths["protocol_c_lean"] / "ProtocolC" / "CompiledR2Phase28To30CutDAGsRW.lean")
    summary = export_all(args.cores, out_path, dry_run=args.dry_run, namespace=args.namespace)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
