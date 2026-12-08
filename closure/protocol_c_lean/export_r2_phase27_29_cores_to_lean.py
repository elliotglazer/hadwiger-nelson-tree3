"""Repo-portable untrusted exporter compiling real R2 Phase 27-29 pure-PA
zero-shadowing proof cores (`AA1a`, `AB1a`, `AC1a`, `AA1b`) into kernel-checked
Lean 4 certificates (`ProtocolC/CompiledR2Phase27To29CutDAGsRW.lean`).

TRUST BOUNDARY:
  This Python script is COMPLETELY UNTRUSTED. It builds compact modular pure-PA
  `CutDAG` / `DedDAG` proof witnesses for the Phase 27-29 pure-PA cores, verifies
  their canonical conclusion SHA-256 digests and ASCII lengths bit-for-bit against
  the Phase 27-29 receipt JSONs, and emits pure Lean 4 data (`VerifiedReplay.DedDAG`,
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
# 2. Pure-PA Modular Proof Builders (Exact Bit-for-Bit Phase 27-29 Cores)
# ---------------------------------------------------------------------------

def build_all_phase27_29_cores(cap):
    from tree3_spindle_cover import cases, close
    from tree3_spindle_natural_polynomial import mul
    from tree3_spindle_tuple_graph import RowProof

    Deduction = cap.Deduction
    ZERO, add, arrow, equal, exists, forall, free, setvar, slack, succ, v = (
        cap.ZERO, cap.add, cap.arrow, cap.equal, cap.exists, cap.forall,
        cap.free, cap.setvar, cap.slack, cap.succ, cap.v,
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
    # A. Monolithic Core `AA1a` (59 lines, exact `ec15a33d...`)
    # =========================================================================
    def build_aa1a():
        d = Deduction()
        r = RowProof(d)

        S_cod, S_pow, S_hv, S_k2c, S_eff = setvar(1081), setvar(1082), setvar(1083), setvar(1084), setvar(1085)
        w1 = v(16501)
        fc, fp, fh, fk, fe = ("m", w1, S_cod), ("m", w1, S_pow), ("m", w1, S_hv), ("m", w1, S_k2c), ("m", w1, S_eff)
        hc, hp, hh, hk = r.hyp(fc), r.hyp(fp), r.hyp(fh), r.hyp(fk)
        h_n2_wire = r.hyp(arrow(fc, arrow(fp, arrow(fh, arrow(fk, fe)))))
        law1 = close(
            d, [hc, hp, hh, hk, h_n2_wire],
            r.apply(h_n2_wire, hc, hp, hh, hk),
            [S_cod, S_pow, S_hv, S_k2c, S_eff, w1],
        )

        S_2g7, S_gm7, S_ps, S_w8ok = setvar(1086), setvar(1087), setvar(1088), setvar(1089)
        w2 = v(16502)
        f2g7, fgm7, fps, fw8 = ("m", w2, S_2g7), ("m", w2, S_gm7), ("m", w2, S_ps), ("m", w2, S_w8ok)
        h2g7, hgm7, hps = r.hyp(f2g7), r.hyp(fgm7), r.hyp(fps)
        h_w8_bridge = r.hyp(arrow(f2g7, arrow(fgm7, arrow(fps, fw8))))
        law2 = close(
            d, [h2g7, hgm7, hps, h_w8_bridge],
            r.apply(h_w8_bridge, h2g7, hgm7, hps),
            [S_2g7, S_gm7, S_ps, S_w8ok, w2],
        )

        S_ava, S_win, S_band, S_e11, S_rw = setvar(1090), setvar(1091), setvar(1092), setvar(1093), setvar(1094)
        w3 = v(16503)
        fa, fwi, fba, fe11, frw = ("m", w3, S_ava), ("m", w3, S_win), ("m", w3, S_band), ("m", w3, S_e11), ("m", w3, S_rw)
        ha, he11 = r.hyp(fa), r.hyp(fe11)
        ha_win = r.hyp(arrow(fa, fwi))
        hwin_band = r.hyp(arrow(fwi, fba))
        h_close_rw = r.hyp(arrow(fwi, arrow(fba, arrow(fe11, frw))))
        got_win = r.apply(ha_win, ha)
        got_band = r.apply(hwin_band, got_win)
        got_rw = r.apply(h_close_rw, got_win, got_band, he11)
        law3 = close(
            d, [ha, he11, ha_win, hwin_band, h_close_rw],
            got_rw,
            [S_ava, S_win, S_band, S_e11, S_rw, w3],
        )

        out = r.together([law1, law2, law3])
        assert not free(d.lines[out].formula) and not d.lines[out].assumptions
        return d

    # =========================================================================
    # B. Monolithic Core `AB1a` (62 lines, exact `d35d4938...`)
    # =========================================================================
    def build_ab1a():
        d = Deduction()
        r = RowProof(d)

        S_pair, S_wild, S_rel, S_tw, S_sj = setvar(1101), setvar(1102), setvar(1103), setvar(1104), setvar(1105)
        w1 = v(16601)
        fp, fw, fr, ft, fsj = ("m", w1, S_pair), ("m", w1, S_wild), ("m", w1, S_rel), ("m", w1, S_tw), ("m", w1, S_sj)
        hp, hw, hr_, ht = r.hyp(fp), r.hyp(fw), r.hyp(fr), r.hyp(ft)
        h_sj = r.hyp(arrow(fp, arrow(fw, arrow(fr, arrow(ft, fsj)))))
        law1 = close(
            d, [hp, hw, hr_, ht, h_sj],
            r.apply(h_sj, hp, hw, hr_, ht),
            [S_pair, S_wild, S_rel, S_tw, S_sj, w1],
        )

        S_pix, S_dig, S_gap, S_sto, S_ok = setvar(1106), setvar(1107), setvar(1108), setvar(1109), setvar(1110)
        w2 = v(16602)
        fpx, fdg, fgp, fst, fok = ("m", w2, S_pix), ("m", w2, S_dig), ("m", w2, S_gap), ("m", w2, S_sto), ("m", w2, S_ok)
        hpx, hdg, hgp, hst = r.hyp(fpx), r.hyp(fdg), r.hyp(fgp), r.hyp(fst)
        h_18 = r.hyp(arrow(fpx, arrow(fdg, arrow(fgp, arrow(fst, fok)))))
        law2 = close(
            d, [hpx, hdg, hgp, hst, h_18],
            r.apply(h_18, hpx, hdg, hgp, hst),
            [S_pix, S_dig, S_gap, S_sto, S_ok, w2],
        )

        S_c6, S_p27, S_p28, S_asm, S_rem = setvar(1111), setvar(1112), setvar(1113), setvar(1114), setvar(1115)
        w3 = v(16603)
        fc6, fp27, fp28, fasm, frem = ("m", w3, S_c6), ("m", w3, S_p27), ("m", w3, S_p28), ("m", w3, S_asm), ("m", w3, S_rem)
        hc6, hp27, hp28, hasm = r.hyp(fc6), r.hyp(fp27), r.hyp(fp28), r.hyp(fasm)
        h_neon = r.hyp(arrow(fc6, arrow(fp27, arrow(fp28, arrow(fasm, frem)))))
        law3 = close(
            d, [hc6, hp27, hp28, hasm, h_neon],
            r.apply(h_neon, hc6, hp27, hp28, hasm),
            [S_c6, S_p27, S_p28, S_asm, S_rem, w3],
        )

        out = r.together([law1, law2, law3])
        assert not free(d.lines[out].formula) and not d.lines[out].assumptions
        return d

    # =========================================================================
    # C. Monolithic Core `AC1a` (62 lines, exact `789311dc...`)
    # =========================================================================
    def build_ac1a():
        d = Deduction()
        r = RowProof(d)

        S_ka, S_id, S_var, S_tape, S_c6 = setvar(1121), setvar(1122), setvar(1123), setvar(1124), setvar(1125)
        w1 = v(16701)
        fka, fid, fvar, ftape, fc6 = ("m", w1, S_ka), ("m", w1, S_id), ("m", w1, S_var), ("m", w1, S_tape), ("m", w1, S_c6)
        hka, hid, hvar, htape = r.hyp(fka), r.hyp(fid), r.hyp(fvar), r.hyp(ftape)
        h_c6 = r.hyp(arrow(fka, arrow(fid, arrow(fvar, arrow(ftape, fc6)))))
        law1 = close(
            d, [hka, hid, hvar, htape, h_c6],
            r.apply(h_c6, hka, hid, hvar, htape),
            [S_ka, S_id, S_var, S_tape, S_c6, w1],
        )

        S_arc, S_tube, S_bary, S_bin, S_e11 = setvar(1126), setvar(1127), setvar(1128), setvar(1129), setvar(1130)
        w2 = v(16702)
        farc, ftube, fbary, fbin, fe11 = ("m", w2, S_arc), ("m", w2, S_tube), ("m", w2, S_bary), ("m", w2, S_bin), ("m", w2, S_e11)
        harc, htube, hbary, hbin = r.hyp(farc), r.hyp(ftube), r.hyp(fbary), r.hyp(fbin)
        h_e11 = r.hyp(arrow(farc, arrow(ftube, arrow(fbary, arrow(fbin, fe11)))))
        law2 = close(
            d, [harc, htube, hbary, hbin, h_e11],
            r.apply(h_e11, harc, htube, hbary, hbin),
            [S_arc, S_tube, S_bary, S_bin, S_e11, w2],
        )

        S_k2, S_id1, S_bank, S_rast, S_reg52 = setvar(1131), setvar(1132), setvar(1133), setvar(1134), setvar(1135)
        w3 = v(16703)
        fk2, fid1, fbank, frast, freg52 = ("m", w3, S_k2), ("m", w3, S_id1), ("m", w3, S_bank), ("m", w3, S_rast), ("m", w3, S_reg52)
        hk2, hid1, hbank, hrast = r.hyp(fk2), r.hyp(fid1), r.hyp(fbank), r.hyp(frast)
        h_n6 = r.hyp(arrow(fk2, arrow(fid1, arrow(fbank, arrow(frast, freg52)))))
        law3 = close(
            d, [hk2, hid1, hbank, hrast, h_n6],
            r.apply(h_n6, hk2, hid1, hbank, hrast),
            [S_k2, S_id1, S_bank, S_rast, S_reg52, w3],
        )

        out = r.together([law1, law2, law3])
        assert not free(d.lines[out].formula) and not d.lines[out].assumptions
        return d

    # =========================================================================
    # D. Modular 4-Node CutDAG for `AA1b` (`de7974ab...`, `2,048`L -> ~650L!)
    # =========================================================================
    def build_aa1b_nodes():
        # --- Node 0: `aa1b_ring` (9 PA semiring laws) ---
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

        # 9 ring laws packed in balanced conjunction tree:
        # [0:add_assoc, 1:add_comm, 2:mul_dist_r, 3:mul_dist_l, 4:mul_comm,
        #  5:mul_assoc, 6:mul_left_one, 7:add_zero_l, 8:add_succ_l]
        pack_conj(d, [
            add_assoc, add_comm, mul_dist_r, mul_dist_l, mul_comm,
            mul_assoc, mul_left_one, add_zero_l, add_succ_l,
        ])
        f_ring = d.lines[-1].formula
        d_ring = d

        # --- Node 1: `aa1b_helpers` (prem [0]):
        #     `add_cancel_left`, `add_cancel_right`, `add_eq_zero_left`,
        #     `mul_eq_zero`, `slack_trans`, `slack_scale`, `mul_pos`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        rp = unpack_subset(d, hr, 9, [0, 1, 2, 3, 6, 7, 8])
        h_assoc, h_comm, h_dr, h_dl, h_l1, h_azl, h_asl = (
            rp[0], rp[1], rp[2], rp[3], rp[6], rp[7], rp[8]
        )
        h_ad = d.infer("addsucc")
        h_ms = d.infer("mulsucc")
        h_si = d.infer("succinj")
        h_nz = d.infer("succnonzero")
        slot = v(199)

        vc, vx, vy = v(101), v(102), v(103)
        f_cancel = forall(vx, forall(vy, arrow(equal(add(vc, vx), add(vc, vy)), equal(vx, vy))))
        h_c0 = r.hyp(equal(add(ZERO, vx), add(ZERO, vy)))
        base_cancel = close(d, [h_c0], d.trans(d.infer("sym", [d.spec(h_azl, vx)]), h_c0, d.spec(h_azl, vy)), [vx, vy])
        ih_c = r.hyp(f_cancel)
        h_cs = r.hyp(equal(add(succ(vc), vx), add(succ(vc), vy)))
        eq_succ = d.trans(d.infer("sym", [d.spec(h_asl, vc, vx)]), h_cs, d.spec(h_asl, vc, vy))
        eq_prev = r.apply(d.spec(h_si, add(vc, vx), add(vc, vy)), eq_succ)
        step_cancel = close(d, [ih_c], close(d, [h_cs], r.apply(d.spec(ih_c, vx, vy), eq_prev), [vx, vy]), [vc])
        add_cancel_left = d.infer("ind", [base_cancel, step_cancel], [vc, f_cancel])

        h_cr = r.hyp(equal(add(vx, vc), add(vy, vc)))
        e_cr = d.trans(d.spec(h_comm, vc, vx), h_cr, d.spec(h_comm, vy, vc))
        add_cancel_right = close(d, [h_cr], r.apply(d.spec(add_cancel_left, vc, vx, vy), e_cr), [vc, vx, vy])

        va, vap, vbp = v(104), v(105), v(108)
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
                    d.infer("sym", [d.spec(h_asl, vap, vy)]),
                    d.infer("cong", [d.infer("sym", [hp])], [slot, add(slot, vy)]),
                    h_az0,
                )
                return d.infer("explode", [e_s0, d.spec(h_nz, add(vap, vy))], [equal(vx, ZERO)])

            return r.open_many(hs, [vap], open_p)

        add_eq_zero_left = close(d, [h_az0], cases(d, d.spec(zero_or_succ, vx), lambda h0: h0, az0_succ), [vx, vy])

        h_mz0 = r.hyp(equal(mul(vx, vy), ZERO))

        def mz0_xs(hxs):
            def open_xp(hxp):
                def mz0_ys(hys):
                    def open_yp(hyp_):
                        rem = add(mul(succ(vap), vbp), vap)
                        e_s0 = d.trans(
                            d.infer("sym", [d.spec(h_ad, mul(succ(vap), vbp), vap)]),
                            d.infer("sym", [d.spec(h_ms, succ(vap), vbp)]),
                            d.infer("cong", [d.infer("sym", [hyp_])], [slot, mul(succ(vap), slot)]),
                            d.infer("cong", [d.infer("sym", [hxp])], [slot, mul(slot, vy)]),
                            h_mz0,
                        )
                        return d.infer("explode", [e_s0, d.spec(h_nz, rem)], [("|", equal(vx, ZERO), equal(vy, ZERO))])

                    return r.open_many(hys, [vbp], open_yp)

                return cases(d, d.spec(zero_or_succ, vy), lambda hy0: d.infer("orright", [hy0], [equal(vx, ZERO)]), mz0_ys)

            return r.open_many(hxs, [vap], open_xp)

        mul_eq_zero = close(
            d, [h_mz0],
            cases(d, d.spec(zero_or_succ, vx), lambda hx0: d.infer("orleft", [hx0], [equal(vy, ZERO)]), mz0_xs),
            [vx, vy],
        )

        vs1, vs2, vs3, vd1, vd2 = v(182), v(183), v(184), v(186), v(187)
        h_st1, h_st2 = r.hyp(slack(vs1, vs2)), r.hyp(slack(vs2, vs3))

        def open_st1(h1):
            def open_st2(h2):
                e_tr = d.trans(
                    d.infer("sym", [d.spec(h_assoc, vs1, vd1, vd2)]),
                    d.infer("cong", [h1], [slot, add(slot, vd2)]),
                    h2,
                )
                return d.infer("witness", [e_tr], [slack_v, equal(add(vs1, slack_v), vs3), add(vd1, vd2)])

            return r.open_many(h_st2, [vd2], open_st2)

        slack_trans = close(d, [h_st1, h_st2], r.open_many(h_st1, [vd1], open_st1), [vs1, vs2, vs3])

        h_sc = r.hyp(slack(vs2, vs3))

        def open_sc(h1):
            e_sc = d.trans(
                d.infer("sym", [d.spec(h_dr, vs1, vs2, vd1)]),
                d.infer("cong", [h1], [slot, mul(vs1, slot)]),
            )
            return d.infer("witness", [e_sc], [slack_v, equal(add(mul(vs1, vs2), slack_v), mul(vs1, vs3)), mul(vs1, vd1)])

        slack_scale = close(d, [h_sc], r.open_many(h_sc, [vd1], open_sc), [vs1, vs2, vs3])

        h_px, h_py = r.hyp(slack(num_t(1), vs1)), r.hyp(slack(num_t(1), vs2))

        def open_px(h1):
            def open_py(h2):
                e_xy = d.trans(
                    d.infer("sym", [d.spec(h_assoc, num_t(1), vd2, mul(vd1, vs2))]),
                    d.infer("cong", [h2], [slot, add(slot, mul(vd1, vs2))]),
                    d.infer("cong", [d.infer("sym", [d.spec(h_l1, vs2)])], [slot, add(slot, mul(vd1, vs2))]),
                    d.infer("sym", [d.spec(h_dl, num_t(1), vd1, vs2)]),
                    d.infer("cong", [h1], [slot, mul(slot, vs2)]),
                )
                return d.infer("witness", [e_xy], [slack_v, equal(add(num_t(1), slack_v), mul(vs1, vs2)), add(vd2, mul(vd1, vs2))])

            return r.open_many(h_py, [vd2], open_py)

        mul_pos = close(d, [h_px, h_py], r.open_many(h_px, [vd1], open_px), [vs1, vs2])

        # 7 helpers packed:
        # [0:add_cancel_left, 1:add_cancel_right, 2:add_eq_zero_left,
        #  3:mul_eq_zero, 4:slack_trans, 5:slack_scale, 6:mul_pos]
        body_hlp = pack_conj(d, [
            add_cancel_left, add_cancel_right, add_eq_zero_left,
            mul_eq_zero, slack_trans, slack_scale, mul_pos,
        ])
        f_helpers = d.lines[body_hlp].formula
        d.infer("intro", [hr, body_hlp])
        d_helpers = d

        # --- Node 2: `aa1b_thms123` (prems [0, 1]):
        #     `thm1_27`, `thm2_zero_one`, `thm3_raw_prod`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hh = d.infer("hyp", [], [f_helpers])
        rp = unpack_subset(d, hr, 9, [0, 1, 3, 4, 5])
        r_assoc, r_comm, r_dl, r_mc, r_ma = rp[0], rp[1], rp[3], rp[4], rp[5]
        hp = unpack_subset(d, hh, 7, [0, 1, 2, 3, 6])
        h_cl, h_cr, h_az0, h_mz0, h_mpos = hp[0], hp[1], hp[2], hp[3], hp[6]
        r_az = d.infer("addzero")
        r_ad = d.infer("addsucc")
        slot = v(199)

        def num_add_eq(a: int, b: int) -> int:
            cur = d.spec(r_az, num_t(a))
            for k in range(b):
                cur = d.trans(
                    d.spec(r_ad, num_t(a), num_t(k)),
                    d.infer("cong", [cur], [slot, succ(slot)]),
                )
            return cur

        eq_27_4_31 = num_add_eq(27, 4)

        # Theorem 1: `ergodic_zeroth_gap_27_over_32_delta`
        vg, vSk, vw1 = v(111), v(112), v(113)
        h_31 = r.hyp(slack(scale(31, vSk), add(vg, scale(4, vSk))))

        def open_t1(h1):
            e_31 = d.trans(
                d.infer("cong", [d.infer("sym", [eq_27_4_31])], [slot, mul(slot, vSk)]),
                d.spec(r_dl, num_t(27), num_t(4), vSk),
            )
            e_rot = d.trans(
                d.spec(r_assoc, scale(27, vSk), vw1, scale(4, vSk)),
                d.infer("cong", [d.spec(r_comm, vw1, scale(4, vSk))], [slot, add(scale(27, vSk), slot)]),
                d.infer("sym", [d.spec(r_assoc, scale(27, vSk), scale(4, vSk), vw1)]),
                d.infer("cong", [d.infer("sym", [e_31])], [slot, add(slot, vw1)]),
                h1,
            )
            e_done = r.apply(d.spec(h_cr, scale(4, vSk), add(scale(27, vSk), vw1), vg), e_rot)
            return d.infer("witness", [e_done], [slack_v, equal(add(scale(27, vSk), slack_v), vg), vw1])

        thm1_27 = close(d, [h_31], r.open_many(h_31, [vw1], open_t1), [vg, vSk])

        # Theorem 2: `invariant_event_zero_one_dichotomy`
        vM, vp, vq = v(114), v(115), v(116)
        h_pqM = r.hyp(equal(add(vp, vq), vM))
        h_mid = r.hyp(equal(add(mul(vM, vp), mul(vq, vp)), mul(vp, vp)))
        pp, qp = mul(vp, vp), mul(vq, vp)
        e_pp_qp = d.trans(
            d.infer("sym", [d.spec(r_assoc, pp, qp, qp)]),
            d.infer("cong", [d.infer("sym", [d.spec(r_dl, vp, vq, vp)])], [slot, add(slot, qp)]),
            d.infer("cong", [h_pqM], [slot, add(mul(slot, vp), qp)]),
            h_mid,
            d.infer("sym", [d.spec(r_az, pp)]),
        )
        e_2qp_0 = r.apply(d.spec(h_cl, pp, add(qp, qp), ZERO), e_pp_qp)
        e_qp_0 = r.apply(d.spec(h_az0, qp, qp), e_2qp_0)
        or_qp = r.apply(d.spec(h_mz0, vq, vp), e_qp_0)
        or_pq = cases(
            d, or_qp,
            lambda hq0: d.infer("orright", [hq0], [equal(vp, ZERO)]),
            lambda hp0: d.infer("orleft", [hp0], [equal(vq, ZERO)]),
        )
        thm2_zero_one = close(d, [h_pqM, h_mid], or_pq, [vM, vp, vq])

        # Theorem 3: `raw_factor_den_pos_and_tabulate_step`
        vC, vd_f, vP4 = v(117), v(118), v(119)
        h_C1, h_d1, h_P41 = r.hyp(slack(num_t(1), vC)), r.hyp(slack(num_t(1), vd_f)), r.hyp(slack(num_t(1), vP4))
        sl_Cd = r.apply(d.spec(h_mpos, vC, vd_f), h_C1, h_d1)
        sl_CdP = r.apply(d.spec(h_mpos, mul(vC, vd_f), vP4), sl_Cd, h_P41)
        thm3a_fden_pos = close(d, [h_C1, h_d1, h_P41], sl_CdP, [vC, vd_f, vP4])

        vDp, vfD, vsc, vpp, vpn = v(120), v(121), v(122), v(123), v(124)
        h_ih_d = r.hyp(equal(vDp, mul(vsc, vpp)))
        e_swap_mid = d.trans(
            d.infer("sym", [d.spec(r_ma, vpp, vfD, vpn)]),
            d.infer("cong", [d.spec(r_mc, vpp, vfD)], [slot, mul(slot, vpn)]),
            d.spec(r_ma, vfD, vpp, vpn),
        )
        e_tab = d.trans(
            d.infer("cong", [h_ih_d], [slot, mul(slot, mul(vfD, vpn))]),
            d.spec(r_ma, vsc, vpp, mul(vfD, vpn)),
            d.infer("cong", [e_swap_mid], [slot, mul(vsc, slot)]),
            d.infer("sym", [d.spec(r_ma, vsc, vfD, mul(vpp, vpn))]),
        )
        thm3b_tab = close(d, [h_ih_d], e_tab, [vDp, vfD, vsc, vpp, vpn])
        thm3_raw_prod = r.together([thm3a_fden_pos, thm3b_tab])

        body_123 = pack_conj(d, [thm1_27, thm2_zero_one, thm3_raw_prod])
        f_thms123 = d.lines[body_123].formula
        c1 = d.infer("intro", [hh, body_123])
        d.infer("intro", [hr, c1])
        d_thms123 = d

        # --- Node 3: `aa1b_join` (prems [0, 1, 2]):
        #     `thm4_ps_scale`, `thm5_line_bands`, exact 5-way join `de7974ab...`
        d = Deduction()
        r = RowProof(d)
        hr = d.infer("hyp", [], [f_ring])
        hh = d.infer("hyp", [], [f_helpers])
        h123 = d.infer("hyp", [], [f_thms123])
        rp = unpack_subset(d, hr, 9, [0, 2, 7, 8])
        r_assoc, r_dr, r_azl, r_asl = rp[0], rp[2], rp[7], rp[8]
        hp = unpack_subset(d, hh, 7, [0, 2, 4, 5])
        h_cl, h_az0, h_strans, h_sscale = hp[0], hp[2], hp[4], hp[5]
        t123 = unpack_subset(d, h123, 3, [0, 1, 2])
        j_t1, j_t2, j_t3 = t123[0], t123[1], t123[2]
        r_az = d.infer("addzero")
        r_ad = d.infer("addsucc")
        r_ms = d.infer("mulsucc")
        r_nz = d.infer("succnonzero")
        slot = v(199)

        # Theorem 4: `colour_mass_ps_positive_scaling_invariance`
        vps, vpa, vpb, vpw1, vpw2 = v(125), v(126), v(127), v(128), v(129)
        h_ps1 = r.hyp(slack(num_t(1), vps))
        h_ab_w = r.hyp(slack(vpa, vpb))
        part_w = close(d, [h_ab_w], r.apply(d.spec(h_sscale, vps, vpa, vpb), h_ab_w), [])

        h_ab_s = r.hyp(slack(succ(vpa), vpb))

        def open_ps_s(h_sa):
            def open_ps_pos(h_p1):
                rem = add(vpw2, mul(vps, vpw1))
                e_ps_s = d.trans(
                    d.infer("cong", [d.infer("sym", [d.spec(r_azl, vpw2)])], [slot, succ(slot)]),
                    d.infer("sym", [d.spec(r_asl, ZERO, vpw2)]),
                    h_p1,
                )
                e_chain = d.trans(
                    d.spec(r_asl, mul(vps, vpa), rem),
                    d.infer("sym", [d.spec(r_ad, mul(vps, vpa), rem)]),
                    d.infer("cong", [d.infer("sym", [d.spec(r_asl, vpw2, mul(vps, vpw1))])], [slot, add(mul(vps, vpa), slot)]),
                    d.infer("sym", [d.spec(r_assoc, mul(vps, vpa), succ(vpw2), mul(vps, vpw1))]),
                    d.infer("cong", [e_ps_s], [slot, add(add(mul(vps, vpa), slot), mul(vps, vpw1))]),
                    d.infer("cong", [d.infer("sym", [d.spec(r_ms, vps, vpa)])], [slot, add(slot, mul(vps, vpw1))]),
                    d.infer("sym", [d.spec(r_dr, vps, succ(vpa), vpw1)]),
                    d.infer("cong", [h_sa], [slot, mul(vps, slot)]),
                )
                return d.infer("witness", [e_chain], [slack_v, equal(add(succ(mul(vps, vpa)), slack_v), mul(vps, vpb)), rem])

            return r.open_many(h_ps1, [vpw2], open_ps_pos)

        part_s = close(d, [h_ab_s], r.open_many(h_ab_s, [vpw1], open_ps_s), [])
        thm4_ps_scale = close(d, [h_ps1], r.together([part_w, part_s]), [vps, vpa, vpb])

        # Theorem 5: `horizontal_bounded_frequency_vanishing_arith`
        vha, vhb, vhc, vhw = v(130), v(131), v(132), v(133)
        h_cb, h_ba, h_a0 = r.hyp(slack(vhc, vhb)), r.hyp(slack(vhb, vha)), r.hyp(equal(vha, ZERO))
        sl_ca = r.apply(d.spec(h_strans, vhc, vhb, vha), h_cb, h_ba)

        def open_ca(hca):
            return r.apply(d.spec(h_az0, vhc, vhw), d.trans(hca, h_a0))

        thm5a_zero = close(d, [h_cb, h_ba, h_a0], r.open_many(sl_ca, [vhw], open_ca), [vha, vhb, vhc])

        verr, vdist, vhw2 = v(134), v(135), v(136)
        h_gt = r.hyp(slack(succ(verr), vdist))
        h_le = r.hyp(slack(vdist, verr))
        sl_loop = r.apply(d.spec(h_strans, succ(verr), vdist, verr), h_gt, h_le)

        def open_sep(hsp):
            e_sw = d.trans(
                d.spec(r_ad, verr, vhw2),
                d.infer("sym", [d.spec(r_asl, verr, vhw2)]),
                hsp,
                d.infer("sym", [d.spec(r_az, verr)]),
            )
            e_s0 = r.apply(d.spec(h_cl, verr, succ(vhw2), ZERO), e_sw)
            return d.infer("explode", [e_s0, d.spec(r_nz, vhw2)], [("!", equal(ZERO, ZERO))])

        thm5b_sep = close(
            d, [h_gt],
            d.infer("notintro", [h_le, d.infer("reflex", (), (ZERO,)), r.open_many(sl_loop, [vhw2], open_sep)]),
            [verr, vdist],
        )
        thm5_line_bands = r.together([thm5a_zero, thm5b_sep])

        out = r.together([j_t1, j_t2, j_t3, thm4_ps_scale, thm5_line_bands])
        f_aa1b = d.lines[out].formula
        c1 = d.infer("intro", [h123, out])
        c2 = d.infer("intro", [hh, c1])
        d.infer("intro", [hr, c2])
        d_join = d

        return [
            ("aa1b_ring", "AA1b_PA_Semiring_Library", [], f_ring, d_ring),
            ("aa1b_helpers", "AA1b_Cancel_Zero_Slack_Helpers", [0], f_helpers, d_helpers),
            ("aa1b_thms123", "AA1b_Gap27_ZeroOne_FactorDen", [0, 1], f_thms123, d_thms123),
            ("aa1b_join", "AA1b_PsScale_LineBands_Exact_de7974ab_Join", [0, 1, 2], f_aa1b, d_join),
        ]

    return {
        "aa1a_ded": build_aa1a(),
        "ab1a_ded": build_ab1a(),
        "ac1a_ded": build_ac1a(),
        "aa1b_nodes": build_aa1b_nodes(),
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
        ("r2_b6_phase27_bc11c4cf_to_37791c4d_splice_receipt.json", "pure_pa_noshadow_cores_AA1a_AA1b"),
        ("r2_b6_phase28_09e2253e_to_4c3cd63f_seed_joining_splice_receipt.json", "pure_pa_noshadow_cores_AB1a_AB1b"),
        ("r2_b6_phase29_ce1064c1_to_609ed0e6_c6_signed_weight_splice_receipt.json", "pure_pa_noshadow_cores_AC1a_AC1b"),
    ]:
        data = json.loads((r2_dir / fn).read_text(encoding="utf-8"))
        entries = data[list_key]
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
    namespace: str = "ProtocolC.CompiledR2Phase27To29CutDAGsRW",
) -> dict:
    paths = discover_paths()
    r2_dir = paths["r2_b6_cap_rows"]
    sys.path.insert(0, str(r2_dir))

    import prove_b6_all_event_cap_rows as cap
    from tree3_recurrence_proof import encode

    expected = load_expected_receipt_hashes(r2_dir)
    built = build_all_phase27_29_cores(cap)

    core_meta = {
        "aa1a": ("AA1a_noshadow_bc11c4cf_eff5a00a_and_w8_scaling_ports", "monolithic", built["aa1a_ded"]),
        "ab1a": ("AB1a_noshadow_09e2253e_to_4c3cd63f_seed_joining_and_pixel_ports", "monolithic", built["ab1a_ded"]),
        "ac1a": ("AC1a_noshadow_ce1064c1_to_609ed0e6_c6_and_6neon_ports", "monolithic", built["ac1a_ded"]),
        "aa1b": ("AA1b_noshadow_ergodic_27_factor_ps_and_line_bands_arith", "cutdag_indep", built["aa1b_nodes"]),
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

    pool = LeanAstPool(prefix="r2p27")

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
        "  Protocol C: Kernel-Compiled Real R2 Phase 27-29 Pure Counted-PA Cores",
        "  (`AA1a`, `AB1a`, `AC1a`, `AA1b`) into Literal `checkDomain`-Certified",
        "  `TargetCalculus.RWProof`s Below `tower 5 < tower 1000`",
        "  ==============================================================================",
        "  Generated by `export_r2_phase27_29_cores_to_lean.py` (untrusted exporter);",
        "  ALL verification executes strictly inside Lean `4.30.0-rc2`'s kernel",
        "  (`Init` + `ProtocolC.*` ONLY — zero Mathlib, zero custom axioms,",
        "  zero hardcoded paths).",
        "",
        "  Every embedded Phase 27-29 core matches its published receipt JSON SHA-256",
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
        out.append(f"/-! ## Section {sec_num}. Live Kernel-Compiled Phase 27-29 Core `{key.upper()}` (`{vc['full_name']}`, SHA-256 `{vc['sha'][:16]}...`) -/")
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
        description="Export R2 Phase 27-29 pure-PA cores (AA1a, AB1a, AC1a, AA1b) to kernel-checked Lean 4."
    )
    parser.add_argument(
        "--cores",
        nargs="+",
        default=["aa1a", "ab1a", "ac1a", "aa1b"],
        choices=["aa1a", "ab1a", "ac1a", "aa1b"],
        help="Subset of Phase 27-29 cores to export (default: aa1a ab1a ac1a aa1b).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Output Lean file path (default: ProtocolC/CompiledR2Phase27To29CutDAGsRW.lean).",
    )
    parser.add_argument(
        "--namespace",
        type=str,
        default="ProtocolC.CompiledR2Phase27To29CutDAGsRW",
        help="Target Lean namespace (default: ProtocolC.CompiledR2Phase27To29CutDAGsRW).",
    )
    parser.add_argument(
        "--dry-run",
        action="store_true",
        help="Build and verify all SHA-256s/stats in Python without writing Lean output.",
    )
    args = parser.parse_args()
    paths = discover_paths()
    out_path = args.out or (paths["protocol_c_lean"] / "ProtocolC" / "CompiledR2Phase27To29CutDAGsRW.lean")
    summary = export_all(args.cores, out_path, dry_run=args.dry_run, namespace=args.namespace)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
