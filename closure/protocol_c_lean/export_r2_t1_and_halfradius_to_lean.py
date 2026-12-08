"""Repo-portable untrusted exporter compiling the R2 Phase 20/21/23 zero-shadowing
pure-PA proof cores (`T1` + modular exact 8-node `W1b` 12-site half-radius `CutDAG`
+ on-demand `U1a`) and live multi-cut R2 `remediateCutDAG` composition chains into
kernel-checked Lean 4 certificates (`ProtocolC/CompiledR2T1AndHalfRadiusRW.lean`).

TRUST BOUNDARY:
  This Python script is COMPLETELY UNTRUSTED. It invokes the R2 Phase 20/21/23 pure-PA
  proof builders, cross-checks their canonical SHA-256 digests and ASCII lengths
  bit-for-bit against the Phase 20/21/23 receipt JSONs, and emits pure Lean 4 data
  (`VerifiedReplay.DedDAG`, `Formula`, `LineStats`, `CutDAG`) plus pure-kernel `rfl` /
  `decide` theorems (ZERO `native_decide`, ZERO `sorry`, ZERO custom axioms). ALL
  verification executes strictly inside Lean `4.30.0-rc2`'s kernel via
  `ProtocolC.CheckDedNoShadowBridge`, `ProtocolC.CertifiedShardCompilation`, and
  `ProtocolC.AlphaRemediatedShardCompilation`.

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
# 1. Modular 8-Node Pure-PA `CutDAG` Builder for Exact `W1b` (`2f238deb...`)
#    Every node is <= 210 native lines, zero-shadowing, and the assembled
#    `CutDAG` output matches Phase 23 `W1b_noshadow_12site_half_radius_arithmetic`
#    BIT-FOR-BIT (`SHA-256 = 2f238deb2866e58ec24c7ff63592a6b21e35602b6b5d9d56f2dd1f687c0b5d2f`,
#    `asciiLen = 1,073,421`)!
# ---------------------------------------------------------------------------

def build_w1b_modular_cutdag(p23):
    Deduction = p23.Deduction
    RowProof = p23.RowProof
    ZERO, add, arrow, cases, close, equal, exists, forall, mul, rank_term, slack, succ, v = (
        p23.ZERO, p23.add, p23.arrow, p23.cases, p23.close, p23.equal,
        p23.exists, p23.forall, p23.mul, p23.rank_term, p23.slack, p23.succ, p23.v,
    )

    def num_t(n: int) -> tuple:
        return rank_term(n)

    def scale(c: int, t: tuple) -> tuple:
        return mul(num_t(c), t)

    def unpack_conj(d, line: int, n: int) -> list[int]:
        """Unpack right-nested conjunction `a0 ∧ (a1 ∧ ... ∧ a_{n-1})`."""
        out = []
        cur = line
        for i in range(n - 1):
            out.append(d.infer("left", [cur]))
            cur = d.infer("right", [cur])
        out.append(cur)
        return out

    def pack_conj(d, lines: list[int]) -> int:
        cur = lines[-1]
        for ln in reversed(lines[:-1]):
            cur = d.infer("both", [ln, cur])
        return cur

    # --- Node 0: `w1b_ring` (~195 lines): 7 PA semiring laws ---
    d_ring = Deduction()
    az = d_ring.infer("addzero")
    ad = d_ring.infer("addsucc")
    mz = d_ring.infer("mulzero")
    ms = d_ring.infer("mulsucc")
    sl_r = v(19)

    def rcong(eq_l, tmpl):
        return d_ring.infer("cong", [eq_l], [sl_r, tmpl])

    vx, vy, vz = v(1), v(2), v(3)
    f_ass = equal(add(add(vx, vy), vz), add(vx, add(vy, vz)))
    b_ass = d_ring.trans(d_ring.spec(az, add(vx, vy)), rcong(d_ring.infer("sym", [d_ring.spec(az, vy)]), add(vx, sl_r)))
    ih = d_ring.infer("hyp", [], [f_ass])
    s_ass = close(
        d_ring, [ih],
        d_ring.trans(
            d_ring.spec(ad, add(vx, vy), vz),
            rcong(ih, succ(sl_r)),
            d_ring.infer("sym", [d_ring.spec(ad, vx, add(vy, vz))]),
            rcong(d_ring.infer("sym", [d_ring.spec(ad, vy, vz)]), add(vx, sl_r)),
        ),
        [vz],
    )
    add_assoc = close(d_ring, [], d_ring.infer("ind", [b_ass, s_ass], [vz, f_ass]), [vx, vy])

    f_z0 = equal(add(ZERO, vx), vx)
    b_z0 = d_ring.spec(az, ZERO)
    ih = d_ring.infer("hyp", [], [f_z0])
    s_z0 = close(d_ring, [ih], d_ring.trans(d_ring.spec(ad, ZERO, vx), rcong(ih, succ(sl_r))), [vx])
    add_zero_l = d_ring.infer("ind", [b_z0, s_z0], [vx, f_z0])

    va, vb = v(4), v(5)
    f_sl = equal(add(succ(va), vb), succ(add(va, vb)))
    b_sl = d_ring.trans(d_ring.spec(az, succ(va)), rcong(d_ring.infer("sym", [d_ring.spec(az, va)]), succ(sl_r)))
    ih = d_ring.infer("hyp", [], [f_sl])
    s_sl = close(
        d_ring, [ih],
        d_ring.trans(
            d_ring.spec(ad, succ(va), vb),
            rcong(ih, succ(sl_r)),
            rcong(d_ring.infer("sym", [d_ring.spec(ad, va, vb)]), succ(sl_r)),
        ),
        [vb],
    )
    add_succ_l = close(d_ring, [], d_ring.infer("ind", [b_sl, s_sl], [vb, f_sl]), [va])

    f_ac = equal(add(vx, vy), add(vy, vx))
    b_ac = d_ring.trans(d_ring.spec(az, vx), d_ring.infer("sym", [d_ring.spec(add_zero_l, vx)]))
    ih = d_ring.infer("hyp", [], [f_ac])
    s_ac = close(
        d_ring, [ih],
        d_ring.trans(d_ring.spec(ad, vx, vy), rcong(ih, succ(sl_r)), d_ring.infer("sym", [d_ring.spec(add_succ_l, vy, vx)])),
        [vy],
    )
    add_comm = close(d_ring, [], d_ring.infer("ind", [b_ac, s_ac], [vy, f_ac]), [vx])

    vd1, vd2, vd3 = v(6), v(7), v(8)
    f_dr = equal(mul(vd1, add(vd2, vd3)), add(mul(vd1, vd2), mul(vd1, vd3)))
    b_dr = d_ring.trans(
        rcong(d_ring.spec(az, vd2), mul(vd1, sl_r)),
        d_ring.infer("sym", [d_ring.spec(az, mul(vd1, vd2))]),
        rcong(d_ring.infer("sym", [d_ring.spec(mz, vd1)]), add(mul(vd1, vd2), sl_r)),
    )
    ih = d_ring.infer("hyp", [], [f_dr])
    s_dr = close(
        d_ring, [ih],
        d_ring.trans(
            rcong(d_ring.spec(ad, vd2, vd3), mul(vd1, sl_r)),
            d_ring.spec(ms, vd1, add(vd2, vd3)),
            rcong(ih, add(sl_r, vd1)),
            d_ring.spec(add_assoc, mul(vd1, vd2), mul(vd1, vd3), vd1),
            rcong(d_ring.infer("sym", [d_ring.spec(ms, vd1, vd3)]), add(mul(vd1, vd2), sl_r)),
        ),
        [vd3],
    )
    mul_dist_r = close(d_ring, [], d_ring.infer("ind", [b_dr, s_dr], [vd3, f_dr]), [vd1, vd2])

    vmz = v(9)
    f_mz0 = equal(mul(ZERO, vmz), ZERO)
    b_mz0 = d_ring.spec(mz, ZERO)
    ih = d_ring.infer("hyp", [], [f_mz0])
    s_mz0 = close(d_ring, [ih], d_ring.trans(d_ring.spec(ms, ZERO, vmz), d_ring.spec(az, mul(ZERO, vmz)), ih), [vmz])
    mul_zero_l = d_ring.infer("ind", [b_mz0, s_mz0], [vmz, f_mz0])

    vms1, vms2 = v(10), v(11)
    f_msl = equal(mul(succ(vms1), vms2), add(mul(vms1, vms2), vms2))
    b_msl = d_ring.trans(
        d_ring.spec(mz, succ(vms1)),
        d_ring.infer("sym", [d_ring.spec(mz, vms1)]),
        d_ring.infer("sym", [d_ring.spec(az, mul(vms1, ZERO))]),
    )
    ih = d_ring.infer("hyp", [], [f_msl])
    s_msl = close(
        d_ring, [ih],
        d_ring.trans(
            d_ring.spec(ms, succ(vms1), vms2),
            rcong(ih, add(sl_r, succ(vms1))),
            d_ring.spec(ad, add(mul(vms1, vms2), vms2), vms1),
            rcong(d_ring.spec(add_assoc, mul(vms1, vms2), vms2, vms1), succ(sl_r)),
            rcong(d_ring.spec(add_comm, vms2, vms1), succ(add(mul(vms1, vms2), sl_r))),
            rcong(d_ring.infer("sym", [d_ring.spec(add_assoc, mul(vms1, vms2), vms1, vms2)]), succ(sl_r)),
            d_ring.infer("sym", [d_ring.spec(ad, add(mul(vms1, vms2), vms1), vms2)]),
            rcong(d_ring.infer("sym", [d_ring.spec(ms, vms1, vms2)]), add(sl_r, succ(vms2))),
        ),
        [vms2],
    )
    mul_succ_l = close(d_ring, [], d_ring.infer("ind", [b_msl, s_msl], [vms2, f_msl]), [vms1])

    vmc1, vmc2 = v(12), v(13)
    f_mc = equal(mul(vmc1, vmc2), mul(vmc2, vmc1))
    b_mc = d_ring.trans(d_ring.spec(mz, vmc1), d_ring.infer("sym", [d_ring.spec(mul_zero_l, vmc1)]))
    ih = d_ring.infer("hyp", [], [f_mc])
    s_mc = close(
        d_ring, [ih],
        d_ring.trans(d_ring.spec(ms, vmc1, vmc2), rcong(ih, add(sl_r, vmc1)), d_ring.infer("sym", [d_ring.spec(mul_succ_l, vmc2, vmc1)])),
        [vmc2],
    )
    mul_comm = close(d_ring, [], d_ring.infer("ind", [b_mc, s_mc], [vmc2, f_mc]), [vmc1])

    vdl1, vdl2, vdl3 = v(14), v(15), v(16)
    e_dl = d_ring.trans(
        d_ring.spec(mul_comm, add(vdl1, vdl2), vdl3),
        d_ring.spec(mul_dist_r, vdl3, vdl1, vdl2),
        rcong(d_ring.spec(mul_comm, vdl3, vdl1), add(sl_r, mul(vdl3, vdl2))),
        rcong(d_ring.spec(mul_comm, vdl3, vdl2), add(mul(vdl1, vdl3), sl_r)),
    )
    mul_dist_l = close(d_ring, [], e_dl, [vdl1, vdl2, vdl3])

    vma1, vma2, vma3 = v(1), v(2), v(3)
    f_ma = equal(mul(mul(vma1, vma2), vma3), mul(vma1, mul(vma2, vma3)))
    b_ma = d_ring.trans(
        d_ring.spec(mz, mul(vma1, vma2)),
        d_ring.infer("sym", [d_ring.spec(mz, vma1)]),
        rcong(d_ring.infer("sym", [d_ring.spec(mz, vma2)]), mul(vma1, sl_r)),
    )
    ih = d_ring.infer("hyp", [], [f_ma])
    s_ma = close(
        d_ring, [ih],
        d_ring.trans(
            d_ring.spec(ms, mul(vma1, vma2), vma3),
            rcong(ih, add(sl_r, mul(vma1, vma2))),
            d_ring.infer("sym", [d_ring.spec(mul_dist_r, vma1, mul(vma2, vma3), vma2)]),
            rcong(d_ring.infer("sym", [d_ring.spec(ms, vma2, vma3)]), mul(vma1, sl_r)),
        ),
        [vma3],
    )
    mul_assoc = close(d_ring, [], d_ring.infer("ind", [b_ma, s_ma], [vma3, f_ma]), [vma1, vma2])

    vlo = v(17)
    mul_left_one = close(
        d_ring, [],
        d_ring.trans(
            d_ring.spec(mul_succ_l, ZERO, vlo),
            rcong(d_ring.spec(mul_zero_l, vlo), add(sl_r, vlo)),
            d_ring.spec(add_zero_l, vlo),
        ),
        [vlo],
    )
    pack_conj(d_ring, [add_comm, add_assoc, mul_dist_r, mul_comm, mul_dist_l, mul_assoc, mul_left_one])
    f_ring = d_ring.lines[-1].formula

    # --- Node 1: `w1b_ground7` (premise [0], ~140 lines): 7 ground equalities using `mul_comm` ---
    d_gnd = Deduction()
    h_ring_g = d_gnd.infer("hyp", [], [f_ring])
    g_comm, g_assoc, g_distr, g_mcomm, g_distl, g_massoc, g_lone = unpack_conj(d_gnd, h_ring_g, 7)
    g_az = d_gnd.infer("addzero")
    g_ad = d_gnd.infer("addsucc")
    g_mz = d_gnd.infer("mulzero")
    g_ms = d_gnd.infer("mulsucc")
    sl_g = v(19)

    def eval_add_g(a, b):
        if b == ZERO:
            return a, d_gnd.spec(g_az, a)
        bp = b[1]
        n, eq_p = eval_add_g(a, bp)
        return succ(n), d_gnd.trans(d_gnd.spec(g_ad, a, bp), d_gnd.infer("cong", [eq_p], [sl_g, succ(sl_g)]))

    def eval_mul2_l(a_num):
        # `2 * a = a * 2 = (a * 1) + a = (a * 0 + a) + a = (0 + a) + a = a + a`
        # Even simpler: `a * 2 = (a * 0 + a) + a`, or use `eval_add_g` on `a * 2`!
        t2 = num_t(2)
        e_comm = d_gnd.spec(g_mcomm, t2, a_num)
        e_ms1 = d_gnd.spec(g_ms, a_num, num_t(1))
        e_ms0 = d_gnd.spec(g_ms, a_num, ZERO)
        e_mz0 = d_gnd.spec(g_mz, a_num)
        e_z0 = d_gnd.trans(d_gnd.spec(g_comm, ZERO, a_num), d_gnd.spec(g_az, a_num))
        e_m1 = d_gnd.trans(e_ms0, d_gnd.infer("cong", [e_mz0], [sl_g, add(sl_g, a_num)]), e_z0)
        e_m2 = d_gnd.trans(e_comm, e_ms1, d_gnd.infer("cong", [e_m1], [sl_g, add(sl_g, a_num)]))
        res, e_aa = eval_add_g(a_num, a_num)
        return res, d_gnd.trans(e_m2, e_aa)

    _, eq_1_8_9 = eval_add_g(num_t(1), num_t(8))
    _, eq_2_9_18 = eval_mul2_l(num_t(9))
    _, eq_2_4_8 = eval_mul2_l(num_t(4))
    _, eq_9_4_13 = eval_add_g(num_t(9), num_t(4))
    t30, eq_2_15_30 = eval_mul2_l(num_t(15))
    _, eq_30_2_32 = eval_add_g(t30, num_t(2))
    eq_2_15_2_32 = d_gnd.trans(d_gnd.infer("cong", [eq_2_15_30], [sl_g, add(sl_g, num_t(2))]), eq_30_2_32)
    _, eq_8_s6_15 = eval_add_g(num_t(8), succ(num_t(6)))
    eq_4_2_8 = d_gnd.trans(d_gnd.spec(g_mcomm, num_t(4), num_t(2)), eq_2_4_8)
    gnd_body = pack_conj(d_gnd, [eq_1_8_9, eq_2_9_18, eq_2_4_8, eq_9_4_13, eq_2_15_2_32, eq_8_s6_15, eq_4_2_8])
    f_ground7 = d_gnd.lines[gnd_body].formula
    d_gnd.infer("intro", [h_ring_g, gnd_body])

    # Shared tiny helpers generator (for any node given ring unpack)
    slot = v(15599)
    slack_v = slack(ZERO, ZERO)[1]

    def make_arith_helpers(d, az_l, ad_l, comm_l, assoc_l, ms_l):
        def add_zero_l_fn(t):
            return d.trans(d.spec(comm_l, ZERO, t), d.spec(az_l, t))

        def add_succ_l_fn(x, y):
            return d.trans(
                d.spec(comm_l, succ(x), y),
                d.spec(ad_l, y, x),
                d.infer("cong", [d.spec(comm_l, y, x)], [slot, succ(slot)]),
            )

        def add_swap_mid_fn(x, y, z):
            return d.trans(
                d.infer("sym", [d.spec(assoc_l, x, y, z)]),
                d.infer("cong", [d.spec(comm_l, x, y)], [slot, add(slot, z)]),
                d.spec(assoc_l, y, x, z),
            )

        def add_pair_swap_fn(a, b, c, e):
            return d.trans(
                d.spec(assoc_l, a, b, add(c, e)),
                d.infer("cong", [add_swap_mid_fn(b, c, e)], [slot, add(a, slot)]),
                d.infer("sym", [d.spec(assoc_l, a, c, add(b, e))]),
            )

        def mul2_succ_fn(x):
            two, one = num_t(2), num_t(1)
            return d.trans(
                d.spec(ms_l, two, x),
                d.spec(ad_l, mul(two, x), one),
                d.infer("cong", [d.spec(ad_l, mul(two, x), ZERO)], [slot, succ(slot)]),
                d.infer("cong", [d.spec(az_l, mul(two, x))], [slot, succ(succ(slot))]),
            )

        def mul2_succ_add_fn(x, y):
            t2x = scale(2, x)
            return d.trans(
                d.infer("cong", [mul2_succ_fn(x)], [slot, add(slot, y)]),
                add_succ_l_fn(succ(t2x), y),
                d.infer("cong", [add_succ_l_fn(t2x, y)], [slot, succ(slot)]),
            )

        return add_zero_l_fn, add_succ_l_fn, add_swap_mid_fn, add_pair_swap_fn, mul2_succ_fn, mul2_succ_add_fn

    # --- Node 2: `w1b_helpers` (premise [0], ~175 lines): `add_cancel_left ∧ zero_or_succ ∧ slack_halve` ---
    d_hlp = Deduction()
    r_hlp = RowProof(d_hlp)
    h_ring_h = d_hlp.infer("hyp", [], [f_ring])
    h_comm, h_assoc, _, _, _, _, _ = unpack_conj(d_hlp, h_ring_h, 7)
    h_az = d_hlp.infer("addzero")
    h_ad = d_hlp.infer("addsucc")
    h_mz = d_hlp.infer("mulzero")
    h_ms = d_hlp.infer("mulsucc")
    h_si = d_hlp.infer("succinj")
    h_nz = d_hlp.infer("succnonzero")
    add_zero_l_h, add_succ_l_h, _, _, mul2_succ_h, mul2_succ_add_h = make_arith_helpers(
        d_hlp, h_az, h_ad, h_comm, h_assoc, h_ms
    )

    vc, vx2, vy2 = v(15501), v(15502), v(15503)
    f_cancel = forall(vx2, forall(vy2, arrow(equal(add(vc, vx2), add(vc, vy2)), equal(vx2, vy2))))
    h_c0 = r_hlp.hyp(equal(add(ZERO, vx2), add(ZERO, vy2)))
    base_cancel = close(d_hlp, [h_c0], d_hlp.trans(d_hlp.infer("sym", [add_zero_l_h(vx2)]), h_c0, add_zero_l_h(vy2)), [vx2, vy2])
    ih_c = r_hlp.hyp(f_cancel)
    h_cs = r_hlp.hyp(equal(add(succ(vc), vx2), add(succ(vc), vy2)))
    eq_succ = d_hlp.trans(d_hlp.infer("sym", [add_succ_l_h(vc, vx2)]), h_cs, add_succ_l_h(vc, vy2))
    eq_prev = r_hlp.apply(d_hlp.spec(h_si, add(vc, vx2), add(vc, vy2)), eq_succ)
    step_cancel = close(d_hlp, [ih_c], close(d_hlp, [h_cs], r_hlp.apply(d_hlp.spec(ih_c, vx2, vy2), eq_prev), [vx2, vy2]), [vc])
    add_cancel_left = d_hlp.infer("ind", [base_cancel, step_cancel], [vc, f_cancel])

    va2, vap = v(15504), v(15505)
    f_zos = ("|", equal(va2, ZERO), exists(vap, equal(va2, succ(vap))))
    base_zos = d_hlp.infer("orleft", [d_hlp.infer("reflex", (), (ZERO,))], [exists(vap, equal(ZERO, succ(vap)))])
    ih_zos = r_hlp.hyp(f_zos)
    wit_s = d_hlp.infer("witness", [d_hlp.infer("reflex", (), (succ(va2),))], [vap, equal(succ(va2), succ(vap)), va2])
    step_zos = close(d_hlp, [ih_zos], d_hlp.infer("orright", [wit_s], [equal(succ(va2), ZERO)]), [va2])
    zero_or_succ = d_hlp.infer("ind", [base_zos, step_zos], [va2, f_zos])

    vb2, vd1h, vd2h, ve1 = v(15506), v(15507), v(15508), v(15509)
    f_halve = forall(va2, arrow(slack(scale(2, va2), scale(2, vb2)), slack(va2, vb2)))
    h_s0 = r_hlp.hyp(slack(scale(2, va2), scale(2, ZERO)))

    def base_open_d(hd):
        def case_a0(ha0):
            e0 = d_hlp.trans(d_hlp.infer("cong", [ha0], [slot, add(slot, ZERO)]), d_hlp.spec(h_az, ZERO))
            return d_hlp.infer("witness", [e0], [slack_v, equal(add(va2, slack_v), ZERO), ZERO])

        def case_as(has):
            def open_ap(hap):
                eq_s0 = d_hlp.trans(
                    d_hlp.infer("sym", [mul2_succ_add_h(vap, vd1h)]),
                    d_hlp.infer("cong", [d_hlp.infer("sym", [hap])], [slot, add(scale(2, slot), vd1h)]),
                    hd, d_hlp.spec(h_mz, num_t(2)),
                )
                return d_hlp.infer("explode", [eq_s0, d_hlp.spec(h_nz, succ(add(scale(2, vap), vd1h)))], [slack(va2, ZERO)])
            return r_hlp.open_many(has, [vap], open_ap)

        return cases(d_hlp, d_hlp.spec(zero_or_succ, va2), case_a0, case_as)

    base_halve = close(d_hlp, [h_s0], r_hlp.open_many(h_s0, [vd1h], base_open_d), [va2])
    ih_h = r_hlp.hyp(f_halve)
    h_ss = r_hlp.hyp(slack(scale(2, va2), scale(2, succ(vb2))))

    def step_open_d(hd):
        def case_a0(ha0):
            e0 = d_hlp.trans(d_hlp.infer("cong", [ha0], [slot, add(slot, succ(vb2))]), add_zero_l_h(succ(vb2)))
            return d_hlp.infer("witness", [e0], [slack_v, equal(add(va2, slack_v), succ(vb2)), succ(vb2)])

        def case_as(has):
            def open_ap(hap):
                eq2 = d_hlp.trans(
                    d_hlp.infer("sym", [mul2_succ_add_h(vap, vd2h)]),
                    d_hlp.infer("cong", [d_hlp.infer("sym", [hap])], [slot, add(scale(2, slot), vd2h)]),
                    hd, mul2_succ_h(vb2),
                )
                eq1 = r_hlp.apply(d_hlp.spec(h_si, succ(add(scale(2, vap), vd2h)), succ(scale(2, vb2))), eq2)
                eq0 = r_hlp.apply(d_hlp.spec(h_si, add(scale(2, vap), vd2h), scale(2, vb2)), eq1)
                sl_prev = d_hlp.infer("witness", [eq0], [slack_v, equal(add(scale(2, vap), slack_v), scale(2, vb2)), vd2h])
                sl_ab = r_hlp.apply(d_hlp.spec(ih_h, vap), sl_prev)

                def open_e(he):
                    e_l = d_hlp.trans(
                        d_hlp.infer("cong", [hap], [slot, add(slot, ve1)]),
                        add_succ_l_h(vap, ve1),
                        d_hlp.infer("cong", [he], [slot, succ(slot)]),
                    )
                    return d_hlp.infer("witness", [e_l], [slack_v, equal(add(va2, slack_v), succ(vb2)), ve1])

                return r_hlp.open_many(sl_ab, [ve1], open_e)
            return r_hlp.open_many(has, [vap], open_ap)

        return cases(d_hlp, d_hlp.spec(zero_or_succ, va2), case_a0, case_as)

    step_halve = close(d_hlp, [ih_h], close(d_hlp, [h_ss], r_hlp.open_many(h_ss, [vd2h], step_open_d), [va2]), [vb2])
    slack_halve = d_hlp.infer("ind", [base_halve, step_halve], [vb2, f_halve])
    hlp_body = pack_conj(d_hlp, [add_cancel_left, zero_or_succ, slack_halve])
    f_helpers = d_hlp.lines[hlp_body].formula
    d_hlp.infer("intro", [h_ring_h, hlp_body])

    # --- Node 3: `w1b_thm1_9k_le_4m` (premises [0, 1, 2], ~75 lines) ---
    d_t1 = Deduction()
    r_t1 = RowProof(d_t1)
    hr1 = d_t1.infer("hyp", [], [f_ring])
    hg1 = d_t1.infer("hyp", [], [f_ground7])
    hh1 = d_t1.infer("hyp", [], [f_helpers])
    t1_comm, t1_assoc, t1_distr, t1_mcomm, t1_distl, t1_massoc, t1_lone = unpack_conj(d_t1, hr1, 7)
    t1_eq189, t1_eq2918, t1_eq248, _, _, _, _ = unpack_conj(d_t1, hg1, 7)
    t1_cancel, _, t1_halve = unpack_conj(d_t1, hh1, 3)
    t1_az = d_t1.infer("addzero"); t1_ad = d_t1.infer("addsucc"); t1_ms = d_t1.infer("mulsucc")
    _, _, swap_mid_1, _, _, _ = make_arith_helpers(d_t1, t1_az, t1_ad, t1_comm, t1_assoc, t1_ms)

    def scale_18_to_9x2(d, eq2918, mcomm, massoc, t):
        return d.trans(
            d.infer("cong", [d.infer("sym", [eq2918])], [slot, mul(slot, t)]),
            d.infer("cong", [d.spec(mcomm, num_t(2), num_t(9))], [slot, mul(slot, t)]),
            d.spec(massoc, num_t(9), num_t(2), t),
        )

    vm, vk, vmiss, vdm = v(15510), v(15511), v(15512), v(15513)
    h_mk = r_t1.hyp(equal(add(vmiss, scale(2, vk)), vm))
    h_slm = r_t1.hyp(slack(vm, scale(9, vmiss)))

    def open_dm(hdm):
        eq_9k_miss = d_t1.trans(
            d_t1.infer("cong", [scale_18_to_9x2(d_t1, t1_eq2918, t1_mcomm, t1_massoc, vk)], [slot, add(slot, scale(9, vmiss))]),
            d_t1.infer("sym", [d_t1.spec(t1_distr, num_t(9), scale(2, vk), vmiss)]),
            d_t1.infer("cong", [d_t1.spec(t1_comm, scale(2, vk), vmiss)], [slot, scale(9, slot)]),
        )
        eq_9m_split = d_t1.trans(
            d_t1.infer("cong", [d_t1.infer("sym", [t1_eq189])], [slot, mul(slot, vm)]),
            d_t1.spec(t1_distl, num_t(1), num_t(8), vm),
            d_t1.infer("cong", [d_t1.spec(t1_lone, vm)], [slot, add(slot, scale(8, vm))]),
        )
        eq_chain = d_t1.trans(
            swap_mid_1(vm, scale(18, vk), vdm),
            d_t1.infer("cong", [hdm], [slot, add(scale(18, vk), slot)]),
            eq_9k_miss,
            d_t1.infer("cong", [h_mk], [slot, scale(9, slot)]),
            eq_9m_split,
        )
        eq_18 = r_t1.apply(d_t1.spec(t1_cancel, vm, add(scale(18, vk), vdm), scale(8, vm)), eq_chain)
        eq_2x9 = d_t1.trans(
            d_t1.infer("sym", [d_t1.spec(t1_massoc, num_t(2), num_t(9), vk)]),
            d_t1.infer("cong", [t1_eq2918], [slot, mul(slot, vk)]),
        )
        eq_8_2x4 = d_t1.trans(
            d_t1.infer("cong", [d_t1.infer("sym", [t1_eq248])], [slot, mul(slot, vm)]),
            d_t1.spec(t1_massoc, num_t(2), num_t(4), vm),
        )
        eq_2x = d_t1.trans(d_t1.infer("cong", [eq_2x9], [slot, add(slot, vdm)]), eq_18, eq_8_2x4)
        sl_2x = d_t1.infer("witness", [eq_2x], [slack_v, equal(add(scale(2, scale(9, vk)), slack_v), scale(2, scale(4, vm))), vdm])
        return r_t1.apply(d_t1.spec(t1_halve, scale(4, vm), scale(9, vk)), sl_2x)

    thm1_line = close(d_t1, [h_mk, h_slm], r_t1.open_many(h_slm, [vdm], open_dm), [vm, vk, vmiss])
    f_thm1 = d_t1.lines[thm1_line].formula
    d_t1.infer("intro", [hr1, d_t1.infer("intro", [hg1, d_t1.infer("intro", [hh1, thm1_line])])])

    # --- Node 4: `w1b_thm2_9K_le_4N` (premise [0], ~145 lines) ---
    d_t2 = Deduction()
    r_t2 = RowProof(d_t2)
    hr2 = d_t2.infer("hyp", [], [f_ring])
    t2_comm, t2_assoc, t2_distr, _, _, _, _ = unpack_conj(d_t2, hr2, 7)
    t2_az = d_t2.infer("addzero"); t2_ad = d_t2.infer("addsucc"); t2_ms = d_t2.infer("mulsucc")
    _, _, _, pair_swap_2, _, _ = make_arith_helpers(d_t2, t2_az, t2_ad, t2_comm, t2_assoc, t2_ms)

    ms_v = [v(15520 + i) for i in range(5)]
    ks_v = [v(15525 + i) for i in range(5)]
    ds_v = [v(15530 + i) for i in range(5)]
    vN, vK = v(15535), v(15536)

    def sum5(ts):
        return add(add(add(add(ts[0], ts[1]), ts[2]), ts[3]), ts[4])

    def sum5_dist_eq(c, ts):
        s1 = add(ts[0], ts[1]); s2 = add(s1, ts[2]); s3 = add(s2, ts[3])
        return d_t2.trans(
            d_t2.spec(t2_distr, c, s3, ts[4]),
            d_t2.infer("cong", [d_t2.spec(t2_distr, c, s2, ts[3])], [slot, add(slot, mul(c, ts[4]))]),
            d_t2.infer("cong", [d_t2.spec(t2_distr, c, s1, ts[2])], [slot, add(add(slot, mul(c, ts[3])), mul(c, ts[4]))]),
            d_t2.infer("cong", [d_t2.spec(t2_distr, c, ts[0], ts[1])], [slot, add(add(add(slot, mul(c, ts[2])), mul(c, ts[3])), mul(c, ts[4]))]),
        )

    def sum5_add_eq(xs, ys):
        x1 = add(xs[0], xs[1]); x2 = add(x1, xs[2]); x3 = add(x2, xs[3])
        y1 = add(ys[0], ys[1]); y2 = add(y1, ys[2]); y3 = add(y2, ys[3])
        p4 = add(xs[4], ys[4]); p3 = add(xs[3], ys[3]); p2 = add(xs[2], ys[2])
        return d_t2.trans(
            pair_swap_2(x3, xs[4], y3, ys[4]),
            d_t2.infer("cong", [pair_swap_2(x2, xs[3], y2, ys[3])], [slot, add(slot, p4)]),
            d_t2.infer("cong", [pair_swap_2(x1, xs[2], y1, ys[2])], [slot, add(add(slot, p3), p4)]),
            d_t2.infer("cong", [pair_swap_2(xs[0], xs[1], ys[0], ys[1])], [slot, add(add(add(slot, p2), p3), p4)]),
        )

    h_sum_m = r_t2.hyp(equal(sum5(ms_v), vN))
    h_sum_k = r_t2.hyp(equal(sum5(ks_v), vK))
    h_sls = [r_t2.hyp(slack(scale(9, ks_v[i]), scale(4, ms_v[i]))) for i in range(5)]

    def open_all5(idx, eqs):
        if idx < 5:
            return r_t2.open_many(h_sls[idx], [ds_v[idx]], lambda h_eq: open_all5(idx + 1, [*eqs, h_eq]))
        k9s = [scale(9, ks_v[i]) for i in range(5)]
        sum_lhs_terms = [add(k9s[i], ds_v[i]) for i in range(5)]
        sum_rhs_terms = [scale(4, ms_v[i]) for i in range(5)]
        cur_eq = d_t2.infer("reflex", (), (sum5(sum_lhs_terms),))
        cur_ts = list(sum_lhs_terms)
        for i in range(5):
            tmp = list(cur_ts); tmp[i] = slot
            cur_eq = d_t2.trans(cur_eq, d_t2.infer("cong", [eqs[i]], [slot, sum5(tmp)]))
            cur_ts[i] = sum_rhs_terms[i]
        d_tot = sum5(ds_v)
        final_eq = d_t2.trans(
            d_t2.infer("cong", [d_t2.infer("sym", [h_sum_k])], [slot, add(scale(9, slot), d_tot)]),
            d_t2.infer("cong", [sum5_dist_eq(num_t(9), ks_v)], [slot, add(slot, d_tot)]),
            sum5_add_eq(k9s, ds_v),
            cur_eq,
            d_t2.infer("sym", [sum5_dist_eq(num_t(4), ms_v)]),
            d_t2.infer("cong", [h_sum_m], [slot, scale(4, slot)]),
        )
        return d_t2.infer("witness", [final_eq], [slack_v, equal(add(scale(9, vK), slack_v), scale(4, vN)), d_tot])

    thm2_line = close(d_t2, [h_sum_m, h_sum_k, *h_sls], open_all5(0, []), [*ms_v, *ks_v, vN, vK])
    f_thm2 = d_t2.lines[thm2_line].formula
    d_t2.infer("intro", [hr2, thm2_line])

    # --- Node 5: `w1b_thm3_18P_le_13N` (premises [0, 1], ~65 lines) ---
    d_t3 = Deduction()
    r_t3 = RowProof(d_t3)
    hr3 = d_t3.infer("hyp", [], [f_ring])
    hg3 = d_t3.infer("hyp", [], [f_ground7])
    _, t3_assoc, t3_distr, t3_mcomm, t3_distl, t3_massoc, _ = unpack_conj(d_t3, hr3, 7)
    _, t3_eq2918, _, t3_eq9413, _, _, _ = unpack_conj(d_t3, hg3, 7)

    vP, vq1, vq2 = v(15537), v(15538), v(15539)
    h_9k4n = r_t3.hyp(slack(scale(9, vK), scale(4, vN)))
    h_2pnk = r_t3.hyp(slack(scale(2, vP), add(vN, vK)))

    def open_q1(hq1):
        def open_q2(hq2):
            w_q = add(scale(9, vq2), vq1)
            eq_lhs = d_t3.trans(
                d_t3.infer("sym", [d_t3.spec(t3_assoc, scale(18, vP), scale(9, vq2), vq1)]),
                d_t3.infer("cong", [scale_18_to_9x2(d_t3, t3_eq2918, t3_mcomm, t3_massoc, vP)], [slot, add(add(slot, scale(9, vq2)), vq1)]),
                d_t3.infer("cong", [d_t3.infer("sym", [d_t3.spec(t3_distr, num_t(9), scale(2, vP), vq2)])], [slot, add(slot, vq1)]),
            )
            eq_mid = d_t3.trans(
                d_t3.infer("cong", [d_t3.spec(t3_distr, num_t(9), vN, vK)], [slot, add(slot, vq1)]),
                d_t3.spec(t3_assoc, scale(9, vN), scale(9, vK), vq1),
            )
            eq_rhs = d_t3.trans(
                d_t3.infer("sym", [d_t3.spec(t3_distl, num_t(9), num_t(4), vN)]),
                d_t3.infer("cong", [t3_eq9413], [slot, mul(slot, vN)]),
            )
            eq_18 = d_t3.trans(
                eq_lhs,
                d_t3.infer("cong", [hq2], [slot, add(scale(9, slot), vq1)]),
                eq_mid,
                d_t3.infer("cong", [hq1], [slot, add(scale(9, vN), slot)]),
                eq_rhs,
            )
            return d_t3.infer("witness", [eq_18], [slack_v, equal(add(scale(18, vP), slack_v), scale(13, vN)), w_q])
        return r_t3.open_many(h_2pnk, [vq2], open_q2)

    thm3_line = close(d_t3, [h_9k4n, h_2pnk], r_t3.open_many(h_9k4n, [vq1], open_q1), [vN, vK, vP])
    f_thm3 = d_t3.lines[thm3_line].formula
    d_t3.infer("intro", [hr3, d_t3.infer("intro", [hg3, thm3_line])])

    # --- Node 6: `w1b_thm4_grade5_le_14` (premises [0, 1, 2], ~110 lines) ---
    d_t4 = Deduction()
    r_t4 = RowProof(d_t4)
    hr4 = d_t4.infer("hyp", [], [f_ring])
    hg4 = d_t4.infer("hyp", [], [f_ground7])
    hh4 = d_t4.infer("hyp", [], [f_helpers])
    t4_comm, t4_assoc, t4_distr, _, t4_distl, t4_massoc, t4_lone = unpack_conj(d_t4, hr4, 7)
    t4_eq189, _, _, _, t4_eq2152, t4_eq8s6, t4_eq428 = unpack_conj(d_t4, hg4, 7)
    t4_cancel, _, _ = unpack_conj(d_t4, hh4, 3)
    t4_az = d_t4.infer("addzero"); t4_ad = d_t4.infer("addsucc"); t4_ms = d_t4.infer("mulsucc")
    t4_nz = d_t4.infer("succnonzero")
    _, add_succ_l_4, _, _, _, _ = make_arith_helpers(d_t4, t4_az, t4_ad, t4_comm, t4_assoc, t4_ms)

    vg1, vg2 = v(15540), v(15541)
    h_g5 = r_t4.hyp(slack(scale(9, vK), scale(4, num_t(32))))
    h_ge15 = r_t4.hyp(slack(num_t(15), vK))
    base128 = add(scale(8, num_t(15)), num_t(8))
    eq_4_32_base = d_t4.trans(
        d_t4.infer("cong", [d_t4.infer("sym", [t4_eq2152])], [slot, scale(4, slot)]),
        d_t4.spec(t4_distr, num_t(4), scale(2, num_t(15)), num_t(2)),
        d_t4.infer("cong", [d_t4.infer("sym", [d_t4.spec(t4_massoc, num_t(4), num_t(2), num_t(15))])], [slot, add(slot, scale(4, num_t(2)))]),
        d_t4.infer("cong", [t4_eq428], [slot, add(mul(slot, num_t(15)), scale(4, num_t(2)))]),
        d_t4.infer("cong", [t4_eq428], [slot, add(scale(8, num_t(15)), slot)]),
    )
    eq_9_15_base = d_t4.trans(
        d_t4.infer("cong", [d_t4.infer("sym", [t4_eq189])], [slot, mul(slot, num_t(15))]),
        d_t4.infer("cong", [d_t4.spec(t4_comm, num_t(1), num_t(8))], [slot, mul(slot, num_t(15))]),
        d_t4.spec(t4_distl, num_t(8), num_t(1), num_t(15)),
        d_t4.infer("cong", [d_t4.spec(t4_lone, num_t(15))], [slot, add(scale(8, num_t(15)), slot)]),
        d_t4.infer("cong", [d_t4.infer("sym", [t4_eq8s6])], [slot, add(scale(8, num_t(15)), slot)]),
        d_t4.infer("sym", [d_t4.spec(t4_assoc, scale(8, num_t(15)), num_t(8), succ(num_t(6)))]),
    )

    def open_g1(hg1_l):
        def open_g2(hg2_l):
            tail = add(scale(9, vg2), vg1)
            rem = add(num_t(6), tail)
            eq_lhs_step = d_t4.trans(
                d_t4.infer("cong", [d_t4.infer("sym", [add_succ_l_4(num_t(6), tail)])], [slot, add(base128, slot)]),
                d_t4.infer("sym", [d_t4.spec(t4_assoc, base128, succ(num_t(6)), tail)]),
                d_t4.infer("cong", [d_t4.infer("sym", [eq_9_15_base])], [slot, add(slot, tail)]),
                d_t4.infer("sym", [d_t4.spec(t4_assoc, scale(9, num_t(15)), scale(9, vg2), vg1)]),
                d_t4.infer("cong", [d_t4.infer("sym", [d_t4.spec(t4_distr, num_t(9), num_t(15), vg2)])], [slot, add(slot, vg1)]),
            )
            eq_128 = d_t4.trans(
                eq_lhs_step,
                d_t4.infer("cong", [hg2_l], [slot, add(scale(9, slot), vg1)]),
                hg1_l, eq_4_32_base, d_t4.infer("sym", [d_t4.spec(t4_az, base128)]),
            )
            eq_s0 = r_t4.apply(d_t4.spec(t4_cancel, base128, succ(rem), ZERO), eq_128)
            return d_t4.infer("explode", [eq_s0, d_t4.spec(t4_nz, rem)], [("!", equal(ZERO, ZERO))])
        return r_t4.open_many(h_ge15, [vg2], open_g2)

    boom = r_t4.open_many(h_g5, [vg1], open_g1)
    not_ge15 = d_t4.infer("notintro", [h_ge15, d_t4.infer("reflex", (), (ZERO,)), boom])
    thm4_line = close(d_t4, [h_g5], not_ge15, [vK])
    f_thm4 = d_t4.lines[thm4_line].formula
    d_t4.infer("intro", [hr4, d_t4.infer("intro", [hg4, d_t4.infer("intro", [hh4, thm4_line])])])

    # --- Node 7: `w1b_join` (premises [3, 4, 5, 6], 11 lines) -> EXACT `((thm1 ∧ thm2) ∧ (thm3 ∧ thm4))`! ---
    d_jn = Deduction()
    j1 = d_jn.infer("hyp", [], [f_thm1])
    j2 = d_jn.infer("hyp", [], [f_thm2])
    j3 = d_jn.infer("hyp", [], [f_thm3])
    j4 = d_jn.infer("hyp", [], [f_thm4])
    j12 = d_jn.infer("both", [j1, j2])
    j34 = d_jn.infer("both", [j3, j4])
    jall = d_jn.infer("both", [j12, j34])
    f_w1b = d_jn.lines[jall].formula
    d_jn.infer("intro", [j1, d_jn.infer("intro", [j2, d_jn.infer("intro", [j3, d_jn.infer("intro", [j4, jall])])])])

    return [
        ("w1b_ring", "W1b_PA_Semiring_7Laws", [], f_ring, d_ring),
        ("w1b_ground7", "W1b_Ground_7Identities", [0], f_ground7, d_gnd),
        ("w1b_helpers", "W1b_Cancel_ZeroOrSucc_Halve", [0], f_helpers, d_hlp),
        ("w1b_thm1", "W1b_Thm1_SingleColour_9k_le_4m", [0, 1, 2], f_thm1, d_t1),
        ("w1b_thm2", "W1b_Thm2_FiveColourSum_9K_le_4N", [0], f_thm2, d_t2),
        ("w1b_thm3", "W1b_Thm3_QuarterOutSpoke_18P_le_13N", [0, 1], f_thm3, d_t3),
        ("w1b_thm4", "W1b_Thm4_Grade5_K_le_14", [0, 1, 2], f_thm4, d_t4),
        ("w1b_join", "W1b_Exact_2f238deb_Join", [3, 4, 5, 6], f_w1b, d_jn),
    ]


# ---------------------------------------------------------------------------
# 2. Exact Python mirror of `TargetCalculus.{termLen, asciiLen, nnfLen}` &
#    `CertifiedShardCompilation.{analyzeStep, analyzeDed, cutChainOverhead}`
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
            extra = max(x_id, max(tc_term_len(le[1]), max(tc_term_len(le[2]), max(tc_ascii_len(tmpl), max(tc_ascii_len(lp), max(se[2], sp[2]))))))
            st = mk(1 + se[0] + sp[0], se[1] + sp[1], extra)
        elif rule == "ind":
            sb, ss = stats[p[0]], stats[p[1]]
            x_id, mat = d[0][1], d[1]
            m0 = subst_form_py(x_id, ("0",), mat)
            ms = subst_form_py(x_id, ("s", ("v", x_id)), mat)
            extra = max(x_id, max(tc_ascii_len(mat), max(tc_nnf_len(m0, True), max(tc_nnf_len(ms, True), max(sb[2], ss[2])))))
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
        "nodes": nodes, "ctxWidth": ctx_w, "maxWidth": max_w,
        "cap": cap, "s_exp": s_exp, "w_exp": w_exp, "cap_exp": cap_exp,
    }


# ---------------------------------------------------------------------------
# 3. Compact DAG-Interning Lean 4 AST Emitter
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
                self.count_term(t[1]); self.count_term(t[2])

    def count_formula(self, f: tuple) -> None:
        self.form_counts[f] += 1
        if self.form_counts[f] == 1:
            tag = f[0]
            if tag == "=":
                self.count_term(f[1]); self.count_term(f[2])
            elif tag == "m":
                self.count_term(f[1])
            elif tag == "!":
                self.count_formula(f[1])
            elif tag in ("&", "|", ">"):
                self.count_formula(f[1]); self.count_formula(f[2])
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
    p20 = json.loads((r2_dir / "r2_b6_phase20_noshadow_and_emitter_splice_receipt.json").read_text(encoding="utf-8"))
    t1 = p20["pure_pa_splice_core_T1"]
    expected[t1["name"]] = (t1["formula_sha256"], int(t1["formula_ascii_len"]))

    p21 = json.loads((r2_dir / "r2_b6_phase21_all_heads_noshadow_receipt.json").read_text(encoding="utf-8"))
    for entry in p21["pure_pa_noshadow_cores_U1a_to_U1f"]:
        expected[entry["name"]] = (entry["formula_sha256"], int(entry["formula_ascii_len"]))

    p23 = json.loads((r2_dir / "r2_b6_phase23_supplier_prewiring_and_compiler_audit_receipt.json").read_text(encoding="utf-8"))
    for entry in p23["pure_pa_noshadow_cores_W1a_W1b"]:
        expected[entry["name"]] = (entry["formula_sha256"], int(entry["formula_ascii_len"]))
    return expected


def export_all(mode: str, out_path: Path) -> dict:
    paths = discover_paths()
    r2_dir = paths["r2_b6_cap_rows"]
    sys.path.insert(0, str(r2_dir))

    import prove_b6_phase20_noshadow_and_emitter_splice as p20
    import prove_b6_phase21_all_heads_noshadow_and_rw_ports as p21
    import prove_b6_phase23_supplier_prewiring_and_compiler_audit as p23
    from tree3_recurrence_proof import Deduction, encode

    expected = load_expected_receipt_hashes(r2_dir)
    pool = LeanAstPool(prefix="r2th")

    # 1. Build T1 (`91`L, SHA-256 `648b17a7...`)
    t1_ded = p20.prove_t1_noshadow_emitter_carrier_lock()
    t1_concl = t1_ded.lines[-1].formula
    t1_enc = encode(t1_concl)
    t1_sha = hashlib.sha256(t1_enc.encode("ascii")).hexdigest()
    exp_t1_sha, exp_t1_len = expected["T1_noshadow_emitter_carrier_lock"]
    assert t1_sha == exp_t1_sha and len(t1_enc) == exp_t1_len and tc_ascii_len(t1_concl) == exp_t1_len
    t1_st = predict_line_stats(t1_ded)

    # 2. Build modular 8-node W1b CutDAG -> EXACT `2f238deb...` (`asciiLen = 1,073,421`)!
    w1b_nodes = build_w1b_modular_cutdag(p23)
    w1b_concl = w1b_nodes[-1][3]
    w1b_enc = encode(w1b_concl)
    w1b_sha = hashlib.sha256(w1b_enc.encode("ascii")).hexdigest()
    exp_w1b_sha, exp_w1b_len = expected["W1b_noshadow_12site_half_radius_arithmetic"]
    assert w1b_sha == exp_w1b_sha, f"W1b SHA mismatch: {w1b_sha} != {exp_w1b_sha}"
    assert len(w1b_enc) == exp_w1b_len and tc_ascii_len(w1b_concl) == exp_w1b_len

    w1b_node_stats: list[dict[str, int]] = []
    w1b_cum_caps: list[int] = []
    for idx, (nkey, nlabel, prems, ntgt, nded) in enumerate(w1b_nodes):
        audit = p23.audit_deduction_lines_and_operands(nded)
        assert audit["all_lines_and_operands_noshadow"], f"Shadowing in {nkey}!"
        nst = predict_line_stats(nded)
        w1b_node_stats.append(nst)
        prem_fs = [w1b_nodes[j][3] for j in prems]
        assert nded.lines[-1].formula == imp_chain_py(prem_fs, ntgt), f"Cut formula mismatch on {nkey}!"
        ncap = nst["cap"] + sum(w1b_cum_caps[j] for j in prems) + cut_chain_overhead(prem_fs, ntgt)
        w1b_cum_caps.append(ncap)

    w1b_total_cap = w1b_cum_caps[-1]
    w1b_total_exp = w1b_total_cap.bit_length()

    # Optional U1a (`898`L) if explicitly requested via `--mode with_u1a`
    u1a_bundle = None
    if mode == "with_u1a":
        u1a_ded = p21.prove_u1a_noshadow_pos_cnt_low_pow2_nbody_num()
        u1a_concl = u1a_ded.lines[-1].formula
        u1a_enc = encode(u1a_concl)
        u1a_sha = hashlib.sha256(u1a_enc.encode("ascii")).hexdigest()
        exp_u1a_sha, exp_u1a_len = expected["U1a_noshadow_pos_cnt_low_pow2_nbody_num"]
        assert u1a_sha == exp_u1a_sha and len(u1a_enc) == exp_u1a_len
        u1a_bundle = (u1a_ded, u1a_concl, u1a_sha, exp_u1a_len, predict_line_stats(u1a_ded))

    # Count all ASTs
    for ln in t1_ded.lines:
        pool.count_step(ln.rule, ln.data)
    pool.count_formula(t1_concl)
    for _, _, _, ntgt, nded in w1b_nodes:
        for ln in nded.lines:
            pool.count_step(ln.rule, ln.data)
        pool.count_formula(ntgt)
        pool.count_formula(nded.lines[-1].formula)
    if u1a_bundle is not None:
        for ln in u1a_bundle[0].lines:
            pool.count_step(ln.rule, ln.data)
        pool.count_formula(u1a_bundle[1])

    # Emit steps & formulas
    t1_steps = [pool.emit_step(ln.rule, ln.parents, ln.data) for ln in t1_ded.lines]
    t1_tgt_str = pool.emit_formula(t1_concl)

    w1b_rendered = []
    for idx, (nkey, nlabel, prems, ntgt, nded) in enumerate(w1b_nodes):
        steps_s = [pool.emit_step(ln.rule, ln.parents, ln.data) for ln in nded.lines]
        tgt_s = pool.emit_formula(ntgt)
        concl_s = pool.emit_formula(nded.lines[-1].formula)
        w1b_rendered.append((nkey, nlabel, prems, steps_s, tgt_s, concl_s, w1b_node_stats[idx], w1b_cum_caps[idx]))

    # Chain A (9-node unified R2 CutDAG): Node 0..7 = W1b, Node 8 = T1, Node 9 = Join `T1 ∧ W1b`!
    join_tw_ded = Deduction()
    h0 = join_tw_ded.infer("hyp", [], [t1_concl])
    h1 = join_tw_ded.infer("hyp", [], [w1b_concl])
    b01 = join_tw_ded.infer("both", [h0, h1])
    join_tw_ded.infer("intro", [h0, join_tw_ded.infer("intro", [h1, b01])])
    join_tw_st = predict_line_stats(join_tw_ded)
    join_tw_target = ("&", t1_concl, w1b_concl)
    chain_a_cap = (
        t1_st["cap"] + w1b_total_cap + join_tw_st["cap"]
        + cut_chain_overhead([t1_concl, w1b_concl], join_tw_target)
    )
    chain_a_exp = chain_a_cap.bit_length()

    # Chain B (live `remediateCutDAG` test): T1 (`648b17a7...`, clean) + shadowed `v906_outer_gen_shadow_cert` -> Join
    f_v906_rem = (
        "A", ("v", 906),
        (">",
         ("A", ("v", 0), ("=", ("+", ("v", 0), ("0",)), ("v", 0))),
         ("=", ("+", ("v", 906), ("0",)), ("v", 906))),
    )
    j2_ded = Deduction()
    h0 = j2_ded.infer("hyp", [], [t1_concl])
    h1 = j2_ded.infer("hyp", [], [f_v906_rem])
    b01 = j2_ded.infer("both", [h0, h1])
    j2_ded.infer("intro", [h0, j2_ded.infer("intro", [h1, b01])])
    j2_st = predict_line_stats(j2_ded)
    v906_cap = 4 * 32768 * (2739 + 32) ** 4
    j2_target = ("&", t1_concl, f_v906_rem)
    chain_b_cap = t1_st["cap"] + v906_cap + j2_st["cap"] + cut_chain_overhead([t1_concl, f_v906_rem], j2_target)
    chain_b_exp = chain_b_cap.bit_length()

    out: list[str] = [
        "/-",
        "  Protocol C (`CP-R2-HALFRADIUS-AND-T1-RW`): Kernel-Compiled Real R2 Phase 20 & 23",
        "  Pure-PA Cores (`T1` + Exact 8-Node Modular `W1b` 12-Site Half-Radius `CutDAG`)",
        "  & Live Multi-Cut `remediateCutDAG` Composition Chains",
        "  ==================================================================================",
        "  Generated by `export_r2_t1_and_halfradius_to_lean.py` (untrusted exporter); ALL",
        "  verification executes strictly inside Lean `4.30.0-rc2`'s kernel (`Init` +",
        "  `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`,",
        "  ZERO custom axioms, ZERO hardcoded paths).",
        "",
        "  Targets embedded and verified bit-for-bit against Phase 20 & 23 receipt JSONs:",
        f"    1. `T1_noshadow_emitter_carrier_lock` (`{len(t1_steps)}` native lines,",
        f"       SHA-256 `{t1_sha[:16]}...`, `asciiLen = {exp_t1_len}`)",
        f"    2. `W1b_noshadow_12site_half_radius_arithmetic` (8-node pure-PA `CutDAG`,",
        f"       `{sum(len(r[3]) for r in w1b_rendered)}` total native lines across 8 zero-shadowing nodes,",
        f"       exact canonical SHA-256 `{w1b_sha[:16]}...`, `asciiLen = {exp_w1b_len}`, proving ALL 4",
        "       subtraction-free PA theorems: `9k <= 4m`, `9K <= 4N`, `18P <= 13N`, grade-5 `¬(15 <= K)`!)",
        "    3. Live multi-cut R2 composition chains:",
        "       - Chain A (10-node R2 `CutDAG` uniting `T1` + all 8 `W1b` nodes -> `T1 ∧ W1b`)",
        "       - Chain B (live `remediateCutDAG` repair of `T1` + shadowed `v906` -> `T1 ∧ v906'`)",
        "-/",
        "",
        "import ProtocolC.TargetCalculus",
        "import ProtocolC.VerifiedReplay",
        "import ProtocolC.NatDedToRWCompiler",
        "import ProtocolC.ReceiptComposition",
        "import ProtocolC.CheckDedNoShadowBridge",
        "import ProtocolC.CertifiedShardCompilation",
        "import ProtocolC.AlphaRemediatedShardCompilation",
        "",
        "namespace ProtocolC.CompiledR2T1AndHalfRadiusRW",
        "",
        "open ProtocolC.TargetCalculus",
        "open ProtocolC.VerifiedReplay",
        "open ProtocolC.NatDedToRWCompiler",
        "open ProtocolC.ReceiptComposition",
        "open ProtocolC.CheckDedNoShadowBridge",
        "open ProtocolC.CertifiedShardCompilation",
        "open ProtocolC.AlphaRemediatedShardCompilation",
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

    axiom_exports: list[str] = []

    # --- Section 2: Real R2 Phase 20 Core `T1` ---
    out.extend([
        f"/-! ## Section 2. Live Kernel-Compiled Phase 20 Core `T1` (`{len(t1_steps)}` Lines, SHA-256 `{t1_sha[:16]}...`) -/",
        "",
        "def t1_dag : ProtocolC.VerifiedReplay.DedDAG := [",
    ])
    for idx, s in enumerate(t1_steps):
        out.append(f"  {s}{',' if idx + 1 < len(t1_steps) else ''}")
    out.extend([
        "]",
        "",
        f"def t1_target : ProtocolC.VerifiedReplay.Formula := {t1_tgt_str}",
        f"def t1_stats : LineStats := ⟨{t1_st['nodes']}, {t1_st['ctxWidth']}, {t1_st['maxWidth']}, true⟩",
        "",
        "set_option maxRecDepth 32768 in",
        "theorem t1_checkDed : ProtocolC.VerifiedReplay.checkDed t1_dag = some t1_target := rfl",
        "set_option maxRecDepth 32768 in",
        "theorem t1_dagArithInd : dagArithInd t1_dag = true := rfl",
        "theorem t1_target_closed : t1_target.isClosed = true := rfl",
        f"theorem t1_target_asciiLen : asciiLen (vrFormToTC t1_target) = {exp_t1_len} := rfl",
        "set_option maxRecDepth 32768 in",
        "theorem t1_noShadow_check : checkLinesNoShadow t1_dag = true := rfl",
        "",
        "theorem t1_noShadowDed :",
        "    HoldsNoShadowDed (checkDed_to_NatDed_public t1_dag t1_target t1_checkDed t1_dagArithInd) :=",
        "  checkLinesNoShadow_implies_HoldsNoShadowDed t1_dag t1_target t1_checkDed t1_dagArithInd t1_noShadow_check",
        "",
        "def t1_rwProof_via_noShadowBridge :=",
        "  compileCheckDed_certified_of_noShadow t1_dag t1_target t1_checkDed t1_dagArithInd t1_noShadow_check",
        "",
        "set_option maxRecDepth 32768 in",
        "theorem t1_analyzeDed : analyzeDed t1_dag = some (t1_target, t1_stats) := rfl",
        "",
        "def t1_certified_rwProof_below_tower_1000 :=",
        "  compileAnalyzedDed_certified_below_tower_1000 t1_dag t1_target t1_stats t1_analyzeDed rfl",
        f"    (s := {t1_st['s_exp']}) (w := {t1_st['w_exp']}) (by decide) (by decide) (by decide)",
        "",
        f"theorem t1_rwLen_lt_pow2 : rwLen t1_certified_rwProof_below_tower_1000.1 < 2 ^ {t1_st['cap_exp']} :=",
        "  Nat.lt_of_le_of_lt t1_certified_rwProof_below_tower_1000.2.2.1 (by decide)",
        "",
        "theorem t1_rwLen_lt_tower_1000 : rwLen t1_certified_rwProof_below_tower_1000.1 < ProtocolC.ReceiptComposition.tower 1000 :=",
        "  Nat.lt_of_le_of_lt t1_certified_rwProof_below_tower_1000.2.2.2.1 tower_5_lt_tower_1000",
        "",
        "theorem t1_sound : ∀ env : Env, holds env (vrFormToTC t1_target) :=",
        "  rwProof_sound t1_certified_rwProof_below_tower_1000.1",
        "",
    ])
    axiom_exports.extend([
        "t1_checkDed", "t1_noShadow_check", "t1_noShadowDed", "t1_rwProof_via_noShadowBridge",
        "t1_analyzeDed", "t1_certified_rwProof_below_tower_1000", "t1_rwLen_lt_pow2",
        "t1_rwLen_lt_tower_1000", "t1_sound",
    ])

    # --- Section 3: Exact 8-Node Modular Pure-PA `W1b` (`2f238deb...`) ---
    out.extend([
        f"/-! ## Section 3. Live Kernel-Compiled Phase 23 `W1b` 12-Site Half-Radius Arithmetic (`2f238deb...`) -/",
        "",
    ])
    for nkey, nlabel, prems, steps_s, tgt_s, concl_s, nst, ncap in w1b_rendered:
        out.append(f"/-! ### Node `{nlabel}` (`{len(steps_s)}` native lines, premises `{prems}`) -/")
        out.append(f"def {nkey}_dag : ProtocolC.VerifiedReplay.DedDAG := [")
        for idx, s in enumerate(steps_s):
            out.append(f"  {s}{',' if idx + 1 < len(steps_s) else ''}")
        out.append("]")
        out.append(f"def {nkey}_target : ProtocolC.VerifiedReplay.Formula := {tgt_s}")
        out.append(f"def {nkey}_concl : ProtocolC.VerifiedReplay.Formula := {concl_s}")
        out.append(f"def {nkey}_stats : LineStats := ⟨{nst['nodes']}, {nst['ctxWidth']}, {nst['maxWidth']}, true⟩")
        out.append("set_option maxRecDepth 32768 in")
        out.append(f"theorem {nkey}_analyzeDed : analyzeDed {nkey}_dag = some ({nkey}_concl, {nkey}_stats) := rfl")
        out.append("")
        axiom_exports.extend([f"{nkey}_analyzeDed"])

    out.extend([
        "/-- Exact canonical Phase 23 `W1b` target formula (`SHA-256 = 2f238deb...`, `asciiLen = 1,073,421`). -/",
        "def w1b_target : ProtocolC.VerifiedReplay.Formula := w1b_join_target",
        "theorem w1b_target_closed : w1b_target.isClosed = true := rfl",
        f"theorem w1b_target_asciiLen : asciiLen (vrFormToTC w1b_target) = {exp_w1b_len} := rfl",
        "",
        "/-- Complete 8-node zero-shadowing pure-PA `CutDAG` proving exact `W1b` (`2f238deb...`). -/",
        "def w1b_cut_dag : ProtocolC.VerifiedReplay.CutDAG := [",
    ])
    for idx, (nkey, nlabel, prems, _, _, _, _, _) in enumerate(w1b_rendered):
        prem_str = "[" + ", ".join(str(j) for j in prems) + "]"
        comma = "," if idx + 1 < len(w1b_rendered) else ""
        out.append(f'  {{ label := "{nlabel}", premises := {prem_str}, target := {nkey}_target, dag := {nkey}_dag, claimedCap := 100000000 }}{comma}')
    out.extend([
        "]",
        "",
        "/-- Live kernel verification of the entire 8-node `W1b` `CutDAG`, reusing all 8 pre-verified node proofs! -/",
        "theorem w1b_cut_analyzed :",
        f"    analyzeCutDAG w1b_cut_dag = some (w1b_target, {w1b_total_cap}) := by",
        "  unfold w1b_cut_dag analyzeCutDAG",
    ])
    for idx, (nkey, _, _, _, _, _, _, _) in enumerate(w1b_rendered):
        out.append("  unfold analyzeCutDAGAux")
        out.append(f"  rw [{nkey}_analyzeDed]; dsimp only")
        if idx + 1 < len(w1b_rendered):
            out.append(f"  simp only [show ({idx} : Nat) < PTree.maxCap by decide, ↓reduceIte]")
    out.extend([
        "  rfl",
        "",
        "/-- **Live Kernel-Compiled `checkDomain`-Passing `TargetCalculus.RWProof` for Exact `W1b` (`2f238deb...`)**:",
        f"    Proves all 4 subtraction-free 12-site half-radius PA theorems with `rwLen ≤ {w1b_total_cap} < 2^{w1b_total_exp} < tower 5 < tower 1000`! -/",
        "def w1b_certified_rwProof_below_tower_1000 :",
        "    { p : RWProof [nnf (vrFormToTC w1b_target) .pos] //",
        "        checkDomain p ∧",
        f"        rwLen p ≤ {w1b_total_cap} ∧",
        "        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧",
        "        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=",
        f"  let hT5 : {w1b_total_cap} ≤ ProtocolC.ReceiptComposition.tower 5 :=",
        f"    le_tower_5_of_le_pow2 (e := {w1b_total_exp}) (by decide) (by decide)",
        f"  let hT1000 : {w1b_total_cap} ≤ ProtocolC.ReceiptComposition.tower 1000 :=",
        "    Nat.le_trans hT5 (Nat.le_of_lt tower_5_lt_tower_1000)",
        "  match compileCutDAG_certified_below_tower_1000 w1b_cut_dag w1b_target",
        f"      {w1b_total_cap} w1b_cut_analyzed hT1000 with",
        "  | ⟨p, hDom, hLen, hT1000'⟩ => ⟨p, hDom, hLen, Nat.le_trans hLen hT5, hT1000'⟩",
        "",
        f"theorem w1b_rwLen_lt_pow2 : rwLen w1b_certified_rwProof_below_tower_1000.1 < 2 ^ {w1b_total_exp} :=",
        "  Nat.lt_of_le_of_lt w1b_certified_rwProof_below_tower_1000.2.2.1 (by decide)",
        "",
        "theorem w1b_rwLen_lt_tower_1000 : rwLen w1b_certified_rwProof_below_tower_1000.1 < ProtocolC.ReceiptComposition.tower 1000 :=",
        "  Nat.lt_of_le_of_lt w1b_certified_rwProof_below_tower_1000.2.2.2.1 tower_5_lt_tower_1000",
        "",
        "theorem w1b_sound : ∀ env : Env, holds env (vrFormToTC w1b_target) :=",
        "  rwProof_sound w1b_certified_rwProof_below_tower_1000.1",
        "",
    ])
    axiom_exports.extend([
        "w1b_target_closed", "w1b_target_asciiLen", "w1b_cut_analyzed",
        "w1b_certified_rwProof_below_tower_1000", "w1b_rwLen_lt_pow2",
        "w1b_rwLen_lt_tower_1000", "w1b_sound",
    ])

    # --- Section 4: Live Multi-Cut R2 Composition Chains & `remediateCutDAG` ---
    out.extend([
        "/-! ## Section 4. Live Multi-Cut R2 Composition Chains & `remediateCutDAG` Certification -/",
        "",
        "/-! ### Chain A: Clean 10-Node Unified R2 Composition (`W1b` 8-Node `CutDAG` + `T1` → `T1 ∧ W1b`) -/",
        "",
        "def r2_t1_w1b_join_target : ProtocolC.VerifiedReplay.Formula := .and t1_target w1b_target",
        "def r2_t1_w1b_join_ded : ProtocolC.VerifiedReplay.DedDAG := [",
        "  .hyp t1_target, .hyp w1b_target, .both 0 1, .intro 1 2, .intro 0 3",
        "]",
        "",
        "def r2_t1_w1b_unified_cut_dag : ProtocolC.VerifiedReplay.CutDAG := [",
    ])
    for nkey, nlabel, prems, _, _, _, _, _ in w1b_rendered:
        prem_str = "[" + ", ".join(str(j) for j in prems) + "]"
        out.append(f'  {{ label := "{nlabel}", premises := {prem_str}, target := {nkey}_target, dag := {nkey}_dag, claimedCap := 100000000 }},')
    out.extend([
        '  { label := "T1_648b17a7", premises := [], target := t1_target, dag := t1_dag, claimedCap := 100000000 },',
        '  { label := "R2_T1_W1b_Unified_Join", premises := [8, 7], target := r2_t1_w1b_join_target, dag := r2_t1_w1b_join_ded, claimedCap := 500000000 }',
        "]",
        "",
        "private theorem r2_t1_w1b_join_analyzed :",
        "    analyzeDed r2_t1_w1b_join_ded =",
        "      some (impChain [t1_target, w1b_target] r2_t1_w1b_join_target,",
        f"            ⟨{join_tw_st['nodes']}, {join_tw_st['ctxWidth']}, {join_tw_st['maxWidth']}, true⟩) := by rfl",
        "",
        "theorem r2_t1_w1b_unified_cut_analyzed :",
        f"    analyzeCutDAG r2_t1_w1b_unified_cut_dag = some (r2_t1_w1b_join_target, {chain_a_cap}) := by",
        "  unfold r2_t1_w1b_unified_cut_dag analyzeCutDAG",
    ])
    for idx, (nkey, _, _, _, _, _, _, _) in enumerate(w1b_rendered):
        out.append("  unfold analyzeCutDAGAux")
        out.append(f"  rw [{nkey}_analyzeDed]; dsimp only")
        out.append(f"  simp only [show ({idx} : Nat) < PTree.maxCap by decide, ↓reduceIte]")
    out.extend([
        "  unfold analyzeCutDAGAux",
        "  rw [t1_analyzeDed]; dsimp only",
        "  simp only [show (8 : Nat) < PTree.maxCap by decide, ↓reduceIte]",
        "  unfold analyzeCutDAGAux",
        "  rw [r2_t1_w1b_join_analyzed]",
        "  rfl",
        "",
        "/-- Single closed literal `checkDomain`-passing `TargetCalculus.RWProof` compiling ALL 10 nodes",
        f"    (`W1b` 8-node `CutDAG` + `T1` → `T1 ∧ W1b`) with `rwLen ≤ {chain_a_cap} < 2^{chain_a_exp} < tower 5 < tower 1000`! -/",
        "def r2_t1_w1b_unified_certified_rw :",
        "    { p : RWProof [nnf (vrFormToTC r2_t1_w1b_join_target) .pos] //",
        "        checkDomain p ∧",
        f"        rwLen p ≤ {chain_a_cap} ∧",
        "        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧",
        "        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=",
        f"  let hT5 : {chain_a_cap} ≤ ProtocolC.ReceiptComposition.tower 5 :=",
        f"    le_tower_5_of_le_pow2 (e := {chain_a_exp}) (by decide) (by decide)",
        f"  let hT1000 : {chain_a_cap} ≤ ProtocolC.ReceiptComposition.tower 1000 :=",
        "    Nat.le_trans hT5 (Nat.le_of_lt tower_5_lt_tower_1000)",
        "  match compileCutDAG_certified_below_tower_1000 r2_t1_w1b_unified_cut_dag r2_t1_w1b_join_target",
        f"      {chain_a_cap} r2_t1_w1b_unified_cut_analyzed hT1000 with",
        "  | ⟨p, hDom, hLen, hT1000'⟩ => ⟨p, hDom, hLen, Nat.le_trans hLen hT5, hT1000'⟩",
        "",
        "/-! ### Chain B: Live `remediateCutDAG` Test on Multi-Cut R2 Composition (`T1` + shadowed `v906` → Join) -/",
        "",
        "def r2_t1_v906_raw_target : ProtocolC.VerifiedReplay.Formula := .and t1_target v906_outer_gen_target",
        "def r2_t1_v906_raw_join_ded : ProtocolC.VerifiedReplay.DedDAG := [",
        "  .hyp t1_target, .hyp v906_outer_gen_target, .both 0 1, .intro 1 2, .intro 0 3",
        "]",
        "def r2_t1_v906_raw_cut_dag : ProtocolC.VerifiedReplay.CutDAG := [",
        '  { label := "T1_648b17a7", premises := [], target := t1_target, dag := t1_dag, claimedCap := 100000000 },',
        '  { label := "v906_shadowed_upstream", premises := [], target := v906_outer_gen_target, dag := v906_outer_gen_shadow_cert, claimedCap := 100000000 },',
        '  { label := "R2_T1_v906_Join", premises := [0, 1], target := r2_t1_v906_raw_target, dag := r2_t1_v906_raw_join_ded, claimedCap := 500000000 }',
        "]",
        "",
        "theorem r2_t1_v906_raw_cut_rejected : analyzeCutDAG r2_t1_v906_raw_cut_dag = none := by",
        "  unfold r2_t1_v906_raw_cut_dag analyzeCutDAG analyzeCutDAGAux",
        "  rw [t1_analyzeDed]; dsimp only",
        "  simp only [show (0 : Nat) < PTree.maxCap by decide, ↓reduceIte]",
        "  unfold analyzeCutDAGAux; rfl",
        "",
        "def r2_t1_v906_remediated_cut_dag : ProtocolC.VerifiedReplay.CutDAG :=",
        "  remediateCutDAG r2_t1_v906_raw_cut_dag",
        "def r2_t1_v906_remediated_target : ProtocolC.VerifiedReplay.Formula :=",
        "  .and t1_target v906_outer_gen_remediated_target",
        "private def r2_t1_v906_remediated_join_ded : ProtocolC.VerifiedReplay.DedDAG := [",
        "  .hyp t1_target, .hyp v906_outer_gen_remediated_target, .both 0 1, .intro 1 2, .intro 0 3",
        "]",
        "private theorem t1_no_shadowing_gen : findShadowingGenVars t1_dag = ([], []) := by rfl",
        "private theorem r2_t1_v906_remediated_cut_dag_eq :",
        "    r2_t1_v906_remediated_cut_dag =",
        '      [ { label := "T1_648b17a7", premises := [], target := t1_target, dag := t1_dag, claimedCap := 100000000 },',
        '        { label := "v906_shadowed_upstream", premises := [], target := v906_outer_gen_remediated_target, dag := v906_outer_gen_remediated_dag, claimedCap := 100000000 },',
        '        { label := "R2_T1_v906_Join", premises := [0, 1], target := r2_t1_v906_remediated_target, dag := r2_t1_v906_remediated_join_ded, claimedCap := 500000000 } ] := by',
        "  unfold r2_t1_v906_remediated_cut_dag remediateCutDAG r2_t1_v906_raw_cut_dag",
        "  unfold remediateCutDAGAux",
        "  have ht1Int : t1_dag.any stepNeedsInternalRem = false := by rfl",
        "  have hRepNil : ∀ f : ProtocolC.VerifiedReplay.Formula, replaceFormSub [] f = f := fun f => by unfold replaceFormSub; rfl",
        "  simp only [List.isEmpty_nil, ↓reduceIte, hRepNil, t1_no_shadowing_gen, ht1Int, Bool.not_false, Bool.and_self, beq_self_eq_true]",
        "  rfl",
        "",
        "private theorem r2_t1_v906_remediated_join_analyzed :",
        "    analyzeDed r2_t1_v906_remediated_join_ded =",
        "      some (impChain [t1_target, v906_outer_gen_remediated_target] r2_t1_v906_remediated_target,",
        f"            ⟨{j2_st['nodes']}, {j2_st['ctxWidth']}, {j2_st['maxWidth']}, true⟩) := by rfl",
        "",
        "theorem r2_t1_v906_remediated_cut_analyzed :",
        f"    analyzeCutDAG r2_t1_v906_remediated_cut_dag = some (r2_t1_v906_remediated_target, {chain_b_cap}) := by",
        "  rw [r2_t1_v906_remediated_cut_dag_eq]",
        "  unfold analyzeCutDAG analyzeCutDAGAux",
        "  rw [t1_analyzeDed]; dsimp only",
        "  simp only [show (0 : Nat) < PTree.maxCap by decide, ↓reduceIte]",
        "  unfold analyzeCutDAGAux",
        "  rw [v906_outer_gen_remediated_analyzed]; dsimp only",
        "  simp only [show (1 : Nat) < PTree.maxCap by decide, ↓reduceIte]",
        "  unfold analyzeCutDAGAux",
        "  rw [r2_t1_v906_remediated_join_analyzed]",
        "  rfl",
        "",
        "def r2_t1_v906_remediated_cut_certified_rw :",
        "    { p : RWProof [nnf (vrFormToTC r2_t1_v906_remediated_target) .pos] //",
        "        checkDomain p ∧",
        f"        rwLen p ≤ {chain_b_cap} ∧",
        "        rwLen p ≤ ProtocolC.ReceiptComposition.tower 5 ∧",
        "        rwLen p ≤ ProtocolC.ReceiptComposition.tower 1000 } :=",
        f"  let hT5 : {chain_b_cap} ≤ ProtocolC.ReceiptComposition.tower 5 :=",
        f"    le_tower_5_of_le_pow2 (e := {chain_b_exp}) (by decide) (by decide)",
        f"  let hT1000 : {chain_b_cap} ≤ ProtocolC.ReceiptComposition.tower 1000 :=",
        "    Nat.le_trans hT5 (Nat.le_of_lt tower_5_lt_tower_1000)",
        "  match compileCutDAG_certified_below_tower_1000 r2_t1_v906_remediated_cut_dag r2_t1_v906_remediated_target",
        f"      {chain_b_cap} r2_t1_v906_remediated_cut_analyzed hT1000 with",
        "  | ⟨p, hDom, hLen, hT1000'⟩ => ⟨p, hDom, hLen, Nat.le_trans hLen hT5, hT1000'⟩",
        "",
    ])
    axiom_exports.extend([
        "r2_t1_w1b_unified_cut_analyzed", "r2_t1_w1b_unified_certified_rw",
        "r2_t1_v906_raw_cut_rejected", "r2_t1_v906_remediated_cut_analyzed",
        "r2_t1_v906_remediated_cut_certified_rw",
    ])

    out.append("end ProtocolC.CompiledR2T1AndHalfRadiusRW")
    out.append("")
    out.append("-- Pure-kernel axiom audit: MUST be ⊆ {propext, Classical.choice, Quot.sound}")
    for ex in axiom_exports:
        out.append(f"#print axioms ProtocolC.CompiledR2T1AndHalfRadiusRW.{ex}")

    out_path.write_text("\n".join(out) + "\n", encoding="utf-8", newline="\n")
    return {
        "out": str(out_path.name),
        "t1": {"lines": len(t1_steps), "sha256": t1_sha, "ascii_len": exp_t1_len, "stats": t1_st},
        "w1b_modular": {
            "sha256": w1b_sha,
            "ascii_len": exp_w1b_len,
            "total_lines": sum(len(r[3]) for r in w1b_rendered),
            "nodes": [
                {"key": r[0], "label": r[1], "lines": len(r[3]), "premises": r[2], "stats": r[6], "cum_cap": r[7]}
                for r in w1b_rendered
            ],
            "total_cap": w1b_total_cap,
            "cap_exp": w1b_total_exp,
        },
        "chain_a_unified": {"total_cap": chain_a_cap, "cap_exp": chain_a_exp},
        "chain_b_remediated": {"total_cap": chain_b_cap, "cap_exp": chain_b_exp},
    }


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Export real R2 Phase 20/23 pure-PA cores (T1 + modular exact 8-node W1b) & multi-cut chains to Lean 4."
    )
    parser.add_argument("--mode", default="standard", choices=["standard", "with_u1a"])
    parser.add_argument("--out", default=None)
    args = parser.parse_args()
    paths = discover_paths()
    out_path = (
        Path(args.out).resolve()
        if args.out
        else paths["protocol_c_lean"] / "ProtocolC" / "CompiledR2T1AndHalfRadiusRW.lean"
    )
    summary = export_all(args.mode, out_path)
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
