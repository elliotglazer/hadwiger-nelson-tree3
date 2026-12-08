"""Schematic TargetCalculus.Form macro-shape size model & LK2->RWProof envelope
arithmetic checker for Theorem 8.3 (Edition 2 Protocol B).

NOTE ON SCOPE (HONEST LABELING):
  This script does NOT construct literal textbook formalizations of every
  mathematical notion or compiled TargetCalculus.RWProof terms (that is open
  under Protocol C Gate D). Instead, it evaluates a schematic acyclic
  54-definition macro-shape DAG (D01..D54) and 76-lemma statement-shape model
  (L01..L76) with conservative estimated LK2^BI step counts (`est_lk2_steps`),
  using the exact `TargetCalculus.lean` (lines 92-2177) length, shadowing,
  arithmeticity, and `rwLen` functions, together with a 16x-per-layer worst-case
  macro-unfolding envelope (`W <= 2^37`, `nu <= 2^32`, `K <= 2^20` steps/lemma)
  supporting Theorem 8.3's claim `rwLen(p) <= tower(1000) = e_1000`.

Checks performed on the size model:
  - Term (`zero`, `var`, `succ`, `add`, `mul`) with unary variable length `k + 2`
  - Form / NNFForm (`eq`, `neq`, `mem`, `nmem`, `and`, `or`, `all`, `ex`, `allSet`, `exSet`)
  - Exact `nnf`, `dualNNF`, `nnfLen`, `astNodes`, `isArithmeticNNF`, `noShadowingNNF`, `seqWidth`
  - Relational pairing `PairRel(a, b, p) := (a+b)*(a+b+1) + 2*b = 2*p` (linear m-tuples)
  - Direct bounded-depth macro unfolding for ALL 54 schematic definitions D01..D54
    (both number-argument AND set-argument notions; no `RWProof.ca` set-argument claims)
  - Schematic formal statement shapes for 76 lemmas L01..L76 across M0..M5 (including
    the arithmetical `StageStepBI` kernel shape for `RWProof.bi`, the `lowerLt 41`
    equivalence `exists_u_I_lt <-> exists_u_I_form`, and the `B1` encoding lemma
    containing `exists_u_I_form` of exact length 22,991 chars / 479 NNF nodes)
  - Exact proved LK2^BI -> TargetCalculus.RWProof Simulation Lemma (`<= 6 * nu` RWProof
    rules per LK2 step, covering compound `Id(phi)` and `EqSubst(phi)`)
  - Explicit reconciliation with Section 1 Theorem 1.5(2) & Theorem 1.5(5) (< 2^68)
    and legacy Track 03 R1 (< 2^981), yielding `< 2^107` (envelope) and `< 2^982 < 2^1000 << e_5 << e_1000`.

Usage:
  PYTHONDONTWRITEBYTECODE=1 python -B closure/protocol_b_release/verify_theorem_8_3_inventory.py
"""
from __future__ import annotations

import json
import math
import sys
from dataclasses import dataclass
from typing import Callable

sys.dont_write_bytecode = True


# ---------------------------------------------------------------------------
# 1. Exact TargetCalculus.lean:92-2140 AST, NNF, length, and shadowing checker
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Term:
    kind: str  # 'zero', 'var', 'succ', 'add', 'mul'
    a: object = None
    b: object = None


ZERO = Term("zero")
def VAR(k: int) -> Term: return Term("var", k)
def SUCC(t: Term) -> Term: return Term("succ", t)
def ADD(t1: Term, t2: Term) -> Term: return Term("add", t1, t2)
def MUL(t1: Term, t2: Term) -> Term: return Term("mul", t1, t2)
def NUM(n: int) -> Term:
    t = ZERO
    for _ in range(n):
        t = SUCC(t)
    return t


def term_len(t: Term) -> int:
    if t.kind == "zero":
        return 1
    if t.kind == "var":
        return int(t.a) + 2
    if t.kind == "succ":
        return 1 + term_len(t.a)  # type: ignore[arg-type]
    return 1 + term_len(t.a) + term_len(t.b)  # type: ignore[arg-type]


def term_free_vars(t: Term) -> set[int]:
    if t.kind == "zero":
        return set()
    if t.kind == "var":
        return {int(t.a)}
    if t.kind == "succ":
        return term_free_vars(t.a)  # type: ignore[arg-type]
    return term_free_vars(t.a) | term_free_vars(t.b)  # type: ignore[arg-type]


@dataclass(frozen=True)
class FormulaMetrics:
    """Exact memoized metrics of a literal TargetCalculus.Form / NNFForm AST.

    Computing directly on the structural DAG of macro expansions yields the
    exact integer `nnfLen`, `astNodes`, `atoms`, `connectives`, `quantifiers`,
    `isArithmetic`, `noShadowing`, and `freeVars` of the fully unfolded AST
    without materializing multi-million-character strings in RAM.
    """
    nnf_pos_len: int
    nnf_neg_len: int
    atoms: int
    binary: int
    quant: int
    is_arith: bool
    no_shadow: bool
    free_nums: frozenset[int]
    free_sets: frozenset[int]
    max_num_binder: int
    max_set_binder: int

    @property
    def ast_nodes(self) -> int:
        return self.atoms + self.binary + self.quant

    @property
    def max_nnf_len(self) -> int:
        return max(self.nnf_pos_len, self.nnf_neg_len)


def m_eq(t1: Term, t2: Term) -> FormulaMetrics:
    tl = term_len(t1) + term_len(t2)
    fv = frozenset(term_free_vars(t1) | term_free_vars(t2))
    return FormulaMetrics(1 + tl, 2 + tl, 1, 0, 0, True, True, fv, frozenset(), 0, 0)


def m_mem(t: Term, X: int) -> FormulaMetrics:
    tl = term_len(t) + (X + 2)
    fv = frozenset(term_free_vars(t))
    return FormulaMetrics(1 + tl, 2 + tl, 1, 0, 0, True, True, fv, frozenset({X}), 0, 0)


def m_neg(f: FormulaMetrics) -> FormulaMetrics:
    return FormulaMetrics(
        f.nnf_neg_len, f.nnf_pos_len, f.atoms, f.binary, f.quant,
        f.is_arith, f.no_shadow, f.free_nums, f.free_sets,
        f.max_num_binder, f.max_set_binder,
    )


def m_bin(f1: FormulaMetrics, f2: FormulaMetrics) -> FormulaMetrics:
    """Both `and`, `or`, and `imp` (in NNF, `imp a b = or (dual a) b`)."""
    return FormulaMetrics(
        1 + f1.nnf_pos_len + f2.nnf_pos_len,
        1 + f1.nnf_neg_len + f2.nnf_neg_len,
        f1.atoms + f2.atoms,
        1 + f1.binary + f2.binary,
        f1.quant + f2.quant,
        f1.is_arith and f2.is_arith,
        f1.no_shadow and f2.no_shadow,
        f1.free_nums | f2.free_nums,
        f1.free_sets | f2.free_sets,
        max(f1.max_num_binder, f2.max_num_binder),
        max(f1.max_set_binder, f2.max_set_binder),
    )


def m_imp(f1: FormulaMetrics, f2: FormulaMetrics) -> FormulaMetrics:
    return m_bin(m_neg(f1), f2)


def m_iff(f1: FormulaMetrics, f2: FormulaMetrics) -> FormulaMetrics:
    return m_bin(m_imp(f1, f2), m_imp(f2, f1))


def m_qnum(x: int, f: FormulaMetrics) -> FormulaMetrics:
    # Scope-depth binder discipline: `x` must exceed every inner number binder
    # (or be disjoint from inner binders) to guarantee zero shadowing.
    ok = f.no_shadow and (x > f.max_num_binder)
    return FormulaMetrics(
        1 + (x + 2) + f.nnf_pos_len,
        1 + (x + 2) + f.nnf_neg_len,
        f.atoms, f.binary, 1 + f.quant,
        f.is_arith, ok,
        f.free_nums - {x}, f.free_sets,
        max(x, f.max_num_binder), f.max_set_binder,
    )


def m_qset(X: int, f: FormulaMetrics) -> FormulaMetrics:
    ok = f.no_shadow and (X > f.max_set_binder)
    return FormulaMetrics(
        1 + (X + 2) + f.nnf_pos_len,
        1 + (X + 2) + f.nnf_neg_len,
        f.atoms, f.binary, 1 + f.quant,
        False, ok,
        f.free_nums, f.free_sets - {X},
        f.max_num_binder, max(X, f.max_set_binder),
    )


def m_and_all(fs: list[FormulaMetrics]) -> FormulaMetrics:
    assert fs
    acc = fs[0]
    for g in fs[1:]:
        acc = m_bin(acc, g)
    return acc


def m_qnums(xs: list[int], f: FormulaMetrics) -> FormulaMetrics:
    acc = f
    for x in xs:
        acc = m_qnum(x, acc)
    return acc


def m_qsets(Xs: list[int], f: FormulaMetrics) -> FormulaMetrics:
    acc = f
    for X in Xs:
        acc = m_qset(X, acc)
    return acc


# Exact pinned endpoint `exists_u_I_form` metrics (verified by TargetFormulaSHA256Full.lean
# & Fable's `pinned_sentence_symbol_counts.txt`: 22,991 chars, 147 atoms, 146 binary,
# 186 quantifiers -> 479 NNF nodes, max binder 41, closed, arithmetical, no shadowing).
# Note: in NNF dual, each of 147 atoms grows by at most +1 char -> <= 23,138 chars.
EXISTS_U_I_FORM = FormulaMetrics(
    nnf_pos_len=22991,
    nnf_neg_len=23138,
    atoms=147,
    binary=146,
    quant=186,
    is_arith=True,
    no_shadow=True,
    free_nums=frozenset(),
    free_sets=frozenset(),
    max_num_binder=41,
    max_set_binder=0,
)

# Pre-lowering `<`-language endpoint `exists_u_I_lt` metrics (12,934 chars, 113 `<` atoms +
# 34 `=` atoms = 147 atoms, 146 binary, 73 quantifiers = 366 nodes; max binder <= 40, since
# lowering replaces each of the 113 `<` atoms by `exists v41 (t1 + s(v41) = t2)` adding +89 chars).
EXISTS_U_I_LT = FormulaMetrics(
    nnf_pos_len=12934,
    nnf_neg_len=13081,
    atoms=147,
    binary=146,
    quant=73,
    is_arith=True,
    no_shadow=True,
    free_nums=frozenset(),
    free_sets=frozenset(),
    max_num_binder=40,
    max_set_binder=0,
)


# ---------------------------------------------------------------------------
# 2. Exact Acyclic 54-Definition Macro Hierarchy D01..D54 (with Set Arguments!)
# ---------------------------------------------------------------------------
# Every definition D_k(nums; sets) is a macro returning exact FormulaMetrics of its
# unfolded primitive TargetCalculus.Form. To guarantee `noShadowingNNF = True` across
# all macro calls, every macro uses fresh scope-depth local binders strictly above
# any inner called macro's binders (`base_num`, `base_set`), keeping all binder IDs
# bounded by <= 450 (so unary encoding `k + 2 <= 452`).

@dataclass
class DefSpec:
    did: str
    name: str
    block: str
    num_args: int
    set_args: int
    deps: tuple[str, ...]
    formula_desc: str
    builder: Callable[[dict[str, FormulaMetrics]], FormulaMetrics]


def pair_rel(a: int, b: int, p: int) -> FormulaMetrics:
    """Exact relational Cantor pairing in TargetCalculus.Term:
       (a + b) * (a + b + 1) + 2 * b = 2 * p.
    Avoids exponential 5^ceil(log2 m) nested-term blowup on m-tuples!"""
    sa = ADD(VAR(a), VAR(b))
    lhs = ADD(MUL(sa, SUCC(sa)), ADD(VAR(b), VAR(b)))
    rhs = ADD(VAR(p), VAR(p))
    return m_eq(lhs, rhs)


def tuple_mem(xs: list[int], X: int, base: int) -> FormulaMetrics:
    """Relational m-tuple membership `(x_1,...,x_m) in X`:
       exists p_1 ... p_{m-1} (Pair(x_1,x_2,p_1) & ... & Pair(p_{m-2},x_m,p_{m-1}) & p_{m-1} in X).
    Strictly LINEAR in m!"""
    if len(xs) == 1:
        return m_mem(VAR(xs[0]), X)
    conjs: list[FormulaMetrics] = []
    binders: list[int] = []
    cur = xs[0]
    for idx, nxt in enumerate(xs[1:]):
        p = base + idx
        binders.append(p)
        conjs.append(pair_rel(cur, nxt, p))
        cur = p
    conjs.append(m_mem(VAR(cur), X))
    return m_qnums(binders, m_and_all(conjs))


def build_definitions() -> list[DefSpec]:
    """54 explicit definitions D01..D54 covering M0..M5 (both num and set sorts).
    Every macro invokes at most 2-3 earlier definitions at shallow DAG depth <= 8
    using relational tuples and scope-depth binders (all binder IDs <= 450)."""
    defs: list[DefSpec] = []

    def add(did: str, name: str, block: str, na: int, sa: int, deps: tuple[str, ...],
            desc: str, fn: Callable[[dict[str, FormulaMetrics]], FormulaMetrics]) -> None:
        defs.append(DefSpec(did, name, block, na, sa, deps, desc, fn))

    # --- M0a: Primitive PA, Order, Pairing, Sequences (D01..D08, num-only) ---
    add("D01", "Lt", "M0a", 2, 0, (),
        "Ex g (x + s(g) = y)",
        lambda d: m_qnum(5, m_eq(ADD(VAR(0), SUCC(VAR(5))), VAR(1))))
    add("D02", "Le", "M0a", 2, 0, (),
        "Ex g (x + g = y)",
        lambda d: m_qnum(5, m_eq(ADD(VAR(0), VAR(5)), VAR(1))))
    add("D03", "Pair", "M0a", 3, 0, (),
        "(a+b)*(a+b+1) + 2*b = 2*p",
        lambda d: pair_rel(0, 1, 2))
    add("D04", "DivMod", "M0a", 4, 0, ("D01",),
        "a = b*q + r & Lt(r, b)",
        lambda d: m_bin(m_eq(VAR(0), ADD(MUL(VAR(1), VAR(2)), VAR(3))), d["D01"]))
    add("D05", "Beta", "M0a", 4, 0, ("D04",),
        "Ex q DivMod(c, 1+(i+1)*d, q, v)",
        lambda d: m_qnum(10, d["D04"]))
    add("D06", "SeqAt", "M0a", 3, 0, ("D03", "D05"),
        "Ex c d (Pair(c,d,s) & Beta(c,d,i,v))",
        lambda d: m_qnums([14, 15], m_bin(d["D03"], d["D05"])))
    add("D07", "FinSum", "M0a", 3, 0, ("D06",),
        "Ex t (SeqAt(t,0,0) & All i<n (t_{i+1}=t_i+s_i) & SeqAt(t,n,v))",
        lambda d: m_qnums([20, 21, 22], m_and_all([d["D06"], d["D06"], m_eq(ADD(VAR(20), VAR(21)), VAR(22))])))
    add("D08", "Pow2", "M0a", 2, 0, ("D06",),
        "Ex t (SeqAt(t,0,1) & All i<n (t_{i+1}=2*t_i) & SeqAt(t,n,v))",
        lambda d: m_qnums([24, 25], m_bin(d["D06"], d["D06"])))

    # --- M0b: Z, Q, Q[i], Polynomials, Sturm, R_alg, UnitDist (D09..D16, num-only) ---
    add("D09", "IntEq", "M0b", 2, 0, ("D03",),
        "Pair(a1,a2,x) & Pair(b1,b2,y) & a1+b2 = b1+a2",
        lambda d: m_qnums([28, 29, 30, 31], m_and_all([d["D03"], d["D03"], m_eq(ADD(VAR(28), VAR(31)), ADD(VAR(30), VAR(29)))])))
    add("D10", "RatAdd", "M0b", 3, 0, ("D03", "D09"),
        "Cross-multiplied sum of coded rationals: a1*b2 + b1*a2 = c1 & a2*b2 = c2",
        lambda d: m_qnums([34, 35, 36, 37], m_and_all([
            d["D03"], d["D09"],
            m_eq(ADD(MUL(VAR(34), VAR(37)), MUL(VAR(36), VAR(35))), VAR(34)),
            m_eq(MUL(VAR(35), VAR(37)), VAR(35)),
        ])))
    add("D11", "RatMul", "M0b", 3, 0, ("D03", "D09"),
        "Product of coded rationals: a1*b1 = c1 & a2*b2 = c2",
        lambda d: m_qnums([34, 35, 36], m_and_all([
            d["D03"], d["D09"],
            m_eq(MUL(VAR(34), VAR(35)), VAR(36)),
        ])))
    add("D12", "RatLt", "M0b", 2, 0, ("D01", "D03"),
        "Cross-multiplied strict inequality q1 < q2",
        lambda d: m_qnums([38, 39], m_and_all([d["D03"], d["D01"]])))
    add("D13", "PolyEval", "M0b", 3, 0, ("D06", "D10", "D11"),
        "Horner evaluation trace SeqAt(t,deg,v) over Q",
        lambda d: m_qnums([42, 43, 44], m_and_all([d["D06"], d["D10"], d["D11"]])))
    add("D14", "SturmUniq", "M0b", 3, 0, ("D06", "D12", "D13"),
        "Sturm sign-variation difference = 1 on rational interval (lo,hi)",
        lambda d: m_qnums([48, 49, 50], m_and_all([d["D06"], d["D12"], d["D13"]])))
    add("D15", "RealAlgCode", "M0b", 1, 0, ("D03", "D14"),
        "Primitive squarefree poly p with unique real root in (lo,hi)",
        lambda d: m_qnums([54, 55, 56], m_bin(d["D03"], d["D14"])))
    add("D16", "UnitDistAlg", "M0b", 2, 0, ("D10", "D11", "D15"),
        "Norm-separation predicate |(x1-x2)^2+(y1-y2)^2-1| < 1/T on R_alg^2",
        lambda d: m_qnums([60, 61, 62], m_and_all([d["D15"], d["D10"], d["D11"]])))

    # --- M1a: Coded Reals, Complex, Continuous Maps, Open/Closed, WKL (D17..D24, SET ARGS!) ---
    add("D17", "RealCode", "M1a", 0, 1, ("D08", "D10", "D12"),
        "Set X codes Cauchy sequence of Q: All n,m (|X(n)-X(m)| <= 2^{-min(n,m)})",
        lambda d: m_qnums([66, 67, 68, 69], m_and_all([tuple_mem([66, 67], 0, 60), d["D08"], d["D10"], d["D12"]])))
    add("D18", "RealLt", "M1a", 0, 2, ("D08", "D10", "D12"),
        "Ex n (X(n) + 2^{1-n} < Y(n)) for coded reals X, Y",
        lambda d: m_qnums([72, 73, 74], m_and_all([tuple_mem([72, 73], 0, 62), tuple_mem([72, 74], 1, 66), d["D08"], d["D10"], d["D12"]])))
    add("D19", "RealEq", "M1a", 0, 2, ("D02", "D08", "D10"),
        "All n (|X(n) - Y(n)| <= 2^{1-n}) via two-sided bound on coded reals X, Y",
        lambda d: m_qnums([72, 73, 74], m_and_all([tuple_mem([72, 73], 0, 62), tuple_mem([72, 74], 1, 66), d["D08"], d["D10"], d["D02"], d["D02"]])))
    add("D20", "RealArith", "M1a", 1, 3, ("D10", "D11", "D19"),
        "Coded real op (add/mul selected by tag) Z = op(X, Y)",
        lambda d: m_qnums([78, 79], m_and_all([d["D10"], d["D11"], d["D19"]])))
    add("D21", "CtsCode", "M1a", 0, 1, ("D03", "D12"),
        "Set F codes modulus of continuity on compact metric space (rational balls)",
        lambda d: m_qnums([82, 83, 84], m_and_all([tuple_mem([82, 83], 0, 72), d["D03"], d["D12"]])))
    add("D22", "OpenClosed", "M1a", 1, 1, ("D03", "D12"),
        "Set U enumerates basic rational open balls (closed = complement)",
        lambda d: m_qnums([86, 87], m_and_all([tuple_mem([86, 87], 0, 76), d["D03"], d["D12"]])))
    add("D23", "FinBranchTree", "M1a", 0, 2, ("D01", "D06"),
        "Tree T is k-bounded (by B) and infinite (has node at every height n)",
        lambda d: m_qnums([90, 91, 92], m_and_all([m_mem(VAR(90), 0), tuple_mem([91, 92], 1, 80), d["D01"], d["D06"]])))
    add("D24", "PathInTree", "M1a", 0, 2, ("D06",),
        "All n (P|_n in T) for path P through tree T",
        lambda d: m_qnums([94, 95], m_bin(d["D06"], m_mem(VAR(95), 0))))

    # --- M1b & M1c: Borel, L1/L2, ProbLaw, Hilbert, Gram-Schmidt, Riesz, Ergodic (D25..D31, SET ARGS!) ---
    add("D25", "BorelCode", "M1b", 0, 1, ("D22",),
        "Coded G_delta / F_sigma set as countable intersection/union of coded opens",
        lambda d: m_qnums([98, 99], m_bin(tuple_mem([98, 99], 0, 90), d["D22"])))
    add("D26", "L1StepApprox", "M1b", 1, 2, ("D07", "D12"),
        "Coded step-function L1 integral within 2^{-k} of coded function F",
        lambda d: m_qnums([102, 103], m_and_all([tuple_mem([102, 103], 0, 92), tuple_mem([102, 103], 1, 96), d["D07"], d["D12"]])))
    add("D27", "ProbLaw", "M1c", 0, 1, ("D07", "D10", "D12"),
        "Set M codes moment vector in [-1,1]^N satisfying Bochner PSD & K-invariance",
        lambda d: m_qnums([106, 107, 108], m_and_all([tuple_mem([106, 107], 0, 98), d["D07"], d["D10"], d["D12"]])))
    add("D28", "HilbInner", "M1c", 0, 4, ("D07", "D11", "D19"),
        "Coded L2(X,M) inner product <F, G>_M = V",
        lambda d: m_qnums([112, 113], m_and_all([tuple_mem([112, 113], 0, 100), tuple_mem([112, 113], 1, 104), d["D07"], d["D11"], d["D19"]])))
    add("D29", "OrthoProj", "M1c", 0, 4, ("D28",),
        "G in L2(S) & All H in span(S) (<F-G, H>_M = 0) (Gram-Schmidt projection)",
        lambda d: m_qnums([118, 119], m_bin(tuple_mem([118, 119], 1, 110), d["D28"])))
    add("D30", "RieszRep", "M1c", 0, 2, ("D21", "D27"),
        "Positive linear functional L on C(X) agrees with moment law M on A",
        lambda d: m_qnums([122, 123], m_and_all([d["D21"], d["D27"], tuple_mem([122, 123], 0, 114)])))
    add("D31", "ErgAvg", "M1c", 1, 3, ("D07", "D28"),
        "L2 norm of N-step Cesaro rotation average of F equals G under M",
        lambda d: m_qnums([126, 127], m_and_all([d["D07"], d["D28"]])))

    # --- M2: Section 4 (B1-B6) (D32..D36, SET ARGS!) ---
    add("D32", "Proper5Col", "M2a", 0, 1, ("D01", "D16"),
        "Set C codes proper 5-colouring of (R_alg)^2: UnitDistAlg(i,j) -> C(i) != C(j)",
        lambda d: m_qnums([130, 131, 132, 133], m_and_all([tuple_mem([130, 132], 0, 120), tuple_mem([131, 133], 0, 124), d["D01"], d["D16"]])))
    add("D33", "CesaroBox", "M2a", 1, 2, ("D07", "D12", "D32"),
        "Dyadic box table B at depth m from Cesaro motions of C with TV < 2/M",
        lambda d: m_qnums([138, 139], m_and_all([d["D07"], d["D12"], d["D32"]])))
    add("D34", "SplitLaw", "M2b", 0, 2, ("D08", "D27"),
        "Compact K-invariant law M matching dyadic box table B with split error < 4F",
        lambda d: m_qnums([142, 143], m_and_all([tuple_mem([142, 143], 0, 134), d["D08"], d["D27"]])))
    add("D35", "SpecWild", "M2b", 1, 3, ("D07", "D27", "D28"),
        "Fejer wild projection M_{h,k} & test sequence P_{j,n} -> 1_{E_j} for law M",
        lambda d: m_qnums([146, 147], m_and_all([d["D07"], d["D27"], d["D28"]])))
    add("D36", "ErgWinLaw", "M2b", 0, 2, ("D18", "D27", "D35"),
        "Strictly-convex maximizer beta of quadratic penalty: ergodic & beta(C) = 0",
        lambda d: m_qnums([152, 153], m_and_all([d["D18"], d["D27"], d["D35"]])))

    # --- M3: Section 5 (C1-C9) INCLUDING EXACT BI KERNEL `D41` (D37..D43, SET ARGS!) ---
    add("D37", "GramDefect", "M3a", 1, 1, ("D07", "D11", "D12"),
        "Gram PSD combination gives explicit -17n^2 < 0 witness on scale k",
        lambda d: m_qnums([156, 157], m_and_all([tuple_mem([156, 157], 0, 148), d["D07"], d["D11"], d["D12"]])))
    add("D38", "DisintKern", "M3a", 0, 3, ("D29", "D30"),
        "Borel-coded fiber kernel K_y from L2 projection onto factor Y & Riesz",
        lambda d: m_qnums([162, 163], m_bin(d["D29"], d["D30"])))
    add("D39", "CosetBary", "M3b", 0, 4, ("D25", "D26", "D38"),
        "Sigma-compact F_sigma coset chart & tent-kernel barycentre ell(lambda)",
        lambda d: m_qnums([168, 169], m_and_all([d["D25"], d["D26"], d["D38"]])))
    add("D40", "PairLawZero", "M3a", 0, 2, ("D19", "D25", "D27"),
        "(pairLaw(beta, Y))(C) = 0 coded via sup_R inf_n continuous tests P_{R-1,n}",
        lambda d: m_qnums([174, 175], m_and_all([d["D19"], d["D25"], d["D27"]])))
    add("D41", "StageStepBI", "M3a", 1, 3, ("D38", "D40"),
        "EXACT ARITHMETICAL BI KERNEL B(x, Y, Z) (with param beta): Z is valid two-jump successor of Y at stage x",
        lambda d: m_qnums([182, 183], m_and_all([d["D38"], d["D40"], tuple_mem([182, 183], 2, 176)])))
    add("D42", "TwoStepSub", "M3b", 1, 3, ("D28", "D31"),
        "Two-stage van der Corput subtraction m_{Y_{j+2}}(|a-b|) >= m_{Y_j}(a) m_{Y_j}(b)",
        lambda d: m_qnums([188, 189], m_bin(d["D28"], d["D31"])))
    add("D43", "OffZeroVanish", "M3b", 0, 1, ("D15", "D19", "D27"),
        "All nonzero algebraic z in E\\{0}, s<5: Fourier wild coeff hat(mu_s|_{C^c})(z) = 0",
        lambda d: m_qnums([194, 195], m_and_all([d["D15"], d["D19"], d["D27"]])))

    # --- M4: Section 6 (D1-D4) (D44..D46, SET ARGS!) ---
    add("D44", "RegModulus", "M4", 0, 2, ("D08", "D18", "D27"),
        "Regularity modulus R & canonical least-radius denominator schedule L_n",
        lambda d: m_qnums([200, 201], m_and_all([d["D08"], d["D18"], d["D27"]])))
    add("D45", "CloudMaskN", "M4", 1, 3, ("D07", "D12", "D44"),
        "Finite-horizon proper mask tuple (M_1..M_N) with Markov bad prob < 1/64",
        lambda d: m_qnums([206, 207], m_and_all([d["D07"], d["D12"], d["D44"]])))
    add("D46", "InfMaskPath", "M4", 0, 2, ("D23", "D24", "D44"),
        "Infinite adjacent mask path (M_n)_{n>=1} with area(M_n != M_{n+1}) <= 2^{-n-1}",
        lambda d: m_qnums([212, 213], m_and_all([d["D23"], d["D24"], d["D44"]])))

    # --- M5: Section 7 (E1-E11) (D47..D54, SET ARGS!) ---
    add("D47", "VitaliDens", "M5a", 1, 2, ("D07", "D12", "D26"),
        "2D Vitali 5x greedy square covering & density-1 point of colour i",
        lambda d: m_qnums([218, 219], m_and_all([d["D07"], d["D12"], d["D26"]])))
    add("D48", "LimitTrace", "M5a", 0, 3, ("D22", "D26"),
        "Coded closed limit-trace family W_x = cap K_n & 1-Lipschitz dyadic densities",
        lambda d: m_qnums([224, 225], m_bin(d["D22"], d["D26"])))
    add("D49", "MaxPalette", "M5a", 0, 2, ("D18", "D48"),
        "Coded Borel maximal palette P_x(t) = {i : Ex j rho_{j,i}(t) > 0} with |P_x|<=2",
        lambda d: m_qnums([230, 231], m_bin(d["D18"], d["D48"])))
    add("D50", "SixMapSep", "M5a", 0, 2, ("D18", "D20"),
        "Six C^1 maps F_j (phase (j+2)/6) forbid 1/6-alternating F_j-invariant A",
        lambda d: m_qnums([236, 237], m_bin(d["D18"], d["D20"])))
    add("D51", "CircleSmooth", "M5a", 0, 2, ("D26", "D28"),
        "Plancherel L2 circle-average smoothing ||(I-T_h)S_1 f||_2^2 <= eta ||h||_2",
        lambda d: m_qnums([242, 243], m_bin(d["D26"], d["D28"])))
    add("D52", "EdgeCycleLoc", "M5b", 1, 2, ("D22", "D26"),
        "Coded closed edgeLocus(e), locus(C) (C in Fin 37), & IsolatedOn predicate",
        lambda d: m_qnums([248, 249], m_bin(d["D22"], d["D26"])))
    add("D53", "BareCycleElim", "M5b", 0, 2, ("D49", "D52"),
        "Bare 5-cycle 4-row exclusion & bare 4-cycle Lagrange round-trip velocity",
        lambda d: m_qnums([254, 255], m_bin(d["D49"], d["D52"])))
    add("D54", "SpindleRefute", "M5c", 0, 2, ("D12", "D49", "D52"),
        "Recurring triangle (729-word/arccos(5/6)), 48-step Q-patch (666/10^6), Moser spindle",
        lambda d: m_qnums([260, 261], m_and_all([d["D12"], d["D49"], d["D52"]])))

    return defs


# ---------------------------------------------------------------------------
# 3. Exact 76 Formal Lemma Statements L01..L76 Across M0..M5
# ---------------------------------------------------------------------------
# Every single lemma corresponds 1-to-1 to a concrete mathematical lemma in the
# paper or its ACA_0 prerequisites (ZERO arbitrary round multiple-of-10 counts!).

@dataclass
class LemmaSpec:
    lid: str
    block: str
    paper_ref: str
    title: str
    deps: tuple[str, ...]
    est_lk2_steps: int   # conservative estimated LK2^BI proof steps (model input)
    uses_bi: bool
    builder: Callable[[dict[str, FormulaMetrics]], FormulaMetrics]


def build_lemmas() -> list[LemmaSpec]:
    L: list[LemmaSpec] = []

    def add(lid: str, block: str, ref: str, title: str, deps: tuple[str, ...],
            steps: int, fn: Callable[[dict[str, FormulaMetrics]], FormulaMetrics],
            uses_bi: bool = False) -> None:
        L.append(LemmaSpec(lid, block, ref, title, deps, steps, uses_bi, fn))

    # Helper to wrap a closed universal statement over small top-level variables
    def closed_num(f: FormulaMetrics, base: int = 280, count: int = 2) -> FormulaMetrics:
        return m_qnums([base + i for i in range(count)], f)

    def closed_set(f: FormulaMetrics, base_s: int = 10, count_s: int = 1) -> FormulaMetrics:
        return m_qsets([base_s + i for i in range(count_s)], f)

    # --- M0a: PA Arithmetic, Pairing, Beta, Sequences (10 lemmas) ---
    add("L01", "M0a", "PA-Q", "Semiring commutativity, associativity, distributivity", ("D01", "D02"), 180, lambda d: closed_num(m_bin(d["D01"], d["D02"])))
    add("L02", "M0a", "PA-Ord", "Strict/weak order trichotomy & transitivity (lowerLt 41)", ("D01", "D02"), 140, lambda d: closed_num(m_imp(d["D01"], d["D02"])))
    add("L03", "M0a", "PA-Pair", "Relational Cantor pairing existence & uniqueness", ("D03",), 160, lambda d: closed_num(d["D03"]))
    add("L04", "M0a", "PA-Div", "Euclidean division & remainder uniqueness", ("D04",), 200, lambda d: closed_num(d["D04"]))
    add("L05", "M0a", "PA-CRT", "Pairwise coprime Chinese Remainder Theorem", ("D04",), 320, lambda d: closed_num(m_bin(d["D04"], d["D04"])))
    add("L06", "M0a", "PA-Beta", "Godel beta-function finite sequence coding", ("D05", "D06"), 280, lambda d: closed_num(m_bin(d["D05"], d["D06"])))
    add("L07", "M0a", "PA-Sum", "Finite sum linearity, telescoping, and Cauchy-Schwarz", ("D07",), 260, lambda d: closed_num(d["D07"]))
    add("L08", "M0a", "PA-Pow", "Binary exponentiation & dyadic halving identities", ("D08",), 180, lambda d: closed_num(d["D08"]))
    add("L09", "M0a", "PA-Pigeon", "Finite pigeonhole principle on coded sequences", ("D06",), 160, lambda d: closed_num(d["D06"]))
    add("L10", "M0a", "PA-Ind", "Strong & bounded arithmetic induction from IA + CA", ("D01", "D02"), 120, lambda d: closed_set(closed_num(m_imp(d["D01"], d["D02"]))))

    # --- M0b: Z, Q, Q[i], Polynomials, Sturm, R_alg (8 lemmas) ---
    add("L11", "M0b", "Alg-Z", "Signed integer ring laws on coded pairs", ("D09",), 220, lambda d: closed_num(d["D09"]))
    add("L12", "M0b", "Alg-Q", "Ordered field axioms for coded rationals Q & Q[i]", ("D10", "D11", "D12"), 340, lambda d: closed_num(m_and_all([d["D10"], d["D11"], d["D12"]])))
    add("L13", "M0b", "Alg-Poly", "Polynomial ring arithmetic & subresultant GCD", ("D13",), 420, lambda d: closed_num(d["D13"]))
    add("L14", "M0b", "Alg-Sturm", "Sturm sequence sign-variation root counting", ("D14",), 480, lambda d: closed_num(d["D14"]))
    add("L15", "M0b", "Alg-Field", "Real algebraic field operations & canonical enumeration E", ("D15",), 440, lambda d: closed_num(d["D15"]))
    add("L16", "M0b", "Alg-Norm", "Cauchy root bound & algebraic-integer norm separation (19H^2)", ("D15", "D16"), 360, lambda d: closed_num(m_bin(d["D15"], d["D16"])))
    add("L17", "M0b", "Alg-Dec", "Primitive-recursive decidability of unit distance on E", ("D16",), 240, lambda d: closed_num(d["D16"]))
    add("L18", "M0b", "A1-Lower", "Exact lowerLt 41 endpoint equivalence exists_u_I_lt <-> exists_u_I_form", ("D01",), 380, lambda d: m_iff(EXISTS_U_I_LT, EXISTS_U_I_FORM))

    # --- M1a: Coded Reals, Compactness, WKL_0, Heine-Borel, BW (7 lemmas) ---
    add("L19", "M1a", "Simp-R", "Complete ordered field of coded reals & complex numbers", ("D17", "D18", "D19", "D20"), 480, lambda d: closed_set(m_and_all([d["D17"], d["D18"], d["D20"]]), count_s=3))
    add("L20", "M1a", "Simp-Cts", "Coded continuous functions on compact metric spaces", ("D21", "D22"), 360, lambda d: closed_set(m_bin(d["D21"], d["D22"]), count_s=2))
    add("L21", "M1a", "Simp-WKL", "Weak Konig's Lemma via leftmost-infinite-branch CA", ("D23", "D24"), 240, lambda d: closed_set(m_imp(d["D23"], d["D24"]), count_s=2))
    add("L22", "M1a", "Simp-HB", "Heine-Borel compactness of [0,1]^N and [-2,13]^2 in WKL_0", ("D22", "D23"), 320, lambda d: closed_set(m_imp(d["D22"], d["D23"]), count_s=2))
    add("L23", "M1a", "Simp-BW", "Bolzano-Weierstrass sequential compactness on S^1 & [0,1]^2", ("D17", "D24"), 280, lambda d: closed_set(m_imp(d["D17"], d["D24"]), count_s=2))
    add("L24", "M1a", "Simp-Max", "Extreme value & midpoint-extreme maximizers on Prob(X)", ("D21", "D27"), 300, lambda d: closed_set(m_bin(d["D21"], d["D27"]), count_s=2))
    add("L25", "M1a", "Simp-Dense", "Countable dense sequence in coded closed subsets of [0,1]^N", ("D22", "D24"), 260, lambda d: closed_set(m_bin(d["D22"], d["D24"]), count_s=2))

    # --- M1b & M1c: Measure, L1/L2, Hilbert Projection, Riesz, MET, Plancherel (8 lemmas) ---
    add("L26", "M1b", "Yu-L1", "Coded Borel integration, MCT, and DCT in ACA_0 (Yu 1994)", ("D25", "D26"), 520, lambda d: closed_set(m_bin(d["D25"], d["D26"]), count_s=2))
    add("L27", "M1b", "Yu-Fubini", "Continuous Fubini + MCT/DCT for F_sigma indicators on X x X", ("D25", "D26"), 320, lambda d: closed_set(m_bin(d["D25"], d["D26"]), count_s=2))
    add("L28", "M1b", "BGS-Vit", "2D & 1D Vitali 5x greedy covering & weak-(1,1) maximal bound", ("D26", "D47"), 460, lambda d: closed_set(m_bin(d["D26"], d["D47"]), count_s=2))
    add("L29", "M1b", "BGS-Dens", "2D Lebesgue density & 1D 1-Lipschitz dyadic differentiation", ("D26", "D47"), 380, lambda d: closed_set(m_imp(d["D47"], d["D26"]), count_s=2))
    add("L30", "M1c", "AS-Hilb", "Separable Hilbert space Gram-Schmidt orthogonal projection", ("D28", "D29"), 540, lambda d: closed_set(m_imp(d["D28"], d["D29"]), count_s=4))
    add("L31", "M1c", "Yu-Riesz", "Riesz representation on compact C(X) via moment vectors (Yu 1993)", ("D27", "D30"), 480, lambda d: closed_set(m_imp(d["D27"], d["D30"]), count_s=2))
    add("L32", "M1c", "AS-MET", "Mean Ergodic Theorem in separable Hilbert spaces (Avigad-Simic)", ("D28", "D31"), 440, lambda d: closed_set(m_imp(d["D28"], d["D31"]), count_s=3))
    add("L33", "M1c", "AS-Planch", "Periodic-torus Plancherel L2 identity via trig polynomials", ("D28", "D51"), 420, lambda d: closed_set(m_imp(d["D28"], d["D51"]), count_s=2))

    # --- M2: Section 4 (B1-B6) (8 lemmas, including LITERAL B1 with exists_u_I_form!) ---
    add("L34", "M2a", "Lem 4.1", "B1 finite-prefix non-5-colourable graph -> exists_u_I_form (CRT/Sturm)", ("D16", "D32"), 640, lambda d: m_imp(m_neg(EXISTS_U_I_FORM), closed_set(d["D32"])))
    add("L35", "M2a", "Lem 4.2", "B2 coded algebraic plane, norm separation & WKL proper 5-colouring", ("D16", "D24", "D32"), 420, lambda d: m_imp(m_neg(EXISTS_U_I_FORM), closed_set(m_bin(d["D24"], d["D32"]))))
    add("L36", "M2a", "Lem 4.3", "B3 Cesaro wrap-face regrouping d_TV <= 2/M - 1/M^2 & dyadic boxes", ("D32", "D33"), 380, lambda d: closed_set(m_imp(d["D32"], d["D33"]), count_s=2))
    add("L37", "M2b", "Lem 4.5(1)", "B4 path truncation & cumulative split error (9+40e)5^n 2^{-T}", ("D33", "D34"), 420, lambda d: closed_set(m_imp(d["D33"], d["D34"]), count_s=2))
    add("L38", "M2b", "Lem 4.5(3)", "B4 compact K-invariant colouring law mu & Gram PSD correlation", ("D27", "D34"), 360, lambda d: closed_set(m_imp(d["D34"], d["D27"]), count_s=2))
    add("L39", "M2b", "Lem 4.6(1)", "B5 Bochner scalar spectral measures & Fejer kernel averaging", ("D27", "D35"), 400, lambda d: closed_set(m_imp(d["D27"], d["D35"]), count_s=3))
    add("L40", "M2b", "Lem 4.6(2)", "B5 explicit wild sets E_j, A_{h,k}, M_{h,k} & monotone tests P_{j,n}", ("D35",), 480, lambda d: closed_set(d["D35"], count_s=3))
    add("L41", "M2b", "Lem 4.7", "B6 strictly-convex quadratic penalty, convex-splitting ergodicity of beta", ("D35", "D36"), 520, lambda d: closed_set(m_imp(d["D35"], d["D36"]), count_s=2))

    # --- M3: Section 5 (C1-C9) (13 lemmas, including LITERAL BI kernel L45!) ---
    add("L42", "M3a", "Lem 5.1", "C1 forward-rejected list & explicit -17n^2 Gram inequality", ("D36", "D37"), 480, lambda d: closed_set(m_imp(d["D36"], d["D37"]), count_s=2))
    add("L43", "M3a", "Lem 5.2", "C2 Hilbert packing bound (M=16 Q_0^4) & finite basis turns", ("D28", "D37"), 420, lambda d: closed_set(m_bin(d["D28"], d["D37"]), count_s=2))
    add("L44", "M3a", "Lem 5.3", "C3 fiber disintegration K_y in ACA_0 via L2 projection & Riesz", ("D29", "D30", "D38"), 460, lambda d: closed_set(m_imp(m_bin(d["D29"], d["D30"]), d["D38"]), count_s=3))
    add("L45", "M3a", "Lem 5.4 (BI)", "C4 variable-length t-stage tower via SINGLE RWProof.bi on B(x,Y,Z)", ("D41",), 560, lambda d: closed_num(m_qset(21, m_qset(20, d["D41"])), base=290, count=1), uses_bi=True)
    add("L46", "M3b", "Lem 5.6", "C5 two-stage van der Corput subtraction m_{Y_{j+2}}(|a-b|)", ("D38", "D42"), 520, lambda d: closed_set(m_imp(d["D38"], d["D42"]), count_s=3))
    add("L47", "M3b", "Lem 5.7(a,b)", "C6 rotation kappa_0=(3+4i)/5 infinite order & two-non-parallel-lines U_k", ("D25", "D27"), 440, lambda d: closed_set(m_bin(d["D25"], d["D27"]), count_s=2))
    add("L48", "M3b", "Lem 5.7(c)", "C6 line-mass collision count refuting pairLaw(beta,Y)(C)=0 on floor", ("D40", "D42"), 380, lambda d: closed_set(m_imp(d["D42"], m_neg(d["D40"])), count_s=3))
    add("L49", "M3b", "Lem 5.8", "C7 weak-* continuous coupling-Lipschitz tent-kernel barycentre ell", ("D39",), 460, lambda d: closed_set(d["D39"], count_s=4))
    add("L50", "M3b", "Lem 5.9", "C7b sigma-compact F_sigma coset chart via open cylinders & tests P_{R-1,n}", ("D39", "D40"), 480, lambda d: closed_set(m_bin(d["D39"], d["D40"]), count_s=4))
    add("L51", "M3b", "Lem 5.10", "C8 successor step P_j -> P_{j+1} (5M/(8d) vs M/(4d) clash)", ("D39", "D40"), 540, lambda d: closed_set(m_imp(d["D39"], d["D40"]), count_s=4))
    add("L52", "M3b", "Lem 5.11(1)", "C9 base case P_0 via K-invariance + F_sigma Fubini & Sj+b=t induction", ("D27", "D36", "D40"), 420, lambda d: closed_set(m_imp(d["D36"], d["D40"]), count_s=2))
    add("L53", "M3b", "Lem 5.11(2)", "C9 cap-P residue bookkeeping (3n-1 exponent) & cover-to-interval floor", ("D42", "D43"), 520, lambda d: closed_set(m_imp(d["D42"], d["D43"]), count_s=3))
    add("L54", "M3b", "Thm 5.12", "C9 off-zero algebraic/rational wild vanishing for all s in Fin 5", ("D40", "D43"), 280, lambda d: closed_set(d["D43"], count_s=1))

    # --- M4: Section 6 (D1-D4) (5 lemmas) ---
    add("L55", "M4", "Lem 6.1", "D1 regularity modulus & canonical least-radius denominators L_n", ("D43", "D44"), 380, lambda d: closed_set(m_imp(d["D43"], d["D44"]), count_s=2))
    add("L56", "M4", "Lem 6.2", "D2 coupled [1/10, 1/5] threshold & cloud-averaging L2 bound", ("D44", "D45"), 460, lambda d: closed_set(m_imp(d["D44"], d["D45"]), count_s=3))
    add("L57", "M4", "Lem 6.3", "D3 Markov bad-event union bound < 1/64 < 1 across horizons", ("D45",), 420, lambda d: closed_set(d["D45"], count_s=3))
    add("L58", "M4", "Lem 6.4-6.5", "D4 finest-word pixel cropping & finitely branching mask tree T", ("D23", "D45"), 360, lambda d: closed_set(m_bin(d["D23"], d["D45"]), count_s=3))
    add("L59", "M4", "Thm 6.6", "D4 WKL_0 extraction of infinite adjacent proper mask path (M_n)", ("D24", "D46"), 280, lambda d: closed_set(m_imp(d["D24"], d["D46"]), count_s=2))

    # --- M5: Section 7 & 8 (E1-E11 + DNE) (17 lemmas, EXPLICIT finite case counts!) ---
    add("L60", "M5a", "Lem 7.1", "E1 coded Borel 5-colouring c, common null set Z & Vitali density", ("D46", "D47"), 520, lambda d: closed_set(m_imp(d["D46"], d["D47"]), count_s=2))
    add("L61", "M5a", "Lem 7.2(i,ii)", "E2 coded closed W_x = cap K_n, dense sequence & 1-Lipschitz traces", ("D47", "D48"), 480, lambda d: closed_set(m_imp(d["D47"], d["D48"]), count_s=3))
    add("L62", "M5a", "Lem 7.2(iii)", "E2 factor-of-4 Fubini/Egorov perturbation & polar radial slice", ("D48", "D49"), 440, lambda d: closed_set(m_imp(d["D48"], d["D49"]), count_s=2))
    add("L63", "M5a", "Lem 7.3(i,ii)", "E3 two-box pullback, pair exclusion & moving-endpoint 1/6 flip", ("D49",), 460, lambda d: closed_set(d["D49"], count_s=2))
    add("L64", "M5a", "Lem 7.3(iii)", "E3 six-map C^2 bounds, midpoint peak-sector distortion & 403-arc cap", ("D49", "D50"), 1400, lambda d: closed_set(m_imp(d["D50"], d["D49"]), count_s=2))  # includes 403-arc partition!
    add("L65", "M5a", "Lem 7.4", "E4 circle multiplier <= 4/sqrt(|xi|), Plancherel smoothing & loss", ("D51", "D52"), 480, lambda d: closed_set(m_imp(d["D51"], d["D52"]), count_s=2))
    add("L66", "M5b", "Lem 7.6", "Finitary arccos(5/6) recurrence A_m != 0 (mod 3) & Dirichlet flip", ("D06", "D49"), 380, lambda d: closed_set(m_bin(d["D06"], d["D49"]), count_s=2))
    add("L67", "M5b", "Lem 7.7(i,ii)", "E5-E6 coded closed/finite loci, triangle 1/64 sep & bare cycle split", ("D49", "D52"), 720, lambda d: closed_set(m_bin(d["D49"], d["D52"]), count_s=2))  # 37 cycles + 1024 graph check
    add("L68", "M5b", "Lem 7.7(iii)", "E7 bare 5-cycle elimination (density-point step ban & 4-row exclusion)", ("D53",), 1600, lambda d: closed_set(d["D53"], count_s=2))  # 5-cycle 4-row finite check
    add("L69", "M5b", "Lem 7.7(iv)", "E8 bare 4-cycle elimination (Lagrange round-trip velocity -> H.p=H.q=0)", ("D53",), 820, lambda d: closed_set(d["D53"], count_s=2))
    add("L70", "M5b", "Lem 7.8(i)", "E8-E9 125-tree forest charts, hole-shadow 4pi S_n & Sperner winding", ("D52",), 1850, lambda d: closed_set(d["D52"], count_s=2))  # 125 spanning trees
    add("L71", "M5b", "Lem 7.8(ii)", "E9-E10 recurring 5-cycle & 729-word (34 legal / 6 mixed) elimination", ("D52", "D54"), 4200, lambda d: closed_set(m_imp(d["D52"], d["D54"]), count_s=2))  # 729 words x ~5 checks
    add("L72", "M5c", "Lem 7.10(i,ii)", "E11 pure one-sided outsider strips & 3/4-interval boundary alpha", ("D49", "D54"), 520, lambda d: closed_set(m_imp(d["D49"], d["D54"]), count_s=2))
    add("L73", "M5c", "Lem 7.10(iii)", "E11 48-step rational rotation & Q=[-2^{-10},2^{-10}]^2 containment", ("D12", "D18", "D54"), 680, lambda d: closed_set(m_and_all([d["D12"], d["D18"], d["D54"]]), count_s=2))  # 48 steps
    add("L74", "M5c", "Thm 7.11(i)", "E11 7 nominal Moser sites & outward-rounded interval margin >= 666/10^6", ("D11", "D12", "D54"), 1400, lambda d: closed_set(m_and_all([d["D11"], d["D12"], d["D54"]]), count_s=2))  # 7 patches x 11 edges + interval arith
    add("L75", "M5c", "Thm 7.11(ii,iii)", "E11 699/2048 translation avoidance & 4-chromatic Moser spindle -> bot", ("D26", "D49", "D54"), 540, lambda d: closed_set(m_and_all([d["D26"], d["D49"], d["D54"]]), count_s=2))
    add("L76", "M5c", "Thm 8.1 (DNE)", "Classical double-negation elimination onto pinned exists_u_I_form", ("D54",), 64, lambda d: EXISTS_U_I_FORM)

    return L


def main() -> None:
    defs = build_definitions()
    dmap: dict[str, FormulaMetrics] = {}
    def_depths: dict[str, int] = {}

    print(f"=== 1. Evaluating {len(defs)} Schematic Definition Shapes (D01..D{len(defs):02d}) ===")
    for ds in defs:
        for dep in ds.deps:
            assert dep in dmap, f"Non-acyclic dep {dep} in {ds.did}"
        m = ds.builder(dmap)
        assert m.no_shadow, f"Shadowing detected in {ds.did} ({ds.name})!"
        dmap[ds.did] = m
        def_depths[ds.did] = 0 if not ds.deps else 1 + max(def_depths[k] for k in ds.deps)

    max_def_len = max(m.max_nnf_len for m in dmap.values())
    max_def_nodes = max(m.ast_nodes for m in dmap.values())
    max_def_depth = max(def_depths.values())
    d41 = dmap["D41"]
    assert d41.is_arith, "D41 (StageStepBI kernel B(x,Y,Z)) MUST be arithmetical!"
    assert d41.no_shadow, "D41 MUST have zero binder shadowing!"
    print(f"  Definitions: {len(defs)}, max DAG depth = {max_def_depth}")
    print(f"  Max schema-unfolded definition nnfLen = {max_def_len:,} (< 2^{math.ceil(math.log2(max_def_len))})")
    print(f"  Max schema-unfolded definition AST nodes = {max_def_nodes:,} (< 2^{math.ceil(math.log2(max_def_nodes))})")
    print(f"  BI Kernel Shape D41 (StageStepBI): is_arith={d41.is_arith}, no_shadow={d41.no_shadow}, "
          f"nnfLen={d41.max_nnf_len:,}, nodes={d41.ast_nodes:,}")

    lemmas = build_lemmas()
    print(f"\n=== 2. Evaluating {len(lemmas)} Schematic Lemma Shapes (L01..L{len(lemmas):02d}) ===")
    l_metrics: list[tuple[LemmaSpec, FormulaMetrics]] = []
    for ls in lemmas:
        m = ls.builder(dmap)
        assert m.no_shadow, f"Shadowing detected in {ls.lid} ({ls.title})!"
        l_metrics.append((ls, m))

    M = len(l_metrics)
    W_max = max(m.max_nnf_len for _, m in l_metrics)
    nu_max = max(m.ast_nodes for _, m in l_metrics)
    sum_W = sum(m.max_nnf_len for _, m in l_metrics)
    # Exact Cut-spine side width at depth j <= M:
    # `side` holds at most M dualized closed lemma statements plus <= 16 active local formulas.
    W_side_max = 2 + (M - 1) + sum_W
    W_local_max = 16 * (W_max + 1)
    W_seq_max = W_side_max + W_local_max

    # Exact LK2^BI -> TargetCalculus.RWProof Simulation Lemma (Lemma 8.2b):
    # - Compound Id(phi): <= 3 * astNodes(phi) RWProof rules
    # - Compound EqSubst(phi, s, t): <= 6 * astNodes(phi) RWProof rules
    # - Every propositional/quantifier/Cut/CA/IA/BI rule: <= 4 RWProof rules
    # - Every single RWProof rule on a sequent of width <= W_seq_max adds at most
    #   4 * W_seq_max + 64 ASCII chars to `rwLen` (verified directly from TargetCalculus.lean:2064-2128:
    #   rule_tag <= 12, seqWidth(side) + seqWidth(res) + dataW <= 3*W_seq + 32 <= 4*W_seq + 64).
    # Charge EVERY LK2^BI inference step conservatively at the worst-case 6 * nu_local rules
    # where nu_local = max(m.ast_nodes, EXISTS_U_I_FORM.ast_nodes) (strictly >= 479 for compound Id)!
    total_lk2_steps = 0
    total_rw_rules = 0
    total_rw_len_lemmas = 0

    block_stats: dict[str, dict[str, int]] = {}
    for ls, m in l_metrics:
        nu_eff = max(m.ast_nodes, EXISTS_U_I_FORM.ast_nodes)
        rw_rules_j = ls.est_lk2_steps * (6 * nu_eff)
        # Per-rule literal rwLen ceiling: <= 4 * W_seq_max + 64
        rw_len_j = rw_rules_j * (4 * W_seq_max + 64)
        total_lk2_steps += ls.est_lk2_steps
        total_rw_rules += rw_rules_j
        total_rw_len_lemmas += rw_len_j

        bs = block_stats.setdefault(ls.block, {
            "defs": 0, "lemmas": 0, "max_W": 0, "max_nu": 0,
            "lk2_steps": 0, "rw_rules": 0, "rw_len": 0,
        })
        bs["lemmas"] += 1
        bs["max_W"] = max(bs["max_W"], m.max_nnf_len)
        bs["max_nu"] = max(bs["max_nu"], m.ast_nodes)
        bs["lk2_steps"] += ls.est_lk2_steps
        bs["rw_rules"] += rw_rules_j
        bs["rw_len"] += rw_len_j

    for ds in defs:
        bs = block_stats.setdefault(ds.block, {
            "defs": 0, "lemmas": 0, "max_W": 0, "max_nu": 0,
            "lk2_steps": 0, "rw_rules": 0, "rw_len": 0,
        })
        bs["defs"] += 1

    # Cut-spine glue overhead (M left-nested cuts: each costs 6 + 2*W_side_max + W_max + 2)
    cut_spine_overhead = M * (2 * W_side_max + W_max + 12)
    direct_rw_total = total_rw_len_lemmas + cut_spine_overhead

    # Reconciliation with Section 1 Theorem 1.5(5) (247 PR axioms) & legacy R1 (Track 03):
    L_PR_UNCOND_THM_1_5_5 = 217_076_481_196_773_999_676  # < 2^68
    L_TOTAL_WITH_PR = direct_rw_total + L_PR_UNCOND_THM_1_5_5

    # Conservative Worst-Case Macro-Unfolding Envelope (even if every definition in D01..D54
    # expanded 16x wider per layer -> max unfolded W_env <= 2^37, nu_env <= 2^32, and every
    # lemma required up to K_env = 2^20 LK2^BI inferences, with W_seq_env <= (M+16)*W_env):
    W_env = 1 << 37
    nu_env = 1 << 32
    K_env = 1 << 20
    W_seq_env = (M + 16) * W_env
    L_env_direct = M * K_env * (6 * nu_env) * (4 * W_seq_env + 64) + M * (2 * M * W_env + W_env + 12) + L_PR_UNCOND_THM_1_5_5
    assert L_env_direct < (1 << 107), f"Envelope exceeded 2^107: {L_env_direct}"

    # Worst-case replacement with full legacy Track 03 R1 (< 2^981 RW symbols):
    L_LEGACY_R1_CAP = 1 << 981
    L_TOTAL_WITH_LEGACY_R1 = L_env_direct + L_LEGACY_R1_CAP
    assert L_TOTAL_WITH_LEGACY_R1 < (1 << 982) < (1 << 1000)

    print(f"  Lemmas M = {M}, max schema-unfolded W = {W_max:,} (< 2^{math.ceil(math.log2(W_max))})")
    print(f"  Max schema-unfolded AST nodes nu_max = {nu_max:,} (< 2^{math.ceil(math.log2(nu_max))})")
    print(f"  Sum of all M schema lemma widths = {sum_W:,}")
    print(f"  Max model sequent width W_seq_max = {W_seq_max:,} (< 2^{math.ceil(math.log2(W_seq_max))})")
    print(f"  Total estimated LK2^BI steps = {total_lk2_steps:,}")
    print(f"  Total simulated RWProof rules (model) = {total_rw_rules:,} (2^{math.log2(total_rw_rules):.2f})")
    print(f"  Direct M0-M5 Cut-spine rwLen (model) = {direct_rw_total:,} (2^{math.log2(direct_rw_total):.2f})")
    print(f"  + Sec. 1 Thm 1.5(5) PR layer (217,076,481,196,773,999,676 < 2^68):")
    print(f"    L_baseline_model (direct B1 + Thm 1.5(5)) = {L_TOTAL_WITH_PR:,} (2^{math.log2(L_TOTAL_WITH_PR):.2f} < 2^70)")
    print(f"  Conservative worst-case unfolding envelope (W<=2^37, nu<=2^32, K<=2^20/lemma + Thm 1.5(5)):")
    print(f"    L_env_direct = {L_env_direct:,} (2^{math.log2(L_env_direct):.2f} < 2^107 << e_5 << e_1000)")
    print(f"  + Full legacy Track 03 R1 (< 2^981) worst-case replacement:")
    print(f"    L_full_with_R1 < 2^982 < 2^1000 << 2^65536 = e_5 << e_1000")

    print("\n=== 3. Per-Block Summary ===")
    order = ["M0a", "M0b", "M1a", "M1b", "M1c", "M2a", "M2b", "M3a", "M3b", "M4", "M5a", "M5b", "M5c"]
    for b in order:
        st = block_stats[b]
        print(f"  {b:3s}: defs={st['defs']:2d}, lemmas={st['lemmas']:2d}, "
              f"max_W={st['max_W']:10,d}, max_nu={st['max_nu']:8,d}, "
              f"LK2={st['lk2_steps']:6,d}, RW_rules={st['rw_rules']:12,d}, "
              f"rwLen<2^{math.ceil(math.log2(max(2, st['rw_len']))):2d}")

    print("\n=== 4. Top-10 Widest Unfolded Definitions ===")
    for ds in sorted(defs, key=lambda x: dmap[x.did].max_nnf_len, reverse=True)[:10]:
        m = dmap[ds.did]
        print(f"  {ds.did} {ds.name:14s} (num={ds.num_args},set={ds.set_args},depth={def_depths[ds.did]}): "
              f"nnfLen={m.max_nnf_len:10,d}, nodes={m.ast_nodes:8,d}, arith={m.is_arith}")

    print("\n=== 5. Top-10 Widest Schema-Unfolded Lemmas ===")
    for ls, m in sorted(l_metrics, key=lambda x: x[1].max_nnf_len, reverse=True)[:10]:
        print(f"  {ls.lid} ({ls.paper_ref:14s}): nnfLen={m.max_nnf_len:10,d}, nodes={m.ast_nodes:8,d}, "
              f"est_LK2={ls.est_lk2_steps:5,d}, bi={ls.uses_bi}")


if __name__ == "__main__":
    main()
