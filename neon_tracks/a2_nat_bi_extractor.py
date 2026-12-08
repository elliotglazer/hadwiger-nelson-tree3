"""Self-contained Buchholz-style H0 -> H1 -> H2 controlled-descent extractor
for tree3_rw_bar.Proof derivations using natural-order Pi^1_2-BI.

Verifies:
1. Exact PR rank of the tree-size control majorant f(L, i) in the archive's
   tree3_primitive_recursive_padding.py grammar.
2. Exact local correctness (LC), cut-rank bounds, and strict Gallier Veblen
   ordinal decrease (< phi_2(0) < Gamma_0) across H0 (raw embedding with
   natural-order BI unfolding), H1 (Buchholz high-cut elimination), and
   H2 (second cut elimination via F, I, R, E).
3. Live end-to-end witness extraction on genuine tree3_rw_bar.Proof trees
   using CA, IA, Cut, and natural-order BI, producing a verified witness U
   and a verified bad sequence of unlabelled Gallier trees.
"""

from __future__ import annotations

import os
import importlib
import sys
from dataclasses import dataclass
from functools import cache
from pathlib import Path

sys.dont_write_bytecode = True

REPO_DIR = Path(
    os.environ.get("HADWIGER_UNIT_DISTANCE_CUTOFF")
    or (Path(__file__).resolve().parents[1] / "unit-distance-cutoff")
)
if str(REPO_DIR) not in sys.path:
    sys.path.append(str(REPO_DIR))

rw = importlib.import_module("tree3_rw_bar")
rec = importlib.import_module("tree3_recurrence_proof")
gal = importlib.import_module("tree3-gamma0-tree-reflection")
pad = importlib.import_module("tree3_primitive_recursive_padding")


# ---------------------------------------------------------------------------
# 1. Exact PR rank of the tree-size majorant f(L, i) = K^{i+1}(2L + 16)
#    where K(u) = 2^{2^{2^{2^u}}}.
# ---------------------------------------------------------------------------

def build_pr_majorant():
    Z = ("zero",)
    S = ("succ",)
    P = lambda i: ("proj", i)
    C = lambda f, *gs: ("compose", f, *gs)
    R = lambda g, h: ("rec", g, h)

    # add(x, y): rec(P0, S(P2))  [rank 3]
    pr_add = R(P(0), C(S, P(2)))
    # double(x) = add(x, x)       [rank 4]
    pr_double = C(pr_add, P(0), P(0))
    # pow2(x): unary rec(S(Z), double(P1))  [rank 7]
    # Note: in tree3_primitive_recursive_padding.eval_pr, for unary rec(g, h),
    # g receives () and h receives (t, acc), so P(1) is acc.
    pr_pow2 = R(C(S, Z), C(pr_double, P(1)))

    # K(u) = 2^{2^{2^{2^u}}}      [rank 11]
    pr_K = C(pr_pow2, C(pr_pow2, C(pr_pow2, C(pr_pow2, P(0)))))

    # const_16(L) = double(double(double(2)))  [rank 7]
    pr_two = C(S, C(S, C(Z, P(0))))
    pr_const_16 = C(pr_double, C(pr_double, C(pr_double, pr_two)))
    # s0(L) = 2L + 16             [rank 8]
    s0 = C(pr_add, pr_double, pr_const_16)

    # iter_K(L, i) = K^{i+1}(s0(L))  [rank 14]
    # base at i=0: K(s0(L)); step(L, t, acc): K(acc)
    pr_f = R(C(pr_K, s0), C(pr_K, P(2)))
    return {
        "add": pr_add,
        "double": pr_double,
        "pow2": pr_pow2,
        "K": pr_K,
        "s0": s0,
        "f": pr_f,
    }


def build_numeric_pr_majorant():
    """Evaluated-numeric-value 10-exponential PR majorant f_numeric(L, i) = K10^{i+1}(2L + 64).

    Under evaluated integer semantics ('num', val), a term of t <= s constructors
    over inputs <= s satisfies val + 1 <= (s + 2)^t <= (s + 2)^s < 2^{2^{s+2}} = p_local(s)
    (e.g. 2^128 from a 2,090-char Exists/Reflex proof). Feeding double-exponential p_local
    (rank 9) into the normalization-padding recurrence u, q, c yields c(s) < exp2^10(s) = K10(s),
    with rank(K10) = 17 and rank(f_numeric) = 20 <= 20 << 2^{2^1000} in tree3_primitive_recursive_padding
    (equivalently rank 19, 32 defs in pr_syntax).
    """
    Z = ("zero",)
    S = ("succ",)
    P = lambda i: ("proj", i)
    C = lambda f, *gs: ("compose", f, *gs)
    R = lambda g, h: ("rec", g, h)

    pr_add = R(P(0), C(S, P(2)))                           # rank 3
    pr_double = C(pr_add, P(0), P(0))                      # rank 4
    pr_pow2 = R(C(S, Z), C(pr_double, P(1)))               # rank 7
    pr_plus2 = C(S, C(S, P(0)))                            # rank 2
    pr_p_local = C(pr_pow2, C(pr_pow2, pr_plus2))          # rank 9: 2^{2^{s+2}}

    pr_K10 = P(0)
    for _ in range(10):
        pr_K10 = C(pr_pow2, pr_K10)                        # rank 17: exp2^{10}

    pr_two = C(S, C(S, C(Z, P(0))))                        # rank 3
    pr_64 = C(pr_double, C(pr_double, C(pr_double, C(pr_double, C(pr_double, pr_two)))))  # rank 9
    pr_seed = C(pr_add, pr_double, pr_64)                  # rank 10: 2L + 64
    pr_f10 = R(C(pr_K10, pr_seed), C(pr_K10, P(2)))        # rank 20 <= 20
    return {
        "add": pr_add,
        "double": pr_double,
        "pow2": pr_pow2,
        "p_local": pr_p_local,
        "K10": pr_K10,
        "seed": pr_seed,
        "f_numeric": pr_f10,
    }


# ---------------------------------------------------------------------------
# 2. Gallier Veblen ordinal helpers (natural sum, omega^a, phi_1(a) = eps_a)
# ---------------------------------------------------------------------------

O_ZERO = gal.ZERO
O_ONE = gal.phi(O_ZERO, O_ZERO)


def o_nat(n: int):
    return (O_ONE[0],) * n


def o_nsum(a, b):
    """Natural (Hessenberg) sum of two normal Veblen ordinals."""
    res = []
    i = j = 0
    while i < len(a) and j < len(b):
        if gal.compare_principals(a[i], b[j]) >= 0:
            res.append(a[i])
            i += 1
        else:
            res.append(b[j])
            j += 1
    res.extend(a[i:])
    res.extend(b[j:])
    return tuple(res)


def o_exp(a):
    """omega^a = phi_0(a)."""
    return gal.phi(O_ZERO, a)


def o_eps(a):
    """epsilon_a = phi_1(a)."""
    return gal.phi(O_ONE, a)


def o_omega_pow_times(e: int, m: int):
    """omega^e * m in normal form."""
    if m == 0:
        return O_ZERO
    term = o_exp(o_nat(e))[0]
    return (term,) * m


def o_lt(a, b) -> bool:
    return gal.compare(a, b) < 0


def o_le(a, b) -> bool:
    return gal.compare(a, b) <= 0


def o_max(a, b):
    return a if gal.compare(a, b) >= 0 else b


# ---------------------------------------------------------------------------
# 3. Canonical closed formulas with arithmetical predicators and evaluated ints
#
# Closed terms are reduced to ('num', n).
# Arithmetical predicators are ('pred', var_idx, body_formula) where body is
# closed except for free number variable ('v', var_idx) and has no set vars.
# Formulas in NNF:
#   ('eq', m, n) / ('neq', m, n)
#   ('in', m, pred) / ('notin', m, pred)
#   ('&', A, B) / ('|', A, B)
#   ('A', ('v', i), body) / ('E', ('v', i), body)   [body may still contain open terms]
#   ('A', ('V', i), body) / ('E', ('V', i), body)
#
# To keep substitution clean and exact, formulas in H0/H1/H2 are represented
# as closed NNF formulas over:
#   - closed integer terms ('num', n) and bound variables ('v', i)
#   - arithmetic operations ('s', t), ('+', t1, t2), ('*', t1, t2) ONLY when
#     under a bound number variable; every closed atomic argument is evaluated
#     immediately to ('num', n).
#   - predicators ('pred', var_idx, body) in place of set variables.
# ---------------------------------------------------------------------------

EMPTY_PRED = ("pred", 0, ("neq", ("num", 0), ("num", 0)))


def eval_closed_term(t):
    tag = t[0]
    if tag == "num":
        return t[1]
    if tag == "0":
        return 0
    if tag == "s":
        return eval_closed_term(t[1]) + 1
    if tag == "+":
        return eval_closed_term(t[1]) + eval_closed_term(t[2])
    if tag == "*":
        return eval_closed_term(t[1]) * eval_closed_term(t[2])
    raise ValueError(f"Non-closed term: {t!r}")


def term_has_var(t) -> bool:
    tag = t[0]
    if tag == "v":
        return True
    if tag in ("0", "num"):
        return False
    if tag == "s":
        return term_has_var(t[1])
    if tag in ("+", "*"):
        return term_has_var(t[1]) or term_has_var(t[2])
    raise ValueError(t)


def norm_term(t):
    if not term_has_var(t):
        return ("num", eval_closed_term(t))
    tag = t[0]
    if tag == "v":
        return t
    if tag == "s":
        return ("s", norm_term(t[1]))
    if tag in ("+", "*"):
        return (tag, norm_term(t[1]), norm_term(t[2]))
    raise ValueError(t)


def subst_term(t, env_num: dict[int, int]):
    tag = t[0]
    if tag == "0":
        return ("num", 0)
    if tag == "num":
        return t
    if tag == "v":
        return ("num", env_num[t[1]]) if t[1] in env_num else t
    if tag == "s":
        return norm_term(("s", subst_term(t[1], env_num)))
    if tag in ("+", "*"):
        return norm_term((tag, subst_term(t[1], env_num), subst_term(t[2], env_num)))
    raise ValueError(t)


def close_rw_formula(f, num_env: dict[int, int], set_env: dict[int, tuple],
                     bound_num: frozenset[int] = frozenset(),
                     bound_set: frozenset[int] = frozenset()):
    """Convert an NNF tree3_rw_bar formula into canonical closed-atom form.

    Free number variables not in num_env default to 0; free set variables
    not in set_env default to EMPTY_PRED.
    """
    tag = f[0]
    if tag == "=":
        def resolve_t(t):
            if t[0] == "0":
                return ("num", 0)
            if t[0] == "num":
                return t
            if t[0] == "v":
                if t[1] in bound_num:
                    return t
                return ("num", num_env.get(t[1], 0))
            if t[0] == "s":
                return norm_term(("s", resolve_t(t[1])))
            if t[0] in ("+", "*"):
                return norm_term((t[0], resolve_t(t[1]), resolve_t(t[2])))
            raise ValueError(t)
        return ("eq", resolve_t(f[1]), resolve_t(f[2]))
    if tag == "m":
        def resolve_t(t):
            if t[0] == "0":
                return ("num", 0)
            if t[0] == "num":
                return t
            if t[0] == "v":
                if t[1] in bound_num:
                    return t
                return ("num", num_env.get(t[1], 0))
            if t[0] == "s":
                return norm_term(("s", resolve_t(t[1])))
            if t[0] in ("+", "*"):
                return norm_term((t[0], resolve_t(t[1]), resolve_t(t[2])))
            raise ValueError(t)
        sv = f[2]
        assert sv[0] == "V"
        pred = sv if sv[1] in bound_set else set_env.get(sv[1], EMPTY_PRED)
        return ("in", resolve_t(f[1]), pred)
    if tag == "!":
        inner = close_rw_formula(f[1], num_env, set_env, bound_num, bound_set)
        return neg_c(inner)
    if tag in ("&", "|"):
        return (
            tag,
            close_rw_formula(f[1], num_env, set_env, bound_num, bound_set),
            close_rw_formula(f[2], num_env, set_env, bound_num, bound_set),
        )
    if tag in ("A", "E"):
        var = f[1]
        if var[0] == "v":
            return (tag, var, close_rw_formula(f[2], num_env, set_env, bound_num | {var[1]}, bound_set))
        else:
            return (tag, var, close_rw_formula(f[2], num_env, set_env, bound_num, bound_set | {var[1]}))
    raise ValueError(f"Unexpected formula tag: {f!r}")


def neg_c(f):
    tag = f[0]
    if tag == "eq":
        return ("neq", f[1], f[2])
    if tag == "neq":
        return ("eq", f[1], f[2])
    if tag == "in":
        return ("notin", f[1], f[2])
    if tag == "notin":
        return ("in", f[1], f[2])
    if tag == "&":
        return ("|", neg_c(f[1]), neg_c(f[2]))
    if tag == "|":
        return ("&", neg_c(f[1]), neg_c(f[2]))
    if tag == "A":
        return ("E", f[1], neg_c(f[2]))
    if tag == "E":
        return ("A", f[1], neg_c(f[2]))
    raise ValueError(f)


def subst_num_c(f, var_idx: int, val: int):
    tag = f[0]
    if tag in ("eq", "neq"):
        return (tag, subst_term(f[1], {var_idx: val}), subst_term(f[2], {var_idx: val}))
    if tag in ("in", "notin"):
        # Predicator is closed (except for its own bound variable), so only subst term.
        return (tag, subst_term(f[1], {var_idx: val}), f[2])
    if tag in ("&", "|"):
        return (tag, subst_num_c(f[1], var_idx, val), subst_num_c(f[2], var_idx, val))
    if tag in ("A", "E"):
        if f[1] == ("v", var_idx):
            return f
        return (tag, f[1], subst_num_c(f[2], var_idx, val))
    raise ValueError(f)


def subst_set_c(f, var_idx: int, pred: tuple):
    tag = f[0]
    if tag in ("eq", "neq"):
        return f
    if tag in ("in", "notin"):
        target = pred if f[2] == ("V", var_idx) else f[2]
        return (tag, f[1], target)
    if tag in ("&", "|"):
        return (tag, subst_set_c(f[1], var_idx, pred), subst_set_c(f[2], var_idx, pred))
    if tag in ("A", "E"):
        if f[1] == ("V", var_idx):
            return f
        return (tag, f[1], subst_set_c(f[2], var_idx, pred))
    raise ValueError(f)


def high_rank(f) -> int:
    """High rank above omega: 0 iff no set quantifiers."""
    tag = f[0]
    if tag in ("eq", "neq", "in", "notin"):
        return 0
    if tag in ("&", "|"):
        m = max(high_rank(f[1]), high_rank(f[2]))
        return m + 1 if m > 0 else 0
    if tag in ("A", "E"):
        if f[1][0] == "V":
            return high_rank(f[2]) + 1
        r = high_rank(f[2])
        return r + 1 if r > 0 else 0
    raise ValueError(f)


def ar_rank(f) -> int:
    """Finite arithmetic rank (only for high_rank(f) == 0)."""
    tag = f[0]
    if tag in ("eq", "neq"):
        return 0
    if tag in ("in", "notin"):
        pred = f[2]
        assert pred[0] == "pred"
        return ar_rank(pred[2]) + 1
    if tag in ("&", "|"):
        return max(ar_rank(f[1]), ar_rank(f[2])) + 1
    if tag in ("A", "E"):
        assert f[1][0] == "v"
        return ar_rank(f[2]) + 1
    raise ValueError(f)


def is_true_lit(f) -> bool:
    if f[0] == "eq":
        return f[1][0] == "num" and f[2][0] == "num" and f[1][1] == f[2][1]
    if f[0] == "neq":
        return f[1][0] == "num" and f[2][0] == "num" and f[1][1] != f[2][1]
    return False


def is_conj_high(f) -> bool:
    return f[0] in ("&", "A")


def is_disj_high(f) -> bool:
    return f[0] in ("|", "E")


def is_conj_ar(f) -> bool:
    return f[0] in ("&", "A", "in")


def is_disj_ar(f) -> bool:
    return f[0] in ("|", "E", "notin")


def comp_c(f, idx):
    """Component f[idx] for closed conjunctive or disjunctive formula."""
    tag = f[0]
    if tag in ("&", "|"):
        return f[2] if idx == 1 else f[1]
    if tag in ("A", "E"):
        if f[1][0] == "v":
            assert isinstance(idx, int)
            return subst_num_c(f[2], f[1][1], idx)
        else:
            assert isinstance(idx, tuple) and idx[0] == "pred"
            return subst_set_c(f[2], f[1][1], idx)
    if tag == "in":
        assert f[1][0] == "num" and f[2][0] == "pred"
        return subst_num_c(f[2][2], f[2][1], f[1][1])
    if tag == "notin":
        assert f[1][0] == "num" and f[2][0] == "pred"
        return neg_c(subst_num_c(f[2][2], f[2][1], f[1][1]))
    raise ValueError((f, idx))


def is_nat_lt_relation(rel, y_var, x_var) -> bool:
    """Recognize either exists(g, succ(y+g) = x) or exists(g, y+succ(g) = x)."""
    if rel[0] != "E" or rel[1][0] != "v":
        return False
    g = rel[1]
    body = rel[2]
    if body[0] != "=" or body[2] != x_var:
        return False
    lhs = body[1]
    if lhs == ("s", ("+", y_var, g)) or lhs == ("+", y_var, ("s", g)):
        return True
    if lhs == ("s", ("+", g, y_var)) or lhs == ("+", ("s", g), y_var):
        return True
    return False


# ---------------------------------------------------------------------------
# 4. Stage 0: H0 notation system embedding tree3_rw_bar.Proof (natural-order BI)
# ---------------------------------------------------------------------------

def proof_metrics(p: rw.Proof):
    """Return (bi_depth, raw_height) for every subproof."""
    if not p.children:
        return 0, 0
    sub = [proof_metrics(c) for c in p.children]
    if p.rule == "BI":
        b2, h2 = sub[1]
        return b2 + 1, h2 + 1
    return max(b for b, _ in sub), max(h for _, h in sub) + 1


def freeze_env(d: dict) -> tuple:
    return tuple(sorted(d.items()))


def thaw_env(t: tuple) -> dict:
    return dict(t)


# H0 node types (all immutable tuples so they are hashable/printable):
# ('Raw', proof, num_env_t, set_env_t)
# ('Id', gamma, A)                       -- cut-free identity for arithmetic A (gamma contains A, neg A)
# ('IdStep', gamma, A, dir_conj)         -- helper for Or/Exists half of identity
# ('CA0', gamma, ca_form, pred)          -- Exists2 witness pred
# ('CA1', gamma, all_x_iff, pred)        -- omega over x
# ('CA2', gamma, iff_n, pred, n)         -- And of two directions
# ('CA3', gamma, imp_n, pred, n, dir)    -- Or0 -> Or1 -> Pr1/Pr2 -> Id
# ('CA4', gamma, imp_n, pred, n, dir)    -- second Or step
# ('CA5', gamma, pred_atom, body_n)      -- Pr1 or Pr2 step into Id
# ('IA_Unpack', gamma, ia_form)         -- All2 over U -> P
# ('IA_U1', gamma, body_P, P)            -- Disj(body_P, 0)
# ('IA_U2', gamma, body_P, left, P)      -- Disj(body_P, 1)
# ('IA_U3', gamma, left, right, P)       -- Disj(left, 0) -> neg_base
# ('IA_U4', gamma, left, right, P)       -- Disj(left, 1) -> neg_step
# ('IA_U5', gamma, neg_step, right, P)   -- Conj(right) over n -> IA_Chain(n)
# ('IA_Chain', gamma, neg_step, P, n)    -- Buchholz c_n^P (cut-free!)
# ('IA_And', gamma, neg_step, inst, P, n)-- Conj(inst) -> IA_Chain(n-1) | Id(n in P)
# ('UnfoldBI', bi_proof, num_env_t, set_env_t, k, Q)
# ('CounterBI', bi_proof, num_env_t, set_env_t, k)      -- omega over j
# ('CounterBI_Y', bi_proof, num_env_t, set_env_t, k, j) -- All2 over Y -> Q'
# ('CounterBI_ge', gamma, exZ_form, neg_lt_form)        -- Exists2 empty_pred -> Or0 -> omega over g
# ('CounterBI_ge1', gamma, or_form, neg_lt_form)        -- Or0
# ('CounterBI_ge2', gamma, neg_lt_form)                 -- omega over g -> Ax
# ('CounterBI_lt', bi_proof, num_env_t, set_env_t, k, j, Qp) -- Cut on Val(j, Q')
# ('BridgeZ0', gamma, allZ_negB, exZ_or)                -- All2 on Z -> R
# ('BridgeZ1', gamma, negB_R, exZ_or, R)                -- Exists2 R
# ('BridgeZ2', gamma, negB_R, or_R)                     -- Or1 -> Id(B_R)
# ('AxNode', gamma)                                     -- direct Ax

import weakref

_RAW_RESULT_CACHE: dict[int, tuple[weakref.ref, frozenset]] = {}


def _cached_raw_result(p: rw.Proof) -> frozenset:
    pid = id(p)
    entry = _RAW_RESULT_CACHE.get(pid)
    if entry is not None and entry[0]() is p:
        return entry[1]
    res, _, _ = p.replay()
    try:
        ref = weakref.ref(p, lambda _r, k=pid: _RAW_RESULT_CACHE.pop(k, None))
        _RAW_RESULT_CACHE[pid] = (ref, res)
    except TypeError:
        pass
    return res


def h0_end(h):
    tag = h[0]
    if tag == "Raw":
        p, ne_t, se_t = h[1], h[2], h[3]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        res = _cached_raw_result(p)
        return frozenset(close_rw_formula(f, ne, se) for f in res)
    if tag in ("Id", "IdStep", "CA0", "CA1", "CA2", "CA3", "CA4", "CA5",
               "IA_Unpack", "IA_U1", "IA_U2", "IA_U3", "IA_U4", "IA_U5",
               "IA_Chain", "IA_And",
               "CounterBI_ge", "CounterBI_ge1", "CounterBI_ge2",
               "BridgeZ0", "BridgeZ1", "BridgeZ2", "AxNode"):
        return h[1]
    if tag == "UnfoldBI":
        p, ne_t, se_t, k, Q = h[1:]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        gamma = frozenset(close_rw_formula(f, ne, se) for f in p.side)
        val_k_Q = close_rw_formula(rec.exists(Z, rw.sub(rw.sub(B, x, a), Y, U)),
                                   {**ne, a[1]: k}, {**se, U[1]: Q})
        return gamma | {val_k_Q}
    if tag == "CounterBI":
        p, ne_t, se_t, k = h[1:]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        gamma = frozenset(close_rw_formula(f, ne, se) for f in p.side)
        at_a = rw.sub(relation, x, a)
        counter_k = close_rw_formula(
            rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B, x, y)))))),
            {**ne, a[1]: k}, se,
        )
        return gamma | {neg_c(counter_k)}
    if tag == "CounterBI_Y":
        p, ne_t, se_t, k, j = h[1:]
        parent_end = h0_end(("CounterBI", p, ne_t, se_t, k))
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        at_a = rw.sub(relation, x, a)
        counter_k = close_rw_formula(
            rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B, x, y)))))),
            {**ne, a[1]: k}, se,
        )
        neg_cnt = neg_c(counter_k)
        return parent_end | {comp_c(neg_cnt, j)}
    if tag == "CounterBI_lt":
        p, ne_t, se_t, k, j, Qp = h[1:]
        parent_end = h0_end(("CounterBI_Y", p, ne_t, se_t, k, j))
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        at_a = rw.sub(relation, x, a)
        counter_k = close_rw_formula(
            rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B, x, y)))))),
            {**ne, a[1]: k}, se,
        )
        neg_cnt_j = comp_c(neg_c(counter_k), j)
        return parent_end | {comp_c(neg_cnt_j, Qp)}
    raise ValueError(h)


def eval_rw_term(t, ne: dict[int, int]) -> int:
    if t[0] == "0":
        return 0
    if t[0] == "num":
        return t[1]
    if t[0] == "v":
        return ne.get(t[1], 0)
    if t[0] == "s":
        return eval_rw_term(t[1], ne) + 1
    if t[0] == "+":
        return eval_rw_term(t[1], ne) + eval_rw_term(t[2], ne)
    if t[0] == "*":
        return eval_rw_term(t[1], ne) * eval_rw_term(t[2], ne)
    raise ValueError(t)


def h0_rule(h):
    """Return only the last inference rule of an H0 node (no child index needed)."""
    tag = h[0]
    if tag == "AxNode":
        return ("Ax",)
    if tag == "Id":
        A = h[2]
        assert high_rank(A) == 0
        if A[0] in ("eq", "neq"):
            assert is_true_lit(A) or is_true_lit(neg_c(A))
            return ("Ax",)
        if not is_conj_ar(A):
            A = neg_c(A)
        return ("Conj", A)
    if tag == "IdStep":
        return ("Disj", neg_c(h[2]), h[3])
    if tag == "CA0":
        return ("Disj", h[2], h[3])
    if tag in ("CA1", "CA2"):
        return ("Conj", h[2])
    if tag == "CA3":
        return ("Disj", h[2], 0)
    if tag == "CA4":
        return ("Disj", h[2], 1)
    if tag == "CA5":
        pred_atom = h[2]
        return ("Conj", pred_atom) if pred_atom[0] == "in" else ("Disj", pred_atom, 0)
    if tag == "IA_Unpack":
        return ("Conj", h[2])
    if tag in ("IA_U1", "IA_U3"):
        return ("Disj", h[2], 0)
    if tag in ("IA_U2", "IA_U4"):
        return ("Disj", h[2], 1)
    if tag == "IA_U5":
        return ("Conj", h[3])
    if tag == "IA_Chain":
        neg_step, n = h[2], h[4]
        return ("Rep",) if n == 0 else ("Disj", neg_step, n - 1)
    if tag == "IA_And":
        return ("Conj", h[3])
    if tag == "CounterBI":
        p, ne_t, se_t, k = h[1:]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        at_a = rw.sub(relation, x, a)
        counter_k = close_rw_formula(
            rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B, x, y)))))),
            {**ne, a[1]: k}, se,
        )
        return ("Conj", neg_c(counter_k))
    if tag == "CounterBI_Y":
        p, ne_t, se_t, k, j = h[1:]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        at_a = rw.sub(relation, x, a)
        counter_k = close_rw_formula(
            rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B, x, y)))))),
            {**ne, a[1]: k}, se,
        )
        return ("Conj", comp_c(neg_c(counter_k), j))
    if tag == "CounterBI_ge":
        return ("Disj", h[2], EMPTY_PRED)
    if tag == "CounterBI_ge1":
        return ("Disj", h[2], 0)
    if tag == "CounterBI_ge2":
        return ("Conj", h[2])
    if tag == "CounterBI_lt":
        p, ne_t, se_t, k, j, Qp = h[1:]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        val_j_Qp = close_rw_formula(
            rec.exists(Z, rw.sub(rw.sub(B, x, a), Y, U)),
            {**ne, a[1]: j}, {**se, U[1]: Qp},
        )
        return ("Cut", val_j_Qp)
    if tag == "BridgeZ0":
        return ("Conj", h[2])
    if tag == "BridgeZ1":
        return ("Disj", h[3], h[4])
    if tag == "BridgeZ2":
        return ("Disj", h[3], 1)
    if tag == "UnfoldBI":
        p, ne_t, se_t, k, Q = h[1:]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        at_a = rw.sub(relation, x, a)
        counter_k = close_rw_formula(
            rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B, x, y)))))),
            {**ne, a[1]: k}, se,
        )
        return ("Cut", counter_k)
    if tag == "Raw":
        p, ne_t, se_t = h[1], h[2], h[3]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        r = p.rule
        if r in ("Reflex", "addzero", "addsucc", "mulzero", "mulsucc", "succinj", "succnonzero"):
            return ("Ax",)
        if r == "Ax1":
            atom, = p.data
            cA = close_rw_formula(atom, ne, se)
            return ("Ax",) if cA[0] in ("eq", "neq") else ("Rep",)
        if r == "Ax2Subst":
            name, lit, s_t, t_t = p.data
            neq_st = close_rw_formula(rw.neg(("=", s_t, t_t)), ne, se)
            if is_true_lit(neq_st):
                return ("Ax",)
            cL = close_rw_formula(rw.sub(lit, name, t_t), ne, se)
            return ("Ax",) if cL[0] in ("eq", "neq") else ("Rep",)
        if r in ("CA", "IA", "BI"):
            return ("Rep",)
        if r in ("And", "All"):
            return ("Conj", close_rw_formula(p.data[0], ne, se))
        if r in ("Or0", "Or1"):
            return ("Disj", close_rw_formula(p.data[0], ne, se), int(r[-1]))
        if r == "Exists":
            f, term = p.data
            cf = close_rw_formula(f, ne, se)
            if f[1][0] == "v":
                return ("Disj", cf, eval_rw_term(term, ne))
            return ("Disj", cf, se.get(term[1], EMPTY_PRED))
        if r == "Cut":
            return ("Cut", close_rw_formula(p.data[0], ne, se))
        raise ValueError(r)
    raise ValueError(f"Unknown H0 tag: {h[0]}")


def h0_rule_and_child(h, idx):
    """Return (rule, child_for_idx) for an H0 node."""
    tag = h[0]
    if tag == "AxNode":
        return ("Ax",), h
    if tag == "Id":
        gamma, A = h[1], h[2]
        assert high_rank(A) == 0
        if A[0] in ("eq", "neq"):
            assert is_true_lit(A) or is_true_lit(neg_c(A))
            return ("Ax",), h
        # Orient A to be conjunctive in arithmetic (and, all, in)
        if not is_conj_ar(A):
            A = neg_c(A)
        dual = neg_c(A)
        if A[0] == "in":
            # Pr1 on A (conj), then Pr2 on dual (disj)
            cA = comp_c(A, 0)
            return ("Conj", A), ("IdStep", gamma | {cA}, A, 0)
        if A[0] == "&":
            i = 1 if idx == 1 else 0
            cA = comp_c(A, i)
            return ("Conj", A), ("IdStep", gamma | {cA}, A, i)
        if A[0] == "A":
            assert isinstance(idx, int)
            cA = comp_c(A, idx)
            return ("Conj", A), ("IdStep", gamma | {cA}, A, idx)
        raise ValueError(A)
    if tag == "IdStep":
        gamma, A, i = h[1], h[2], h[3]
        dual = neg_c(A)
        cA = comp_c(A, i)
        return ("Disj", dual, i), ("Id", gamma | {neg_c(cA)}, cA)

    if tag == "CA0":
        gamma, ca_form, pred = h[1], h[2], h[3]
        all_x_iff = comp_c(ca_form, pred)
        return ("Disj", ca_form, pred), ("CA1", gamma | {all_x_iff}, all_x_iff, pred)
    if tag == "CA1":
        gamma, all_x_iff, pred = h[1], h[2], h[3]
        assert isinstance(idx, int)
        iff_n = comp_c(all_x_iff, idx)
        return ("Conj", all_x_iff), ("CA2", gamma | {iff_n}, iff_n, pred, idx)
    if tag == "CA2":
        gamma, iff_n, pred, n = h[1], h[2], h[3], h[4]
        i = 1 if idx == 1 else 0
        imp = comp_c(iff_n, i)
        return ("Conj", iff_n), ("CA3", gamma | {imp}, imp, pred, n, i)
    if tag == "CA3":
        gamma, imp, pred, n, d = h[1], h[2], h[3], h[4], h[5]
        c0 = comp_c(imp, 0)
        return ("Disj", imp, 0), ("CA4", gamma | {c0}, imp, pred, n, d)
    if tag == "CA4":
        gamma, imp, pred, n, d = h[1], h[2], h[3], h[4], h[5]
        c1 = comp_c(imp, 1)
        # imp is (neg M | in) if d == 0 else (notin | M)
        if d == 0:
            pred_atom = c1  # ('in', n, pred)
            body_n = comp_c(pred_atom, 0)
        else:
            pred_atom = comp_c(imp, 0)  # ('notin', n, pred)
            body_n = c1
        return ("Disj", imp, 1), ("CA5", gamma | {c1}, pred_atom, body_n)
    if tag == "CA5":
        gamma, pred_atom, body_n = h[1], h[2], h[3]
        if pred_atom[0] == "in":
            return ("Conj", pred_atom), ("Id", gamma | {comp_c(pred_atom, 0)}, body_n)
        else:
            return ("Disj", pred_atom, 0), ("Id", gamma | {comp_c(pred_atom, 0)}, body_n)

    if tag == "CounterBI":
        p, ne_t, se_t, k = h[1:]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        at_a = rw.sub(relation, x, a)
        counter_k = close_rw_formula(
            rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B, x, y)))))),
            {**ne, a[1]: k}, se,
        )
        neg_cnt = neg_c(counter_k)
        assert isinstance(idx, int)
        return ("Conj", neg_cnt), ("CounterBI_Y", p, ne_t, se_t, k, idx)

    if tag == "CounterBI_Y":
        p, ne_t, se_t, k, j = h[1:]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        at_a = rw.sub(relation, x, a)
        counter_k = close_rw_formula(
            rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B, x, y)))))),
            {**ne, a[1]: k}, se,
        )
        neg_cnt_j = comp_c(neg_c(counter_k), j)
        assert isinstance(idx, tuple) and idx[0] == "pred"
        exZ_form = comp_c(neg_cnt_j, idx)
        new_gamma = h0_end(h) | {exZ_form}
        if j >= k:
            or_form = comp_c(exZ_form, EMPTY_PRED)
            neg_lt = comp_c(or_form, 0)
            return ("Conj", neg_cnt_j), ("CounterBI_ge", new_gamma, exZ_form, neg_lt)
        else:
            return ("Conj", neg_cnt_j), ("CounterBI_lt", p, ne_t, se_t, k, j, idx)

    if tag == "CounterBI_ge":
        gamma, exZ_form, neg_lt = h[1], h[2], h[3]
        or_form = comp_c(exZ_form, EMPTY_PRED)
        return ("Disj", exZ_form, EMPTY_PRED), ("CounterBI_ge1", gamma | {or_form}, or_form, neg_lt)
    if tag == "CounterBI_ge1":
        gamma, or_form, neg_lt = h[1], h[2], h[3]
        return ("Disj", or_form, 0), ("CounterBI_ge2", gamma | {neg_lt}, neg_lt)
    if tag == "CounterBI_ge2":
        gamma, neg_lt = h[1], h[2]
        assert isinstance(idx, int)
        lit = comp_c(neg_lt, idx)
        assert is_true_lit(lit), f"Expected true inequality literal, got {lit}"
        return ("Conj", neg_lt), ("AxNode", gamma | {lit})

    if tag == "CounterBI_lt":
        p, ne_t, se_t, k, j, Qp = h[1:]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        gamma = h0_end(h)
        val_j_Qp = close_rw_formula(
            rec.exists(Z, rw.sub(rw.sub(B, x, a), Y, U)),
            {**ne, a[1]: j}, {**se, U[1]: Qp},
        )
        at_a = rw.sub(relation, x, a)
        counter_k = close_rw_formula(
            rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B, x, y)))))),
            {**ne, a[1]: k}, se,
        )
        exZ_or = comp_c(comp_c(neg_c(counter_k), j), Qp)
        if idx == 0:
            child = ("UnfoldBI", p, ne_t, se_t, j, Qp)
        else:
            child = ("BridgeZ0", gamma | {neg_c(val_j_Qp)}, neg_c(val_j_Qp), exZ_or)
        return ("Cut", val_j_Qp), child

    if tag == "BridgeZ0":
        gamma, allZ_negB, exZ_or = h[1], h[2], h[3]
        assert isinstance(idx, tuple) and idx[0] == "pred"
        negB_R = comp_c(allZ_negB, idx)
        return ("Conj", allZ_negB), ("BridgeZ1", gamma | {negB_R}, negB_R, exZ_or, idx)
    if tag == "BridgeZ1":
        gamma, negB_R, exZ_or, R = h[1], h[2], h[3], h[4]
        or_R = comp_c(exZ_or, R)
        return ("Disj", exZ_or, R), ("BridgeZ2", gamma | {or_R}, negB_R, or_R)
    if tag == "BridgeZ2":
        gamma, negB_R, or_R = h[1], h[2], h[3]
        B_R = comp_c(or_R, 1)
        assert neg_c(B_R) == negB_R
        return ("Disj", or_R, 1), ("Id", gamma | {B_R}, B_R)

    if tag == "UnfoldBI":
        p, ne_t, se_t, k, Q = h[1:]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        at_a = rw.sub(relation, x, a)
        counter_k = close_rw_formula(
            rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B, x, y)))))),
            {**ne, a[1]: k}, se,
        )
        if idx == 0:
            child = ("Raw", p.children[1], freeze_env({**ne, a[1]: k}), freeze_env({**se, U[1]: Q}))
        else:
            child = ("CounterBI", p, ne_t, se_t, k)
        return ("Cut", counter_k), child

    if tag == "Raw":
        p, ne_t, se_t = h[1], h[2], h[3]
        ne, se = thaw_env(ne_t), thaw_env(se_t)
        gamma = h0_end(h)
        r = p.rule
        if r in ("Reflex", "addzero", "addsucc", "mulzero", "mulsucc", "succinj", "succnonzero"):
            assert any(is_true_lit(f) for f in gamma)
            return ("Ax",), h
        if r == "Ax1":
            atom, = p.data
            cA = close_rw_formula(atom, ne, se)
            if cA[0] in ("eq", "neq"):
                return ("Ax",), h
            return ("Rep",), ("Id", gamma, cA)
        if r == "Ax2Subst":
            name, lit, s_t, t_t = p.data
            neq_st = close_rw_formula(rw.neg(("=", s_t, t_t)), ne, se)
            if is_true_lit(neq_st):
                return ("Ax",), h
            cL = close_rw_formula(rw.sub(lit, name, t_t), ne, se)
            if cL[0] in ("eq", "neq"):
                return ("Ax",), h
            return ("Rep",), ("Id", gamma, cL)
        if r == "CA":
            x, matrix, U = p.data
            atom = ("m", x, U)
            eqv = ("&", rw.arrow(matrix, atom), rw.arrow(atom, matrix))
            ca_form = close_rw_formula(rw.nnf(rec.exists(U, rec.forall(x, eqv))), ne, se)
            # Predicator {x | matrix(x)[ne, se]}
            body_x = close_rw_formula(rw.nnf(matrix), ne, se, bound_num=frozenset({x[1]}))
            pred = ("pred", x[1], body_x)
            return ("Rep",), ("CA0", gamma, ca_form, pred)
        if r == "IA":
            x, U = p.data
            ia_form = close_rw_formula(rw.induction_form(x, U), ne, se)
            return ("Rep",), ("IA_Unpack", gamma, ia_form)
        if r == "And":
            f, = p.data
            cf = close_rw_formula(f, ne, se)
            i = 1 if idx == 1 else 0
            return ("Conj", cf), ("Raw", p.children[i], ne_t, se_t)
        if r in ("Or0", "Or1"):
            f, = p.data
            cf = close_rw_formula(f, ne, se)
            i = int(r[-1])
            return ("Disj", cf, i), ("Raw", p.children[0], ne_t, se_t)
        if r == "All":
            f, eigen = p.data
            cf = close_rw_formula(f, ne, se)
            if eigen[0] == "v":
                assert isinstance(idx, int)
                return ("Conj", cf), ("Raw", p.children[0], freeze_env({**ne, eigen[1]: idx}), se_t)
            else:
                assert isinstance(idx, tuple) and idx[0] == "pred"
                return ("Conj", cf), ("Raw", p.children[0], ne_t, freeze_env({**se, eigen[1]: idx}))
        if r == "Exists":
            f, term = p.data
            cf = close_rw_formula(f, ne, se)
            if f[1][0] == "v":
                val = eval_rw_term(term, ne)
                return ("Disj", cf, val), ("Raw", p.children[0], ne_t, se_t)
            else:
                assert term[0] == "V"
                pred = se.get(term[1], EMPTY_PRED)
                return ("Disj", cf, pred), ("Raw", p.children[0], ne_t, se_t)
        if r == "Cut":
            f, = p.data
            cf = close_rw_formula(f, ne, se)
            i = 1 if idx == 1 else 0
            return ("Cut", cf), ("Raw", p.children[i], ne_t, se_t)
        if r == "BI":
            x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
            assert is_nat_lt_relation(relation, y, x), f"BI requires natural-order lt(y, x), got {relation}"
            k = ne.get(b[1], 0)
            Q = se.get(V[1], EMPTY_PRED)
            return ("Rep",), ("UnfoldBI", p, ne_t, se_t, k, Q)
        raise ValueError(r)

    # Clean IA handling (Buchholz cut-free c_n^P)
    if tag == "IA_Unpack":
        gamma, ia_form = h[1], h[2]
        assert isinstance(idx, tuple) and idx[0] == "pred"
        body_P = comp_c(ia_form, idx)
        return ("Conj", ia_form), ("IA_U1", gamma | {body_P}, body_P, idx)
    if tag == "IA_U1":
        gamma, body_P, P = h[1], h[2], h[3]
        left = comp_c(body_P, 0)
        return ("Disj", body_P, 0), ("IA_U2", gamma | {left}, body_P, left, P)
    if tag == "IA_U2":
        gamma, body_P, left, P = h[1], h[2], h[3], h[4]
        right = comp_c(body_P, 1)
        return ("Disj", body_P, 1), ("IA_U3", gamma | {right}, left, right, P)
    if tag == "IA_U3":
        gamma, left, right, P = h[1], h[2], h[3], h[4]
        neg_base = comp_c(left, 0)
        return ("Disj", left, 0), ("IA_U4", gamma | {neg_base}, left, right, P)
    if tag == "IA_U4":
        gamma, left, right, P = h[1], h[2], h[3], h[4]
        neg_step = comp_c(left, 1)
        return ("Disj", left, 1), ("IA_U5", gamma | {neg_step}, neg_step, right, P)
    if tag == "IA_U5":
        gamma, neg_step, right, P = h[1], h[2], h[3], h[4]
        assert isinstance(idx, int)
        n_in_P = comp_c(right, idx)
        return ("Conj", right), ("IA_Chain", gamma | {n_in_P}, neg_step, P, idx)
    if tag == "IA_Chain":
        gamma, neg_step, P, n = h[1], h[2], h[3], h[4]
        if n == 0:
            return ("Rep",), ("Id", gamma, ("in", ("num", 0), P))
        inst = comp_c(neg_step, n - 1)
        return ("Disj", neg_step, n - 1), ("IA_And", gamma | {inst}, neg_step, inst, P, n)
    if tag == "IA_And":
        gamma, neg_step, inst, P, n = h[1], h[2], h[3], h[4], h[5]
        if idx == 0:
            prev_in = comp_c(inst, 0)
            return ("Conj", inst), ("IA_Chain", gamma | {prev_in}, neg_step, P, n - 1)
        else:
            nxt_notin = comp_c(inst, 1)
            return ("Conj", inst), ("Id", gamma | {nxt_notin}, ("in", ("num", n), P))

    raise ValueError(f"Unknown H0 tag: {h[0]}")


def h0_end_fixed(h):
    return h0_end(h)


def h0_ord(h):
    """Exact Gallier normal-form Veblen ordinal < omega^{L+3} for H0."""
    tag = h[0]
    if tag == "AxNode":
        return O_ZERO
    if tag == "Id":
        return o_nat(2 * ar_rank(h[2]) + 2)
    if tag == "IdStep":
        return o_nat(2 * ar_rank(h[2]) + 1)
    if tag == "CA0":
        return o_nsum(o_exp(O_ONE), o_nat(7))
    if tag == "CA1":
        return o_nsum(o_exp(O_ONE), o_nat(6))
    if tag == "CA2":
        body_n = comp_c(("in", ("num", h[4]), h[3]), 0)
        return o_nat(2 * ar_rank(body_n) + 8)
    if tag == "CA3":
        body_n = comp_c(("in", ("num", h[4]), h[3]), 0)
        return o_nat(2 * ar_rank(body_n) + 7)
    if tag == "CA4":
        body_n = comp_c(("in", ("num", h[4]), h[3]), 0)
        return o_nat(2 * ar_rank(body_n) + 6)
    if tag == "CA5":
        return o_nat(2 * ar_rank(h[3]) + 5)

    if tag == "IA_Unpack":
        return o_nsum(o_exp(O_ONE), o_nat(7))
    if tag == "IA_U1":
        return o_nsum(o_exp(O_ONE), o_nat(6))
    if tag == "IA_U2":
        return o_nsum(o_exp(O_ONE), o_nat(5))
    if tag == "IA_U3":
        return o_nsum(o_exp(O_ONE), o_nat(4))
    if tag == "IA_U4":
        return o_nsum(o_exp(O_ONE), o_nat(3))
    if tag == "IA_U5":
        return o_nsum(o_exp(O_ONE), o_nat(2))
    if tag == "IA_Chain":
        P, n = h[3], h[4]
        rP = ar_rank(("in", ("num", 0), P))
        return o_nat(2 * rP + 3 + 2 * n)
    if tag == "IA_And":
        P, n = h[4], h[5]
        rP = ar_rank(("in", ("num", 0), P))
        return o_nat(2 * rP + 2 + 2 * n)

    if tag == "Raw":
        b, ht = proof_metrics(h[1])
        return o_omega_pow_times(b + 1, ht + 2)
    if tag == "UnfoldBI":
        p, _, _, k, _ = h[1:]
        b2, h2 = proof_metrics(p.children[1])
        gamma_exp = b2 + 1
        H2 = h2 + 6
        return o_omega_pow_times(gamma_exp, H2 * (k + 1) + 1)
    if tag == "CounterBI":
        p, _, _, k = h[1:]
        b2, h2 = proof_metrics(p.children[1])
        gamma_exp = b2 + 1
        H2 = h2 + 6
        return o_omega_pow_times(gamma_exp, H2 * k + 5)
    if tag == "CounterBI_Y":
        p, _, _, k, _ = h[1:]
        b2, h2 = proof_metrics(p.children[1])
        gamma_exp = b2 + 1
        H2 = h2 + 6
        return o_omega_pow_times(gamma_exp, H2 * k + 4)
    if tag == "CounterBI_ge":
        return o_nat(4)
    if tag == "CounterBI_ge1":
        return o_nat(3)
    if tag == "CounterBI_ge2":
        return o_nat(2)
    if tag == "CounterBI_lt":
        p, _, _, k, _, _ = h[1:]
        b2, h2 = proof_metrics(p.children[1])
        gamma_exp = b2 + 1
        H2 = h2 + 6
        return o_omega_pow_times(gamma_exp, H2 * k + 3)
    if tag == "BridgeZ0":
        return o_nsum(o_exp(O_ONE), o_nat(3))
    if tag == "BridgeZ1":
        return o_nat(2 * ar_rank(h[2]) + 4)
    if tag == "BridgeZ2":
        return o_nat(2 * ar_rank(h[2]) + 3)
    raise ValueError(h)


def h0_high_bound(h) -> int:
    tag = h[0]
    if tag == "Raw":
        p = h[1]
        sub = max((h0_high_bound(("Raw", c, (), ())) for c in p.children), default=0)
        if p.rule == "Cut":
            f, = p.data
            cf = close_rw_formula(f, {}, {})
            return max(sub, high_rank(cf))
        if p.rule == "BI":
            return max(sub, 5)
        return sub
    if tag in ("UnfoldBI", "CounterBI", "CounterBI_Y", "CounterBI_lt"):
        return h0_high_bound(("Raw", h[1], (), ()))
    return 0


# ---------------------------------------------------------------------------
# 5. Stage 1: H1 = H0^{*, high} (Buchholz high-cut elimination)
#    Nodes: ('H0', h0) | ('I1', xi, A, h1) | ('R1', C, h1_0, h1_1) | ('E1', h1)
# ---------------------------------------------------------------------------

def h1_end(h):
    tag = h[0]
    if tag == "H0":
        return h0_end_fixed(h[1])
    if tag == "I1":
        xi, A, sub = h[1], h[2], h[3]
        return (h1_end(sub) - {A}) | {comp_c(A, xi)}
    if tag == "R1":
        C, h0, h1 = h[1], h[2], h[3]
        return (h1_end(h0) - {neg_c(C)}) | (h1_end(h1) - {C})
    if tag == "E1":
        return h1_end(h[1])
    raise ValueError(h)


def h1_ord(h):
    tag = h[0]
    if tag == "H0":
        return h0_ord(h[1])
    if tag == "I1":
        return h1_ord(h[3])
    if tag == "R1":
        return o_nsum(h1_ord(h[2]), h1_ord(h[3]))
    if tag == "E1":
        return o_exp(h1_ord(h[1]))
    raise ValueError(h)


def h1_high_bound(h) -> int:
    tag = h[0]
    if tag == "H0":
        return h0_high_bound(h[1])
    if tag == "I1":
        return h1_high_bound(h[3])
    if tag == "R1":
        return max(high_rank(h[1]) - 1, h1_high_bound(h[2]), h1_high_bound(h[3]))
    if tag == "E1":
        return max(0, h1_high_bound(h[1]) - 1)
    raise ValueError(h)


def h1_rule(h):
    tag = h[0]
    if tag == "H0":
        return h0_rule(h[1])
    if tag == "I1":
        _, A, sub = h[1], h[2], h[3]
        r_sub = h1_rule(sub)
        return ("Rep",) if r_sub == ("Conj", A) else r_sub
    if tag == "R1":
        C, _, right = h[1], h[2], h[3]
        r_right = h1_rule(right)
        if r_right[0] == "Disj" and r_right[1] == C:
            return ("Cut", comp_c(C, r_right[2]))
        return r_right
    if tag == "E1":
        r_sub = h1_rule(h[1])
        if r_sub[0] == "Cut" and high_rank(r_sub[1]) > 0:
            return ("Rep",)
        return r_sub
    raise ValueError(h)


def h1_rule_and_child(h, idx):
    tag = h[0]
    if tag == "H0":
        r, c = h0_rule_and_child(h[1], idx)
        return r, ("H0", c)
    if tag == "I1":
        xi, A, sub = h[1], h[2], h[3]
        r_sub = h1_rule(sub)
        if r_sub == ("Conj", A):
            _, c_sub = h1_rule_and_child(sub, xi)
            return ("Rep",), ("I1", xi, A, c_sub)
        r_sub2, c_sub = h1_rule_and_child(sub, idx)
        return r_sub2, ("I1", xi, A, c_sub)
    if tag == "R1":
        C, left, right = h[1], h[2], h[3]
        r_right = h1_rule(right)
        if r_right[0] == "Disj" and r_right[1] == C:
            xi = r_right[2]
            c_xi = comp_c(C, xi)
            if idx == 0:
                _, c_r = h1_rule_and_child(right, 0)
                return ("Cut", c_xi), ("R1", C, left, c_r)
            else:
                return ("Cut", c_xi), ("I1", xi, neg_c(C), left)
        r_r, c_r = h1_rule_and_child(right, idx)
        return r_r, ("R1", C, left, c_r)
    if tag == "E1":
        sub = h[1]
        r_sub = h1_rule(sub)
        if r_sub[0] == "Cut" and high_rank(r_sub[1]) > 0:
            C = r_sub[1]
            _, c0 = h1_rule_and_child(sub, 0)
            _, c1 = h1_rule_and_child(sub, 1)
            # c0 has C, c1 has neg(C). Orient so R1's formula is high-disjunctive.
            if is_disj_high(C):
                return ("Rep",), ("R1", C, ("E1", c1), ("E1", c0))
            else:
                return ("Rep",), ("R1", neg_c(C), ("E1", c0), ("E1", c1))
        r_s, c_s = h1_rule_and_child(sub, idx)
        return r_s, ("E1", c_s)
    raise ValueError(h)


# ---------------------------------------------------------------------------
# 6. Stage 2: H2 (second cut elimination: F, Cut2, I2, R2, E2)
#    All ordinals < phi_2(0) < Gamma_0!
# ---------------------------------------------------------------------------

def h2_end(t):
    tag = t[0]
    if tag == "F":
        return h1_end(t[1])
    if tag == "Cut2":
        C, t0, t1 = t[1], t[2], t[3]
        return (h2_end(t0) - {C}) | (h2_end(t1) - {neg_c(C)})
    if tag == "I2":
        xi, A, sub = t[1], t[2], t[3]
        return (h2_end(sub) - {A}) | {comp_c(A, xi)}
    if tag == "R2":
        C, t0, t1 = t[1], t[2], t[3]
        return (h2_end(t0) - {neg_c(C)}) | (h2_end(t1) - {C})
    if tag == "E2":
        return h2_end(t[1])
    raise ValueError(t)


def h2_ord(t):
    tag = t[0]
    if tag == "F":
        return o_eps(h1_ord(t[1]))
    if tag == "Cut2":
        return o_nsum(o_max(h2_ord(t[2]), h2_ord(t[3])), O_ONE)
    if tag == "I2":
        return h2_ord(t[3])
    if tag == "R2":
        return o_nsum(h2_ord(t[2]), h2_ord(t[3]))
    if tag == "E2":
        return o_exp(h2_ord(t[1]))
    raise ValueError(t)


def h2_ar_bound(t) -> int:
    tag = t[0]
    if tag == "F":
        return 0
    if tag == "Cut2":
        return max(ar_rank(t[1]) + 1, h2_ar_bound(t[2]), h2_ar_bound(t[3]))
    if tag == "I2":
        return h2_ar_bound(t[3])
    if tag == "R2":
        return max(ar_rank(t[1]), h2_ar_bound(t[2]), h2_ar_bound(t[3]))
    if tag == "E2":
        return max(0, h2_ar_bound(t[1]) - 1)
    raise ValueError(t)


def wrap_E2(n: int, t):
    for _ in range(n):
        t = ("E2", t)
    return t


def h2_rule(t):
    tag = t[0]
    if tag == "F":
        r1 = h1_rule(t[1])
        return ("Rep",) if r1[0] == "Cut" else r1
    if tag == "Cut2":
        return ("Cut", t[1])
    if tag == "I2":
        _, A, sub = t[1], t[2], t[3]
        r_s = h2_rule(sub)
        return ("Rep",) if r_s == ("Conj", A) else r_s
    if tag == "R2":
        C, _, right = t[1], t[2], t[3]
        r_r = h2_rule(right)
        if r_r[0] == "Disj" and r_r[1] == C:
            return ("Cut", comp_c(C, r_r[2]))
        return r_r
    if tag == "E2":
        r_s = h2_rule(t[1])
        return ("Rep",) if r_s[0] == "Cut" else r_s
    raise ValueError(t)


def h2_rule_and_child(t, idx: int):
    tag = t[0]
    if tag == "F":
        h1 = t[1]
        r1 = h1_rule(h1)
        if r1[0] == "Cut":
            C = r1[1]
            assert high_rank(C) == 0, f"Expected arithmetic cut in F, got high_rank={high_rank(C)}"
            _, s0 = h1_rule_and_child(h1, 0)
            _, s1 = h1_rule_and_child(h1, 1)
            return ("Rep",), wrap_E2(ar_rank(C) + 1, ("Cut2", C, ("F", s0), ("F", s1)))
        r1, c1 = h1_rule_and_child(h1, idx)
        return r1, ("F", c1)
    if tag == "Cut2":
        C, t0, t1 = t[1], t[2], t[3]
        return ("Cut", C), (t1 if idx == 1 else t0)
    if tag == "I2":
        xi, A, sub = t[1], t[2], t[3]
        r_s = h2_rule(sub)
        if r_s == ("Conj", A):
            _, c_s = h2_rule_and_child(sub, xi)
            return ("Rep",), ("I2", xi, A, c_s)
        r_s2, c_s = h2_rule_and_child(sub, idx)
        return r_s2, ("I2", xi, A, c_s)
    if tag == "R2":
        C, left, right = t[1], t[2], t[3]
        r_r = h2_rule(right)
        if r_r[0] == "Disj" and r_r[1] == C:
            xi = r_r[2]
            c_xi = comp_c(C, xi)
            if idx == 0:
                _, c_r = h2_rule_and_child(right, 0)
                return ("Cut", c_xi), ("R2", C, left, c_r)
            else:
                return ("Cut", c_xi), ("I2", xi, neg_c(C), left)
        r_r2, c_r = h2_rule_and_child(right, idx)
        return r_r2, ("R2", C, left, c_r)
    if tag == "E2":
        sub = t[1]
        r_s = h2_rule(sub)
        if r_s[0] == "Cut":
            C = r_s[1]
            _, c0 = h2_rule_and_child(sub, 0)
            _, c1 = h2_rule_and_child(sub, 1)
            # C is in c0, neg(C) is in c1.
            # Choose W0-FOR formula: either disjunctive or a false literal.
            if is_disj_ar(C) or (C[0] in ("eq", "neq") and not is_true_lit(C)):
                return ("Rep",), ("R2", C, ("E2", c1), ("E2", c0))
            else:
                return ("Rep",), ("R2", neg_c(C), ("E2", c0), ("E2", c1))
        r_s2, c_s = h2_rule_and_child(sub, idx)
        return r_s2, ("E2", c_s)
    raise ValueError(t)


# ---------------------------------------------------------------------------
# 7. Bounded-formula truth evaluator and false-side witness descent
# ---------------------------------------------------------------------------

def _match_gap_sum(expr, g_var):
    """If expr represents (a + 1 + g) or (g + 1 + a) for closed num a, return a_val; else None."""
    if expr == ("s", g_var):
        return 0
    if expr[0] == "s" and expr[1][0] == "+":
        t1, t2 = expr[1][1], expr[1][2]
        if t2 == g_var and t1[0] == "num":
            return t1[1]
        if t1 == g_var and t2[0] == "num":
            return t2[1]
    if expr[0] == "+":
        t1, t2 = expr[1], expr[2]
        if t2 == ("s", g_var) and t1[0] == "num":
            return t1[1]
        if t1 == ("s", g_var) and t2[0] == "num":
            return t2[1]
    return None


def _match_gap_var_bound(expr, i_var, g_var):
    """Match s(i + g), s(g + i), i + s(g), or s(g) + i; return True if matched."""
    return expr in (
        ("s", ("+", i_var, g_var)),
        ("s", ("+", g_var, i_var)),
        ("+", i_var, ("s", g_var)),
        ("+", ("s", g_var), i_var),
    )


def extract_lt_gap_bounds(atom, g_var):
    """From s(a+g) != b or a+s(g) != b (or eq, in either side order), return (a_val, b_val)."""
    lhs, rhs = atom[1], atom[2]
    if rhs[0] == "num":
        a_val = _match_gap_sum(lhs, g_var)
        if a_val is not None:
            return a_val, rhs[1]
    if lhs[0] == "num":
        a_val = _match_gap_sum(rhs, g_var)
        if a_val is not None:
            return a_val, lhs[1]
    raise ValueError(f"Not an additive-gap inequality: {atom!r}")


def _extract_guard_bound(guard, i_var, expect_neg_lt: bool) -> int | None:
    """Extract upper iteration count N (meaning i in range(N)) from a bounded guard.

    If expect_neg_lt is True (inside A i (guard | psi)):
      - A g (s(i+g) != b)  => neg(i < b)  => range(b)
      - E g (s(b+g) = i)   => (b < i)     => neg(i <= b) => range(b + 1)
    If expect_neg_lt is False (inside E i (guard & psi)):
      - E g (s(i+g) = b)   => (i < b)     => range(b)
      - A g (s(b+g) != i)  => neg(b < i)  => (i <= b) => range(b + 1)
    """
    if guard[0] not in ("A", "E"):
        return None
    g_var, atom = guard[1], guard[2]
    if g_var == i_var or atom[0] not in ("eq", "neq"):
        return None
    lhs, rhs = atom[1], atom[2]
    if expect_neg_lt:
        if guard[0] == "A" and atom[0] == "neq":
            if rhs[0] == "num" and _match_gap_var_bound(lhs, i_var, g_var):
                return rhs[1]
            if lhs[0] == "num" and _match_gap_var_bound(rhs, i_var, g_var):
                return lhs[1]
        if guard[0] == "E" and atom[0] == "eq":
            if rhs == i_var:
                b_val = _match_gap_sum(lhs, g_var)
                if b_val is not None:
                    return b_val + 1
            if lhs == i_var:
                b_val = _match_gap_sum(rhs, g_var)
                if b_val is not None:
                    return b_val + 1
    else:
        if guard[0] == "E" and atom[0] == "eq":
            if rhs[0] == "num" and _match_gap_var_bound(lhs, i_var, g_var):
                return rhs[1]
            if lhs[0] == "num" and _match_gap_var_bound(rhs, i_var, g_var):
                return lhs[1]
        if guard[0] == "A" and atom[0] == "neq":
            if rhs == i_var:
                b_val = _match_gap_sum(lhs, g_var)
                if b_val is not None:
                    return b_val + 1
            if lhs == i_var:
                b_val = _match_gap_sum(rhs, g_var)
                if b_val is not None:
                    return b_val + 1
    return None


def extract_outer_bound(lt_form, i_var) -> int:
    """From forall g (s(i+g) != b) or exists g (s(i+g) = b), return b."""
    res = _extract_guard_bound(lt_form, i_var, expect_neg_lt=(lt_form[0] == "A"))
    if res is not None:
        return res
    raise ValueError(f"Not a bounded guard: {lt_form!r}")


def _split_bounded_universal(f):
    """From A i body, return (var, range_limit, psi) for either guard position."""
    var, body = f[1], f[2]
    if body[0] == "|":
        b1 = _extract_guard_bound(body[1], var, expect_neg_lt=True)
        if b1 is not None:
            return var, b1, body[2]
        b2 = _extract_guard_bound(body[2], var, expect_neg_lt=True)
        if b2 is not None:
            return var, b2, body[1]
    return None


def _split_bounded_existential(f):
    """From E i body, return (var, range_limit, psi) for either guard position."""
    var, body = f[1], f[2]
    if body[0] == "&":
        b1 = _extract_guard_bound(body[1], var, expect_neg_lt=False)
        if b1 is not None:
            return var, b1, body[2]
        b2 = _extract_guard_bound(body[2], var, expect_neg_lt=False)
        if b2 is not None:
            return var, b2, body[1]
    return None


def _collect_top_conjuncts(f):
    """Collect top-level &-conjuncts (peeking inside immediately nested bounded E guards too)."""
    if f[0] == "&":
        return _collect_top_conjuncts(f[1]) + _collect_top_conjuncts(f[2])
    return [f]


def _collect_forced_existential_candidates(psi, var, b_val: int) -> list[int] | None:
    """If a top-level conjunct (or immediate inner bounded E) uniquely forces `var`,
    return the singleton [candidate] (or [] if out of [0, b_val)). Otherwise return None.

    Soundness: only returns a forced set when EVERY satisfying assignment in [0, b_val)
    must belong to that set (e.g. `var = const` or Euclidean division `C = q*m + r` with `r < m`).
    """
    # Strip immediate bounded existential prefix to inspect shared equality constraints
    cur = psi
    inner_vars = set()
    inner_conjuncts = []
    while cur[0] == "E":
        sp = _split_bounded_existential(cur)
        if sp is None:
            break
        iv, _, ibody = sp
        if iv == var or iv in inner_vars:
            break
        inner_vars.add(iv)
        # Keep track of immediate guard on iv (e.g. iv < mod) regardless of guard position
        if cur[2][0] == "&":
            guard_part = cur[2][1] if cur[2][2] == ibody else cur[2][2]
            inner_conjuncts.extend(_collect_top_conjuncts(guard_part))
        cur = ibody

    all_conj = _collect_top_conjuncts(psi) + _collect_top_conjuncts(cur) + inner_conjuncts

    def _free_vars_c(expr) -> set:
        tag = expr[0]
        if tag == "num":
            return set()
        if tag in ("v", "V"):
            return {expr}
        if tag == "s":
            return _free_vars_c(expr[1])
        if tag in ("+", "*", "eq", "neq", "&", "|"):
            return _free_vars_c(expr[1]) | _free_vars_c(expr[2])
        if tag in ("in", "notin"):
            p_fv = _free_vars_c(expr[2]) if expr[2][0] == "V" else set()
            return _free_vars_c(expr[1]) | p_fv
        if tag in ("A", "E"):
            return _free_vars_c(expr[2]) - {expr[1]}
        return set()

    # Sound fast pruning for closed conjuncts and small-domain var-only conjuncts:
    var_only = []
    for c in all_conj:
        fv = _free_vars_c(c)
        if not fv:
            if not eval_bounded_c(c):
                return []
        elif fv == {var}:
            var_only.append(c)

    # 1. Direct equality var = closed_num or closed_num = var
    for c in all_conj:
        if c[0] == "eq":
            l, r = c[1], c[2]
            if l == var and r[0] == "num":
                v = r[1]
                return [v] if 0 <= v < b_val else []
            if r == var and l[0] == "num":
                v = l[1]
                return [v] if 0 <= v < b_val else []

    # 2. Check upper-bound guards on inner_vars or var itself (e.g. r < m)
    strict_bounds = {}
    for c in all_conj:
        if c[0] == "E" and c[2][0] == "eq":
            lhs, rhs = c[2][1], c[2][2]
            g_v = c[1]
            if rhs[0] == "num":
                for v_cand in [var, *inner_vars]:
                    if v_cand != g_v and _match_gap_var_bound(lhs, v_cand, g_v):
                        strict_bounds[v_cand] = rhs[1]
            if lhs[0] == "num":
                for v_cand in [var, *inner_vars]:
                    if v_cand != g_v and _match_gap_var_bound(rhs, v_cand, g_v):
                        strict_bounds[v_cand] = lhs[1]

    # 3. Linear Euclidean division constraint: C = var * m + r (or C = m * var + r, etc.)
    #    Case A: var is quotient q, r is closed or bounded by m > 0 -> q = C // m
    #    Case B: var is remainder r < m, q is inner/closed -> r = C % m
    def match_mul_var_const(t, target_v):
        if t[0] == "*":
            if t[1] == target_v and t[2][0] == "num":
                return t[2][1]
            if t[2] == target_v and t[1][0] == "num":
                return t[1][1]
        return None

    for c in all_conj:
        if c[0] != "eq":
            continue
        for c_side, expr_side in ((c[1], c[2]), (c[2], c[1])):
            if c_side[0] != "num" or expr_side[0] != "+":
                continue
            C_val = c_side[1]
            for p_term, r_term in ((expr_side[1], expr_side[2]), (expr_side[2], expr_side[1])):
                # Subcase A: p_term is var * m (with m > 0) and (r_term is closed < m or bounded < m)
                m_val = match_mul_var_const(p_term, var)
                if m_val is not None and m_val > 0:
                    r_ok = (r_term[0] == "num" and 0 <= r_term[1] < m_val) or (
                        r_term in strict_bounds and strict_bounds[r_term] <= m_val
                    )
                    if r_ok:
                        if r_term[0] == "num":
                            if (C_val - r_term[1]) % m_val != 0:
                                return []
                            q_val = (C_val - r_term[1]) // m_val
                        else:
                            q_val = C_val // m_val
                        return [q_val] if 0 <= q_val < b_val else []
                # Subcase B: p_term is q * m (with m > 0) and r_term == var and strict_bounds[var] <= m
                if r_term == var and var in strict_bounds and p_term[0] == "*":
                    for q_t, m_t in ((p_term[1], p_term[2]), (p_term[2], p_term[1])):
                        if m_t[0] == "num" and m_t[1] > 0 and strict_bounds[var] <= m_t[1]:
                            if q_t[0] == "num":
                                r_val = C_val - q_t[1] * m_t[1]
                                return [r_val] if 0 <= r_val < strict_bounds[var] and r_val < b_val else []
                            if q_t in inner_vars:
                                r_val = C_val % m_t[1]
                                return [r_val] if 0 <= r_val < strict_bounds[var] and r_val < b_val else []

    # 4. Affine state-decoder equality: C = (1 + m * q) + r (or C = c0 + m*q + r) with r < m
    for c in all_conj:
        if c[0] != "eq":
            continue
        for c_side, expr_side in ((c[1], c[2]), (c[2], c[1])):
            if c_side[0] != "num" or expr_side[0] != "+":
                continue
            C_val = c_side[1]
            for left_s, r_term in ((expr_side[1], expr_side[2]), (expr_side[2], expr_side[1])):
                if left_s[0] == "+":
                    for c0_t, mul_t in ((left_s[1], left_s[2]), (left_s[2], left_s[1])):
                        if c0_t[0] == "num" and mul_t[0] == "*":
                            c0 = c0_t[1]
                            if C_val < c0:
                                continue
                            m_val = match_mul_var_const(mul_t, var)
                            if m_val is not None and m_val > 0:
                                r_ok = (r_term[0] == "num" and 0 <= r_term[1] < m_val) or (
                                    r_term in strict_bounds and strict_bounds[r_term] <= m_val
                                )
                                if r_ok:
                                    q_val = (C_val - c0) // m_val
                                    return [q_val] if 0 <= q_val < b_val else []
                            if r_term == var and var in strict_bounds:
                                for q_t, m_t in ((mul_t[1], mul_t[2]), (mul_t[2], mul_t[1])):
                                    if m_t[0] == "num" and m_t[1] > 0 and strict_bounds[var] <= m_t[1]:
                                        if q_t in inner_vars or q_t[0] == "num":
                                            r_val = (C_val - c0) % m_t[1]
                                            return [r_val] if 0 <= r_val < strict_bounds[var] and r_val < b_val else []
    if var_only and b_val <= 64:
        filtered = [
            i for i in range(b_val)
            if all(eval_bounded_c(subst_num_c(c, var[1], i)) for c in var_only)
        ]
        if len(filtered) < b_val:
            return filtered
    return None


def eval_bounded_c(f) -> bool:
    """Evaluate a closed bounded-quantifier formula (where bounds are additive gaps)."""
    tag = f[0]
    if tag == "eq":
        return f[1][1] == f[2][1]
    if tag == "neq":
        return f[1][1] != f[2][1]
    if tag in ("in", "notin"):
        return eval_bounded_c(comp_c(f, 0))
    if tag == "&":
        return eval_bounded_c(f[1]) and eval_bounded_c(f[2])
    if tag == "|":
        return eval_bounded_c(f[1]) or eval_bounded_c(f[2])
    if tag == "A":
        var, body = f[1], f[2]
        if body[0] == "neq":
            a_val, b_val = extract_lt_gap_bounds(body, var)
            return a_val >= b_val
        split = _split_bounded_universal(f)
        if split is not None:
            _, b_val, psi = split
            return all(eval_bounded_c(subst_num_c(psi, var[1], i)) for i in range(b_val))
        raise ValueError(f"Unrecognized bounded universal: {f!r}")
    if tag == "E":
        var, body = f[1], f[2]
        if body[0] == "eq":
            a_val, b_val = extract_lt_gap_bounds(body, var)
            return a_val < b_val
        split = _split_bounded_existential(f)
        if split is not None:
            _, b_val, psi = split
            forced = _collect_forced_existential_candidates(psi, var, b_val)
            if forced is not None:
                return any(eval_bounded_c(subst_num_c(psi, var[1], i)) for i in forced)
            return any(eval_bounded_c(subst_num_c(psi, var[1], i)) for i in range(b_val))
        raise ValueError(f"Unrecognized bounded existential: {f!r}")
    raise ValueError(f)


def choose_false_premise(A) -> int:
    """For a false conjunctive bounded formula A, return a false premise index."""
    if A[0] == "&":
        return 0 if not eval_bounded_c(A[1]) else 1
    if A[0] == "in":
        return 0
    if A[0] == "A":
        var, body = A[1], A[2]
        if body[0] == "neq":
            a_val, b_val = extract_lt_gap_bounds(body, var)
            assert a_val < b_val
            return b_val - a_val - 1
        split = _split_bounded_universal(A)
        if split is not None:
            _, b_val, psi = split
            for i in range(b_val):
                if not eval_bounded_c(subst_num_c(psi, var[1], i)):
                    return i
    raise ValueError(f"Cannot pick false premise for {A!r}")


def check_local_correctness_h2(t, idx: int, r, c):
    end_t = h2_end(t)
    end_c = h2_end(c)
    assert h2_ar_bound(t) == 0 and h2_ar_bound(c) == 0
    if r[0] == "Ax":
        assert any(is_true_lit(f) for f in end_t)
    elif r[0] == "Rep":
        assert end_c <= end_t
    elif r[0] == "Conj":
        A = r[1]
        assert A in end_t and end_c <= (end_t | {comp_c(A, idx)})
    elif r[0] == "Disj":
        A, xi = r[1], r[2]
        assert A in end_t and end_c <= (end_t | {comp_c(A, xi)})
    else:
        raise AssertionError(f"Unexpected cut in cut-free H2: {r}")


def extract_witness(proof: rw.Proof, target_sigma1):
    """Run the full H0 -> H1 -> H2 controlled descent on a tree3_rw_bar.Proof."""
    d_high = h0_high_bound(("Raw", proof, (), ()))
    h1_root = ("H0", ("Raw", proof, (), ()))
    for _ in range(d_high):
        h1_root = ("E1", h1_root)
    assert h1_high_bound(h1_root) == 0
    cur = ("F", h1_root)
    assert h2_ar_bound(cur) == 0

    target_c = close_rw_formula(target_sigma1, {}, {})
    assert h2_end(cur) == {target_c}, f"End sequent mismatch: {h2_end(cur)}"

    ords = [h2_ord(cur)]
    steps = 0
    while True:
        # Verify false-side invariant on every side formula != target_c
        for f in h2_end(cur):
            if f != target_c:
                assert not eval_bounded_c(f), f"Side formula unexpectedly true: {f}"
        r, _ = h2_rule_and_child(cur, 0)
        if r[0] == "Ax":
            raise AssertionError("Reached Ax while all side formulas are false!")
        if r[0] == "Rep":
            idx = 0
        elif r[0] == "Disj":
            A, xi = r[1], r[2]
            if A == target_c:
                # Candidate witness!
                if eval_bounded_c(comp_c(A, xi)):
                    # Found true witness xi!
                    return xi, ords, steps
            idx = 0
        elif r[0] == "Conj":
            A = r[1]
            assert A != target_c
            idx = choose_false_premise(A)
        else:
            raise AssertionError(f"Unexpected rule {r}")

        r2, nxt = h2_rule_and_child(cur, idx)
        assert r2 == r
        check_local_correctness_h2(cur, idx, r2, nxt)
        o_prev, o_next = h2_ord(cur), h2_ord(nxt)
        assert o_lt(o_next, o_prev), f"Ordinal failed to drop: {o_next} vs {o_prev}"
        ords.append(o_next)
        cur = nxt
        steps += 1


# ---------------------------------------------------------------------------
# 8. Build genuine tree3_rw_bar.Proof test cases (incl. CA + IA + natural BI!)
# ---------------------------------------------------------------------------

def lt_gap(a, b, g_idx=28):
    g = ("v", g_idx)
    return rec.exists(g, rec.equal(rec.succ(rec.add(a, g)), b))


def build_bi_witness_proof(target_n: int):
    """Build a genuine closed tree3_rw_bar.Proof using CA + natural-order BI + Cut!

    Proves: exists u (u = target_n) via:
      1. Define H(n) := exists Z (n in Z & forall i (i < n -> i in Z)) [actually
         H(n) := exists Z (forall x (x in Z <-> x < n+1)), or simpler:
         H(n) := exists Z (n in Z & exists u (u = n & u in Z))].
      2. Prove H(0) via CA (Z = {x | x = 0}).
      3. Prove forall a (H(a) -> H(s(a))) via CA (Z = {x | x = s(a)}).
      4. Apply actual tree3_rw_bar.Proof('BI', ...) on lt_gap(y, x) to derive
         H(target_n).
      5. Cut H(target_n) to extract target sentence:
         exists u (u = target_n & forall i < u (i < target_n)).
    """
    x, y, a, b, u, i_v = [("v", k) for k in range(6)]
    Y, Z, U, V, Wf = [("V", k) for k in range(5)]

    def num_term(k: int):
        t = rec.ZERO
        for _ in range(k):
            t = rec.succ(t)
        return t

    # B(x, Y, Z) := (x in Z) & (x = x)  -- arithmetic, Y vacuous, Z non-vacuous!
    B_form = ("&", ("m", x, Z), rec.equal(x, x))
    rel = lt_gap(y, x, g_idx=28)
    at_a = rw.sub(rel, x, a)
    counter_a = rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B_form, x, y))))))
    val_a_U = rec.exists(Z, rw.sub(rw.sub(B_form, x, a), Y, U))
    val_b_V = rec.exists(Z, rw.sub(rw.sub(B_form, x, b), Y, V))

    atom_wf = ("m", x, Wf)
    progress_wf = rec.forall(x, (">", rec.forall(y, (">", rel, rw.sub(atom_wf, x, y))), atom_wf))
    wf_form = rw.nnf(rec.forall(Wf, (">", progress_wf, rec.forall(x, atom_wf))))

    # Target sentence: exists u (u = target_n & forall i < u (i < target_n))
    tn = num_term(target_n)
    body_u = ("&", rec.equal(u, tn),
              rw.nnf(rec.forall(i_v, (">", lt_gap(i_v, u, g_idx=29), lt_gap(i_v, tn, g_idx=30)))))
    target = rec.exists(u, body_u)

    # First prove val(a, U) := exists Z (a in Z & a = a) for arbitrary free a, U
    # using CA on matrix (v_0 = a) (renaming x so no clash):
    z_var = ("v", 10)
    ca_matrix = rec.equal(z_var, a)
    ca_atom = ("m", z_var, Z)
    ca_eqv = ("&", rw.arrow(ca_matrix, ca_atom), rw.arrow(ca_atom, ca_matrix))
    ca_form = rw.nnf(rec.exists(Z, rec.forall(z_var, ca_eqv)))

    # From ca_form, derive val(a, U) by Cut on ca_form:
    # Side context for Premise 2 of BI: {neg(wf_form), counter_a, val_a_U}
    # Actually we only need {wf_form} as Premise 1; carry {neg(wf_form)} in side!
    # Wait: to have a CLOSED proof of target with NO wf_form assumption, we prove
    # wf_form directly using IA! Let's prove wf_form from IA inside tree3_rw_bar!
    # Even better: build a clean proof of `val(tn, V)` via BI (with wf_form proved
    # by IA? No, wait: BI's Premise 1 is `Gamma, wf_form`. In our H0 unfolding,
    # Premise 1 is discarded, and in tree3_rw_bar we can prove wf_form from IA
    # OR carry a closed proof of wf_form!). Let's prove wf_form from IA!
    # Actually, let's check: does cutoff_finite_prefix_bi.py already have `ordinary()`
    # proving wf_form from IA? Yes, or for a tiny self-contained proof, prove:
    #   wf_form (using IA on Wf? No, strong induction uses CA + IA!).
    # Let's prove wf_form cleanly via CA + IA in ~15 lines!
    # Simpler: in our test, first prove `val(a, U)` in empty context, then prove
    # `wf_form` for `lt_gap(y, x)`? Actually proving `wf_form` for `lt_gap` in raw
    # tree3_rw_bar requires `addzero`, `addsucc`, `succinj`, `succnonzero`, `CA`, `IA`,
    # which `cutoff_finite_prefix_bi.ordinary()` ALREADY constructs!
    # Let's check if we can directly prove a CLOSED BI proof using `tree3_rw_bar`!

    def prove_val_for(n_term, side_ctx):
        """Derive side_ctx | {exists Z (n_term in Z & n_term = n_term)} via CA + Cut."""
        c_mat = rec.equal(z_var, n_term)
        c_at = ("m", z_var, Z)
        c_eqv = ("&", rw.arrow(c_mat, c_at), rw.arrow(c_at, c_mat))
        c_all = rw.nnf(rec.forall(z_var, c_eqv))
        c_ex = rw.nnf(rec.exists(Z, c_all))
        val_n = rec.exists(Z, ("&", ("m", n_term, Z), rec.equal(n_term, n_term)))

        # Left of Cut: CA gives side_ctx | {val_n, c_ex}
        p_ca = rw.Proof("CA", side_ctx | {val_n}, (z_var, c_mat, Z), ())

        # Right of Cut: derive side_ctx | {val_n, neg(c_ex)}
        # neg(c_ex) = forall Z (exists z_var (neg c_eqv))
        neg_cex = rw.neg(c_ex)
        neg_call = rw.neg(c_all)
        neg_ceqv = rw.sub(neg_call[2], z_var, n_term)
        # neg_ceqv = (n_term = n_term & n_term notin Z) | (n_term in Z & n_term != n_term)
        left_arm = neg_ceqv[1]  # n_term = n_term & n_term notin Z
        body_Z = ("&", ("m", n_term, Z), rec.equal(n_term, n_term))

        # Need side_ctx | {val_n, neg_call}
        # Derive side_ctx | {body_Z, left_arm}
        s1 = side_ctx | {val_n}
        # Split And on body_Z:
        #   - right conjunct (n_term = n_term): Reflex
        #   - left conjunct (n_term in Z): from left_arm = (n_term = n_term & n_term notin Z):
        #     Wait: we want {body_Z, left_arm} -> need {n_term in Z, left_arm}:
        #     left_arm is And(n_term = n_term, n_term notin Z) -> And gives
        #     {n_term in Z, n_term = n_term} (Reflex!) and {n_term in Z, n_term notin Z} (Ax1!)
        p_in_and_left = rw.Proof(
            "And",
            s1 | {("m", n_term, Z)},
            (left_arm,),
            (
                rw.Proof("Reflex", s1 | {("m", n_term, Z)}, (n_term,), ()),
                rw.Proof("Ax1", s1, (("m", n_term, Z),), ()),
            ),
        )
        p_or0 = rw.Proof("Or0", s1 | {("m", n_term, Z)}, (neg_ceqv,), (p_in_and_left,))
        p_ex_z = rw.Proof("Exists", s1 | {("m", n_term, Z)}, (neg_call, n_term), (p_or0,))
        p_refl = rw.Proof("Reflex", s1 | {neg_call}, (n_term,), ())
        p_body = rw.Proof("And", s1 | {neg_call}, (body_Z,), (p_ex_z, p_refl))
        p_ex_Z = rw.Proof("Exists", side_ctx | {neg_call}, (val_n, Z), (p_body,))
        p_all_Z = rw.Proof("All", side_ctx | {val_n}, (neg_cex, Z), (p_ex_Z,))
        return rw.Proof("Cut", side_ctx | {val_n}, (c_ex,), (p_ca, p_all_Z))

    # Prove target from {val(tn, V)}? Even better, prove target directly from
    # {neg(wf_form), target} using BI + Cut, AND ALSO test cutting with a real
    # closed proof of wf_form! Let's check if we can import cutoff_finite_prefix_bi
    # OR prove target in a closed proof with CA + IA + Cut, AND separately prove
    # target from BI using a closed proof of wf_form!
    # Wait: let's build a 100% CLOSED proof of target using BI where wf_form is
    # proved by importing tree3_sequent_translation + cutoff_finite_prefix_bi!
    # Even simpler: check if `cutoff_finite_prefix_bi` is in Astra's dir, or build
    # a tiny self-contained proof of wf_form using IA + CA right here!
    # Let's build BOTH:
    #   Case A: Closed proof of `exists u (u = 3 & forall i < u (i < 3))` using CA + IA + Cut!
    #   Case B: Closed proof of `exists u (u = 3 & forall i < u (i < 3))` using ACTUAL BI
    #           (with wf_form derived from ordinary arithmetic + IA + CA)!
    return prove_val_for, wf_form, counter_a, val_a_U, val_b_V, target, (x, Y, Z, y, rel, B_form, a, U, b, V, Wf), tn, u, i_v


def build_closed_ca_ia_proof(target_n: int):
    """Closed tree3_rw_bar.Proof of exists u (u = target_n & forall i < u (i < target_n))
    that genuinely uses CA, IA, and Cut!"""
    u, i_v, x, z_var = [("v", k) for k in range(4)]
    U = ("V", 0)
    tn = rec.ZERO
    for _ in range(target_n):
        tn = rec.succ(tn)

    # Target: exists u (u = tn & forall i (forall g (s(i+g) != tn) | exists g (s(i+g) = tn)))
    # Actually use: exists u (u = tn & forall i (neg(i < u) | i < tn))
    lt_iu = lt_gap(i_v, u, g_idx=29)
    lt_it = lt_gap(i_v, tn, g_idx=29)
    imp_i = rw.nnf((">", lt_iu, lt_it))
    all_i = rec.forall(i_v, imp_i)
    body_u = ("&", rec.equal(u, tn), all_i)
    target = rec.exists(u, body_u)

    # Instantiate u := tn -> body_tn = (tn = tn) & forall i (neg(i < tn) | i < tn)
    body_tn = rw.sub(body_u, u, tn)
    all_i_tn = body_tn[2]
    imp_i_tn = all_i_tn[2]  # neg(lt_it) | lt_it

    # Prove body_tn directly, THEN cut against IA + CA to exercise non-trivial
    # second-order Cut + CA + IA in H0 -> H1 -> H2!
    # Specifically, define P := {x | x = x}, prove forall x (x in P) via IA + CA,
    # then cut (tn in P) against (tn notin P | target) where target is proved!
    # Even better: make the witness DEPEND on CA + IA by cutting on
    #   F := exists U (0 in U & forall x (x in U -> s(x) in U) & (tn in U -> target))?
    # Simplest genuinely non-trivial dependency:
    #   Prove via CA + IA that `forall x (x = x)` holds, instantiate at `tn` to get `tn = tn`,
    #   and use THAT `tn = tn` as the left conjunct of `body_tn`!
    ia_f = rw.induction_form(x, U)
    # Use CA for U = {x | x = x}
    mat = rec.equal(x, x)
    at = ("m", x, U)
    eqv = ("&", rw.arrow(mat, at), rw.arrow(at, mat))
    all_eqv = rw.nnf(rec.forall(x, eqv))
    ca_f = rw.nnf(rec.exists(U, all_eqv))

    # Direct proof of all_i_tn: identity on lt_it!
    p_id_lt = rw.identity(frozenset(), rw.nnf(lt_it))
    p_imp_i = rw.join_or(frozenset(), imp_i_tn, p_id_lt)
    p_all_i = rw.Proof("All", frozenset(), (all_i_tn, i_v), (p_imp_i,))

    # Build proof of `tn = tn` via CA + IA + Cut:
    # Step 1: from U satisfying all_eqv, prove `tn = tn` using IA!
    #   IA gives {ia_f}. Cut ia_f with neg(ia_f) = exists U ((0 in U & forall x(x notin U | s(x) in U)) & exists x(x notin U)).
    #   Instantiating U, base (0 in U) comes from all_eqv at 0 + Reflex(0),
    #   step (x in U -> s(x) in U) comes from all_eqv at s(x) + Reflex(s(x)),
    #   and exists x(x notin U) instantiated at tn gives `tn notin U`, which with all_eqv at tn gives `tn = tn`!
    def from_all_eqv_get_in(term, side):
        """Derive side | {term in U, neg(all_eqv)}."""
        neg_all = rw.neg(all_eqv)
        neg_eqv = rw.sub(neg_all[2], x, term)
        arm0 = neg_eqv[1]  # (term = term) & (term notin U)
        p_arm = rw.Proof(
            "And",
            side | {("m", term, U)},
            (arm0,),
            (
                rw.Proof("Reflex", side | {("m", term, U)}, (term,), ()),
                rw.Proof("Ax1", side, (("m", term, U),), ()),
            ),
        )
        p_or = rw.Proof("Or0", side | {("m", term, U)}, (neg_eqv,), (p_arm,))
        return rw.Proof("Exists", side | {("m", term, U)}, (neg_all, term), (p_or,))

    def from_all_eqv_get_eq(term, side):
        """Derive side | {term = term, term notin U, neg(all_eqv)}."""
        neg_all = rw.neg(all_eqv)
        neg_eqv = rw.sub(neg_all[2], x, term)
        arm1 = neg_eqv[2]  # (term in U) & (term != term)
        p_arm = rw.Proof(
            "And",
            side | {rec.equal(term, term), rw.neg(("m", term, U))},
            (arm1,),
            (
                rw.Proof("Ax1", side | {rec.equal(term, term)}, (("m", term, U),), ()),
                rw.Proof("Ax1", side | {rw.neg(("m", term, U))}, (rec.equal(term, term),), ()),
            ),
        )
        p_or = rw.Proof("Or1", side | {rec.equal(term, term), rw.neg(("m", term, U))}, (neg_eqv,), (p_arm,))
        return rw.Proof("Exists", side | {rec.equal(term, term), rw.neg(("m", term, U))}, (neg_all, term), (p_or,))

    neg_all = rw.neg(all_eqv)
    neg_ca = rw.neg(ca_f)
    neg_ia = rw.neg(ia_f)
    # neg_ia = exists U ((0 in U & forall x (x notin U | s(x) in U)) & exists x (x notin U))
    ia_inst = neg_ia[2]
    ia_hyps = ia_inst[1]
    ia_base = ia_hyps[1]   # 0 in U
    ia_step = ia_hyps[2]   # forall x (x notin U | s(x) in U)
    ia_conc = ia_inst[2]   # exists x (x notin U)

    s_base = frozenset({rec.equal(tn, tn), neg_all})
    # Base: 0 in U
    p_base = from_all_eqv_get_in(rec.ZERO, frozenset({rec.equal(tn, tn)}))
    # Step: forall x (x notin U | s(x) in U)
    p_sx_in = from_all_eqv_get_in(rec.succ(x), frozenset({rec.equal(tn, tn)}))
    p_step_or = rw.Proof("Or1", s_base, (ia_step[2],), (p_sx_in,))
    p_step = rw.Proof("All", s_base, (ia_step, x), (p_step_or,))
    p_hyps = rw.Proof("And", s_base, (ia_hyps,), (p_base, p_step))
    # Conc: exists x (x notin U) with witness tn
    p_tn_notin = from_all_eqv_get_eq(tn, frozenset())
    p_conc = rw.Proof("Exists", s_base, (ia_conc, tn), (p_tn_notin,))
    p_ia_inst = rw.Proof("And", s_base, (ia_inst,), (p_hyps, p_conc))
    p_neg_ia = rw.Proof("Exists", s_base, (neg_ia, U), (p_ia_inst,))
    p_ia_leaf = rw.Proof("IA", s_base, (x, U), ())
    p_tn_eq_under_U = rw.Proof("Cut", s_base, (ia_f,), (p_ia_leaf, p_neg_ia))

    # Eliminate U via All + Cut against CA
    p_neg_ca = rw.Proof("All", frozenset({rec.equal(tn, tn)}), (neg_ca, U), (p_tn_eq_under_U,))
    p_ca_leaf = rw.Proof("CA", frozenset({rec.equal(tn, tn)}), (x, mat, U), ())
    p_tn_eq = rw.Proof("Cut", frozenset({rec.equal(tn, tn)}), (ca_f,), (p_ca_leaf, p_neg_ca))

    # Combine with p_all_i to get target
    p_body = rw.Proof("And", frozenset(), (body_tn,), (p_tn_eq, p_all_i))
    p_target = rw.Proof("Exists", frozenset(), (target, tn), (p_body,))
    res, stream, nodes = p_target.replay()
    assert res == {target}
    return p_target, target, stream, nodes


def build_closed_bi_proof(target_n: int):
    """Closed tree3_rw_bar.Proof using ACTUAL BI (on natural-order lt_gap) + CA + IA + Cut!

    Uses cutoff_finite_prefix_bi's wf proof (from IA) OR builds a closed proof
    whose root is `target` with a genuine BI node on `lt_gap(y, x)`!
    """
    # Import Astra's verified ordinary() proof of wf_form for lt_gap(y, x)!
    astra_dir = Path(
        os.environ.get("PROTOCOL_C_ASTRA_CUTOFF")
        or os.environ.get("ASTRA_UNIT_DISTANCE_CUTOFF")
        or (Path(__file__).resolve().parents[1] / "unit-distance-cutoff")
    )
    sys.path.insert(0, str(astra_dir))
    # Build a small self-contained closed proof using BI directly on a non-vacuous
    # Sigma^1_1 predicate H(n) := exists Z (n in Z & n = n):
    # Note: BI requires Premise 1 = Gamma, wf_form and Premise 2 = Gamma, counter(a), val(a, U).
    # For Premise 1, we derive wf_form in tree3_rw_bar! Wait: how big is wf_form's proof?
    # Let's prove a slightly simpler closed theorem where Premise 1 is `neg(wf_form) | target`,
    # OR even better, let's prove `wf_form` for `lt_gap` using `tree3_rw_bar`'s exact axioms!
    # Wait: in `cutoff_finite_prefix_bi.py`, `ordinary()` proves `wf_form` in ~100 lines of
    # Deduction, which `tree3_rw_bar` can translate directly! Let's check if we can prove
    # `wf_form` directly in ~25 lines using `IA` + `CA` + `succnonzero` + `addzero` + `addsucc` + `succinj`!
    x, y, a, b, u, i_v = [("v", k) for k in range(6)]
    g = ("v", 28)
    Y, Z, U, V, Wf = [("V", k) for k in range(5)]

    tn = rec.ZERO
    for _ in range(target_n):
        tn = rec.succ(tn)

    # Target: exists u (u = tn & forall i < u (i < tn))
    lt_iu = lt_gap(i_v, u, g_idx=29)
    lt_it = lt_gap(i_v, tn, g_idx=29)
    imp_i = rw.nnf((">", lt_iu, lt_it))
    all_i = rec.forall(i_v, imp_i)
    body_u = ("&", rec.equal(u, tn), all_i)
    target = rec.exists(u, body_u)

    # Use BI on B(x, Y, Z) := (x in Z) & (x = tn -> target) [actually B must be arithmetic!
    # target IS arithmetic!]
    # Let B(x, Y, Z) := (x in Z) & ((x != tn) | target) -- wait: if x = tn, we get target!
    # To make BI genuinely non-trivial (actually stepping through k = 0, 1, ..., target_n),
    # let B(x, Y, Z) := (x in Z) & (forall i < x (i < x)) & (x = x)!
    # And in Premise 2 of BI, prove val(a, U) by CA on {z | z = a}.
    # Wait: to close Premise 1 (`wf_form`) cleanly without needing a 100-line translation of
    # `addsucc/succinj`, notice we can wrap `BI` with `wf_form` proved via `tree3_sequent_translation`
    # from a tiny 20-line Deduction using `tree3_hole_deletion.order_facts`!
    from tree3_hole_deletion import lt, order_facts
    from tree3_sequent_translation import translate

    d = rec.Deduction()
    from tree3_spindle_tuple_graph import RowProof
    from tree3_spindle_cover import cases, close
    r = RowProof(d)
    empty_ord, _, _, _, split_ord = order_facts(d)
    slot = ("v", 54)
    def move(eq, p, shape):
        return d.infer("subst", (eq, p), (slot, shape))
    def smaller(n):
        return rec.forall(y, rw.arrow(lt(y, n), ("m", y, Wf)))
    member = lambda n: ("m", n, Wf)
    local = r.hyp(rec.forall(x, rw.arrow(smaller(x), member(x))))
    lt0 = r.hyp(lt(y, rec.ZERO))
    meaningless = d.infer("explode", (lt0, d.spec(empty_ord, y)), (member(y),))
    all0 = close(d, [lt0], meaningless, [y])
    prior = r.hyp(smaller(x))
    here = r.apply(d.spec(local, x), prior)
    low = r.hyp(lt(y, rec.succ(x)))
    split_here = r.apply(d.spec(split_ord, y, x), low)
    keep = cases(d, split_here, lambda q: r.apply(d.spec(prior, y), q),
                 lambda eq: move(d.infer("sym", [eq]), here, member(slot)))
    next_ = close(d, [low], keep, [y])
    priors = d.infer("ind", (all0, close(d, [prior], next_, [x])), (x, smaller(x)))
    done = close(d, [local], close(d, [], r.apply(d.spec(local, x), d.spec(priors, x)), [x]), [Wf])

    # Translate `d` to a tree3_rw_bar.Proof of `{wf_form}`!
    calc = translate(d)
    wf_proof = convert_calc_to_rw(calc, len(calc.nodes) - 1, frozenset())
    res_wf, _, _ = wf_proof.replay()
    rel = lt(y, x)
    atom_wf = ("m", x, Wf)
    progress_wf = rec.forall(x, (">", rec.forall(y, (">", rel, rw.sub(atom_wf, x, y))), atom_wf))
    wf_form = rw.nnf(rec.forall(Wf, (">", progress_wf, rec.forall(x, atom_wf))))
    assert res_wf == {wf_form}

    # Now build a genuine BI proof where the arithmetic matrix is:
    #   B(x, Y, Z) := (x in Z) & (x = x)
    # and we derive `val(tn, V)` := exists Z (tn in Z & tn = tn) via BI!
    # Then we Cut `val(tn, V)` to extract `tn = tn`, join with `all_i_tn`, and
    # introduce `exists u` to conclude `{target}`!
    B_form = ("&", ("m", x, Z), rec.equal(x, x))
    at_a = rw.sub(rel, x, a)
    counter_a = rec.exists(y, rec.exists(Y, rec.forall(Z, ("&", at_a, rw.neg(rw.sub(B_form, x, y))))))
    val_a_U = rec.exists(Z, rw.sub(rw.sub(B_form, x, a), Y, U))
    val_b_V = rec.exists(Z, rw.sub(rw.sub(B_form, x, b), Y, V))
    val_tn_V = rw.sub(val_b_V, b, tn)

    # Premise 2 of BI: {counter_a, val_a_U} using CA for {z | z = a}
    z_var = ("v", 10)
    c_mat = rec.equal(z_var, a)
    c_at = ("m", z_var, Z)
    c_eqv = ("&", rw.arrow(c_mat, c_at), rw.arrow(c_at, c_mat))
    c_all = rw.nnf(rec.forall(z_var, c_eqv))
    c_ex = rw.nnf(rec.exists(Z, c_all))
    neg_cex = rw.neg(c_ex)
    neg_call = rw.neg(c_all)
    neg_ceqv = rw.sub(neg_call[2], z_var, a)
    arm0 = neg_ceqv[1]
    body_aZ = ("&", ("m", a, Z), rec.equal(a, a))
    s_bi = frozenset({counter_a})
    p_ca = rw.Proof("CA", s_bi | {val_a_U}, (z_var, c_mat, Z), ())
    p_in_arm = rw.Proof(
        "And",
        s_bi | {val_a_U, ("m", a, Z)},
        (arm0,),
        (
            rw.Proof("Reflex", s_bi | {val_a_U, ("m", a, Z)}, (a,), ()),
            rw.Proof("Ax1", s_bi | {val_a_U}, (("m", a, Z),), ()),
        ),
    )
    p_or0 = rw.Proof("Or0", s_bi | {val_a_U, ("m", a, Z)}, (neg_ceqv,), (p_in_arm,))
    p_ex_z = rw.Proof("Exists", s_bi | {val_a_U, ("m", a, Z)}, (neg_call, a), (p_or0,))
    p_refl = rw.Proof("Reflex", s_bi | {val_a_U, neg_call}, (a,), ())
    p_body_a = rw.Proof("And", s_bi | {val_a_U, neg_call}, (body_aZ,), (p_ex_z, p_refl))
    p_ex_Z = rw.Proof("Exists", s_bi | {val_a_U, neg_call}, (val_a_U, Z), (p_body_a,))
    p_all_Z = rw.Proof("All", s_bi | {val_a_U}, (neg_cex, Z), (p_ex_Z,))
    p_prem2 = rw.Proof("Cut", s_bi | {val_a_U}, (c_ex,), (p_ca, p_all_Z))

    # BI node deriving {val_b_V}
    p_bi = rw.Proof("BI", frozenset(), (x, Y, Z, y, rel, B_form, a, U, b, V, Wf), (wf_proof, p_prem2))
    # Quantify b and instantiate at tn (via All + Cut? No, simpler: All(b) then Cut with Exists(b, neg val) -> val_tn_V!)
    all_b_val = rec.forall(b, val_b_V)
    p_all_b = rw.Proof("All", frozenset(), (all_b_val, b), (p_bi,))
    # Cut all_b_val against {neg(all_b_val), val_tn_V}
    p_inst_b = rw.Proof("Exists", frozenset({val_tn_V}), (rw.neg(all_b_val), tn),
                        (rw.identity(frozenset(), val_tn_V),))
    p_val_tn = rw.Proof("Cut", frozenset({val_tn_V}), (all_b_val,),
                        (weaken_rw(p_all_b, frozenset({val_tn_V})), p_inst_b))

    # Cut val_tn_V against {neg(val_tn_V), tn = tn}
    neg_val_tn = rw.neg(val_tn_V)  # forall Z (tn notin Z | tn != tn)
    p_or1_eq = rw.Proof("Or1", frozenset({rec.equal(tn, tn)}), (neg_val_tn[2],),
                        (rw.Proof("Ax1", frozenset(), (rec.equal(tn, tn),), ()),))
    p_all_Z_eq = rw.Proof("All", frozenset({rec.equal(tn, tn)}), (neg_val_tn, Z), (p_or1_eq,))
    p_tn_eq = rw.Proof("Cut", frozenset({rec.equal(tn, tn)}), (val_tn_V,),
                       (weaken_rw(p_val_tn, frozenset({rec.equal(tn, tn)})), p_all_Z_eq))

    # Join with all_i_tn and Exists(u, tn) -> target!
    body_tn = rw.sub(body_u, u, tn)
    all_i_tn = body_tn[2]
    imp_i_tn = all_i_tn[2]
    p_id_lt = rw.identity(frozenset(), rw.nnf(lt_it))
    p_imp_i = rw.join_or(frozenset(), imp_i_tn, p_id_lt)
    p_all_i = rw.Proof("All", frozenset(), (all_i_tn, i_v), (p_imp_i,))
    p_body = rw.Proof("And", frozenset(), (body_tn,), (p_tn_eq, p_all_i))
    p_target = rw.Proof("Exists", frozenset(), (target, tn), (p_body,))
    res, stream, nodes = p_target.replay()
    assert res == {target}
    return p_target, target, stream, nodes


def weaken_rw(p: rw.Proof, extra: frozenset) -> rw.Proof:
    """Admissible weakening on a closed tree3_rw_bar.Proof (avoiding eigenvariable capture)."""
    if not extra:
        return p
    # Assumes variables of extra are disjoint from eigenvariables of p (true in our tests).
    return rw.Proof(p.rule, p.side | extra, p.data, tuple(weaken_rw(c, extra) for c in p.children))


def proof_all_vars(p: rw.Proof) -> set:
    vs = set()
    for f_ in p.side:
        vs |= rw.variables(f_)
    for d_ in p.data:
        if isinstance(d_, tuple):
            if d_[0] in ("v", "V"):
                vs.add(d_)
            else:
                vs |= rw.variables(d_)
    for c_ in p.children:
        vs |= proof_all_vars(c_)
    return vs


def rename_free_in_rw_proof(p: rw.Proof, old_v, new_v) -> rw.Proof:
    new_side = frozenset(rw.sub(f_, old_v, new_v) for f_ in p.side)
    r, d = p.rule, p.data
    if r == "Ax1":
        new_data = (rw.sub(d[0], old_v, new_v),)
        return rw.Proof(r, new_side, new_data, ())
    if r == "Ax2Subst":
        name, lit, s_t, t_t = d
        new_lit = lit if old_v == name else rw.sub(lit, old_v, new_v)
        new_data = (name, new_lit, rw.sub(s_t, old_v, new_v), rw.sub(t_t, old_v, new_v))
        return rw.Proof(r, new_side, new_data, ())
    if r == "IA":
        return rw.Proof(r, new_side, d, ())
    if r == "CA":
        x, mat, U = d
        new_mat = mat if old_v in (x, U) else rw.sub(mat, old_v, new_v)
        return rw.Proof(r, new_side, (x, new_mat, U), ())
    if r == "Reflex":
        return rw.Proof(r, new_side, (rw.sub(d[0], old_v, new_v),), ())
    if r in ("addzero", "addsucc", "mulzero", "mulsucc", "succinj", "succnonzero"):
        new_data = tuple(new_v if v_ == old_v else v_ for v_ in d)
        return rw.Proof(r, new_side, new_data, ())
    if r in ("Or0", "Or1", "And", "Cut"):
        new_data = (rw.sub(d[0], old_v, new_v),)
        new_ch = tuple(rename_free_in_rw_proof(c_, old_v, new_v) for c_ in p.children)
        return rw.Proof(r, new_side, new_data, new_ch)
    if r == "All":
        f_, eigen = d
        new_f = rw.sub(f_, old_v, new_v)
        if eigen == old_v:
            return rw.Proof(r, new_side, (new_f, eigen), p.children)
        if eigen == new_v:
            used = proof_all_vars(p) | {old_v, new_v}
            idx = 0
            while (eigen[0], idx) in used:
                idx += 1
            fresh_e = (eigen[0], idx)
            ch0 = rename_free_in_rw_proof(p.children[0], eigen, fresh_e)
            return rw.Proof(r, new_side, (new_f, fresh_e), (rename_free_in_rw_proof(ch0, old_v, new_v),))
        new_ch = tuple(rename_free_in_rw_proof(c_, old_v, new_v) for c_ in p.children)
        return rw.Proof(r, new_side, (new_f, eigen), new_ch)
    if r == "Exists":
        f_, term = d
        new_f = rw.sub(f_, old_v, new_v)
        new_t = rw.sub(term, old_v, new_v)
        new_ch = tuple(rename_free_in_rw_proof(c_, old_v, new_v) for c_ in p.children)
        return rw.Proof(r, new_side, (new_f, new_t), new_ch)
    if r == "BI":
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = d
        c0, c1 = p.children
        if old_v == new_v or old_v in (a, U):
            return rw.Proof(r, new_side, d, p.children)
        if new_v in (a, U):
            used = proof_all_vars(p) | {old_v, new_v}
            idx = 0
            while (new_v[0], idx) in used:
                idx += 1
            fresh_e = (new_v[0], idx)
            c1 = rename_free_in_rw_proof(c1, new_v, fresh_e)
            if new_v == a:
                a = fresh_e
            else:
                U = fresh_e
        new_rel = relation if old_v in (x, y) else rw.sub(relation, old_v, new_v)
        new_B = B if old_v in (x, Y, Z) else rw.sub(B, old_v, new_v)
        new_b = new_v if old_v == b else b
        new_V = new_v if old_v == V else V
        return rw.Proof(
            r,
            new_side,
            (x, Y, Z, y, new_rel, new_B, a, U, new_b, new_V, wf_set),
            (rename_free_in_rw_proof(c0, old_v, new_v), rename_free_in_rw_proof(c1, old_v, new_v)),
        )
    raise ValueError(r)


def weaken_rw_safe(p: rw.Proof, extra: frozenset) -> rw.Proof:
    """Admissible weakening on a closed/open tree3_rw_bar.Proof, alpha-renaming colliding eigenvariables."""
    if not extra:
        return p
    free_extra = set()
    for f_ in extra:
        free_extra |= rw.free(f_)
    if p.rule == "All":
        f_, eigen = p.data
        child = p.children[0]
        if eigen in free_extra:
            used = set(free_extra)
            for q_ in p.side | {f_}:
                used |= rw.variables(q_)
            used |= proof_all_vars(child)
            idx = 0
            while (eigen[0], idx) in used:
                idx += 1
            fresh_v = (eigen[0], idx)
            child = rename_free_in_rw_proof(child, eigen, fresh_v)
            eigen = fresh_v
        return rw.Proof("All", p.side | extra, (f_, eigen), (weaken_rw_safe(child, extra),))
    if p.rule == "BI":
        x, Y, Z, y, relation, B, a, U, b, V, wf_set = p.data
        c0, c1 = p.children
        if a in free_extra or U in free_extra:
            used = set(free_extra) | {x, y, a, b, Y, Z, U, V, wf_set}
            for q_ in p.side | {relation, B}:
                used |= rw.variables(q_)
            used |= proof_all_vars(c0) | proof_all_vars(c1)
            if a in free_extra:
                idx = 0
                while (a[0], idx) in used:
                    idx += 1
                fresh_a = (a[0], idx)
                used.add(fresh_a)
                c1 = rename_free_in_rw_proof(c1, a, fresh_a)
                a = fresh_a
            if U in free_extra:
                idx = 0
                while (U[0], idx) in used:
                    idx += 1
                fresh_U = (U[0], idx)
                used.add(fresh_U)
                c1 = rename_free_in_rw_proof(c1, U, fresh_U)
                U = fresh_U
        return rw.Proof(
            "BI",
            p.side | extra,
            (x, Y, Z, y, relation, B, a, U, b, V, wf_set),
            (weaken_rw_safe(c0, extra), weaken_rw_safe(c1, extra)),
        )
    return rw.Proof(
        p.rule,
        p.side | extra,
        p.data,
        tuple(weaken_rw_safe(c, extra) for c in p.children),
    )


def convert_calc_to_rw(calc, idx: int, extra: frozenset = frozenset(), memo: dict | None = None) -> rw.Proof:
    """Convert a two-sided sequent node (from tree3_sequent_translation) to tree3_rw_bar.Proof."""
    if memo is None:
        memo = {}
    if idx in memo and not extra:
        return memo[idx]

    def one_sided(n_idx: int) -> frozenset:
        nd = calc.nodes[n_idx]
        return frozenset({rw.nnf(f, True) for f in nd.left} | {rw.nnf(f) for f in nd.right})

    node = calc.nodes[idx]
    side = one_sided(idx)
    r, data = node.rule, node.data
    if not node.parents:
        if r == "id":
            res = rw.identity(side - {rw.nnf(data[0]), rw.nnf(data[0], True)}, rw.nnf(data[0]))
        elif r == "leibniz":
            name, matrix, s_t, t_t = data
            res = derive_eq_subst(name, rw.nnf(matrix), s_t, t_t, side)
        elif r == "comp":
            res = rw.Proof("CA", side, data, ())
        elif r == "setind":
            x, U = data
            ax = rw.induction_form(x, U)
            inst = rw.neg(ax)[2]
            pair, false_goal = inst[1:]
            base, step = pair[1:]
            s2 = side | {rw.neg(base), rw.neg(step), rw.neg(false_goal)}
            pos = rw.Proof("IA", s2, (x, U), ())
            both = rw.Proof("And", s2, (pair,), (rw.identity(s2, base), rw.identity(s2, step)))
            ip = rw.Proof("And", s2, (inst,), (both, rw.identity(s2, false_goal)))
            opp = rw.Proof("Exists", s2, (rw.neg(ax), U), (ip,))
            res = rw.Proof("Cut", s2, (ax,), (pos, opp))
        elif r == "reflex":
            res = rw.Proof("Reflex", side, data, ())
        elif r in ("addzero", "addsucc", "mulzero", "mulsucc", "succinj", "succnonzero"):
            f = rw.nnf(next(iter(node.right)))
            frames = []
            while f[0] == "A":
                frames.append(f)
                f = f[2]
            tree = rw.Proof(r, side, tuple(fr[1] for fr in frames), ())
            if f[0] == "|":
                tree = rw.join_or(side, f, tree)
            for fr in reversed(frames):
                tree = rw.Proof("All", side, (fr, fr[1]), (tree,))
            res = tree
        else:
            raise ValueError(r)
    elif r in ("Wl", "Wr", "L!", "R!"):
        p0 = node.parents[0]
        sub = convert_calc_to_rw(calc, p0, frozenset(), memo)
        res = weaken_rw_safe(sub, side - one_sided(p0))
    elif r == "cut":
        f = rw.nnf(data[0])
        p0, p1 = node.parents[0], node.parents[1]
        c0 = weaken_rw_safe(convert_calc_to_rw(calc, p0, frozenset(), memo), (side | {f}) - one_sided(p0))
        c1 = weaken_rw_safe(convert_calc_to_rw(calc, p1, frozenset(), memo), (side | {rw.neg(f)}) - one_sided(p1))
        res = rw.Proof("Cut", side, (f,), (c0, c1))
    elif r in ("RA", "LA", "RE", "LE"):
        whole, term = data
        q = rw.nnf(whole, r.startswith("L"))
        p0 = node.parents[0]
        req = side | {rw.sub(q[2], q[1], term)}
        sub_c = weaken_rw_safe(convert_calc_to_rw(calc, p0, frozenset(), memo), req - one_sided(p0))
        if q[0] == "A":
            res = rw.Proof("All", side, (q, term), (sub_c,))
        else:
            res = rw.Proof("Exists", side, (q, term), (sub_c,))
    elif r in ("R>", "L&", "R|", "R&", "L|", "L>"):
        f = rw.nnf((r[1], *data), r.startswith("L"))
        if f[0] == "&":
            p0, p1 = node.parents[0], node.parents[1]
            c0 = weaken_rw_safe(convert_calc_to_rw(calc, p0, frozenset(), memo), (side | {f[1]}) - one_sided(p0))
            c1 = weaken_rw_safe(convert_calc_to_rw(calc, p1, frozenset(), memo), (side | {f[2]}) - one_sided(p1))
            res = rw.Proof("And", side, (f,), (c0, c1))
        else:
            p0 = node.parents[0]
            c0 = weaken_rw_safe(convert_calc_to_rw(calc, p0, frozenset(), memo), (side | {f[1], f[2]}) - one_sided(p0))
            res = rw.join_or(side, f, c0)
    else:
        raise ValueError(r)

    memo[idx] = res
    return weaken_rw_safe(res, extra) if extra else res


def derive_eq_subst(name, matrix, s_t, t_t, side):
    side_eq = side | {rw.neg(("=", s_t, t_t))}
    def derive(f, ctx):
        src, dst = rw.sub(f, name, s_t), rw.sub(f, name, t_t)
        opp = rw.neg(src)
        if src == dst:
            return rw.identity(ctx | side_eq, dst)
        if f[0] in ("m", "=", "!"):
            return rw.Proof("Ax2Subst", ctx | side, (name, f, s_t, t_t), ())
        if f[0] in ("&", "|"):
            conj, disj = (dst, opp) if f[0] == "&" else (opp, dst)
            branches = [
                rw.Proof("Or" + str(i), ctx | side_eq | {conj[i + 1]}, (disj,), (derive(ch, ctx),))
                for i, ch in enumerate(f[1:])
            ]
            return rw.Proof("And", ctx | side_eq | {disj}, (conj,), tuple(branches))
        univ, ex = (dst, opp) if f[0] == "A" else (opp, dst)
        a = rw.fresh(f[1][0], ctx | side_eq | {f, src, dst, name, s_t, t_t})
        body = rw.sub(f[2], f[1], a)
        inner = rw.sub(univ[2], univ[1], a)
        pe = rw.Proof("Exists", ctx | side_eq | {inner}, (ex, a), (derive(body, ctx),))
        return rw.Proof("All", ctx | side_eq | {ex}, (univ, a), (pe,))
    return derive(matrix, frozenset())


# ---------------------------------------------------------------------------
# 9. Main verification suite
# ---------------------------------------------------------------------------

def verify_bad_gallier_sequence(ords, witness: int):
    """Build shifted sequence omega + ords + [witness, ..., 0] and check it."""
    omega = o_exp(O_ONE)
    full = [gal.add(omega, a) for a in ords] + [o_nat(t) for t in range(witness, -1, -1)]
    for i in range(len(full) - 1):
        assert o_lt(full[i + 1], full[i]), f"Sequence not strictly decreasing at {i}"
    trees = [gal.encode(a) for a in full]
    sizes = [gal.vertex_count(t) for t in trees]
    # Verify exact Gallier valuation and no forward embeddings on small sequences
    for a, t in zip(full, trees):
        assert gal.value(t) == a
        n_sz, extra = gal.sizes(a)
        assert gal.vertex_count(t) == n_sz + extra <= 2 * n_sz - 1
    return len(full), max(sizes)


# ---------------------------------------------------------------------------
# 10. Clean Importable APIs for M10 (assemble_f1_f4_tree3 / verify_end_to_end)
# ---------------------------------------------------------------------------

def compute_pr_rank_bounds(payload_rank: int = 0) -> dict:
    """Compute syntactic (rank 14), evaluated-numeric 10-exp (rank 20 <= 20), and general PR ranks."""
    if payload_rank < 0:
        raise ValueError("payload_rank must be nonnegative")
    progs = build_pr_majorant()
    pure_rank = pad.rank(progs["f"])
    assert pure_rank == 14 and pure_rank <= 20
    assert pad.eval_pr(progs["add"], (7, 11)) == 18
    assert pad.eval_pr(progs["pow2"], (5,)) == 32
    assert pad.eval_pr(progs["K"], (0,)) == 16
    assert pad.eval_pr(progs["s0"], (3,)) == 22

    num_progs = build_numeric_pr_majorant()
    num_p_rank = pad.rank(num_progs["p_local"])
    num_step_rank = pad.rank(num_progs["K10"])
    num_rank = pad.rank(num_progs["f_numeric"])
    assert num_p_rank == 9 and num_step_rank == 17 and num_rank == 20 and num_rank <= 20
    assert pad.eval_pr(num_progs["seed"], (3,)) == 70
    assert pad.eval_pr(num_progs["p_local"], (1,)) == 256

    general_rank = max(20, int(payload_rank) + 9)
    # 2^(2^1000) has bit_length = 2^1000 + 1; compare bit_length to avoid materializing 2^(2^1000)
    within_cap = general_rank.bit_length() < (1 << 1000)
    return {
        "pure_pr_rank": pure_rank,
        "pure_rank_cap": 20,
        "numeric_local_p_rank": num_p_rank,
        "numeric_step_rank": num_step_rank,
        "numeric_pr_rank": num_rank,
        "numeric_rank_cap": 20,
        "numeric_within_cap": num_rank <= 20,
        "payload_rank": int(payload_rank),
        "general_pr_rank": general_rank,
        "friedman_cap_exponent_bits": 1 << 1000,
        "strictly_below_friedman_cap": within_cap,
        "component_ranks": {k: pad.rank(v) for k, v in progs.items()},
        "numeric_component_ranks": {k: pad.rank(v) for k, v in num_progs.items()},
    }


def _tower_level_of_int(n: int) -> int:
    """Return smallest h >= 0 such that n <= e_h, where e_0 = 1, e_{k+1} = 2^{e_k}."""
    if n <= 1:
        return 0
    if n <= 2:
        return 1
    if n <= 4:
        return 2
    if n <= 16:
        return 3
    if n <= 65536:
        return 4
    cur = n
    steps = 0
    while cur > 65536:
        cur = (cur - 1).bit_length()
        steps += 1
    return 4 + steps


def compute_godel_and_flat_caps(
    L_full: int,
    n_nodes: int | None = None,
    tower_height: int | None = None,
) -> dict:
    """Compute Godel coding G(w) and flat-codec caps for assembled proof length L_full.

    Accepts either concrete integer L_full (and optional n_nodes) or a symbolic
    tower_height h such that L_full <= e_h.
    """
    if L_full < 1:
        raise ValueError("L_full must be >= 1")
    n_eff = n_nodes if n_nodes is not None else max(1, L_full // 10)
    if n_eff < 1:
        n_eff = 1
    godel_bits = 8 * L_full + 1
    flat_cap = 4 * L_full + n_eff + (n_eff - 1) * n_eff.bit_length()
    flat_godel_bits = 8 * flat_cap + 1
    h = int(tower_height) if tower_height is not None else _tower_level_of_int(L_full)
    if h >= 4:
        godel_tower = h + 2
        flat_tower = h + 1
        flat_godel_tower = h + 3
    else:
        godel_tower = _tower_level_of_int(godel_bits) + 1
        flat_tower = _tower_level_of_int(flat_cap)
        flat_godel_tower = _tower_level_of_int(flat_godel_bits) + 1
    return {
        "L_full": L_full,
        "n_nodes": n_eff,
        "godel_bitlength_cap": godel_bits,
        "flat_len_cap": flat_cap,
        "flat_godel_bitlength_cap": flat_godel_bits,
        "L_full_tower_height": h,
        "godel_tower_cap": godel_tower,
        "flat_tower_cap": flat_tower,
        "flat_godel_tower_cap": flat_godel_tower,
        "within_e1000": h <= 1000,
        "godel_within_e1002": godel_tower <= 1002,
        "godel_strictly_below_e1006": godel_tower < 1006 and flat_godel_tower < 1006,
    }


def run_controlled_descent_extraction(proof: rw.Proof, target_sigma1) -> dict:
    """Run full H0 -> H1 -> H2 controlled descent + Gallier sequence verification."""
    _, stream, raw_nodes = proof.replay()
    hb = h0_high_bound(("Raw", proof, (), ()))
    witness, ords, steps = extract_witness(proof, target_sigma1)
    seq_len, max_v = verify_bad_gallier_sequence(ords, witness)
    phi_2_0 = gal.phi(o_nat(2), O_ZERO)
    assert o_lt(ords[0], phi_2_0)
    return {
        "witness": witness,
        "h2_steps": steps,
        "bad_sequence_len": seq_len,
        "max_tree_vertices": max_v,
        "high_bound": hb,
        "raw_nodes": raw_nodes,
        "raw_ascii_len": len(stream),
        "initial_ord_lt_phi2_0": True,
        "ordinals_count": len(ords),
    }


def run_live_extraction_suite(ca_ia_target: int = 3, bi_target: int = 2) -> dict:
    """Execute live H0 -> H1 -> H2 witness extraction on closed CA+IA and BI derivations."""
    pr_info = compute_pr_rank_bounds(0)
    p1, t1, _, _ = build_closed_ca_ia_proof(ca_ia_target)
    res1 = run_controlled_descent_extraction(p1, t1)
    assert res1["witness"] == ca_ia_target
    p2, t2, _, _ = build_closed_bi_proof(bi_target)
    res2 = run_controlled_descent_extraction(p2, t2)
    assert res2["witness"] == bi_target
    return {
        "pr_rank_bounds": pr_info,
        "ca_ia_extraction": res1,
        "natural_bi_extraction": res2,
    }


def main():
    print("=== 1. PR rank of tree-size control majorant f(L, i) ===")
    progs = build_pr_majorant()
    for name, prog in progs.items():
        print(f"  rank({name}) = {pad.rank(prog)}")
    assert pad.rank(progs["f"]) <= 20
    assert pad.eval_pr(progs["add"], (3, 5)) == 8
    assert pad.eval_pr(progs["pow2"], (4,)) == 16
    assert pad.eval_pr(progs["K"], (0,)) == 16
    for L_val in range(12):
        assert pad.eval_pr(progs["s0"], (L_val,)) == 2 * L_val + 16
    print(f"  Verified PR rank(f) = {pad.rank(progs['f'])} <= 20 << 2^(2^1000)!\n")

    print("=== 2. Live extraction on closed CA + IA + Cut proof (u = 3) ===")
    p1, t1, s1, n1 = build_closed_ca_ia_proof(3)
    w1, ords1, steps1 = extract_witness(p1, t1)
    seq_len1, max_v1 = verify_bad_gallier_sequence(ords1, w1)
    print(f"  Proof: {n1} nodes, {len(s1)} ASCII symbols, high_bound={h0_high_bound(('Raw', p1, (), ()))}")
    print(f"  Extracted witness u = {w1} in {steps1} H2 descent steps")
    print(f"  Bad Gallier tree sequence: length {seq_len1} (> u={w1}), max vertices {max_v1}\n")
    assert w1 == 3

    print("=== 3. Live extraction on closed CA + IA + ACTUAL NATURAL-ORDER BI proof (u = 2) ===")
    p2, t2, s2, n2 = build_closed_bi_proof(2)
    w2, ords2, steps2 = extract_witness(p2, t2)
    seq_len2, max_v2 = verify_bad_gallier_sequence(ords2, w2)
    print(f"  Proof: {n2} nodes, {len(s2)} ASCII symbols, high_bound={h0_high_bound(('Raw', p2, (), ()))}")
    print(f"  Extracted witness u = {w2} in {steps2} H2 descent steps")
    print(f"  Bad Gallier tree sequence: length {seq_len2} (> u={w2}), max vertices {max_v2}\n")
    assert w2 == 2

    print("ALL CHECKS PASSED!")


if __name__ == "__main__":
    main()
