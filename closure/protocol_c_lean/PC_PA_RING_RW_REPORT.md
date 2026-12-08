# Protocol C — `PC-PA-RING-RW` Verification Report
**Module:** `ProtocolC/PASemiringLawsRW.lean`
**Scope:** Complete Peano Commutative Semiring & Additive Cancellation Library as **actual, literal, `checkDomain`-certified `TargetCalculus.RWProof` terms** (`CertRW`), with proved explicit `rwLen` upper bounds and live `#eval rwLen` benchmarks (zero `F-COST-01` / `F-COST-02` proxy gap).

---

## 1. Build, Computability & Hygiene Summary

| Metric | Value |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.30.0-rc2` (pure `Init` + `ProtocolC.{TargetCalculus, RWProofCombinatorLibrary, Phase19DistinctnessAndPAAxiomsRW}`, zero Mathlib) |
| Direct compile command | `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/PASemiringLawsRW.olean ProtocolC/PASemiringLawsRW.lean` |
| Exit status / diagnostics | `EXIT=0`, `0` errors, `0` warnings (`DIAG_LINES=0`) |
| Source line count | `2,047` lines |
| `.olean` artifact size | `11,509,920` bytes |
| Public declarations audited (`#print axioms`) | `98 / 98` (`46` theorems + `52` computable `def`s) |
| Axiom compliance | `98 / 98` strictly `⊆ {propext, Classical.choice, Quot.sound}`; `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` custom axioms |
| Audit + 11 live `#eval rwLen` wall-clock | `1.14s` |
| Computability | `100%` computable (`0` `noncomputable` declarations) |
| Hygiene / path-leak audit | `0` forbidden tokens, `0` hardcoded paths across `.lean` and `.md` |

---

## 2. Live `#eval rwLen` & Proved Explicit Upper Bounds (All 10 New Laws + 16-Law `certPASemiringFull`)

Every entry below is an **actual literal `TargetCalculus.RWProof`** bundled with its kernel-checked `checkDomain` proof (`CertRW`), evaluated live via `#eval rwLen`:

| Certificate (`CertRW`) | Formula Proved | Live `#eval rwLen` (chars) | Proved Explicit Upper Bound | Theorem |
|---|---|---:|---:|---|
| `certMulSuccLeft` | $\forall v_0\,\forall v_1,\; S(v_0) \cdot v_1 = v_0 \cdot v_1 + v_1$ | **90,925** | `< 2 ^ 19` (`524,288`) | `certMulSuccLeft_rwLen_lt` |
| `certMulComm` | $\forall v_0\,\forall v_1,\; v_0 \cdot v_1 = v_1 \cdot v_0$ | **109,643** | `< 2 ^ 20` (`1,048,576`) | `certMulComm_rwLen_lt` |
| `certMulOneRight` | $\forall v_0,\; v_0 \cdot S(0) = v_0$ | **8,976** | `< 2 ^ 17` (`131,072`) | `certMulOneRight_rwLen_lt` |
| `certMulOneLeft` | $\forall v_0,\; S(0) \cdot v_0 = v_0$ | **119,948** | `< 2 ^ 21` (`2,097,152`) | `certMulOneLeft_rwLen_lt` |
| `certMulLeftDistrib` | $\forall v_0\,\forall v_1\,\forall v_2,\; v_0 \cdot (v_1 + v_2) = v_0 \cdot v_1 + v_0 \cdot v_2$ | **38,466** | `< 2 ^ 18` (`262,144`) | `certMulLeftDistrib_rwLen_lt` |
| `certMulRightDistrib` | $\forall v_0\,\forall v_1\,\forall v_2,\; (v_0 + v_1) \cdot v_2 = v_0 \cdot v_2 + v_1 \cdot v_2$ | **377,067** | `< 2 ^ 23` (`8,388,608`) | `certMulRightDistrib_rwLen_lt` |
| `certMulAssoc` | $\forall v_0\,\forall v_1\,\forall v_2,\; (v_0 \cdot v_1) \cdot v_2 = v_0 \cdot (v_1 \cdot v_2)$ | **59,263** | `< 2 ^ 19` (`524,288`) | `certMulAssoc_rwLen_lt` |
| `certAddCancelRight` | $\forall v_0\,\forall v_1\,\forall v_2,\; (v_0 + v_2 \neq v_1 + v_2) \vee (v_0 = v_1)$ | **17,690** | `< 2 ^ 17` (`131,072`) | `certAddCancelRight_rwLen_lt` |
| `certAddCancelLeft` | $\forall v_0\,\forall v_1\,\forall v_2,\; (v_2 + v_0 \neq v_2 + v_1) \vee (v_0 = v_1)$ | **84,182** | `< 2 ^ 20` (`1,048,576`) | `certAddCancelLeft_rwLen_lt` |
| `certAddEqZeroLeft` | $\forall v_0\,\forall v_1,\; (v_0 + v_1 \neq 0) \vee (v_0 = 0)$ | **10,537** | `< 2 ^ 16` (`65,536`) | `certAddEqZeroLeft_rwLen_lt` |
| **`certPASemiringFull`** | **Conjunction of `certPAArithCore6` (6 base laws) + all 10 semiring/cancellation laws (16 total)** | **994,768** | **`< 2 ^ 26`** (`67,108,864` — **67.5× headroom!**) | `certPASemiringFull_rwLen_bound` |

---

## 3. Architecture & Reusable Proof Combinators Exported

1. **Closed-form recursive tautology & multi-variable instantiation layer (Part 1):**
   - `certTautOr`, `certTautOrLit`, `certTautAll`, `certTautAllEqS`, `certTautAll2EqS`, `certTautAllOrLitS`, `certTautAll2OrLitS` — each with proved linear algebraic `_rwLen_le` bounds.
   - Congruence application helpers (`certSuccCongApply`, `certAddCongLeftApply`, `certAddCongRightApply`, `certMulCongLeftApply`, `certMulCongRightApply`) and arbitrary-term PA axiom instantiators (`certAddSuccS`, `certMulSuccS`, `certSuccInjS`).
   - Capture-free arbitrary-term 2-variable and 3-variable instantiators via fresh pivot variables (`certAddCommAt`, `certAddAssocAt`, `certMulSuccLeftAt`, `certMulCommAt`, `certMulLeftDistribAt`) with proved linear `_rwLen_le` bounds.
2. **Multiplicative commutative semiring derivations (Part 2):**
   - `certMulSuccLeft`, `certMulComm`, `certMulLeftDistrib`, `certMulAssoc` proved by first-order equality induction (`certEqInd` from `Phase19DistinctnessAndPAAxiomsRW`).
   - `certMulOneRight`, `certMulOneLeft`, `certMulRightDistrib` proved directly by algebraic chaining without induction.
3. **First-order equality-implication induction combinator `certImpEqInd` & cancellation/zero-sum laws (Part 3):**
   - `certImpEqComp` (`RWProof.ca` on `Form.imp (.eq l1 r1) (.eq l2 r2)`), `certImpEqCompFwd`, `certImpEqCompBwd`, `certIndUnpackS`, and `certImpEqInd` with proved closed-form `certImpEqInd_rwLen_le`.
   - `certAddCancelRight` (induction on `v2` via `certImpEqInd` + `certSuccInjS`), `certAddCancelLeft` (`certCancelRInst` + `certAddCommAt`), and `certAddEqZeroLeft` (induction on `v1` via `certImpEqInd` + `certSuccNonZero`).
4. **Complete 16-law Peano semiring certificate (Part 4):**
   - `certPASemiringFull : CertRW [paSemiringFullForm]`
   - `certPASemiringFull_noShadowing : noShadowingNNF [] [] paSemiringFullForm = true`
   - `certPASemiringFull_checkDomain : checkDomain certPASemiringFull.1`
   - `certPASemiringFull_rwLen_bound : rwLen certPASemiringFull.1 < 2 ^ 26`
   - `certPASemiringFull_sound : ∀ env, holdsNNF env paSemiringFullForm`
   - `certPASemiringFull_extract_laws` recovering all 10 new standard `Nat` commutative-semiring and additive-cancellation theorems directly from `certPASemiringFull_sound`.
