# Protocol C — `CP-D4-E11-BUDGET-RW` Verification Report

## Summary

`ProtocolC/D4AndE11BudgetInequalitiesRW.lean` constructs **literal, `checkDomain`-certified `TargetCalculus.RWProof` terms (`CertRW`)** for all **12 core E11 & D4 numerical and universal-arithmetic budget inequalities**, together with a single conjoined portfolio certificate `certD4AndE11BudgetsFull`, standard-model soundness (`certD4AndE11BudgetsFull_sound`), direct `Nat` theorem extraction (`certD4AndE11BudgetsFull_extract_nat`), and a proved shared-context `rwLen` overhead theorem (`certD4AndE11BudgetsFull_rwLen_bound`).

- **Module:** `ProtocolC/D4AndE11BudgetInequalitiesRW.lean` (`3,648` lines, `206,734` bytes)
- **Imports:** `import ProtocolC.PASemiringLawsRW` ONLY (pure Lean 4 `v4.30.0-rc2` `Init` + `ProtocolC.*`, zero external library dependencies)
- **Declarations:** `267` source declarations (`85` theorems: `18` public + `67` private; `182` defs/abbrevs: `134` public + `48` private)
- **Standalone Build (`lean -j 1 -R . -o ...D4AndE11BudgetInequalitiesRW.olean`):**
  - Exit status: `0` (`0` errors, `0` warnings, `OLEAN=True`)
  - Wall time: `15.25s`
  - Peak Private Memory: `326.1 MB` (`306.8 MB` on 500ms run)
  - Peak WorkingSet: `489.8 MB` (elaboration + typechecking + LCNF/IR without `-o`), `490.6 MB` (500ms sampling with `-o`) / `517.7 MB` (400ms sampling catching brief `.olean` compaction)
  - Compiled `.olean` size: `7,264,088` bytes
- **Hygiene & Soundness:**
  - `0` UTF-8 BOMs, `0` hardcoded local paths, `0` forbidden tokens
  - `checkDomain certD4AndE11BudgetsFull.1 = true`
  - `noShadowingNNF [] [] d4AndE11BudgetsFullForm = true`
  - Every exported certificate and theorem satisfies `#print axioms ⊆ {propext, Classical.choice, Quot.sound}` (zero `sorryAx`, zero `Lean.ofReduceBool`, zero custom axioms)

---

## Architecture Highlights

1. **Shared High-Binder Semiring Context (`ringCtx`, binders `20, 21, 22`):**
   - All 11 universal Peano semiring & cancellation laws (`addComm`, `addAssoc`, `mulComm`, `mulAssoc`, `mulLDist`, `mulSuccL`, `addSuccL`, `addZeroL`, `mulZeroL`, `mulOneL`, `addCancelL`) are α-renamed once to binders `20, 21, 22` so they never shadow low working variables (`0..17`).
   - All 12 budget derivations operate inside `CertRW (φ :: ringCtx)` and are conjoined *before* calling `certDischargeRingCtx` **once** at the top of `certD4AndE11BudgetsFull`, eliminating `11×` redundant semiring-law discharge.
   - `certDischargeRingCtx_rwLen_le` formally proves that discharging `ringCtx` costs `< 22 * nnfLen φ + 2 ^ 23` independent of how many theorems are conjoined in `φ`.

2. **Logarithmic Binary Arithmetic & General PA Induction Inside `ringCtx`:**
   - `binTerm n` encodes numerals in `O(log n)` syntax; `certBinSucc`, `certBinAdd`, and `certBinMul` certify successor, addition, and multiplication inside `ringCtx` via structural fuel-bounded recursion.
   - `certFormInd` provides a general arithmetic comprehension + induction schema inside any closed context, deriving both `certZeroOrSucc20` (`∀ x, x = 0 ∨ ∃ y, x = S(y)`, `rwLen = 36,707`) and `certNatLeOrLt18InRing` (`∀ x y, x ≤ y ∨ y < x`, `rwLen = 346,731`).
   - `rLeCancelTwo` proves subtraction-free `2 * a ≤ 2 * b → a ≤ b` inside `ringCtx`, and `rSumPerm` normalizes arbitrary additive multiset permutations.

3. **Subtraction-Free 5-Term Cauchy-Schwarz (`certD4CauchySchwarz5`):**
   - Uses `rTwoMulLeSqSum` (`2 * x * y ≤ x^2 + y^2`, proved via `rLeOrLt` case split on `x ≤ y` vs `y < x`) over all `10` unordered pairs of `(a, b, c, d, e)`, combines them via `cs5CombinePairs`, and bridges both sides to `(a + b + c + d + e)^2` and `5 * (a^2 + b^2 + c^2 + d^2 + e^2)` via `rSumPerm`.

---

## Live `#eval rwLen` Benchmark Table (All 12 Budgets + Portfolio)

All `rwLen` numbers below are **literal `TargetCalculus.rwLen`** byte counts measured live via `#eval` on the compiled `CertRW` terms (zero proxy cost).

| # | Certificate | Statement | `nnfLen` | `InRing` `rwLen` | Standalone `Closed` `rwLen` |
| :-: | :--- | :--- | --: | --: | --: |
| 01 | `certE11ThreeCoverSum` | `349 + 350 + 32 = 731` | `147` | `1,009,001` | `1,667,830` |
| 02 | `certE11ThreeCoverLtHalf` | `2 * 731 < 2048` | `135` | `1,076,708` | `1,735,273` |
| 03 | `certCoarseToFineGeneral` | `∀ den num L T s, den*s ≤ num*(T*T) → den*((L*L)*s) ≤ num*((L*T)*(L*T))` | `165` | `315,443` | `974,668` |
| 04 | `certE11CoarseToFine350` | `∀ L T s, 2048*s ≤ 350*(T*T) → 2048*((L*L)*s) ≤ 350*((L*T)*(L*T))` | `292` | `346,858` | `1,008,877` |
| 05 | `certD4HalfRadius9K4M` | `∀ miss k m, miss + (k + k) = m → m ≤ 9*miss → 9*k ≤ 4*m` | `157` | `1,162,476` | `1,821,525` |
| 05b | `certD4HalfRadius12K5M` | `∀ miss k m, miss + (k + k) = m → m ≤ 6*miss → 12*k ≤ 5*m` | `154` | `635,228` | `1,294,211` |
| 06 | `certD4QuarterOut18P13N` | `∀ k n p, 9*k ≤ 4*n → p + p ≤ n + k → 18*p ≤ 13*n` | `212` | `726,538` | `1,386,797` |
| 07 | `certD4QuarterOut24P17N` | `∀ k n p, 12*k ≤ 5*n → p + p ≤ n + k → 24*p ≤ 17*n` | `216` | `790,663` | `1,451,010` |
| 08 | `certD4Mismatch6x13Lt256` | `6 * 13 < 256` | `100` | `1,003,629` | `1,661,424` |
| 09 | `certD4Mismatch7x15Lt148` | `7 * 15 < 148` | `100` | `1,347,366` | `2,005,161` |
| 10 | `certD4Mismatch148Lt350` | `148 < 350` | `109` | `400,267` | `1,058,260` |
| 11 | `certD4CauchySchwarz5` | `∀ a b c d e, (a+b+c+d+e)^2 ≤ 5*(a^2+b^2+c^2+d^2+e^2)` | `172` | `32,671,995` | `33,331,374` |
| — | **Sum of 12 `InRing` proofs** | — | — | **`41,486,172`** | — |
| — | **Sum of 12 `Closed` proofs** | — | — | — | **`49,396,410`** |
| **ALL** | **`certD4AndE11BudgetsFull`** | **Conjunction of all 12 budgets (single `ringCtx` discharge)** | **`1,970`** | — | **`42,246,348`** |

### Shared-Context Deduplication & Supporting Metrics

- **`certD4AndE11BudgetsFull` literal `rwLen`:** `42,246,348` (`< 2^26 = 67,108,864`)
- **Savings vs. 12 standalone discharges (`49,396,410 − 42,246,348`):** **`7,150,062` bytes saved** (`11×` PA semiring law deduplication)
- **Exact overhead over `SUM_IN_RING` (`42,246,348 − 41,486,172`):** **`760,176` bytes** (formally proved `< 2^24 = 16,777,216` in `certD4AndE11BudgetsFull_rwLen_bound`)
- **Core induction lemmas:** `certZeroOrSucc20` `rwLen = 36,707`, `certNatLeOrLt18InRing` `rwLen = 346,731`, `seqWidth ringCtx = 1,683`

---

## Scope & Integrity Note

`certD4AndE11BudgetsFull` certifies the **12 isolated E11 & D4 arithmetic/combinatorial budget inequalities** listed above as literal `checkDomain`-verified `TargetCalculus.RWProof` terms (`rwLen = 42,246,348 < 2^26`). It does **not** by itself constitute an end-to-end `TargetCalculus.RWProof` of the full Hadwiger-Nelson / D4 / E11 geometric contradiction or a complete `TREE(3)` proof-length certification; rather, it supplies the verified, reusable arithmetic budget shard (both standalone and `InRing`) ready for composition with the geometry clause and finite-coloring shards.

---

## Verbatim `#print axioms` Audit

```text
'ProtocolC.D4AndE11BudgetInequalitiesRW.certE11ThreeCoverSum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certE11ThreeCoverLtHalf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certCoarseToFineGeneral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certE11CoarseToFine350' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4HalfRadius9K4M' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4HalfRadius12K5M' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4QuarterOut18P13N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4QuarterOut24P17N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4Mismatch6x13Lt256' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4Mismatch7x15Lt148' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4Mismatch148Lt350' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4CauchySchwarz5' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull_checkDomain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull_rwLen_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certD4AndE11BudgetsFull_extract_nat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certDischargeRingCtx_rwLen_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certZeroOrSucc20' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.D4AndE11BudgetInequalitiesRW.certNatLeOrLt18InRing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
