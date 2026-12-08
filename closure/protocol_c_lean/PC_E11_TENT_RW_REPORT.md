# Protocol C Report: `E11PhysicalTentArithmeticRW` (`CP-E11-TENT-77D0-RW`)

## 1. Executive Summary

`ProtocolC/E11PhysicalTentArithmeticRW.lean` directly supports checkpoint `8bd03b30`'s E11 physical tent decision layer (`77d06a7a`, spanning all 5 `Tree3E11*` Lean modules) in pure `Init` + `ProtocolC` Lean 4 (**zero Mathlib**, standalone `lean.exe -j 1 -o`, peak RSS `472.3 MB < 500 MB`).

It delivers **both**:
1. **34 100%-constructive discrete E11 arithmetic theorems** (`#print axioms ⊆ {propext, Quot.sound}`, zero `Classical.choice`) formalizing dyadic tent addressing (`TentEntry`, `tentAddr`, `tentAddrDecode`, `tentAddr_inj`, `tentAddr_surjective`), the `8bd03b30` precision-`p` exponent schedule (`e3GridDepth`, `e3BigScale`, `e3DenomExp`), strict crossing scaling (`2^e < u * 2^p`), rounding-error absorption & completeness, closed-box halving/splitting pigeonhole & liveness, and kernel verification of all 4 published `8bd03b30` fixture rows (`fixture_8bd03b30_all_four_rows`).
2. **Literal `checkDomain`-passing, zero-shadowing (`noShadowingNNF = true`) `TargetCalculus.RWProof` certificates (`CertRW`)**:
   - **6 universally quantified subtraction-free first-order PA laws** covering strict-order positive multiplication (`certStrictLtMulPosRW`), dyadic crossing scaling (`certCrossingScaleStepRW`), exact & subadditive closed-box split pigeonhole (`certBoxSplitEqRW`, `certBoxSplitSubaddRW`), and rounding-error absorption & completeness (`certErrorAbsorptionRW`, `certErrorCompletenessRW`);
   - **1 conjoined 6-law master certificate** (`certE11TentArithFull`, `rwLen = 1,561,980 < 2^26`, with standard-model soundness `certE11TentArithFull_sound` and direct `Nat` law extraction `certE11TentArithFull_extract_laws`);
   - **4 computable ground `CertRW` generators** (`certEvalTentCrossing`, `certEvalTentCrossingScaled`, `certEvalBoxSplitWitness`, `certEvalErrorAbsorption`) and **6 live kernel benchmarks** (`all_e11_tent_rw_benchmarks_certified`).

---

## 2. Build, Footprint & Hygiene Summary

| Metric | Value |
|---|---|
| Module | `ProtocolC/E11PhysicalTentArithmeticRW.lean` |
| Lines | `2,062` |
| Imports | `ProtocolC.TargetCalculus`, `ProtocolC.RWProofCombinatorLibrary`, `ProtocolC.PASemiringLawsRW`, `ProtocolC.PrimitiveRecursiveEvalRW`, `ProtocolC.DivModPow2AndBitOpsRW` (zero Mathlib) |
| Public Declarations | `56` theorems (`+ 50` private theorems = `106` total), `47` defs, `4` abbrevs, `1` structure (`TentEntry`) |
| Standalone Compile Command | `lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/E11PhysicalTentArithmeticRW.olean ProtocolC/E11PhysicalTentArithmeticRW.lean` |
| Compile Exit / Warnings | `0` exit / `0` errors / `0` warnings |
| Compile Elapsed Time | `15.72 s` |
| Compile Peak RSS | `472.3 MB` (`< 500 MB`) |
| `.olean` Size | `5,982,528` bytes |
| Audit (`#eval rwLen` + `#print axioms` on all 56 public theorems) | `AUDIT_EXIT=0`, `2.08 s`, `268.7 MB` peak RSS, `0` forbidden axioms |
| `sorry` / `admit` / `native_decide` / custom `axiom` | `0` / `0` / `0` / `0` |
| UTF-8 BOM / Hardcoded Local Paths | `0` / `0` |

---

## 3. Exact Correspondence to Checkpoint `8bd03b30` (`77d06a7a`, 5 `Tree3E11*` Modules)

| `8bd03b30` Module | Key `8bd03b30` Declarations | `ProtocolC/E11PhysicalTentArithmeticRW.lean` Counterparts |
|---|---|---|
| `Tree3E11PositiveBoxSplit.lean` | `Entry`, `addr`, `no_overlap`, `addr_inj`, `split_cover`, `child_alive` | `TentEntry`, `tentAddr`, `tentNoOverlap`, `tentAddr_inj`, `box_split_pigeonhole`, `box_split_eq_pigeonhole`, `discrete_child_alive_contra`, **`certBoxSplitEqRW`**, **`certBoxSplitSubaddRW`**, `certEvalBoxSplitWitness` |
| `Tree3E11PositiveScheduledChart.lean` | `advance_alive`, `before_alive`, `phases_alive` | `discreteAdvance`, `discreteBefore`, `discreteAdvance_alive`, `discreteBefore_alive`, `dyadic_midpoint_width_conservation` |
| `Tree3E11FiniteBoxTentTruth.lean` | `query_iff` (`|approx - exact| ≤ eps p ⇒ (∃ p, eps p < approx) ↔ 0 < exact`) | `error_absorption_nat`, `strictCrossing_error_absorption`, `error_completeness_nat`, `exists_crossing_of_pos_mass`, `strictCrossing_of_pos_mass_accurate`, **`certErrorAbsorptionRW`**, **`certErrorCompletenessRW`**, `certEvalErrorAbsorption` |
| `Tree3E11FiniteTentSelectedChart.lean` | `ask`, `Accurate`, `answers`, `phases_eq` | Discrete accuracy-to-decision equivalence (`strictCrossing_error_absorption` + `strictCrossing_of_pos_mass_accurate`) and subtraction-free PA certificates `certErrorAbsorptionRW` / `certErrorCompletenessRW` |
| `Tree3E11WeightedMeanTentQueries.lean` | `address_complete`, `arithmetic` (`2^e < u * 2^p ↔ eps p < u / 2^e`), exponent schedule `d = max(g, p+3)`, `P = max(k, g, face, n+1+2d)`, `e = P + 3d`, `positive-tent-query-fixture.audit.log` (4 rows) | `tentEntrySucc`, `tentAddr_succ`, `tentAddrDecode`, `tentAddr_decode_right`, `tentAddr_decode_left`, `tentAddr_surjective`, `e3GridDepth`, `e3BigScale`, `e3DenomExp` (`_ge_p3`, `_mono_p`, `_ge_5d`, `_gt_p`), `strictCrossing`, `mul_lt_mul_of_pos_right_c`, `lt_of_mul_lt_mul_right_c`, `strictCrossing_scale_one`, `strictCrossing_scale_k`, `strictCrossing_mono_u/p`, `strictCrossing_anti_e`, `strictCrossing_pos_u`, `fixture_8bd03b30_all_four_rows`, **`certStrictLtMulPosRW`**, **`certCrossingScaleStepRW`**, `certEvalTentCrossing`, `certEvalTentCrossingScaled` |

---

## 4. Literal `CertRW` Certificates: Proved Upper Bounds & Live `#eval rwLen`

All certificates below pass `TargetCalculus.checkDomain` with `noShadowingNNF [] [] φ = true`:

### 4A. Universal First-Order PA Certificates

| Certificate | Formula Summary | Proved `rwLen` Upper Bound | Live `#eval rwLen` |
|---|---|---|---|
| `certStrictLtMulPosRW` | `∀ a b c d, a + S(d) = b → ∃ w, a * S(c) + S(w) = b * S(c)` | `< 2^24` (`16,777,216`) | `495,408` |
| `certCrossingScaleStepRW` | `∀ D u P d, D + S(d) = u * P → ∃ w, D * 2 + S(w) = u * (P * 2)` | `< 2^24` (`16,777,216`) | `553,191` |
| `certBoxSplitEqRW` | `∀ v0 v1 v2, v1 + v2 = S(v0) → v1 ≠ 0 ∨ v2 ≠ 0` | `< 2^14` (`16,384`) | `5,559` |
| `certBoxSplitSubaddRW` | `∀ v0 v1 v2 s, S(v0) + s = v1 + v2 → v1 ≠ 0 ∨ v2 ≠ 0` | `< 2^18` (`262,144`) | `19,061` |
| `certErrorAbsorptionRW` | `∀ ap ex er d1 d2, ap + d1 = ex + er → er + S(d2) = ap → ∃ w, 0 + S(w) = ex` | `< 2^22` (`4,194,304`) | `211,270` |
| `certErrorCompletenessRW` | `∀ ap ex er d1 d2, ex + d1 = ap + er → (er + er) + S(d2) = ex → ∃ w, er + S(w) = ap` | `< 2^22` (`4,194,304`) | `269,325` |
| **`certE11TentArithFull`** | Conjunction of all 6 universal E11 tent PA laws | `< 2^26` (`67,108,864`) | **`1,561,980`** |

### 4B. Concrete Ground `CertRW` Benchmarks (`all_e11_tent_rw_benchmarks_certified`)

| Benchmark | Certified Ground Statement | Live `#eval rwLen` |
|---|---|---|
| `bench_tent_crossing_3_2_1` | `2^2 = 4 ∧ 2^1 = 2 ∧ 3 * 2 = 6 ∧ 4 < 6` (`strictCrossing 3 2 1`) | `36,122` |
| `bench_tent_crossing_5_3_1` | `2^3 = 8 ∧ 2^1 = 2 ∧ 5 * 2 = 10 ∧ 8 < 10` (`strictCrossing 5 3 1`) | `60,629` |
| `bench_tent_crossing_scaled_3_2_1` | `strictCrossing 3 2 1 ∧ strictCrossing 3 3 2` | `118,722` |
| `bench_box_split_0_3` | `0 + 3 = 3 ∧ (0 ≠ 0 ∨ 3 ≠ 0)` | `3,691` |
| `bench_box_split_2_5` | `2 + 5 = 7 ∧ (2 ≠ 0 ∨ 5 ≠ 0)` | `7,295` |
| `bench_error_absorption_10_6_8` | `10 ≤ 6 + 8 ∧ 8 < 10 ∧ 0 < 6` | `20,779` |

---

## 5. Verbatim `#print axioms` Audit (All 56 Public Theorems)

- **45 / 56 public theorems** (all 34 Part 1 discrete E11 arithmetic theorems + all 11 `*_noShadowing` theorems) are **100% constructive** (`⊆ {propext, Quot.sound}`, zero `Classical.choice`; `strictCrossing_mono_u` and `fixture_8bd03b30_all_four_rows` depend on no axioms at all).
- **11 / 56 public theorems** (`certE11TentArithFull_*`, `cert*_rwLen_lt`, `all_e11_tent_rw_benchmarks_certified`) depend strictly on `[propext, Classical.choice, Quot.sound]`, with `Classical.choice` inherited solely from upstream `ProtocolC.{RWProofCombinatorLibrary, PASemiringLawsRW, TargetCalculus}` combinators and soundness.
- **0 forbidden axioms** (`sorryAx = 0`, `Lean.ofReduceBool = 0`, `Lean.trustCompiler = 0`, custom axioms `= 0`).

```text
'ProtocolC.E11PhysicalTentArithmeticRW.pow2_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.pow2_mono' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.tentNoOverlap' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.tentAddr_inj' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.tentAddr_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.tentAddr_decode_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.tentAddr_decode_left' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.tentAddr_surjective' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.e3GridDepth_ge_p3' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.e3GridDepth_mono_p' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.e3BigScale_mono_p' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.e3DenomExp_mono_p' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.e3DenomExp_ge_5d' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.e3DenomExp_gt_p' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.mul_lt_mul_of_pos_right_c' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.lt_of_mul_lt_mul_right_c' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.strictCrossing_scale_one' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.strictCrossing_scale_k' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.strictCrossing_mono_u' does not depend on any axioms
'ProtocolC.E11PhysicalTentArithmeticRW.strictCrossing_mono_p' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.strictCrossing_anti_e' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.strictCrossing_pos_u' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.error_absorption_nat' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.strictCrossing_error_absorption' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.error_completeness_nat' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.exists_crossing_of_pos_mass' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.strictCrossing_of_pos_mass_accurate' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.box_split_pigeonhole' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.box_split_eq_pigeonhole' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.discrete_child_alive_contra' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.discreteAdvance_alive' depends on axioms: [propext]
'ProtocolC.E11PhysicalTentArithmeticRW.discreteBefore_alive' depends on axioms: [propext]
'ProtocolC.E11PhysicalTentArithmeticRW.dyadic_midpoint_width_conservation' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.fixture_8bd03b30_all_four_rows' does not depend on any axioms
'ProtocolC.E11PhysicalTentArithmeticRW.strictLtMulPosForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.crossingScaleStepForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.boxSplitEqForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.boxSplitSubaddForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.errorAbsorptionForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.errorCompletenessForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.e11TentArithFullForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.certE11TentArithFull_checkDomain' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.certE11TentArithFull_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.certE11TentArithFull_extract_laws' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.certBoxSplitEqRW_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.certBoxSplitSubaddRW_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.certStrictLtMulPosRW_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.certCrossingScaleStepRW_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.certErrorAbsorptionRW_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.certErrorCompletenessRW_rwLen_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.certE11TentArithFull_rwLen_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.tentCrossingSpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.tentCrossingScaledSpecForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.boxSplitWitnessForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.errorAbsorptionWitnessForm_noShadowing' depends on axioms: [propext, Quot.sound]
'ProtocolC.E11PhysicalTentArithmeticRW.all_e11_tent_rw_benchmarks_certified' depends on axioms: [propext, Classical.choice, Quot.sound]
```
