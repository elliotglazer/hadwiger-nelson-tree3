# `PC-RAT-INTERVAL` Report — `ProtocolC/RationalIntervalArithmetic.lean`

## Overview

`ProtocolC/RationalIntervalArithmetic.lean` ([RationalIntervalArithmetic.lean](ProtocolC/RationalIntervalArithmetic.lean)) is a standalone, **100% constructive pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — zero Mathlib, zero external imports)** formalization of exact rational interval arithmetic, 2D determinant/dot-product sign & margin certification, `10⁻⁸`-width radical enclosures for `√2, √3, √5, √11, √15`, and alternating-series Taylor bracket monotonicity for `cos`, `sin`, and `arcsin`.

## Build & Verification Metrics

| Metric | Result |
| --- | --- |
| Source file | [ProtocolC/RationalIntervalArithmetic.lean](ProtocolC/RationalIntervalArithmetic.lean) (`1,345` lines) |
| Toolchain | Lean 4 `v4.30.0-rc2` (`Init` only; zero `import` statements) |
| Direct compile time | `4.36s` (`EXIT=0`, `0` errors, `0` warnings) |
| Exported theorems | `93` proved theorems (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`s) |
| Axiom footprint (`#print axioms`) | **100% constructive (`93/93`)**: every theorem `⊆ {propext, Quot.sound}` (**`0` `Classical.choice`**; all 5 radical specs depend on **zero axioms**!) |

### Reproducible Build Command (Repo-Relative)

```bash
LEAN_PATH=.lake/build/lib/lean lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/RationalIntervalArithmetic.olean ProtocolC/RationalIntervalArithmetic.lean
```

```powershell
$env:LEAN_PATH = ".lake\build\lib\lean"
lean -j 1 -R . -o ".lake\build\lib\lean\ProtocolC\RationalIntervalArithmetic.olean" "ProtocolC\RationalIntervalArithmetic.lean"
```

## Formalized Sections & Exported Theorems (`93` Total)

### Section 1: Exact Constructive Rationals (`RatQ`) & Ordered Field Algebra (`48` Theorems)
- `RatQ.den_int_pos`, `RatQ.den_int_nonneg`
- Equivalence & ordering: `qEq_refl`, `qEq_symm`, `qEq_trans`, `qLe_refl`, `qLe_antisymm`, `qLe_trans`, `qLe_total`, `qLe_of_qLt`, `qLe_of_qEq`, `qLt_of_qLt_of_qLe`, `qLt_of_qLe_of_qLt`, `qNe_of_qLt`, `qNe_of_qGt`
- Sign characterizations: `qEq_qZero_iff`, `qZero_le_iff`, `qLe_qZero_iff`, `qZero_lt_iff`, `qLt_qZero_iff`
- Min/max lattice laws: `qMin_le_left`, `qMin_le_right`, `le_qMin`, `le_qMax_left`, `le_qMax_right`, `qMax_le`
- Ring & monotonicity laws: `qAdd_comm`, `qAdd_assoc`, `qAdd_zero`, `qAdd_neg_self`, `qAdd_congr_right`, `qSub_self`, `qNeg_neg`, `qMul_comm`, `qMul_assoc`, `qMul_one`, `qMul_zero`, `qAdd_le_add`, `qNeg_le_neg`, `qSub_le_sub`, `qMul_le_mul_of_nonneg_left`, `qMul_le_mul_of_nonneg_right`, `qMul_le_mul_of_nonpos_left`, `qMul_le_mul_of_nonpos_right`, `qZero_le_mul_self`, `qZero_le_qAbs`, `qLe_qAbs`, `qNeg_le_qAbs`

### Section 2: Verified Sound Rational Interval Arithmetic (`13` Theorems)
- Soundness: `inInterval_const`, `inInterval_add`, `inInterval_neg`, `inInterval_sub`, `inInterval_mul` (exact 4-corner min/max), `inInterval_sq` (tight nonneg squaring)
- Width laws: `iWidth_nonneg`, `iWidth_add`, `iWidth_neg`, `iWidth_sub`
- Sign certification: `iPositive_implies_gt_zero`, `iNegative_implies_lt_zero`, `iDisjoint_zero_of_sign`

### Section 3: 2D Rational-Interval Determinant, Dot-Product & Margin Certification (`7` Theorems)
- `det2I_sound`, `dot2I_sound`, `sqNorm2I_sound`
- `det2I_certifies_nonzero`: `qLt qZero (det2I u v).lo ∨ qLt (det2I u v).hi qZero → ∀ p q, InVec2I p u → InVec2I q v → ¬ qEq (det2 p q) qZero`
- `dot2I_certifies_margin`: `qLe c (dot2I u v).lo → ∀ p q, InVec2I p u → InVec2I q v → qLe c (dot2 p q)`
- `dot2I_certifies_abs_margin`: certifies `|dot2 p q| ≥ c` uniformly
- `sqNorm2I_certifies_bounds`

### Section 4: Radical Enclosures (`√2, √3, √5, √11, √15`) & Alternating Taylor Brackets (`25` Theorems)
- **Kernel-certified `10⁻⁸`-width (≤ `10⁻⁷`) radical enclosures (`0` axioms)**:
  - `sqrt2I_spec`: `[141421356 / 10^8, 141421357 / 10^8]`
  - `sqrt3I_spec`: `[173205080 / 10^8, 173205081 / 10^8]`
  - `sqrt5I_spec`: `[223606797 / 10^8, 223606798 / 10^8]`
  - `sqrt11I_spec`: `[331662479 / 10^8, 331662480 / 10^8]`
  - `sqrt15I_spec`: `[387298334 / 10^8, 387298335 / 10^8]`
  - `inInterval_of_sq_bounds`: any `r ≥ 0` with `lo² ≤ r² ≤ hi²` lies in `[lo, hi]`
- **Alternating-series bracket engine**:
  - `altSum_even_succ`, `altSum_odd_succ`, `altSum_even_antitone`, `altSum_odd_monotone`, `altSum_odd_le_even`, `altSum_gap_even_odd`, `altBracket_width`, `altBracket_nested`
- **`cos`, `sin`, and `arcsin` Taylor instantiations**:
  - `fact_pos`, `qPow_nonneg`, `qPow_le_self_of_le_one`
  - `cosTerm_decreasing_on_unit`, `sinTerm_decreasing_on_unit`, `cosTaylor_odd_le_even`, `sinTaylor_odd_le_even` (yielding certified `cosBracket` and `sinBracket` on `[0, 1]`)
  - `evenDoubleFact_pos`, `arcsinTerm_nonneg`, `arcsinTaylor_monotone`, `arcsinTerm_step_le_mul_sq` (`arcsinTerm x (k + 1) ≤ x² * arcsinTerm x k` for `x ≥ 0`)

## Verbatim `#print axioms` Audit (`93/93` Constructive — `0` `Classical.choice`)

```text
'ProtocolC.RationalIntervalArithmetic.RatQ.den_int_pos' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.RatQ.den_int_nonneg' does not depend on any axioms
'ProtocolC.RationalIntervalArithmetic.qEq_refl' does not depend on any axioms
'ProtocolC.RationalIntervalArithmetic.qEq_symm' does not depend on any axioms
'ProtocolC.RationalIntervalArithmetic.qEq_trans' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qLe_refl' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qLe_antisymm' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qLe_trans' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qLe_total' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qLe_of_qLt' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qLe_of_qEq' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qLt_of_qLt_of_qLe' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qLt_of_qLe_of_qLt' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qNe_of_qLt' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qNe_of_qGt' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qEq_qZero_iff' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qZero_le_iff' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qLe_qZero_iff' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qZero_lt_iff' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qLt_qZero_iff' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qMin_le_left' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qMin_le_right' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.le_qMin' does not depend on any axioms
'ProtocolC.RationalIntervalArithmetic.le_qMax_left' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.le_qMax_right' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qMax_le' does not depend on any axioms
'ProtocolC.RationalIntervalArithmetic.qAdd_comm' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qAdd_assoc' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qAdd_zero' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qAdd_neg_self' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qAdd_congr_right' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qSub_self' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qNeg_neg' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qMul_comm' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qMul_assoc' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qMul_one' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qMul_zero' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qAdd_le_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qNeg_le_neg' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qSub_le_sub' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qMul_le_mul_of_nonneg_left' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qMul_le_mul_of_nonneg_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qMul_le_mul_of_nonpos_left' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qMul_le_mul_of_nonpos_right' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qZero_le_mul_self' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.qZero_le_qAbs' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qLe_qAbs' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qNeg_le_qAbs' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.inInterval_const' depends on axioms: [propext]
'ProtocolC.RationalIntervalArithmetic.inInterval_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.inInterval_neg' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.inInterval_sub' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.inInterval_mul' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.inInterval_sq' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.iWidth_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.iWidth_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.iWidth_neg' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.iWidth_sub' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.iPositive_implies_gt_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.iNegative_implies_lt_zero' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.iDisjoint_zero_of_sign' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.det2I_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.dot2I_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.sqNorm2I_sound' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.det2I_certifies_nonzero' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.dot2I_certifies_margin' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.dot2I_certifies_abs_margin' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.sqNorm2I_certifies_bounds' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.sqrt2I_spec' does not depend on any axioms
'ProtocolC.RationalIntervalArithmetic.sqrt3I_spec' does not depend on any axioms
'ProtocolC.RationalIntervalArithmetic.sqrt5I_spec' does not depend on any axioms
'ProtocolC.RationalIntervalArithmetic.sqrt11I_spec' does not depend on any axioms
'ProtocolC.RationalIntervalArithmetic.sqrt15I_spec' does not depend on any axioms
'ProtocolC.RationalIntervalArithmetic.inInterval_of_sq_bounds' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.altSum_even_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.altSum_odd_succ' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.altSum_even_antitone' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.altSum_odd_monotone' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.altSum_odd_le_even' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.altSum_gap_even_odd' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.altBracket_width' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.altBracket_nested' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.fact_pos' does not depend on any axioms
'ProtocolC.RationalIntervalArithmetic.qPow_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.qPow_le_self_of_le_one' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.cosTerm_decreasing_on_unit' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.sinTerm_decreasing_on_unit' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.cosTaylor_odd_le_even' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.sinTaylor_odd_le_even' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.evenDoubleFact_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.arcsinTerm_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.arcsinTaylor_monotone' depends on axioms: [propext, Quot.sound]
'ProtocolC.RationalIntervalArithmetic.arcsinTerm_step_le_mul_sq' depends on axioms: [propext, Quot.sound]
```
