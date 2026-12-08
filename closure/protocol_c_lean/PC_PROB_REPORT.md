# `PC-PROB` Report — `ProtocolC/FiniteProbabilityAndMomentInequalities.lean`

## Overview

`ProtocolC/FiniteProbabilityAndMomentInequalities.lean` ([FiniteProbabilityAndMomentInequalities.lean](ProtocolC/FiniteProbabilityAndMomentInequalities.lean)) is a standalone, **100% constructive pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — zero Mathlib, zero external imports)** formalization of exact integer-cleared finite probability, variance/covariance Cauchy–Schwarz, Markov/Chebyshev/Paley–Zygmund inequalities, `k`-color density sum-of-squares, affine-portfolio positivity, and the exact dyadic 4-tick rounding → `> 3/2^T` oscillation & wild-tail transfer (`B4/B6/C1–C9/D4`).

## Build & Verification Metrics

| Metric | Result |
| --- | --- |
| Source file | [ProtocolC/FiniteProbabilityAndMomentInequalities.lean](ProtocolC/FiniteProbabilityAndMomentInequalities.lean) (`1,049` lines) |
| Toolchain | Lean 4 `v4.30.0-rc2` (`Init` only; zero `import` statements) |
| Direct compile time | `4.51s` (`EXIT=0`, `0` errors, `0` warnings) |
| Exported theorems | `53` proved theorems (`0` `sorry`, `0` `admit`, `0` `native_decide`, `0` custom `axiom`s) |
| Axiom footprint (`#print axioms`) | **100% constructive (`53/53`)**: every theorem `⊆ {propext, Quot.sound}` (**`0` `Classical.choice`**!) |

### Reproducible Build Command (Repo-Relative)

```bash
LEAN_PATH=.lake/build/lib/lean lean -j 1 -R . -o .lake/build/lib/lean/ProtocolC/FiniteProbabilityAndMomentInequalities.olean ProtocolC/FiniteProbabilityAndMomentInequalities.lean
```

```powershell
$env:LEAN_PATH = ".lake\build\lib\lean"
lean -j 1 -R . -o ".lake\build\lib\lean\ProtocolC\FiniteProbabilityAndMomentInequalities.olean" "ProtocolC\FiniteProbabilityAndMomentInequalities.lean"
```

## Formalized Sections & Exported Theorems (`53` Total)

### Helpers (`sumFinI`, `int_mul_self_nonneg`, `intAbs` — `20` Theorems)
- `sumFinI_zero`, `sumFinI_succ`, `sumFinI_congr`, `sumFinI_add`, `sumFinI_sub`, `sumFinI_const`, `sumFinI_mul_left`, `sumFinI_mul_right`, `sumFinI_nonneg`, `sumFinI_le_sumFinI`, `sumFinI_comm`, `exists_pos_of_sumFinI_pos`
- `int_mul_self_nonneg`, `intAbs_nonneg`, `intAbs_neg`, `intAbs_sub_comm`, `intAbs_sq`, `intAbs_triangle`, `intAbs_ge_of_le_sub`, `intAbs_ge_of_sub_le`

### Section 1: Weighted Sums, Lagrange / Cauchy–Schwarz, Variance & Covariance (`16` Theorems)
- `weighted_lagrange_identity`: `2 * ((∑ w_i f_i²) * (∑ w_i g_i²) - (∑ w_i f_i g_i)²) = ∑_i ∑_j w_i w_j (f_i g_j - f_j g_i)²`
- `weighted_cauchy_schwarz`: `(∑ w_i f_i g_i)² ≤ (∑ w_i f_i²) * (∑ w_i g_i²)` for all `w i ≥ 0`
- `wTotal_nonneg`, `wSum_const`, `wSum_linear`
- `wCov_eq_centered_sum`, `wVar_eq_centered_sum_unscaled`, `wVar_eq_centered_sum` (`W * ∑ w_i (W * f_i - wSum w f)² = W² * wVarNum w f`)
- `wVar_lagrange` (`2 * wVarNum w f = ∑_i ∑_j w_i w_j (f_i - f_j)²`), `wVar_nonneg`, `wCov_symm`, `wCov_self`
- `wCov_cauchy_schwarz`: `(wCovNum w f g)² ≤ wVarNum w f * wVarNum w g`
- `weighted_max_witness` (`0 < W → ∃ i, 0 < w i ∧ wSum w f ≤ W * f i`), `weighted_min_witness`

### Section 2: Finite Markov, Chebyshev, Paley–Zygmund & `k`-Color Density (`7` Theorems)
- `finite_markov_int`: `∀ i, 0 ≤ f i → t * (∑_{f i ≥ t} w i) ≤ wSum w f`
- `finite_chebyshev_sharp_int`: `W * t² * (∑_{|W * f i - wSum w f| ≥ W * t} w i) ≤ wVarNum w f`
- `finite_chebyshev_int`: `t² * (∑_{|W * f i - wSum w f| ≥ W * t} w i) ≤ wVarNum w f`
- `finite_paley_zygmund_int`: `(wSum w f)² ≤ (∑_{f i > 0} w i) * (∑ w_i * (f i)²)`
- `finite_paley_zygmund_pos_witness`: `0 < wSum w f → ∃ i, 0 < w i ∧ 0 < f i`
- `k_color_density_sum_sq_int`: `(∑ p c)² ≤ k * ∑ (p c)²`
- `five_color_density_sum_sq_int`: `(∑_{c < 5} p c)² ≤ 5 * ∑_{c < 5} (p c)²`

### Section 3: Finite Affine-Portfolio Positivity & Dual Witnesses (`4` Theorems)
- `portfolio_weighted_pos_implies_exists`: `∀ j, 0 ≤ α j → 0 < ∑ α j * s j → ∃ j, 0 < α j ∧ 0 < s j`
- `portfolio_all_pos_implies_weighted_pos`: `∀ j, 0 ≤ α j → 0 < ∑ α j → (∀ j, 0 < s j) → 0 < ∑ α j * s j`
- `portfolio_all_ge_margin_implies_weighted_ge`, `portfolio_weighted_ge_implies_exists_ge`

### Section 4: Exact Dyadic Rounding & 4-Tick → `≥ 3/2^T` Oscillation Transfer (`6` Theorems)
- `floorTick_bounds`: `0 < Q → floorTick p Q * Q ≤ p < (floorTick p Q + 1) * Q`
- `k_tick_sep_implies_strict_dyadic_diff`: `k ≤ |⌊p/Q⌋ - ⌊q/Q⌋| → (k - 1) * Q < |p - q|`
- `four_tick_sep_implies_three_dyadic_diff`: `4 ≤ |⌊p/Q⌋ - ⌊q/Q⌋| → 3 * Q < |p - q| ∧ 3 * Q ≤ |p - q|`
- `nearest_tick_sep_implies_dyadic_diff`: `|p - t_p * Q| ≤ R ∧ |q - t_q * Q| ≤ R → |t_p - t_q| * Q - 2 * R ≤ |p - q|`
- `oscillation_minus_continuous_forces_wild_tail`: `3 * Q ≤ |p - q| ∧ |p_ord - q_ord| ≤ Q → 2 * Q ≤ |(p - p_ord) - (q - q_ord)| ∧ (Q ≤ |p - p_ord| ∨ Q ≤ |q - q_ord|)`
- `oscillation_minus_strict_continuous_forces_strict_wild_tail` & `four_tick_and_continuous_forces_strict_wild_tail` (strict `> Q` wild tail!)

## Verbatim `#print axioms` Audit (`53/53` Constructive — `0` `Classical.choice`)

```text
'ProtocolC.FiniteProbabilityAndMomentInequalities.sumFinI_zero' does not depend on any axioms
'ProtocolC.FiniteProbabilityAndMomentInequalities.sumFinI_succ' does not depend on any axioms
'ProtocolC.FiniteProbabilityAndMomentInequalities.sumFinI_congr' does not depend on any axioms
'ProtocolC.FiniteProbabilityAndMomentInequalities.sumFinI_add' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.sumFinI_sub' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.sumFinI_const' depends on axioms: [propext]
'ProtocolC.FiniteProbabilityAndMomentInequalities.sumFinI_mul_left' depends on axioms: [propext]
'ProtocolC.FiniteProbabilityAndMomentInequalities.sumFinI_mul_right' depends on axioms: [propext]
'ProtocolC.FiniteProbabilityAndMomentInequalities.sumFinI_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.sumFinI_le_sumFinI' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.sumFinI_comm' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.exists_pos_of_sumFinI_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.int_mul_self_nonneg' depends on axioms: [propext]
'ProtocolC.FiniteProbabilityAndMomentInequalities.intAbs_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.intAbs_neg' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.intAbs_sub_comm' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.intAbs_sq' depends on axioms: [propext]
'ProtocolC.FiniteProbabilityAndMomentInequalities.intAbs_triangle' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.intAbs_ge_of_le_sub' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.intAbs_ge_of_sub_le' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.weighted_lagrange_identity' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.weighted_cauchy_schwarz' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.wTotal_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.wSum_const' depends on axioms: [propext]
'ProtocolC.FiniteProbabilityAndMomentInequalities.wSum_linear' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.wCov_eq_centered_sum' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.wVar_eq_centered_sum_unscaled' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.wVar_eq_centered_sum' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.wVar_lagrange' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.wVar_nonneg' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.wCov_symm' depends on axioms: [propext]
'ProtocolC.FiniteProbabilityAndMomentInequalities.wCov_self' does not depend on any axioms
'ProtocolC.FiniteProbabilityAndMomentInequalities.wCov_cauchy_schwarz' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.weighted_max_witness' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.weighted_min_witness' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.finite_markov_int' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.finite_chebyshev_sharp_int' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.finite_chebyshev_int' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.finite_paley_zygmund_int' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.finite_paley_zygmund_pos_witness' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.k_color_density_sum_sq_int' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.five_color_density_sum_sq_int' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.portfolio_weighted_pos_implies_exists' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.portfolio_all_pos_implies_weighted_pos' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.portfolio_all_ge_margin_implies_weighted_ge' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.portfolio_weighted_ge_implies_exists_ge' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.floorTick_bounds' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.k_tick_sep_implies_strict_dyadic_diff' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.four_tick_sep_implies_three_dyadic_diff' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.nearest_tick_sep_implies_dyadic_diff' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.oscillation_minus_continuous_forces_wild_tail' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.oscillation_minus_strict_continuous_forces_strict_wild_tail' depends on axioms: [propext, Quot.sound]
'ProtocolC.FiniteProbabilityAndMomentInequalities.four_tick_and_continuous_forces_strict_wild_tail' depends on axioms: [propext, Quot.sound]
```
