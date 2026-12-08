# Protocol C — Measure, Correlation & Radial Averaging Standard Theorems Report (`PC_MEAS_RADIAL_REPORT.md`)

## Summary

`ProtocolC/MeasureAndRadialAveragingSTD.lean` formally kernel-verifies the Hadwiger–Nelson 5-color density/correlation foundations, weighted Jensen & probabilistic-method witness extraction, unit-shift zero-correlation & 60° equilateral triangle exclusion, universal rotated/translated Moser-spindle embeddings on `ℝ²`, and quantitative Lipschitz discretization & periodic Riemann-sum bounds (`STD-13`, `STD-14`, `STD-19`, `STD-20`, `STD-22`, `STD-23`) in Lean 4 (`v4.30.0-rc2`) + Mathlib (`5450b53e5ddc75d46418fabb605edbf36bd0beb6`) with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

- **Build Result:** `lake build ProtocolC.MeasureAndRadialAveragingSTD` → `✔ [2862/2862] Built ProtocolC.MeasureAndRadialAveragingSTD (34s)`, `Build completed successfully (2862 jobs).`, exit `0`, wall time `41.79s`
- **Hygiene:** `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` hardcoded paths

## Exported Theorems (`ProtocolC.MeasureAndRadialAveragingSTD`, 14 Core Theorems)

### 1. Weighted Jensen, `L¹ ≤ L²`, & Exact `k`-Color Density Floor (`STD-20` / `STD-23`)
- `weighted_jensen_sq`: `(∑ i, w i * x i) ^ 2 ≤ (∑ i, w i) * (∑ i, w i * x i ^ 2)`
- `color_density_sum_sq_ge_inv`: `0 < k → ∑ c, p c = 1 → 1 / k ≤ ∑ c, p c ^ 2`
- `five_color_density_sum_sq_ge_one_fifth`: `∑ c : Fin 5, p c = 1 → 1 / 5 ≤ ∑ c, p c ^ 2`
- `weighted_average_le_max`: probabilistic-method first-moment witness `∃ i, (∑ w j * f j) / (∑ w j) ≤ f i`
- `five_color_max_density_ge_one_fifth`: `∑ c : Fin 5, p c = 1 → ∃ c : Fin 5, 1 / 5 ≤ p c`

### 2. Proper Coloring Unit-Shift Zero-Correlation & 60° Triangle Exclusion (`B2` / `C1` / `E8`)
- `proper_coloring_unit_shift_ne`: `∀ x θ, c (x + unitCirclePt θ) ≠ c x`
- `proper_coloring_unit_shift_indicator_zero`: `∑ a, 𝟙[c x = a] * 𝟙[c (x + unitCirclePt θ) = a] = 0`
- `proper_coloring_equilateral_three_distinct`: `x`, `x + unitCirclePt θ`, and `x + unitCirclePt (θ + π / 3)` receive 3 pairwise distinct colors under any proper `k`-coloring `c`

### 3. Universal Rotated & Translated Moser-Spindle Family on `ℝ²` (`E11`)
- `moserMotionIso x θ`, `rotatedMoserVert x θ`, `rotatedMoserFinset x θ`
- `rotated_translated_moser_embedding`: for every `x ∈ ℝ²` and `θ ∈ ℝ`, `φ := rotatedMoserVert x θ` is injective with `φ 0 = x`, `φ 1 = x + unitCirclePt θ`, and all 11 Moser-spindle unit-distance edges satisfied in `euclideanUnitDistGraph`
- `no_three_coloring_on_any_rotated_moser`: `E.card = 7 ∧ IsEmpty (G.Coloring (Fin 3)) ∧ Nonempty (G.Coloring (Fin 4)) ∧ G.chromaticNumber = 4` for every `(x, θ)`

### 4. Quantitative Lipschitz Discretization & Periodic Riemann-Sum Invariance (`STD-13/14/19/22`)
- `lipschitz_interval_approx`: `∀ t ∈ [a, b], ∃ i : Fin N, |f t - f (a + i * (b - a) / N)| ≤ L * (b - a) / N`
- `leftRiemannSum`, `rightRiemannSum`
- `lipschitz_riemann_sum_diff_le`: `|rightRiemannSum f a b N - leftRiemannSum f a b N| ≤ L * (b - a) ^ 2 / N`
- `periodic_riemann_sum_shift_eq`: exact grid-shift invariance for any `P`-periodic function `f` and shift `m : ℕ`
- `periodic_left_eq_right_riemannSum`: `rightRiemannSum f a (a + P) N = leftRiemannSum f a (a + P) N`

## Verbatim `#print axioms` Output

```text
'ProtocolC.MeasureAndRadialAveragingSTD.weighted_jensen_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.color_density_sum_sq_ge_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.five_color_density_sum_sq_ge_one_fifth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.weighted_average_le_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.five_color_max_density_ge_one_fifth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.proper_coloring_unit_shift_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.proper_coloring_unit_shift_indicator_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.proper_coloring_equilateral_three_distinct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.rotated_translated_moser_embedding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.no_three_coloring_on_any_rotated_moser' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.lipschitz_interval_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.lipschitz_riemann_sum_diff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.periodic_riemann_sum_shift_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.MeasureAndRadialAveragingSTD.periodic_left_eq_right_riemannSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
