# Protocol C — `PC-MATHLIB-BOCHNER` Verification Report (`ProtocolC/BochnerAndPositiveDefiniteSTD.lean`)

## Build Summary

- **Target:** `lake build ProtocolC.BochnerAndPositiveDefiniteSTD` (single-threaded build from `protocol_c_lean`)
- **Result:** `✔ [2864/2864] Built ProtocolC.BochnerAndPositiveDefiniteSTD (21s)` — `Build completed successfully (2864 jobs).`
- **Total Wall Time:** `28.84s` (exit code `0`)
- **Module Size:** `365` lines, `17` audited exported theorems + `1` definition (`IsPositiveDefinite`)
- **Errors / Warnings in `BochnerAndPositiveDefiniteSTD.lean`:** `0` errors, `0` warnings
- **Proof Hygiene:** `0` code `sorry`, `0` `admit`, `0` code `native_decide`, `0` custom `axiom`, `0` hardcoded paths or leaked workspace strings

---

## Exported Declarations (`namespace ProtocolC.BochnerAndPositiveDefiniteSTD`)

### 1. Positive-Definite Kernels on `EuclideanSpace ℝ (Fin 2)` (`B4` / `C1–C9`)

- `IsPositiveDefinite` — `∀ n x c, 0 ≤ ∑ i, ∑ j, c i * c j * K (x i - x j)`
- `isPositiveDefinite_zero_nonneg` — `0 ≤ K 0`
- `isPositiveDefinite_add` — closure under pointwise addition
- `isPositiveDefinite_smul` — closure under nonnegative scalar multiplication
- `isPositiveDefinite_finset_sum` — closure under finite sums
- `isPositiveDefinite_scale` — closure under radial dilation `v ↦ K (r • v)`
- `isPositiveDefinite_abs_le_zero` — Bochner maximum principle at `0`: for any even positive-definite `K`, `∀ v, |K v| ≤ K 0`

### 2. Bochner Elementary, Schur Product & Circle-Average Positive Definiteness

- `cos_inner_quadForm_eq_sum_sq` — exact sum-of-squares identity `∑ c_i c_j cos ⟪ξ, x_i - x_j⟫ = (∑ c_i cos ⟪ξ, x_i⟫)^2 + (∑ c_i sin ⟪ξ, x_i⟫)^2`
- `cos_inner_isPositiveDefinite` — `IsPositiveDefinite (fun v => Real.cos ⟪ξ, v⟫_ℝ)`
- `circleAvg_isPositiveDefinite` — `0 < N → IsPositiveDefinite (circleAvg N)`
- `radial_cos_mix_isPositiveDefinite` — nonnegative radial mixtures `∑ m, w m * circleAvg N (r m • v)` are positive definite
- `bochner_schur_product_cos` — Schur product closure: `v ↦ Real.cos ⟪ξ, v⟫_ℝ * Real.cos ⟪η, v⟫_ℝ` is positive definite

### 3. Bochner / Delsarte Independence & Chromatic Lower-Bound Engine on `ℝ²`

- `isPositiveDefinite_finset_quadForm` — `0 ≤ ∑ i ∈ I, ∑ j ∈ I, K (x i - x j)` for every `I : Finset (Fin n)`
- `bochner_indep_set_bound` — `(I.card : ℝ) ≤ 1 + K 0 / m` whenever `K (x i - x j) ≤ -m < 0` on distinct pairs in `I`
- `bochner_color_partition_sum_nonneg` — `0 ≤ ∑ a : Fin k, ∑ i ∈ class a, ∑ j ∈ class a, K (x i - x j)`
- `bochner_proper_coloring_intra_class_nonadj` — intra-color pairs of any proper coloring never have `dist = 1`
- `bochner_chromatic_lower_bound` — `(n : ℝ) / (1 + K 0 / m) ≤ (k : ℝ)`
- `bochner_not_k_colorable_of_bound` — contrapositive non-`k`-colorability criterion `(k : ℝ) * (1 + K 0 / m) < n`

---

## Verbatim `#print axioms` Audit

All `17` exported theorems were verified via `lake env lean --stdin` (`AXIOM_EXIT=0`). Every declaration depends **strictly** on `{propext, Classical.choice, Quot.sound}`:

```text
'ProtocolC.BochnerAndPositiveDefiniteSTD.isPositiveDefinite_zero_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.isPositiveDefinite_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.isPositiveDefinite_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.isPositiveDefinite_finset_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.isPositiveDefinite_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.isPositiveDefinite_abs_le_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.cos_inner_quadForm_eq_sum_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.cos_inner_isPositiveDefinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.circleAvg_isPositiveDefinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.radial_cos_mix_isPositiveDefinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.bochner_schur_product_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.isPositiveDefinite_finset_quadForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.bochner_indep_set_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.bochner_color_partition_sum_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.bochner_proper_coloring_intra_class_nonadj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.bochner_chromatic_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.BochnerAndPositiveDefiniteSTD.bochner_not_k_colorable_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
