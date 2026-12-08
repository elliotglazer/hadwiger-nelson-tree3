# Protocol C — Fourier, Gram-PSD & Plane Geometry Standard Theorems Report (`PC_FOURIER_GEOM_REPORT.md`)

## Summary

`ProtocolC/FourierAndPlaneGeometrySTD.lean` formally kernel-verifies the six Fourier, Gram-PSD, `S¹` chord geometry, and finite-sample `L²` standard packages (`STD-09`, `STD-11`, `STD-12`, `STD-15`, `STD-18`, `STD-21`) in Lean 4 (`v4.30.0-rc2`) + Mathlib (`5450b53e5ddc75d46418fabb605edbf36bd0beb6`) with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

- **Build Result:** `lake build ProtocolC.FourierAndPlaneGeometrySTD` → `✔ [2428/2428] Built ProtocolC.FourierAndPlaneGeometrySTD (17s)`, `Build completed successfully (2428 jobs).`, exit `0`, wall time `22.95s`
- **Hygiene:** `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` hardcoded paths

## Exported Theorems (`ProtocolC.FourierAndPlaneGeometrySTD`, 19 Core Theorems)

### 1. Discrete Fourier Orthogonality, Inversion & Parseval (`STD-09` / `STD-11`)
- `rootOfUnity N k := Complex.exp (2 * π * I * k / N)` and `dft f k := ∑ j : Fin N, f j * rootOfUnity N (-(j * k))`
- `rootOfUnity_sum_eq`: `∑ j : Fin N, rootOfUnity N (m * j) = if (N : ℤ) ∣ m then N else 0`
- `dft_orthogonality`: `∑ k : Fin N, rootOfUnity N ((j - l) * k) = if j = l then N else 0`
- `dft_inversion`: `∑ k : Fin N, dft f k * rootOfUnity N (j * k) = N * f j`
- `dft_parseval`: `∑ k : Fin N, ‖dft f k‖ ^ 2 = N * ∑ j : Fin N, ‖f j‖ ^ 2`

### 2. Real-Analytic Gram Matrix Positive Semidefiniteness (`B4` / `R2`, `STD-18`)
- `gramMatrix v i j := inner ℝ (v i) (v j)` (general real inner product spaces + specialization to `EuclideanSpace ℝ (Fin d)`)
- `gramMatrix_symm`: `gramMatrix v i j = gramMatrix v j i`
- `gramMatrix_diag_nonneg`: `0 ≤ gramMatrix v i i`
- `gramMatrix_quadForm_eq_norm_sq`: `∑ i, ∑ j, c i * c j * gramMatrix v i j = ‖∑ i, c i • v i‖ ^ 2`
- `gramMatrix_psd`: `0 ≤ ∑ i, ∑ j, c i * c j * gramMatrix v i j`
- `gramMatrix_two_by_two_det_nonneg`: `0 ≤ inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2`
- `euclidean_gramMatrix_psd`: specialization on `EuclideanSpace ℝ (Fin d)`

### 3. Euclidean Plane `S¹` Chord Geometry & 60°-Rotation Separation (`STD-12` / `STD-15` / `STD-21`)
- `unitCirclePt θ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.cos θ, Real.sin θ]`
- `unitCirclePt_norm_eq_one`: `‖unitCirclePt θ‖ = 1`
- `unitCirclePt_dist_sq`: `dist (unitCirclePt θ) (unitCirclePt φ) ^ 2 = 4 * Real.sin ((θ - φ) / 2) ^ 2`
- `unitCirclePt_dist_eq_two_sin_half`: `dist (unitCirclePt θ) (unitCirclePt φ) = 2 * |Real.sin ((θ - φ) / 2)|`
- `unitCirclePt_dist_pi_div_three`: `dist (unitCirclePt θ) (unitCirclePt (θ + Real.pi / 3)) = 1`
- `unitCirclePt_dist_le_arc`: `dist (unitCirclePt θ) (unitCirclePt φ) ≤ |θ - φ|`
- `unitCirclePt_dist_ge_chord_margin`: `|θ - φ| ≤ Real.pi → (2 / Real.pi) * |θ - φ| ≤ dist (unitCirclePt θ) (unitCirclePt φ)` (via Jordan's inequality `Real.mul_le_sin`)

### 4. Finite-Sample `L²` Cauchy–Schwarz, Triangle & Variance Identity (`STD-15`)
- `fin_l2_cauchy_schwarz`: `(∑ i, f i * g i) ^ 2 ≤ (∑ i, f i ^ 2) * (∑ i, g i ^ 2)`
- `fin_l2_triangle`: `Real.sqrt (∑ i, (f i + g i) ^ 2) ≤ Real.sqrt (∑ i, f i ^ 2) + Real.sqrt (∑ i, g i ^ 2)`
- `fin_l2_variance_identity`: `(1 / N) * ∑ i, (f i - μ) ^ 2 = (1 / N) * ∑ i, f i ^ 2 - μ ^ 2`

## Verbatim `#print axioms` Output

```text
'ProtocolC.FourierAndPlaneGeometrySTD.rootOfUnity_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.dft_orthogonality' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.dft_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.dft_parseval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.gramMatrix_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.gramMatrix_diag_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.gramMatrix_quadForm_eq_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.gramMatrix_psd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.gramMatrix_two_by_two_det_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.euclidean_gramMatrix_psd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.unitCirclePt_norm_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.unitCirclePt_dist_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.unitCirclePt_dist_eq_two_sin_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.unitCirclePt_dist_pi_div_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.unitCirclePt_dist_le_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.unitCirclePt_dist_ge_chord_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.fin_l2_cauchy_schwarz' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.fin_l2_triangle' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.FourierAndPlaneGeometrySTD.fin_l2_variance_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
