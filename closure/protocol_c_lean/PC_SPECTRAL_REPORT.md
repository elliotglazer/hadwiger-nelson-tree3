# Protocol C — Spectral Bessel/Circle Averages & Hoffman Ratio Bound Report (`PC_SPECTRAL_REPORT.md`)

## Summary

`ProtocolC/SpectralBesselAndCircleAverageSTD.lean` formally kernel-verifies discrete `N`-point circle averages (Riemann approximants to `J_0(‖ξ‖)`), hexagonal 6-point spectral negativity witnesses (`-1/3` and `-1/2`), Hoffman's spectral independence & chromatic ratio bounds for symmetric `d`-regular graphs, and the exact Cayley-graph Fourier diagonalization on `ℤ / nℤ` connecting `dft_parseval` directly to Hoffman's bound, in Lean 4 (`v4.30.0-rc2`) + Mathlib (`5450b53e5ddc75d46418fabb605edbf36bd0beb6`) with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

- **Build Result:** `lake build ProtocolC.SpectralBesselAndCircleAverageSTD` → `✔ [2863/2863] Built ProtocolC.SpectralBesselAndCircleAverageSTD (22s)`, `Build completed successfully (2863 jobs).`, exit `0`, wall time `29.01s`
- **Hygiene:** `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` hardcoded paths

## Exported Theorems (`ProtocolC.SpectralBesselAndCircleAverageSTD`, 16 Core Theorems)

### 1. Discrete `N`-Point Circle Average (`circleAvg`)
- `circleAvg_zero`: `0 < N → circleAvg N 0 = 1`
- `circleAvg_neg`: `circleAvg N (-ξ) = circleAvg N ξ`
- `abs_circleAvg_le_one`: `0 < N → |circleAvg N ξ| ≤ 1`
- `circleAvg_eq_real_dft_sum`: equivalence with `(1 / N) * (∑ exp(i ⟪ξ, u_k⟫)).re`

### 2. Hexagonal `6`-Point Circle Average & Spectral Negativity (`C1` / `B4`)
- `circleAvg_six_closed_form`: `circleAvg 6 ξ = (cos (ξ 0) + cos (ξ 0 / 2 + √3 * ξ 1 / 2) + cos (-(ξ 0) / 2 + √3 * ξ 1 / 2)) / 3`
- `circleAvg_six_pi_zero`: `circleAvg 6 (WithLp.toLp 2 ![Real.pi, 0]) = -1 / 3`
- `circleAvg_six_four_pi_div_three`: `circleAvg 6 (WithLp.toLp 2 ![4 * Real.pi / 3, 0]) = -1 / 2`

### 3. Spectral Hoffman Ratio & Chromatic Lower Bounds (`B4` / `C1–C9`)
- `indep_set_quad_form_zero`: quadratic form vanishes on independent-set indicators
- `quad_form_decomp_ortho`: orthogonal decomposition `v^T A v = d * n * α^2 + w^T A w` on `w ⊥ 1`
- `hoffman_ratio_bound`: `(I.card : ℝ) / n ≤ (-lam) / (d - lam)`
- `hoffman_chromatic_lower_bound`: `1 + d / (-lam) ≤ (k : ℝ)`

### 4. Cayley-Graph Fourier Eigenvalue Formula on `ℤ / nℤ` via `dft_parseval`
- `dft_inner_product`: polarized Plancherel `∑ k, dft f k * conj (dft g k) = n * ∑ j, f j * conj (g j)`
- `cayley_quad_form_eq_fourier`: `n * (w^T A_S w) = ∑ k, ‖dft w k‖^2 * cayleyEig S k`
- `cayley_rayleigh_lower_bound`: Rayleigh lower bound on `w ⊥ 1` via `dft_parseval`
- `cayley_hoffman_ratio_bound`: `(I.card : ℝ) / n ≤ (-lam) / (|S| - lam)` for `Cay(ℤ / nℤ, S)`
- `cayley_hoffman_chromatic_lower_bound`: `1 + |S| / (-lam) ≤ (k : ℝ)` for `Cay(ℤ / nℤ, S)`

## Verbatim `#print axioms` Output

```text
'ProtocolC.SpectralBesselAndCircleAverageSTD.circleAvg_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.circleAvg_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.abs_circleAvg_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.circleAvg_eq_real_dft_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.circleAvg_six_closed_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.circleAvg_six_pi_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.circleAvg_six_four_pi_div_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.indep_set_quad_form_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.quad_form_decomp_ortho' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.hoffman_ratio_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.hoffman_chromatic_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.dft_inner_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.cayley_quad_form_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.cayley_rayleigh_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.cayley_hoffman_ratio_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.SpectralBesselAndCircleAverageSTD.cayley_hoffman_chromatic_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
