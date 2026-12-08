# Protocol C — `PC-MATHLIB-PARSEVAL` Verification Report (`ProtocolC/ParsevalRiemannLebesgueSTD.lean`)

## Build Summary

- **Target:** `lake build ProtocolC.ParsevalRiemannLebesgueSTD` (single-threaded build from `protocol_c_lean`)
- **Result:** `✔ [2869/2869] Built ProtocolC.ParsevalRiemannLebesgueSTD (20s)` — `Build completed successfully (2869 jobs).`
- **Total Wall Time:** `27.26s` (exit code `0`)
- **Module Size:** `831` lines, `12` audited exported theorems + `1` definition (`trigPoly`)
- **Errors / Warnings in `ParsevalRiemannLebesgueSTD.lean`:** `0` errors, `0` warnings
- **Proof Hygiene:** `0` code `sorry`, `0` `admit`, `0` code `native_decide`, `0` custom `axiom`, `0` hardcoded paths or leaked workspace strings

---

## Exported Declarations (`namespace ProtocolC.ParsevalRiemannLebesgueSTD`)

### 1. Riemann–Lebesgue Lemma on `[-π, π]`

- `fourier_sq_summable` — `Summable (fun k : ℕ => fourierCos f (k + 1) ^ 2 + fourierSin f (k + 1) ^ 2)` for any continuous `f : ℝ → ℝ`
- `riemann_lebesgue_cos` — `Filter.Tendsto (fun k : ℕ => fourierCos f k) Filter.atTop (nhds 0)`
- `riemann_lebesgue_sin` — `Filter.Tendsto (fun k : ℕ => fourierSin f k) Filter.atTop (nhds 0)`

### 2. Exact `L²` Best Trigonometric Approximation Theorem

- `trigPoly N c0 a b θ` — general real trigonometric polynomial of degree `≤ N`
- `integral_residual_mul_trigPoly_eq_zero` — exact `L²[-π, π]` orthogonality of `f - S_N f` to every degree-`N` trigonometric polynomial
- `l2_pythagoras_trigPoly` — `∫ (f - T)^2 = ∫ (f - S_N f)^2 + ∫ (S_N f - T)^2`
- `l2_best_approx_trigPoly` — `∫ (f - S_N f)^2 ≤ ∫ (f - T)^2` over all degree-`N` trigonometric polynomials `T`

### 3. Exact Fejér–Fourier Cesàro Identity

- `fejerKernel_eq_cesaro_cos` — `fejerKernel N θ = 1 + 2 * ∑ k ∈ Finset.Icc 1 N, (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * θ)`
- `fejerConv_eq_cesaro_trigPoly` — for any `2π`-periodic continuous `f`, `fejerConv N f x` equals the exact degree-`N` Cesàro trigonometric polynomial `a₀ + ∑_{k=1}^N (1 - k / (N + 1)) (a_k cos(k x) + b_k sin(k x))`

### 4. Continuous Parseval's Identity & Fourier Uniqueness for Periodic Lipschitz Functions

- `periodic_continuous_bounded` — every `2π`-periodic continuous `f : ℝ → ℝ` is uniformly bounded on `ℝ`
- `fourierPartialSum_l2_tendsto` — `Filter.Tendsto (fun N => ∫ θ in (-π)..π, (f θ - fourierPartialSum N f θ)^2) atTop (nhds 0)`
- `parseval_identity_periodic_lipschitz` — `Filter.Tendsto (fun N => fourierA0 f ^ 2 + (1 / 2) * ∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2)) atTop (nhds ((1 / (2 * π)) * ∫ θ in (-π)..π, f θ ^ 2))`
- `fourier_uniqueness_periodic_lipschitz` — vanishing of all Fourier coefficients of a `2π`-periodic `L`-Lipschitz `f` implies `∀ x, f x = 0`

---

## Verbatim `#print axioms` Audit

All `12` exported theorems were verified via `lake env lean --stdin` (`AXIOM_EXIT=0`). Every declaration depends **strictly** on `{propext, Classical.choice, Quot.sound}`:

```text
'ProtocolC.ParsevalRiemannLebesgueSTD.fourier_sq_summable' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.ParsevalRiemannLebesgueSTD.riemann_lebesgue_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.ParsevalRiemannLebesgueSTD.riemann_lebesgue_sin' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.ParsevalRiemannLebesgueSTD.integral_residual_mul_trigPoly_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ParsevalRiemannLebesgueSTD.l2_pythagoras_trigPoly' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.ParsevalRiemannLebesgueSTD.l2_best_approx_trigPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ParsevalRiemannLebesgueSTD.fejerKernel_eq_cesaro_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ParsevalRiemannLebesgueSTD.fejerConv_eq_cesaro_trigPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ParsevalRiemannLebesgueSTD.periodic_continuous_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ParsevalRiemannLebesgueSTD.fourierPartialSum_l2_tendsto' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ParsevalRiemannLebesgueSTD.parseval_identity_periodic_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ParsevalRiemannLebesgueSTD.fourier_uniqueness_periodic_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
