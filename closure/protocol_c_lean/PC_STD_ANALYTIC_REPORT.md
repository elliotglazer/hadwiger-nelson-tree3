# Protocol C — Real-Analytic Standard Theorems Report (`PC_STD_ANALYTIC_REPORT.md`)

## Summary

`ProtocolC/RealAnalyticSTD.lean` formally kernel-verifies all five real-analytic standard theorem packages (`STD-07`, `STD-10`, `STD-16`, `STD-17`, `STD-24`) in Lean 4 (`v4.30.0-rc2`) + Mathlib (`5450b53e5ddc75d46418fabb605edbf36bd0beb6`) with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

- **Build Result:** `lake build ProtocolC.RealAnalyticSTD` → `✔ [2170/2170] Built ProtocolC.RealAnalyticSTD (17s)`, `Build completed successfully (2170 jobs).`, exit `0`, wall time `23.04s`
- **Hygiene:** `0` errors, `0` warnings, `0` `sorry`, `0` `admit`, `0` `native_decide`, `0` `Lean.ofReduceBool`, `0` hardcoded paths

## Discharged Real-Analytic Standard Facts (`ProtocolC.RealAnalyticSTD`)

### 1. `STD-24`: Machin's Formula & Exact 8-Digit Rational `π` Bracket
- `machin_formula`: `Real.pi / 4 = 4 * Real.arctan (1 / 5 : ℝ) - Real.arctan (1 / 239 : ℝ)`
- `arctanSum_even_le_arctan` & `arctan_le_arctanSum_odd`: Mean Value Theorem proof that even/odd partial sums of the alternating Gregory–Leibniz series lower/upper-bound `Real.arctan x` for all `x ≥ 0`
- `pi_bounds_8_digits`: `(3.14159265 : ℝ) < Real.pi ∧ Real.pi < (3.14159266 : ℝ)`

### 2. `STD-10` & `STD-16`: Dirichlet & Fejér Kernels on `ℝ`
- `dirichletKernel N θ := 1 + 2 * ∑ k ∈ Finset.Icc 1 N, Real.cos (k * θ)` and `fejerKernel N θ := (1 / (N + 1)) * ∑ n ∈ Finset.range (N + 1), dirichletKernel n θ`
- `dirichlet_kernel_zero`: `dirichletKernel N 0 = 2 * N + 1`
- `fejer_kernel_zero`: `fejerKernel N 0 = N + 1`
- `dirichletKernel_eq_complex_sum`: `dirichletKernel N θ = (∑ k ∈ Finset.Icc (-N : ℤ) N, Complex.exp (k * θ * I)).re`
- `fejer_sum_eq_norm_sq`: `∑ n ∈ Finset.range (N + 1), dirichletKernel n θ = ‖∑ j ∈ Finset.range (N + 1), Complex.exp (j * θ * I)‖ ^ 2`
- `fejer_kernel_nonneg`: `0 ≤ fejerKernel N θ`
- `fejer_kernel_sin_sq_identity`: `(N + 1) * fejerKernel N θ * Real.sin (θ / 2) ^ 2 = Real.sin ((N + 1) * θ / 2) ^ 2`

### 3. `STD-07`: Bernstein Polynomial Partition of Unity, Variance & `1 / (2s)` Ramp Reserve Bound
- `bernstein n k x := (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)` and `bernsteinOp n f x`
- `bernstein_nonneg`: `0 ≤ x ≤ 1 → 0 ≤ bernstein n k x`
- `bernstein_sum_eq_one`: `∑ k ∈ Finset.range (n + 1), bernstein n k x = 1`
- `bernstein_first_moment`: `0 < n → ∑ k ∈ Finset.range (n + 1), (k / n) * bernstein n k x = x`
- `bernstein_variance`: `0 < n → ∑ k ∈ Finset.range (n + 1), (k / n - x) ^ 2 * bernstein n k x = x * (1 - x) / n`
- `bernstein_variance_le`: `0 < n → ∑ k ∈ Finset.range (n + 1), (k / n - x) ^ 2 * bernstein n k x ≤ 1 / (4 * n)`
- `bernstein_lipschitz_error_sq`: `|bernsteinOp n f x - f x| ^ 2 ≤ L ^ 2 / (4 * n)` for `L`-Lipschitz `f` on `[0, 1]`
- `bernstein_ramp_reserve_bound`: for `0 < s`, `s ^ 2 ≤ n`, and `1`-Lipschitz `f` on `[0, 1]`, `|bernsteinOp n f x - f x| ≤ 1 / (2 * s)`

### 4. `STD-17`: Discrete Finite-Weight Markov & Chebyshev Inequalities
- `discrete_markov_ineq`: `(∑_{t ≤ X i} w i) * t ≤ ∑ i, w i * X i`
- `discrete_markov_div`: `0 < t → ∑_{t ≤ X i} w i ≤ (∑ i, w i * X i) / t`
- `discrete_chebyshev_ineq`: `0 < t → (∑_{t ≤ |X i - μ|} w i) * t ^ 2 ≤ ∑ i, w i * (X i - μ) ^ 2`
- `discrete_chebyshev_div`: `0 < t → ∑_{t ≤ |X i - μ|} w i ≤ (∑ i, w i * (X i - μ) ^ 2) / t ^ 2`

## Verbatim `#print axioms` Output

```text
'ProtocolC.RealAnalyticSTD.machin_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.arctanSum_even_le_arctan' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.arctan_le_arctanSum_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.pi_bounds_8_digits' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.dirichlet_kernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.fejer_kernel_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.dirichletKernel_eq_complex_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.fejer_sum_eq_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.fejer_kernel_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.fejer_kernel_sin_sq_identity' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.bernstein_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.bernstein_sum_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.bernstein_first_moment' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.bernstein_variance' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.bernstein_variance_le' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.bernstein_lipschitz_error_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.bernstein_ramp_reserve_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.discrete_markov_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.discrete_markov_div' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.discrete_chebyshev_ineq' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.RealAnalyticSTD.discrete_chebyshev_div' depends on axioms: [propext, Classical.choice, Quot.sound]
```
