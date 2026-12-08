# Protocol C — `PC-MATHLIB-FEJER` Verification Report (`ProtocolC/ChebyshevAndFejerApproxSTD.lean`)

## Build Summary

- **Target:** `lake build ProtocolC.ChebyshevAndFejerApproxSTD` (single-threaded build from `protocol_c_lean`)
- **Result:** `✔ [2625/2625] Built ProtocolC.ChebyshevAndFejerApproxSTD (21s)` — `Build completed successfully (2625 jobs).`
- **Total Wall Time:** `28.50s` (exit code `0`, first-try clean build!)
- **Module Size:** `412` lines, `12` audited exported theorems + `3` definitions (`chebTReal`, `chebUReal`, `fejerConv`)
- **Errors / Warnings in `ChebyshevAndFejerApproxSTD.lean`:** `0` errors, `0` warnings
- **Proof Hygiene:** `0` code `sorry`, `0` `admit`, `0` code `native_decide`, `0` custom `axiom`, `0` hardcoded paths or leaked workspace strings

---

## Exported Declarations (`namespace ProtocolC.ChebyshevAndFejerApproxSTD`)

### 1. Real Chebyshev Polynomials `chebTReal` / `chebUReal` & Trigonometric Identities

- `chebTReal`, `chebUReal` — Chebyshev polynomials of the first and second kind on `ℝ`
- `chebTReal_cos` — `chebTReal n (Real.cos θ) = Real.cos ((n : ℝ) * θ)`
- `chebUReal_cos_mul_sin` — `chebUReal n (Real.cos θ) * Real.sin θ = Real.sin (((n + 1 : ℕ) : ℝ) * θ)`
- `abs_chebTReal_le_one` — `|x| ≤ 1 → |chebTReal n x| ≤ 1`
- `chebTReal_mul` — `n ≤ m → 2 * chebTReal m x * chebTReal n x = chebTReal (m + n) x + chebTReal (m - n) x` (holds for ALL `x : ℝ`)

### 2. Continuous Cosine Orthogonality & Exact Fejér Kernel Normalization (`STD-10` / `STD-16`)

- `intervalIntegral_cos_nat_mul` — `1 ≤ k → ∫ θ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * θ) = 0`
- `dirichletKernel_continuous`, `fejerKernel_continuous`
- `dirichletKernel_integral_eq_two_pi` — `∫ θ in (-Real.pi)..Real.pi, dirichletKernel N θ = 2 * Real.pi`
- `fejerKernel_integral_eq_two_pi` — `∫ θ in (-Real.pi)..Real.pi, fejerKernel N θ = 2 * Real.pi`
- `fejerKernel_prob_norm` — `(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, fejerKernel N θ = 1`

### 3. Quantitative Uniform Fejér Convolution Approximation (`STD-16` / `C1–C9`)

- `fejerConv N f x` — `(1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f (x - θ) * fejerKernel N θ`
- `fejerConv_lipschitz_error_bound` — for continuous `L`-Lipschitz `f` uniformly bounded by `M ≥ 0` and any `δ ∈ (0, π]`,
  `|fejerConv N f x - f x| ≤ L * δ + 2 * M * Real.pi ^ 2 / (((N : ℝ) + 1) * δ ^ 2)`
- `fejerConv_uniform_convergence_of_lipschitz` — for every `ε > 0`, explicit `N₀ : ℕ` such that `∀ N ≥ N₀, ∀ x : ℝ, |fejerConv N f x - f x| ≤ ε`

---

## Verbatim `#print axioms` Audit

All `12` exported theorems were verified via `lake env lean --stdin` (`AXIOM_EXIT=0`). Every declaration depends **strictly** on `{propext, Classical.choice, Quot.sound}`:

```text
'ProtocolC.ChebyshevAndFejerApproxSTD.chebTReal_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.ChebyshevAndFejerApproxSTD.chebUReal_cos_mul_sin' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.ChebyshevAndFejerApproxSTD.abs_chebTReal_le_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.ChebyshevAndFejerApproxSTD.chebTReal_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.ChebyshevAndFejerApproxSTD.intervalIntegral_cos_nat_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ChebyshevAndFejerApproxSTD.dirichletKernel_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ChebyshevAndFejerApproxSTD.fejerKernel_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.ChebyshevAndFejerApproxSTD.dirichletKernel_integral_eq_two_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ChebyshevAndFejerApproxSTD.fejerKernel_integral_eq_two_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ChebyshevAndFejerApproxSTD.fejerKernel_prob_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
'ProtocolC.ChebyshevAndFejerApproxSTD.fejerConv_lipschitz_error_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'ProtocolC.ChebyshevAndFejerApproxSTD.fejerConv_uniform_convergence_of_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
