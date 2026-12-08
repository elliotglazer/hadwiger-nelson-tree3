import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Protocol C — Real-Analytic Standard Theorems (`STD-07`, `STD-10`, `STD-16`, `STD-17`, `STD-24`)

Kernel-verifies the five core real-analytic standard facts used across the Hadwiger–Nelson
analytic tracks in Lean 4 + Mathlib with ZERO `sorry`, ZERO `native_decide`, and ONLY the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **`STD-24` (Machin's Formula & Exact Rational `π` Bracket):**
   * `machin_formula`: `Real.pi / 4 = 4 * Real.arctan (1 / 5) - Real.arctan (1 / 239)`
   * `arctanSum_even_le_arctan` & `arctan_le_arctanSum_odd`: alternating-series truncation
     brackets for `Real.arctan x` (`x ≥ 0`) proved via the Mean Value Theorem
   * `pi_bounds_8_digits`: `3.14159265 < Real.pi ∧ Real.pi < 3.14159266`
2. **`STD-10` & `STD-16` (Dirichlet & Fejér Kernels on `ℝ`):**
   * `dirichletKernel` (`1 + 2 * ∑_{k=1}^N cos(k θ)`) and `fejerKernel`
   * `dirichletKernel_eq_complex_sum`: exact equivalence with `∑_{k=-N}^N e^{i k θ}`
   * `fejer_sum_eq_norm_sq`: `∑_{n=0}^N D_n(θ) = ‖∑_{j=0}^N e^{i j θ}‖^2`
   * `fejer_kernel_nonneg`: `0 ≤ fejerKernel N θ`
   * `fejer_kernel_sin_sq_identity`: `(N + 1) * F_N(θ) * sin(θ/2)^2 = sin((N+1)θ/2)^2`
   * `dirichlet_kernel_zero` (`= 2N + 1`) and `fejer_kernel_zero` (`= N + 1`)
3. **`STD-07` (Bernstein Polynomial Partition of Unity, Moments & `1 / (2s)` Ramp Bound):**
   * `bernstein_nonneg`, `bernstein_sum_eq_one`, `bernstein_first_moment`,
     `bernstein_variance` (`= x (1 - x) / n ≤ 1 / (4 n)`),
     `bernstein_lipschitz_error_sq`, `bernstein_lipschitz_error`, and
     `bernstein_ramp_reserve_bound` (`|B_{s^2} f x - f x| ≤ 1 / (2s)` for `1`-Lipschitz `f`)
4. **`STD-17` (Discrete Finite-Weight Markov & Chebyshev Inequalities):**
   * `discrete_markov_ineq`, `discrete_markov_div`,
     `discrete_chebyshev_ineq`, `discrete_chebyshev_div`
-/

namespace ProtocolC.RealAnalyticSTD

/-! ## Section 1: `STD-24` — Machin's Formula & Exact Rational `π` Bracket -/

/-- **`STD-24` (Machin's Formula):**
    `π / 4 = 4 * arctan (1 / 5) - arctan (1 / 239)`. -/
theorem machin_formula :
    Real.pi / 4 = 4 * Real.arctan (1 / 5 : ℝ) - Real.arctan (1 / 239 : ℝ) := by
  have h1 : Real.arctan (1 / 5 : ℝ) + Real.arctan (1 / 5 : ℝ) = Real.arctan (5 / 12 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h2 : Real.arctan (5 / 12 : ℝ) + Real.arctan (5 / 12 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have h3 : Real.arctan (1 : ℝ) + Real.arctan (1 / 239 : ℝ) = Real.arctan (120 / 119 : ℝ) := by
    rw [Real.arctan_add (by norm_num)]
    congr 1; norm_num
  have hpi : Real.arctan (1 : ℝ) = Real.pi / 4 := Real.arctan_one
  linarith

/-- `n`-term alternating Gregory–Leibniz partial sum for `arctan x`. -/
noncomputable def arctanSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1 : ℝ)

private lemma hasDerivAt_arctanSum (n : ℕ) (x : ℝ) :
    HasDerivAt (arctanSum n) (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k)) x := by
  unfold arctanSum
  have h := HasDerivAt.fun_sum (u := Finset.range n)
    (A := fun k (t : ℝ) => (-1 : ℝ) ^ k * t ^ (2 * k + 1) / (2 * k + 1 : ℝ))
    (A' := fun k => (-1 : ℝ) ^ k * x ^ (2 * k))
    (x := x) ?_
  · exact h
  · intro k _
    have hpow : HasDerivAt (fun t : ℝ => t ^ (2 * k + 1)) (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
      simpa using hasDerivAt_pow (2 * k + 1) x
    have hmul := hpow.const_mul ((-1 : ℝ) ^ k)
    have hdiv := hmul.div_const (2 * (k : ℝ) + 1)
    have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    convert hdiv using 1
    push_cast
    field_simp [hne]

private lemma arctan_deriv_sub_sum (n : ℕ) (x : ℝ) :
    1 / (1 + x ^ 2) - ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) =
      (-1 : ℝ) ^ n * x ^ (2 * n) / (1 + x ^ 2) := by
  have hpos : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hne : (1 + x ^ 2 : ℝ) ≠ 0 := ne_of_gt hpos
  have hgeom : (∑ k ∈ Finset.range n, (-x ^ 2) ^ k) * (-x ^ 2 - 1) = (-x ^ 2) ^ n - 1 :=
    geom_sum_mul (-x ^ 2) n
  have hsum_eq : ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) =
      ∑ k ∈ Finset.range n, (-x ^ 2) ^ k := by
    apply Finset.sum_congr rfl
    intro k _
    calc (-1 : ℝ) ^ k * x ^ (2 * k)
        = (-1 : ℝ) ^ k * (x ^ 2) ^ k := by rw [pow_mul]
      _ = ((-1 : ℝ) * x ^ 2) ^ k := (mul_pow (-1 : ℝ) (x ^ 2) k).symm
      _ = (-x ^ 2) ^ k := by ring
  have hpow_n : (-x ^ 2) ^ n = (-1 : ℝ) ^ n * x ^ (2 * n) := by
    calc (-x ^ 2) ^ n
        = ((-1 : ℝ) * x ^ 2) ^ n := by ring
      _ = (-1 : ℝ) ^ n * (x ^ 2) ^ n := mul_pow (-1 : ℝ) (x ^ 2) n
      _ = (-1 : ℝ) ^ n * x ^ (2 * n) := by rw [← pow_mul]
  rw [hsum_eq, ← hpow_n]
  field_simp [hne]
  linarith

/-- Even partial sums lower-bound `arctan x` for all `x ≥ 0`. -/
theorem arctanSum_even_le_arctan (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    arctanSum (2 * m) x ≤ Real.arctan x := by
  let f : ℝ → ℝ := fun t => Real.arctan t - arctanSum (2 * m) t
  have hderiv : ∀ t : ℝ, HasDerivAt f ((-1 : ℝ) ^ (2 * m) * t ^ (2 * (2 * m)) / (1 + t ^ 2)) t := by
    intro t
    have h := (Real.hasDerivAt_arctan t).sub (hasDerivAt_arctanSum (2 * m) t)
    rwa [arctan_deriv_sub_sum (2 * m) t] at h
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      have h1 : (-1 : ℝ) ^ (2 * m) = 1 := by
        rw [pow_mul]; norm_num
      have hpow : 0 ≤ t ^ (2 * (2 * m)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg t) (2 * m)
      rw [h1, one_mul]
      exact div_nonneg hpow (by positivity)
  have h0 : f 0 = 0 := by
    simp [f, arctanSum]
  have hle : f 0 ≤ f x := hmono Set.self_mem_Ici hx hx
  rw [h0] at hle
  linarith

/-- Odd partial sums upper-bound `arctan x` for all `x ≥ 0`. -/
theorem arctan_le_arctanSum_odd (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.arctan x ≤ arctanSum (2 * m + 1) x := by
  let f : ℝ → ℝ := fun t => arctanSum (2 * m + 1) t - Real.arctan t
  have hderiv : ∀ t : ℝ, HasDerivAt f (t ^ (2 * (2 * m + 1)) / (1 + t ^ 2)) t := by
    intro t
    have h := (hasDerivAt_arctanSum (2 * m + 1) t).sub (Real.hasDerivAt_arctan t)
    have heq : (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * t ^ (2 * k)) - 1 / (1 + t ^ 2) =
        t ^ (2 * (2 * m + 1)) / (1 + t ^ 2) := by
      have hsub := arctan_deriv_sub_sum (2 * m + 1) t
      have hneg1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hneg1, neg_one_mul, neg_div] at hsub
      linarith
    rwa [heq] at h
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt).continuousOn
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      have hpow : 0 ≤ t ^ (2 * (2 * m + 1)) := by
        rw [pow_mul]; exact pow_nonneg (sq_nonneg t) (2 * m + 1)
      exact div_nonneg hpow (by positivity)
  have h0 : f 0 = 0 := by
    simp [f, arctanSum]
  have hle : f 0 ≤ f x := hmono Set.self_mem_Ici hx hx
  rw [h0] at hle
  linarith

/-- **`STD-24` (Exact 8-Digit Rational `π` Bracket):**
    `3.14159265 < Real.pi < 3.14159266`, proved directly from Machin's formula
    and the 6/7-term (at `1/5`) and 2/3-term (at `1/239`) arctan truncation bounds. -/
theorem pi_bounds_8_digits : (3.14159265 : ℝ) < Real.pi ∧ Real.pi < (3.14159266 : ℝ) := by
  have h5_lo : arctanSum 6 (1 / 5 : ℝ) ≤ Real.arctan (1 / 5 : ℝ) :=
    arctanSum_even_le_arctan 3 (by norm_num)
  have h5_hi : Real.arctan (1 / 5 : ℝ) ≤ arctanSum 7 (1 / 5 : ℝ) :=
    arctan_le_arctanSum_odd 3 (by norm_num)
  have h239_lo : arctanSum 2 (1 / 239 : ℝ) ≤ Real.arctan (1 / 239 : ℝ) :=
    arctanSum_even_le_arctan 1 (by norm_num)
  have h239_hi : Real.arctan (1 / 239 : ℝ) ≤ arctanSum 3 (1 / 239 : ℝ) :=
    arctan_le_arctanSum_odd 1 (by norm_num)
  have hmachin := machin_formula
  have hlo_num : (3.14159265 : ℝ) < 4 * (4 * arctanSum 6 (1 / 5 : ℝ) - arctanSum 3 (1 / 239 : ℝ)) := by
    unfold arctanSum
    norm_num [Finset.sum_range_succ]
  have hhi_num : 4 * (4 * arctanSum 7 (1 / 5 : ℝ) - arctanSum 2 (1 / 239 : ℝ)) < (3.14159266 : ℝ) := by
    unfold arctanSum
    norm_num [Finset.sum_range_succ]
  constructor <;> linarith

/-! ## Section 2: `STD-10` & `STD-16` — Dirichlet and Fejér Kernels on `ℝ` -/

/-- The `N`-th Dirichlet kernel `D_N(θ) = 1 + 2 ∑_{k=1}^N cos(k θ)`. -/
noncomputable def dirichletKernel (N : ℕ) (θ : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * θ)

/-- The `N`-th Fejér kernel `F_N(θ) = (1 / (N + 1)) ∑_{n=0}^N D_n(θ)`. -/
noncomputable def fejerKernel (N : ℕ) (θ : ℝ) : ℝ :=
  (1 / (N + 1 : ℝ)) * ∑ n ∈ Finset.range (N + 1), dirichletKernel n θ

/-- Normalization of the Dirichlet kernel at `0`: `D_N(0) = 2 N + 1`. -/
theorem dirichlet_kernel_zero (N : ℕ) : dirichletKernel N 0 = 2 * (N : ℝ) + 1 := by
  unfold dirichletKernel
  simp only [mul_zero, Real.cos_zero, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hsub : N + 1 - 1 = N := Nat.add_sub_cancel N 1
  rw [hsub]
  ring

/-- Normalization of the Fejér kernel at `0`: `F_N(0) = N + 1`. -/
theorem fejer_kernel_zero (N : ℕ) : fejerKernel N 0 = (N : ℝ) + 1 := by
  unfold fejerKernel
  have hsum : ∑ n ∈ Finset.range (N + 1), dirichletKernel n 0 = ((N : ℝ) + 1) ^ 2 := by
    induction N with
    | zero => simp [dirichlet_kernel_zero]
    | succ N ih =>
        rw [Finset.sum_range_succ, ih, dirichlet_kernel_zero]
        push_cast
        ring
  rw [hsum]
  have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]

/-- Exact equivalence of `dirichletKernel N θ` with the symmetric exponential sum
    `(∑_{k=-N}^N exp(i k θ)).re`. -/
theorem dirichletKernel_eq_complex_sum (N : ℕ) (θ : ℝ) :
    dirichletKernel N θ =
      (∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)).re := by
  induction N with
  | zero =>
      simp [dirichletKernel]
  | succ N ih =>
      have hD : dirichletKernel (N + 1) θ =
          dirichletKernel N θ + 2 * Real.cos (((N + 1 : ℕ) : ℝ) * θ) := by
        unfold dirichletKernel
        rw [show Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        ring
      have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert ((N + 1 : ℕ) : ℤ) (insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hD, ih, hIcc]
      have hnot1 : ((N + 1 : ℕ) : ℤ) ∉ insert (-((N + 1 : ℕ) : ℤ)) (Finset.Icc (-(N : ℤ)) (N : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]
        omega
      have hnot2 : (-((N + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
        simp only [Finset.mem_Icc]
        omega
      rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, Complex.add_re, Complex.add_re]
      have hexp_pos : (Complex.exp ((((N + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re =
          Real.cos (((N + 1 : ℕ) : ℝ) * θ) := by
        have hcast : ((((N + 1 : ℕ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
            ((((N + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hcast, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero]
      have hexp_neg : (Complex.exp (((-((N + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I)).re =
          Real.cos (((N + 1 : ℕ) : ℝ) * θ) := by
        have hcast : (((-((N + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (θ : ℂ) * Complex.I) =
            ((-(((N + 1 : ℕ) : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hcast, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
          Complex.I_im, Complex.ofReal_im, mul_zero, mul_one, sub_zero, add_zero, Real.cos_neg]
      rw [hexp_pos, hexp_neg]
      ring

private lemma exp_re_mul_conj_eq_cos (a b : ℝ) :
    (Complex.exp ((a : ℂ) * Complex.I) * starRingEnd ℂ (Complex.exp ((b : ℂ) * Complex.I))).re =
      Real.cos (a - b) := by
  rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.mul_re,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im, Real.cos_sub]
  ring

/-- Exact squared-norm identity for the Fejér sum:
    `∑_{n=0}^N D_n(θ) = ‖∑_{j=0}^N exp(i j θ)‖^2`. -/
theorem fejer_sum_eq_norm_sq (N : ℕ) (θ : ℝ) :
    ∑ n ∈ Finset.range (N + 1), dirichletKernel n θ =
      ‖∑ j ∈ Finset.range (N + 1), Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)‖ ^ 2 := by
  induction N with
  | zero =>
      simp [dirichletKernel]
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      conv_rhs => rw [Finset.sum_range_succ]
      set S : ℂ := ∑ j ∈ Finset.range (N + 1), Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)
      set w : ℂ := Complex.exp (((N + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I)
      have hw_norm : ‖w‖ = 1 := by
        have hcast : (((N + 1 : ℕ) : ℂ) * (θ : ℂ) * Complex.I) =
            ((((N + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [show w = Complex.exp ((((N + 1 : ℕ) : ℝ) * θ : ℝ) * Complex.I) from congrArg Complex.exp hcast]
        exact Complex.norm_exp_ofReal_mul_I _
      have hnorm_add : ‖S + w‖ ^ 2 = ‖S‖ ^ 2 + 2 * (S * starRingEnd ℂ w).re + ‖w‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        rw [Complex.normSq_add]
        simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      rw [hnorm_add, hw_norm, one_pow]
      have hcross : (S * starRingEnd ℂ w).re =
          ∑ k ∈ Finset.Icc 1 (N + 1), Real.cos ((k : ℝ) * θ) := by
        simp only [S, Finset.sum_mul, Complex.re_sum]
        have hterm : ∀ j ∈ Finset.range (N + 1),
            (Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) * starRingEnd ℂ w).re =
              Real.cos (((N + 1 - j : ℕ) : ℝ) * θ) := by
          intro j hj
          have hj_le : j ≤ N + 1 := le_of_lt (Finset.mem_range.mp hj)
          have h1 : (j : ℂ) * (θ : ℂ) * Complex.I = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
          have h2 : w = Complex.exp (((((N + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
            simp only [w]; congr 1; push_cast; ring
          rw [h1, h2, exp_re_mul_conj_eq_cos, ← Real.cos_neg]
          congr 1
          rw [Nat.cast_sub hj_le]
          ring
        rw [Finset.sum_congr rfl hterm]
        refine Finset.sum_bij (fun j _ => N + 1 - j) ?_ ?_ ?_ ?_
        · intro j hj
          have := Finset.mem_range.mp hj
          dsimp only
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · intro j1 hj1 j2 hj2 heq
          have h1 := Finset.mem_range.mp hj1
          have h2 := Finset.mem_range.mp hj2
          dsimp only at heq
          omega
        · intro k hk
          rcases Finset.mem_Icc.mp hk with ⟨hk1, hk2⟩
          refine ⟨N + 1 - k, Finset.mem_range.mpr (by omega), ?_⟩
          dsimp only; omega
        · intro _ _; rfl
      rw [hcross]
      unfold dirichletKernel
      ring

/-- **`STD-16` (Fejér Kernel Nonnegativity):** `0 ≤ F_N(θ)` for every `N : ℕ` and `θ : ℝ`. -/
theorem fejer_kernel_nonneg (N : ℕ) (θ : ℝ) : 0 ≤ fejerKernel N θ := by
  unfold fejerKernel
  rw [fejer_sum_eq_norm_sq]
  positivity

private lemma norm_one_sub_exp_mul_I (α : ℝ) :
    ‖(1 : ℂ) - Complex.exp ((α : ℂ) * Complex.I)‖ ^ 2 = 4 * Real.sin (α / 2) ^ 2 := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have h := Real.cos_two_mul' (α / 2)
    have h2 : 2 * (α / 2) = α := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (α / 2)
    linarith
  have hsc := Real.sin_sq_add_cos_sq α
  nlinarith

/-- **`STD-16` (Exact Squared-Sine Fejér Identity):**
    `(N + 1) * F_N(θ) * sin(θ / 2)^2 = sin((N + 1) θ / 2)^2`. -/
theorem fejer_kernel_sin_sq_identity (N : ℕ) (θ : ℝ) :
    ((N : ℝ) + 1) * fejerKernel N θ * Real.sin (θ / 2) ^ 2 =
      Real.sin (((N : ℝ) + 1) * θ / 2) ^ 2 := by
  unfold fejerKernel
  have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [show ((N : ℝ) + 1) * (1 / ((N : ℝ) + 1) * ∑ n ∈ Finset.range (N + 1), dirichletKernel n θ) =
      ∑ n ∈ Finset.range (N + 1), dirichletKernel n θ by field_simp [hne]]
  rw [fejer_sum_eq_norm_sq]
  set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have hpow : ∀ j : ℕ, Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) = z ^ j := by
    intro j
    simp only [z, ← Complex.exp_nat_mul]
    congr 1; ring
  have hgeom : (∑ j ∈ Finset.range (N + 1), z ^ j) * (1 - z) = 1 - z ^ (N + 1) := by
    have h := geom_sum_mul z (N + 1)
    linear_combination -h
  have hsum_eq : ∑ j ∈ Finset.range (N + 1), Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) =
      ∑ j ∈ Finset.range (N + 1), z ^ j := Finset.sum_congr rfl (fun j _ => hpow j)
  rw [hsum_eq]
  have hnorm_mul : ‖(∑ j ∈ Finset.range (N + 1), z ^ j) * (1 - z)‖ ^ 2 = ‖1 - z ^ (N + 1)‖ ^ 2 := by
    rw [hgeom]
  rw [norm_mul, mul_pow] at hnorm_mul
  have hz1 : ‖1 - z‖ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := norm_one_sub_exp_mul_I θ
  have hzN : ‖1 - z ^ (N + 1)‖ ^ 2 = 4 * Real.sin (((N : ℝ) + 1) * θ / 2) ^ 2 := by
    have hpowN : z ^ (N + 1) = Complex.exp (((((N : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
      simp only [z, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    rw [hpowN]
    exact norm_one_sub_exp_mul_I (((N : ℝ) + 1) * θ)
  rw [hz1, hzN] at hnorm_mul
  linarith

/-! ## Section 3: `STD-07` — Bernstein Basis, Variance & `1 / (2s)` Ramp Reserve Bound -/

/-- The `k`-th Bernstein basis polynomial of degree `n` evaluated at `x`. -/
def bernstein (n k : ℕ) (x : ℝ) : ℝ :=
  (Nat.choose n k : ℝ) * x ^ k * (1 - x) ^ (n - k)

/-- The `n`-th Bernstein operator `B_n f(x) = ∑_{k=0}^n f(k/n) * B_{n,k}(x)`. -/
noncomputable def bernsteinOp (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f ((k : ℝ) / (n : ℝ)) * bernstein n k x

/-- Bernstein basis polynomials are nonnegative on `[0, 1]`. -/
theorem bernstein_nonneg (n k : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ bernstein n k x := by
  unfold bernstein
  have h1x : 0 ≤ 1 - x := by linarith
  positivity

/-- Partition of unity: `∑_{k=0}^n B_{n,k}(x) = 1`. -/
theorem bernstein_sum_eq_one (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), bernstein n k x = 1 := by
  unfold bernstein
  have h := add_pow x (1 - x) n
  have hx : x + (1 - x) = 1 := by ring
  rw [hx, one_pow] at h
  conv_rhs => rw [h]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma bernstein_raw_first_moment (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * bernstein n k x = (n : ℝ) * x := by
  cases n with
  | zero => simp [bernstein]
  | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          ((j + 1 : ℕ) : ℝ) * bernstein (m + 1) (j + 1) x =
            ((m + 1 : ℕ) : ℝ) * x * bernstein m j x := by
        intro j _
        unfold bernstein
        have hchNat : (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j := by
          rw [mul_comm, ← Nat.add_one_mul_choose_eq]
        have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by
          exact_mod_cast hchNat
        have hsub : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
        rw [hsub, pow_succ']
        calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose (m + 1) (j + 1) : ℝ) * (x * x ^ j) * (1 - x) ^ (m - j))
            = (((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ)) * x * x ^ j * (1 - x) ^ (m - j) := by ring
          _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ)) * x * x ^ j * (1 - x) ^ (m - j) := by rw [hch]
          _ = ((m + 1 : ℕ) : ℝ) * x * ((Nat.choose m j : ℝ) * x ^ j * (1 - x) ^ (m - j)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, bernstein_sum_eq_one m x, mul_one]

private lemma bernstein_raw_second_fact_moment (n : ℕ) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (k : ℝ) * ((k : ℝ) - 1) * bernstein n k x =
      (n : ℝ) * ((n : ℝ) - 1) * x ^ 2 := by
  cases n with
  | zero => simp [bernstein]
  | succ m =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          ((j + 1 : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) - 1) * bernstein (m + 1) (j + 1) x =
            ((m + 1 : ℕ) : ℝ) * x * ((j : ℝ) * bernstein m j x) := by
        intro j _
        unfold bernstein
        have hchNat : (j + 1) * Nat.choose (m + 1) (j + 1) = (m + 1) * Nat.choose m j := by
          rw [mul_comm, ← Nat.add_one_mul_choose_eq]
        have hch : ((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ) := by
          exact_mod_cast hchNat
        have hsub : m + 1 - (j + 1) = m - j := Nat.succ_sub_succ m j
        have hj1 : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
        rw [hsub, hj1, pow_succ']
        calc ((j + 1 : ℕ) : ℝ) * (j : ℝ) * ((Nat.choose (m + 1) (j + 1) : ℝ) * (x * x ^ j) * (1 - x) ^ (m - j))
            = (((j + 1 : ℕ) : ℝ) * (Nat.choose (m + 1) (j + 1) : ℝ)) * (j : ℝ) * x * x ^ j * (1 - x) ^ (m - j) := by ring
          _ = (((m + 1 : ℕ) : ℝ) * (Nat.choose m j : ℝ)) * (j : ℝ) * x * x ^ j * (1 - x) ^ (m - j) := by rw [hch]
          _ = ((m + 1 : ℕ) : ℝ) * x * ((j : ℝ) * ((Nat.choose m j : ℝ) * x ^ j * (1 - x) ^ (m - j))) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, bernstein_raw_first_moment m x]
      push_cast
      ring

/-- First moment of the Bernstein basis: `∑_{k=0}^n (k/n) * B_{n,k}(x) = x` for `n ≥ 1`. -/
theorem bernstein_first_moment {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ)) * bernstein n k x = x := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have h1 : ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ)) * bernstein n k x =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.range (n + 1), (k : ℝ) * bernstein n k x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _; ring
  rw [h1, bernstein_raw_first_moment n x]
  field_simp [hnR]

/-- Exact Bernstein variance identity:
    `∑_{k=0}^n (k/n - x)^2 * B_{n,k}(x) = x (1 - x) / n`. -/
theorem bernstein_variance {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ) - x) ^ 2 * bernstein n k x =
      x * (1 - x) / (n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hexpand : ∀ k ∈ Finset.range (n + 1),
      ((k : ℝ) / (n : ℝ) - x) ^ 2 * bernstein n k x =
        (1 / (n : ℝ) ^ 2) * ((k : ℝ) * ((k : ℝ) - 1) * bernstein n k x) +
        ((1 / (n : ℝ) ^ 2 - 2 * x / (n : ℝ)) * ((k : ℝ) * bernstein n k x)) +
        x ^ 2 * bernstein n k x := by
    intro k _
    field_simp [hnR]
    ring
  rw [Finset.sum_congr rfl hexpand, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [bernstein_raw_second_fact_moment n x, bernstein_raw_first_moment n x, bernstein_sum_eq_one n x]
  field_simp [hnR]
  ring

/-- Uniform Bernstein variance upper bound `x (1 - x) / n ≤ 1 / (4 n)`. -/
theorem bernstein_variance_le {n : ℕ} (hn : 0 < n) (x : ℝ) :
    ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ) - x) ^ 2 * bernstein n k x ≤
      1 / (4 * (n : ℝ)) := by
  rw [bernstein_variance hn x]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hquad : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  rw [div_le_div_iff₀ hn_pos (by positivity)]
  nlinarith

/-- Squared error bound for Bernstein approximation of any `L`-Lipschitz function on `[0, 1]`:
    `|B_n f(x) - f(x)|^2 ≤ L^2 / (4 n)`. -/
theorem bernstein_lipschitz_error_sq {n : ℕ} (hn : 0 < n) {f : ℝ → ℝ} {L x : ℝ}
    (_hL : 0 ≤ L) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hlip : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |f u - f v| ≤ L * |u - v|) :
    |bernsteinOp n f x - f x| ^ 2 ≤ L ^ 2 / (4 * (n : ℝ)) := by
  have hdiff : bernsteinOp n f x - f x =
      ∑ k ∈ Finset.range (n + 1), (f ((k : ℝ) / (n : ℝ)) - f x) * bernstein n k x := by
    unfold bernsteinOp
    have hfx : f x = ∑ k ∈ Finset.range (n + 1), f x * bernstein n k x := by
      rw [← Finset.mul_sum, bernstein_sum_eq_one n x, mul_one]
    conv_lhs => rw [hfx]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _; ring
  have hstep1 : |bernsteinOp n f x - f x| ≤
      L * ∑ k ∈ Finset.range (n + 1), |(k : ℝ) / (n : ℝ) - x| * bernstein n k x := by
    rw [hdiff, Finset.mul_sum]
    calc |∑ k ∈ Finset.range (n + 1), (f ((k : ℝ) / (n : ℝ)) - f x) * bernstein n k x|
        ≤ ∑ k ∈ Finset.range (n + 1), |(f ((k : ℝ) / (n : ℝ)) - f x) * bernstein n k x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range (n + 1), L * (|(k : ℝ) / (n : ℝ) - x| * bernstein n k x) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hkn0 : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by positivity
          have hkn1 : (k : ℝ) / (n : ℝ) ≤ 1 := by
            rw [div_le_one (Nat.cast_pos.mpr hn)]
            exact_mod_cast hk_le
          have hb : 0 ≤ bernstein n k x := bernstein_nonneg n k hx0 hx1
          rw [abs_mul, abs_of_nonneg hb, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hlip _ _ hkn0 hkn1 hx0 hx1) hb
  -- Apply Cauchy–Schwarz to `√B_{n,k}(x)` and `|k/n - x| * √B_{n,k}(x)`
  have hcs : (∑ k ∈ Finset.range (n + 1), |(k : ℝ) / (n : ℝ) - x| * bernstein n k x) ^ 2 ≤
      (∑ k ∈ Finset.range (n + 1), bernstein n k x) *
      (∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ) - x) ^ 2 * bernstein n k x) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (n + 1))
      (fun k => Real.sqrt (bernstein n k x))
      (fun k => |(k : ℝ) / (n : ℝ) - x| * Real.sqrt (bernstein n k x))
    have hlhs : ∑ k ∈ Finset.range (n + 1),
        Real.sqrt (bernstein n k x) * (|(k : ℝ) / (n : ℝ) - x| * Real.sqrt (bernstein n k x)) =
        ∑ k ∈ Finset.range (n + 1), |(k : ℝ) / (n : ℝ) - x| * bernstein n k x := by
      apply Finset.sum_congr rfl
      intro k _
      have hb := bernstein_nonneg n k hx0 hx1
      calc Real.sqrt (bernstein n k x) * (|(k : ℝ) / (n : ℝ) - x| * Real.sqrt (bernstein n k x))
          = |(k : ℝ) / (n : ℝ) - x| * (Real.sqrt (bernstein n k x) * Real.sqrt (bernstein n k x)) := by ring
        _ = |(k : ℝ) / (n : ℝ) - x| * bernstein n k x := by rw [Real.mul_self_sqrt hb]
    have hrhs1 : ∑ k ∈ Finset.range (n + 1), Real.sqrt (bernstein n k x) ^ 2 =
        ∑ k ∈ Finset.range (n + 1), bernstein n k x := by
      apply Finset.sum_congr rfl
      intro k _; exact Real.sq_sqrt (bernstein_nonneg n k hx0 hx1)
    have hrhs2 : ∑ k ∈ Finset.range (n + 1),
        (|(k : ℝ) / (n : ℝ) - x| * Real.sqrt (bernstein n k x)) ^ 2 =
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) / (n : ℝ) - x) ^ 2 * bernstein n k x := by
      apply Finset.sum_congr rfl
      intro k _
      rw [mul_pow, sq_abs, Real.sq_sqrt (bernstein_nonneg n k hx0 hx1)]
    rwa [hlhs, hrhs1, hrhs2] at h
  rw [bernstein_sum_eq_one n x, one_mul] at hcs
  have hvar := bernstein_variance_le hn x
  have hsq_sum : (∑ k ∈ Finset.range (n + 1), |(k : ℝ) / (n : ℝ) - x| * bernstein n k x) ^ 2 ≤
      1 / (4 * (n : ℝ)) := le_trans hcs hvar
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (n + 1), |(k : ℝ) / (n : ℝ) - x| * bernstein n k x :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (bernstein_nonneg n k hx0 hx1))
  calc |bernsteinOp n f x - f x| ^ 2
      ≤ (L * ∑ k ∈ Finset.range (n + 1), |(k : ℝ) / (n : ℝ) - x| * bernstein n k x) ^ 2 := by
        exact pow_le_pow_left₀ (abs_nonneg _) hstep1 2
    _ = L ^ 2 * (∑ k ∈ Finset.range (n + 1), |(k : ℝ) / (n : ℝ) - x| * bernstein n k x) ^ 2 := by
        ring
    _ ≤ L ^ 2 * (1 / (4 * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hsq_sum (sq_nonneg L)
    _ = L ^ 2 / (4 * (n : ℝ)) := by ring

/-- **`STD-07` (`1 / (2s)` Lipschitz-Ramp Reserve Bound):**
    For any `1`-Lipschitz ramp `f` on `[0, 1]` and any `s ≥ 1`, Bernstein approximation
    of degree `n ≥ s ^ 2` satisfies `|B_n f(x) - f(x)| ≤ 1 / (2 s)` uniformly on `[0, 1]`. -/
theorem bernstein_ramp_reserve_bound {s n : ℕ} (hs : 0 < s) (hn : s ^ 2 ≤ n)
    {f : ℝ → ℝ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hlip : ∀ u v, 0 ≤ u → u ≤ 1 → 0 ≤ v → v ≤ 1 → |f u - f v| ≤ |u - v|) :
    |bernsteinOp n f x - f x| ≤ 1 / (2 * (s : ℝ)) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.pow_pos hs) hn
  have hsq := bernstein_lipschitz_error_sq hn_pos (L := 1) (by norm_num) hx0 hx1
    (fun u v hu0 hu1 hv0 hv1 => by simpa using hlip u v hu0 hu1 hv0 hv1)
  have hs2_le : ((s : ℝ) ^ 2) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hbound : (1 : ℝ) ^ 2 / (4 * (n : ℝ)) ≤ (1 / (2 * (s : ℝ))) ^ 2 := by
    rw [one_pow, div_pow, one_pow]
    have h4s : (2 * (s : ℝ)) ^ 2 = 4 * (s : ℝ) ^ 2 := by ring
    rw [h4s]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have hle_sq : |bernsteinOp n f x - f x| ^ 2 ≤ (1 / (2 * (s : ℝ))) ^ 2 :=
    le_trans hsq hbound
  have hnn1 : 0 ≤ |bernsteinOp n f x - f x| := abs_nonneg _
  have hnn2 : 0 ≤ 1 / (2 * (s : ℝ)) := by positivity
  nlinarith only [hle_sq, hnn1, hnn2]

/-! ## Section 4: `STD-17` — Discrete Finite-Weight Markov & Chebyshev Inequalities -/

/-- **`STD-17` (Discrete Finite-Weight Markov Inequality, Multiplicative Form):**
    For nonnegative weights `w` and nonnegative observables `X` on `Fin N`,
    `(∑_{X i ≥ t} w i) * t ≤ ∑ i, w i * X i`. -/
theorem discrete_markov_ineq {N : ℕ} (w X : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hX : ∀ i, 0 ≤ X i) {t : ℝ} :
    (∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), w i) * t ≤ ∑ i, w i * X i := by
  rw [Finset.sum_mul]
  calc ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), w i * t
      ≤ ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), w i * X i := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hi).2 (hw i)
    _ ≤ ∑ i ∈ Finset.univ, w i * X i := by
        apply Finset.sum_le_univ_sum_of_nonneg
        intro i
        exact mul_nonneg (hw i) (hX i)

/-- **`STD-17` (Discrete Finite-Weight Markov Inequality, Tail-Bound Form):** -/
theorem discrete_markov_div {N : ℕ} (w X : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hX : ∀ i, 0 ≤ X i) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ Finset.univ.filter (fun i => t ≤ X i), w i ≤ (∑ i, w i * X i) / t := by
  rw [le_div_iff₀ ht]
  exact discrete_markov_ineq w X hw hX

/-- **`STD-17` (Discrete Finite-Weight Chebyshev Inequality, Multiplicative Form):**
    For nonnegative weights `w`, any observable `X : Fin N → ℝ`, center `μ : ℝ`, and `t > 0`,
    `(∑_{|X i - μ| ≥ t} w i) * t^2 ≤ ∑ i, w i * (X i - μ)^2`. -/
theorem discrete_chebyshev_ineq {N : ℕ} (w X : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    (∑ i ∈ Finset.univ.filter (fun i => t ≤ |X i - μ|), w i) * t ^ 2 ≤
      ∑ i, w i * (X i - μ) ^ 2 := by
  have hfilt : Finset.univ.filter (fun i : Fin N => t ≤ |X i - μ|) =
      Finset.univ.filter (fun i : Fin N => t ^ 2 ≤ (X i - μ) ^ 2) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hsq : t ^ 2 ≤ |X i - μ| ^ 2 := pow_le_pow_left₀ (le_of_lt ht) h 2
      rwa [sq_abs] at hsq
    · intro h
      rw [← sq_abs (X i - μ)] at h
      have habs : 0 ≤ |X i - μ| := abs_nonneg _
      nlinarith only [h, ht, habs]
  rw [hfilt]
  exact discrete_markov_ineq w (fun i => (X i - μ) ^ 2) hw (fun i => sq_nonneg _)

/-- **`STD-17` (Discrete Finite-Weight Chebyshev Inequality, Tail-Bound Form):** -/
theorem discrete_chebyshev_div {N : ℕ} (w X : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (μ : ℝ) {t : ℝ} (ht : 0 < t) :
    ∑ i ∈ Finset.univ.filter (fun i => t ≤ |X i - μ|), w i ≤
      (∑ i, w i * (X i - μ) ^ 2) / t ^ 2 := by
  rw [le_div_iff₀ (pow_pos ht 2)]
  exact discrete_chebyshev_ineq w X hw μ ht

end ProtocolC.RealAnalyticSTD
