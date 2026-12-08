import ProtocolC.RealAnalyticSTD
import ProtocolC.RealTrigAndArcsineBoundsSTD
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Protocol C — Chebyshev Polynomial Identities & Quantitative Fejér Approximation (`PC-MATHLIB-FEJER`)

Kernel-verifies real Chebyshev `T_n` / `U_n` trigonometric & product identities,
exact continuous cosine orthogonality & Fejér kernel probability normalization
`(1 / (2 π)) ∫_{-π}^π F_N(θ) dθ = 1`, and an explicit quantitative uniform Fejér
convolution approximation bound for Lipschitz bounded functions in Lean 4 + Mathlib
with ZERO `sorry`, ZERO `native_decide`, and ONLY `[propext, Classical.choice, Quot.sound]`:

1. **Real Chebyshev Polynomials `chebTReal` / `chebUReal` & Trigonometric Identities:**
   * `chebTReal`, `chebUReal`
   * `chebTReal_cos`: `chebTReal n (Real.cos θ) = Real.cos (n * θ)`
   * `chebUReal_cos_mul_sin`: `chebUReal n (Real.cos θ) * Real.sin θ = Real.sin ((n + 1) * θ)`
   * `abs_chebTReal_le_one`: `|x| ≤ 1 → |chebTReal n x| ≤ 1`
   * `chebTReal_mul`: `n ≤ m → 2 * chebTReal m x * chebTReal n x = chebTReal (m + n) x + chebTReal (m - n) x`
2. **Continuous Cosine Orthogonality & Exact Fejér Kernel Normalization (`STD-10` / `STD-16`):**
   * `intervalIntegral_cos_nat_mul`: `1 ≤ k → ∫ θ in (-π)..π, Real.cos (k * θ) = 0`
   * `dirichletKernel_continuous`, `fejerKernel_continuous`
   * `dirichletKernel_integral_eq_two_pi`: `∫ θ in (-π)..π, dirichletKernel N θ = 2 * π`
   * `fejerKernel_integral_eq_two_pi`: `∫ θ in (-π)..π, fejerKernel N θ = 2 * π`
   * `fejerKernel_prob_norm`: `(1 / (2 * π)) * ∫ θ in (-π)..π, fejerKernel N θ = 1`
3. **Quantitative Uniform Fejér Convolution Approximation (`STD-16` / `C1–C9`):**
   * `fejerConv N f x = (1 / (2 * π)) * ∫ θ in (-π)..π, f (x - θ) * fejerKernel N θ`
   * `fejerConv_lipschitz_error_bound`:
     `|fejerConv N f x - f x| ≤ L * δ + 2 * M * π^2 / ((N + 1) * δ^2)`
   * `fejerConv_uniform_convergence_of_lipschitz`:
     explicit `N₀` with `∀ N ≥ N₀, ∀ x, |fejerConv N f x - f x| ≤ ε`
-/

namespace ProtocolC.ChebyshevAndFejerApproxSTD

open ProtocolC.RealAnalyticSTD
open ProtocolC.RealTrigAndArcsineBoundsSTD
open MeasureTheory

/-! ## Section 1: Real Chebyshev Polynomials `chebTReal` / `chebUReal` & Trig Identities -/

/-- Chebyshev polynomial of the first kind `T_n(x)` on `ℝ`. -/
def chebTReal : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebTReal (n + 1) x - chebTReal n x

/-- Chebyshev polynomial of the second kind `U_n(x)` on `ℝ`. -/
def chebUReal : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | n + 2, x => 2 * x * chebUReal (n + 1) x - chebUReal n x

/-- **Exact Chebyshev First-Kind Trigonometric Identity:**
    `chebTReal n (Real.cos θ) = Real.cos (n * θ)` for all `n : ℕ` and `θ : ℝ`. -/
theorem chebTReal_cos : ∀ (n : ℕ) (θ : ℝ),
    chebTReal n (Real.cos θ) = Real.cos ((n : ℝ) * θ)
  | 0, θ => by simp [chebTReal]
  | 1, θ => by simp [chebTReal]
  | n + 2, θ => by
    rw [chebTReal, chebTReal_cos (n + 1) θ, chebTReal_cos n θ]
    set a : ℝ := ((n + 1 : ℕ) : ℝ) * θ
    have hplus : (((n + 2 : ℕ) : ℝ) * θ) = a + θ := by
      dsimp only [a]; push_cast; ring
    have hminus : ((n : ℝ) * θ) = a - θ := by
      dsimp only [a]; push_cast; ring
    rw [hplus, hminus, Real.cos_add, Real.cos_sub]
    ring

/-- **Exact Chebyshev Second-Kind Trigonometric Identity:**
    `chebUReal n (Real.cos θ) * Real.sin θ = Real.sin ((n + 1) * θ)` for all `n : ℕ` and `θ : ℝ`. -/
theorem chebUReal_cos_mul_sin : ∀ (n : ℕ) (θ : ℝ),
    chebUReal n (Real.cos θ) * Real.sin θ = Real.sin (((n + 1 : ℕ) : ℝ) * θ)
  | 0, θ => by simp [chebUReal]
  | 1, θ => by
    simp only [chebUReal]
    have h2 : (((1 + 1 : ℕ) : ℝ) * θ) = 2 * θ := by push_cast; ring
    rw [h2, Real.sin_two_mul]
    ring
  | n + 2, θ => by
    have h1 := chebUReal_cos_mul_sin (n + 1) θ
    have h0 := chebUReal_cos_mul_sin n θ
    rw [chebUReal]
    have hmul :
        (2 * Real.cos θ * chebUReal (n + 1) (Real.cos θ) - chebUReal n (Real.cos θ)) * Real.sin θ =
          2 * Real.cos θ * (chebUReal (n + 1) (Real.cos θ) * Real.sin θ) -
            chebUReal n (Real.cos θ) * Real.sin θ := by ring
    rw [hmul, h1, h0]
    set a : ℝ := ((n + 2 : ℕ) : ℝ) * θ
    have hplus : (((n + 3 : ℕ) : ℝ) * θ) = a + θ := by
      dsimp only [a]; push_cast; ring
    have hminus : (((n + 1 : ℕ) : ℝ) * θ) = a - θ := by
      dsimp only [a]; push_cast; ring
    rw [hplus, hminus, Real.sin_add, Real.sin_sub]
    ring

/-- **Chebyshev Uniform Bound on `[-1, 1]`:**
    For all `x ∈ [-1, 1]` and `n : ℕ`, `|chebTReal n x| ≤ 1`. -/
theorem abs_chebTReal_le_one (n : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |chebTReal n x| ≤ 1 := by
  rcases abs_le.mp hx with ⟨hlo, hhi⟩
  rw [← Real.cos_arccos hlo hhi, chebTReal_cos]
  exact Real.abs_cos_le_one _

/-- **Chebyshev Product-to-Sum Identity (All `x : ℝ`):**
    For all `n ≤ m` and `x : ℝ`,
    `2 * chebTReal m x * chebTReal n x = chebTReal (m + n) x + chebTReal (m - n) x`. -/
theorem chebTReal_mul : ∀ (n m : ℕ) (_hnm : n ≤ m) (x : ℝ),
    2 * chebTReal m x * chebTReal n x = chebTReal (m + n) x + chebTReal (m - n) x
  | 0, m, _, x => by
    simp [chebTReal]
    ring
  | 1, m, hnm, x => by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    simp only [chebTReal]
    ring
  | n + 2, m, hnm, x => by
    have ih1 := chebTReal_mul (n + 1) m (by omega) x
    have ih0 := chebTReal_mul n m (by omega) x
    rw [chebTReal]
    have hstep :
        2 * chebTReal m x * (2 * x * chebTReal (n + 1) x - chebTReal n x) =
          2 * x * (2 * chebTReal m x * chebTReal (n + 1) x) -
            2 * chebTReal m x * chebTReal n x := by ring
    rw [hstep, ih1, ih0]
    have hadd : m + (n + 2) = (m + n) + 2 := by omega
    have hadd1 : m + (n + 1) = (m + n) + 1 := by omega
    have hrec_add :
        chebTReal (m + (n + 2)) x =
          2 * x * chebTReal (m + (n + 1)) x - chebTReal (m + n) x := by
      rw [hadd, hadd1, chebTReal]
    set r := m - (n + 2)
    have hr1 : m - (n + 1) = r + 1 := by omega
    have hr2 : m - n = r + 2 := by omega
    have hrec_sub :
        chebTReal (m - n) x =
          2 * x * chebTReal (m - (n + 1)) x - chebTReal (m - (n + 2)) x := by
      rw [hr2, hr1, chebTReal]
    linarith

/-! ## Section 2: Continuous Cosine Orthogonality & Exact Fejér Normalization (`STD-10` / `STD-16`) -/

/-- **Continuous Cosine Orthogonality (`STD-10`):**
    For every integer harmonic `k ≥ 1`, `∫ θ in (-π)..π, Real.cos (k * θ) = 0`. -/
theorem intervalIntegral_cos_nat_mul {k : ℕ} (hk : 1 ≤ k) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * θ) = 0 := by
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let F : ℝ → ℝ := fun θ => Real.sin ((k : ℝ) * θ) / (k : ℝ)
  have hderiv : ∀ θ : ℝ, HasDerivAt F (Real.cos ((k : ℝ) * θ)) θ := by
    intro θ
    have h1 : HasDerivAt (fun s : ℝ => (k : ℝ) * s) (k : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (k : ℝ)
    have h2 : HasDerivAt (fun s : ℝ => Real.sin ((k : ℝ) * s))
        (Real.cos ((k : ℝ) * θ) * (k : ℝ)) θ :=
      (Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ h1
    have h3 : HasDerivAt F (Real.cos ((k : ℝ) * θ) * (k : ℝ) / (k : ℝ)) θ :=
      h2.div_const (k : ℝ)
    convert h3 using 1
    field_simp [hkR]
  have hint : IntervalIntegrable (fun θ => Real.cos ((k : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) hint]
  dsimp only [F]
  have hpos : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_nat_mul_pi k
  have hneg : Real.sin ((k : ℝ) * -Real.pi) = 0 := by
    rw [mul_neg, Real.sin_neg, hpos, neg_zero]
  rw [hpos, hneg]
  ring

/-- Global continuity of the `N`-th Dirichlet kernel `D_N(θ)`. -/
theorem dirichletKernel_continuous (N : ℕ) : Continuous (dirichletKernel N) := by
  unfold dirichletKernel
  refine continuous_const.add (continuous_const.mul ?_)
  refine continuous_finset_sum (Finset.Icc 1 N) (fun k _ => ?_)
  exact Real.continuous_cos.comp (continuous_const.mul continuous_id)

/-- Global continuity of the `N`-th Fejér kernel `F_N(θ)`. -/
theorem fejerKernel_continuous (N : ℕ) : Continuous (fejerKernel N) := by
  unfold fejerKernel
  refine continuous_const.mul ?_
  exact continuous_finset_sum (Finset.range (N + 1)) (fun n _ => dirichletKernel_continuous n)

/-- **Exact Dirichlet Kernel Integral (`STD-10`):**
    `∫ θ in (-π)..π, dirichletKernel N θ = 2 * π` for every `N : ℕ`. -/
theorem dirichletKernel_integral_eq_two_pi (N : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, dirichletKernel N θ = 2 * Real.pi := by
  unfold dirichletKernel
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (-Real.pi) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hsum_int : ∀ k ∈ Finset.Icc 1 N,
      IntervalIntegrable (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    fun k _ => (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have h2 : IntervalIntegrable
      (fun θ : ℝ => 2 * ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * θ))
      volume (-Real.pi) Real.pi := by
    have hcont : Continuous (fun θ : ℝ => 2 * ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * θ)) :=
      continuous_const.mul
        (continuous_finset_sum _ (fun k _ => Real.continuous_cos.comp (continuous_const.mul continuous_id)))
    exact hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum hsum_int]
  have hzero :
      (∑ k ∈ Finset.Icc 1 N, ∫ θ in (-Real.pi)..Real.pi, Real.cos ((k : ℝ) * θ)) = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    exact intervalIntegral_cos_nat_mul (Finset.mem_Icc.mp hk).1
  rw [hzero, mul_zero, add_zero, smul_eq_mul, mul_one]
  ring

/-- **Exact Fejér Kernel Integral (`STD-16`):**
    `∫ θ in (-π)..π, fejerKernel N θ = 2 * π` for every `N : ℕ`. -/
theorem fejerKernel_integral_eq_two_pi (N : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, fejerKernel N θ = 2 * Real.pi := by
  unfold fejerKernel
  have hsum_int : ∀ n ∈ Finset.range (N + 1),
      IntervalIntegrable (fun θ : ℝ => dirichletKernel n θ) volume (-Real.pi) Real.pi :=
    fun n _ => (dirichletKernel_continuous n).intervalIntegrable _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hsum_int]
  have hsum :
      (∑ n ∈ Finset.range (N + 1), ∫ θ in (-Real.pi)..Real.pi, dirichletKernel n θ) =
        ((N : ℝ) + 1) * (2 * Real.pi) := by
    have hcongr : ∀ n ∈ Finset.range (N + 1),
        (∫ θ in (-Real.pi)..Real.pi, dirichletKernel n θ) = 2 * Real.pi :=
      fun n _ => dirichletKernel_integral_eq_two_pi n
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rfl
  rw [hsum]
  have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]

/-- **Fejér Kernel Probability Normalization (`STD-16`):**
    `(1 / (2 * π)) * ∫ θ in (-π)..π, fejerKernel N θ = 1`. -/
theorem fejerKernel_prob_norm (N : ℕ) :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, fejerKernel N θ = 1 := by
  rw [fejerKernel_integral_eq_two_pi]
  have hne : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)
  field_simp [hne]

/-! ## Section 3: Quantitative Uniform Fejér Convolution Approximation (`STD-16` / `C1–C9`) -/

/-- Continuous Fejér convolution operator:
    `fejerConv N f x = (1 / (2 π)) * ∫_{-π}^π f(x - θ) F_N(θ) dθ`. -/
noncomputable def fejerConv (N : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f (x - θ) * fejerKernel N θ

/-- **Quantitative Uniform Fejér Convolution Error Bound (`STD-16` / `C1–C9`):**
    For any continuous `L`-Lipschitz function `f : ℝ → ℝ` uniformly bounded by `M ≥ 0`,
    every `N : ℕ`, every `δ ∈ (0, π]`, and every `x : ℝ`:
    `|fejerConv N f x - f x| ≤ L * δ + 2 * M * π^2 / ((N + 1) * δ^2)`. -/
theorem fejerConv_lipschitz_error_bound (N : ℕ) {f : ℝ → ℝ} (hf_cont : Continuous f)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (hf_bdd : ∀ t : ℝ, |f t| ≤ M)
    {δ : ℝ} (hδ0 : 0 < δ) (hδpi : δ ≤ Real.pi) (x : ℝ) :
    |fejerConv N f x - f x| ≤
      L * δ + 2 * M * Real.pi ^ 2 / (((N : ℝ) + 1) * δ ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h2pi_pos : 0 < 2 * Real.pi := by linarith
  have hneg_le : -Real.pi ≤ Real.pi := by linarith
  have hF_cont : Continuous (fejerKernel N) := fejerKernel_continuous N
  have hshift_cont : Continuous (fun θ : ℝ => f (x - θ)) :=
    hf_cont.comp (continuous_const.sub continuous_id)
  have hint1 : IntervalIntegrable (fun θ : ℝ => f (x - θ) * fejerKernel N θ)
      volume (-Real.pi) Real.pi :=
    (hshift_cont.mul hF_cont).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ => f x * fejerKernel N θ)
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul hF_cont).intervalIntegrable _ _
  have hdiff_eq :
      fejerConv N f x - f x =
        (1 / (2 * Real.pi)) *
          ∫ θ in (-Real.pi)..Real.pi, (f (x - θ) - f x) * fejerKernel N θ := by
    unfold fejerConv
    have hfx : f x = (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f x * fejerKernel N θ := by
      rw [intervalIntegral.integral_const_mul, fejerKernel_integral_eq_two_pi]
      have hne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
      field_simp [hne]
    conv_lhs => rw [hfx]
    rw [← mul_sub, ← intervalIntegral.integral_sub hint1 hint2]
    congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (div_pos one_pos h2pi_pos)]
  have habs_int :
      |∫ θ in (-Real.pi)..Real.pi, (f (x - θ) - f x) * fejerKernel N θ| ≤
        ∫ θ in (-Real.pi)..Real.pi, |(f (x - θ) - f x) * fejerKernel N θ| :=
    intervalIntegral.abs_integral_le_integral_abs hneg_le
  set tailC : ℝ := 2 * M * Real.pi ^ 2 / (((N : ℝ) + 1) * δ ^ 2)
  have htailC_nn : 0 ≤ tailC := by
    dsimp only [tailC]
    have hN1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM) (sq_nonneg Real.pi))
      (mul_nonneg (le_of_lt hN1) (sq_nonneg δ))
  have hmaj_pt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |(f (x - θ) - f x) * fejerKernel N θ| ≤
        L * δ * fejerKernel N θ + tailC := by
    intro θ hθ
    have hF_nn : 0 ≤ fejerKernel N θ := fejer_kernel_nonneg N θ
    rw [abs_mul, abs_of_nonneg hF_nn]
    by_cases hsmall : |θ| ≤ δ
    · have hlip : |f (x - θ) - f x| ≤ L * δ := by
        have h1 := hf_lip (x - θ) x
        have hsub : (x - θ) - x = -θ := by ring
        rw [hsub, abs_neg] at h1
        exact le_trans h1 (mul_le_mul_of_nonneg_left hsmall hL)
      have hmul := mul_le_mul_of_nonneg_right hlip hF_nn
      linarith
    · push Not at hsmall
      have hθ0 : 0 < |θ| := lt_trans hδ0 hsmall
      have hθpi : |θ| ≤ Real.pi := abs_le.mpr hθ
      have hF_tail : fejerKernel N θ ≤ Real.pi ^ 2 / (((N : ℝ) + 1) * δ ^ 2) := by
        have h1 := fejer_kernel_tail_bound N hθ0 hθpi
        have hδ2_le : δ ^ 2 ≤ θ ^ 2 := by
          have hsq : δ ^ 2 ≤ |θ| ^ 2 := by nlinarith
          rwa [sq_abs] at hsq
        have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have hden_pos : 0 < ((N : ℝ) + 1) * δ ^ 2 := mul_pos hN1_pos (sq_pos_of_pos hδ0)
        have hden_le : ((N : ℝ) + 1) * δ ^ 2 ≤ ((N : ℝ) + 1) * θ ^ 2 :=
          mul_le_mul_of_nonneg_left hδ2_le (le_of_lt hN1_pos)
        have h2 : Real.pi ^ 2 / (((N : ℝ) + 1) * θ ^ 2) ≤
            Real.pi ^ 2 / (((N : ℝ) + 1) * δ ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg Real.pi) hden_pos hden_le
        exact le_trans h1 h2
      have hdiff_bdd : |f (x - θ) - f x| ≤ 2 * M := by
        have htri : |f (x - θ) - f x| ≤ |f (x - θ)| + |f x| := abs_sub _ _
        linarith [hf_bdd (x - θ), hf_bdd x]
      have hprod : |f (x - θ) - f x| * fejerKernel N θ ≤ tailC := by
        dsimp only [tailC]
        calc
          |f (x - θ) - f x| * fejerKernel N θ
              ≤ (2 * M) * (Real.pi ^ 2 / (((N : ℝ) + 1) * δ ^ 2)) :=
                mul_le_mul hdiff_bdd hF_tail hF_nn (by linarith)
          _ = 2 * M * Real.pi ^ 2 / (((N : ℝ) + 1) * δ ^ 2) := by ring
      have hLδF_nn : 0 ≤ L * δ * fejerKernel N θ :=
        mul_nonneg (mul_nonneg hL (le_of_lt hδ0)) hF_nn
      linarith
  have hint_lhs : IntervalIntegrable
      (fun θ : ℝ => |(f (x - θ) - f x) * fejerKernel N θ|) volume (-Real.pi) Real.pi :=
    ((hshift_cont.sub continuous_const).mul hF_cont).abs.intervalIntegrable _ _
  have hint_rhs1 : IntervalIntegrable
      (fun θ : ℝ => L * δ * fejerKernel N θ) volume (-Real.pi) Real.pi :=
    (continuous_const.mul hF_cont).intervalIntegrable _ _
  have hint_rhs2 : IntervalIntegrable (fun _ : ℝ => tailC) volume (-Real.pi) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hint_mono :
      (∫ θ in (-Real.pi)..Real.pi, |(f (x - θ) - f x) * fejerKernel N θ|) ≤
        ∫ θ in (-Real.pi)..Real.pi, (L * δ * fejerKernel N θ + tailC) :=
    intervalIntegral.integral_mono_on hneg_le hint_lhs (hint_rhs1.add hint_rhs2) hmaj_pt
  have hrhs_eval :
      (∫ θ in (-Real.pi)..Real.pi, (L * δ * fejerKernel N θ + tailC)) =
        (2 * Real.pi) * (L * δ + tailC) := by
    rw [intervalIntegral.integral_add hint_rhs1 hint_rhs2,
        intervalIntegral.integral_const_mul, fejerKernel_integral_eq_two_pi,
        intervalIntegral.integral_const, smul_eq_mul]
    ring
  calc
    (1 / (2 * Real.pi)) * |∫ θ in (-Real.pi)..Real.pi, (f (x - θ) - f x) * fejerKernel N θ|
        ≤ (1 / (2 * Real.pi)) *
            ∫ θ in (-Real.pi)..Real.pi, |(f (x - θ) - f x) * fejerKernel N θ| :=
          mul_le_mul_of_nonneg_left habs_int (by positivity)
    _ ≤ (1 / (2 * Real.pi)) *
            ∫ θ in (-Real.pi)..Real.pi, (L * δ * fejerKernel N θ + tailC) :=
          mul_le_mul_of_nonneg_left hint_mono (by positivity)
    _ = (1 / (2 * Real.pi)) * ((2 * Real.pi) * (L * δ + tailC)) := by rw [hrhs_eval]
    _ = L * δ + tailC := by
          have hne : 2 * Real.pi ≠ 0 := ne_of_gt h2pi_pos
          field_simp [hne]

/-- **Quantitative Uniform Fejér Convergence for Bounded Lipschitz Functions (`STD-16`):**
    For every continuous `L`-Lipschitz function `f : ℝ → ℝ` uniformly bounded by `M ≥ 0`
    and every `ε > 0`, there exists `N₀ : ℕ` such that for all `N ≥ N₀` and all `x : ℝ`,
    `|fejerConv N f x - f x| ≤ ε`. -/
theorem fejerConv_uniform_convergence_of_lipschitz {f : ℝ → ℝ} (hf_cont : Continuous f)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (hf_bdd : ∀ t : ℝ, |f t| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : ℝ, |fejerConv N f x - f x| ≤ ε := by
  have hL1_pos : 0 < L + 1 := by linarith
  let δ : ℝ := min Real.pi (ε / (2 * (L + 1)))
  have hδ0 : 0 < δ := lt_min Real.pi_pos (div_pos hε (by linarith))
  have hδpi : δ ≤ Real.pi := min_le_left _ _
  have hδ_le : δ ≤ ε / (2 * (L + 1)) := min_le_right _ _
  have hLδ : L * δ ≤ ε / 2 := by
    calc
      L * δ ≤ L * (ε / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hδ_le hL
      _ ≤ (L + 1) * (ε / (2 * (L + 1))) :=
        mul_le_mul_of_nonneg_right (by linarith) (le_of_lt (div_pos hε (by linarith)))
      _ = ε / 2 := by
        have hne : L + 1 ≠ 0 := ne_of_gt hL1_pos
        field_simp [hne]
  rcases exists_nat_gt (4 * M * Real.pi ^ 2 / (ε * δ ^ 2)) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN x => ?_⟩
  have hbound := fejerConv_lipschitz_error_bound N hf_cont hL hM hf_lip hf_bdd hδ0 hδpi x
  have hN_ge : 4 * M * Real.pi ^ 2 / (ε * δ ^ 2) < (N : ℝ) + 1 := by
    have hNR : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    linarith
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have htail_le : 2 * M * Real.pi ^ 2 / (((N : ℝ) + 1) * δ ^ 2) ≤ ε / 2 := by
    have hmul : 4 * M * Real.pi ^ 2 < ((N : ℝ) + 1) * (ε * δ ^ 2) := by
      rwa [div_lt_iff₀ (mul_pos hε hδ2_pos)] at hN_ge
    rw [div_le_iff₀ (mul_pos hN1_pos hδ2_pos)]
    linarith
  linarith

end ProtocolC.ChebyshevAndFejerApproxSTD
