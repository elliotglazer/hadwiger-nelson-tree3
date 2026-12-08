import ProtocolC.ChebyshevAndFejerApproxSTD
import ProtocolC.BesselInequalityAndGridRecoverySTD
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Protocol C — Riemann–Lebesgue Lemma, `L²` Best Approximation, Parseval's Identity & Uniqueness

Completes the continuous `L²[-π, π]` harmonic-analysis trilogy on top of
`ChebyshevAndFejerApproxSTD` and `BesselInequalityAndGridRecoverySTD` in Lean 4 + Mathlib
with ZERO `sorry`, ZERO `native_decide`, and ONLY `[propext, Classical.choice, Quot.sound]`:

1. **Riemann–Lebesgue Lemma on `[-π, π]` (from `bessel_inequality_continuous`):**
   * `fourier_sq_summable`
   * `riemann_lebesgue_cos`, `riemann_lebesgue_sin`
2. **Exact `L²` Best Trigonometric Approximation Theorem:**
   * `trigPoly`
   * `integral_residual_mul_trigPoly_eq_zero`
   * `l2_pythagoras_trigPoly`, `l2_best_approx_trigPoly`
3. **Exact Fejér–Fourier Identity (`fejerConv N f` as Cesàro Average):**
   * `fejerKernel_eq_cesaro_cos`
   * `fejerConv_eq_cesaro_trigPoly`
4. **Continuous Parseval's Identity & Fourier Uniqueness for Periodic Lipschitz Functions:**
   * `periodic_continuous_bounded`
   * `fourierPartialSum_l2_tendsto`
   * `parseval_identity_periodic_lipschitz`
   * `fourier_uniqueness_periodic_lipschitz`
-/

namespace ProtocolC.ParsevalRiemannLebesgueSTD

open ProtocolC.RealAnalyticSTD
open ProtocolC.ChebyshevAndFejerApproxSTD
open ProtocolC.BesselInequalityAndGridRecoverySTD
open MeasureTheory

/-! ## Section 1: Riemann–Lebesgue Lemma on `[-π, π]` -/

private lemma sum_range_shift_eq_sum_Icc (g : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, g (k + 1) = ∑ k ∈ Finset.Icc 1 N, g k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot]
    ring

/-- **Square-Summability of Continuous Fourier Coefficients (via Bessel's Inequality):**
    For any continuous `f : ℝ → ℝ`, `∑_{k≥1} (a_k(f)^2 + b_k(f)^2)` converges. -/
theorem fourier_sq_summable {f : ℝ → ℝ} (hf : Continuous f) :
    Summable (fun k : ℕ => fourierCos f (k + 1) ^ 2 + fourierSin f (k + 1) ^ 2) := by
  apply summable_of_sum_range_le
    (c := 2 * ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ ^ 2))
  · intro k
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro N
    rw [sum_range_shift_eq_sum_Icc (fun k => fourierCos f k ^ 2 + fourierSin f k ^ 2) N]
    have hb := bessel_inequality_continuous N hf
    have ha0 : 0 ≤ fourierA0 f ^ 2 := sq_nonneg _
    linarith

/-- **Riemann–Lebesgue Lemma (Cosine Coefficients):**
    For any continuous `f : ℝ → ℝ`, `fourierCos f k → 0` as `k → ∞`. -/
theorem riemann_lebesgue_cos {f : ℝ → ℝ} (hf : Continuous f) :
    Filter.Tendsto (fun k : ℕ => fourierCos f k) Filter.atTop (nhds 0) := by
  have hzero := (fourier_sq_summable hf).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  rcases hzero (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
  refine ⟨N + 1, fun m hm => ?_⟩
  have hlt := hN (m - 1) (by omega)
  have hm_eq : m - 1 + 1 = m := by omega
  rw [hm_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hlt
  rw [Real.dist_eq, sub_zero]
  have hsq : |fourierCos f m| ^ 2 < ε ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (fourierSin f m)]
  nlinarith [abs_nonneg (fourierCos f m)]

/-- **Riemann–Lebesgue Lemma (Sine Coefficients):**
    For any continuous `f : ℝ → ℝ`, `fourierSin f k → 0` as `k → ∞`. -/
theorem riemann_lebesgue_sin {f : ℝ → ℝ} (hf : Continuous f) :
    Filter.Tendsto (fun k : ℕ => fourierSin f k) Filter.atTop (nhds 0) := by
  have hzero := (fourier_sq_summable hf).tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at hzero ⊢
  intro ε hε
  rcases hzero (ε ^ 2) (sq_pos_of_pos hε) with ⟨N, hN⟩
  refine ⟨N + 1, fun m hm => ?_⟩
  have hlt := hN (m - 1) (by omega)
  have hm_eq : m - 1 + 1 = m := by omega
  rw [hm_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hlt
  rw [Real.dist_eq, sub_zero]
  have hsq : |fourierSin f m| ^ 2 < ε ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (fourierCos f m)]
  nlinarith [abs_nonneg (fourierSin f m)]

/-! ## Section 2: Exact `L²` Best Trigonometric Approximation Theorem -/

/-- General real trigonometric polynomial of degree `≤ N`. -/
noncomputable def trigPoly (N : ℕ) (c0 : ℝ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  c0 + ∑ k ∈ Finset.Icc 1 N, (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))

private lemma trigPoly_continuous (N : ℕ) (c0 : ℝ) (a b : ℕ → ℝ) :
    Continuous (trigPoly N c0 a b) := by
  unfold trigPoly
  refine continuous_const.add (continuous_finset_sum _ (fun k _ => ?_))
  exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

private lemma integral_residual_eq_zero (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ θ in (-Real.pi)..Real.pi, (f θ - fourierPartialSum N f θ) = 0 := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hP_cont : Continuous (fourierPartialSum N f) :=
    trigPoly_continuous N (fourierA0 f) (fourierCos f) (fourierSin f)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hP_cont.intervalIntegrable _ _)]
  have hS : ∫ θ in (-Real.pi)..Real.pi, fourierPartialSum N f θ =
      ∫ θ in (-Real.pi)..Real.pi, f θ := by
    unfold fourierPartialSum
    have hi0 : IntervalIntegrable (fun _ : ℝ => fourierA0 f) volume (-Real.pi) Real.pi :=
      continuous_const.intervalIntegrable _ _
    have hik : ∀ k ∈ Finset.Icc 1 N,
        IntervalIntegrable
          (fun θ : ℝ => fourierCos f k * Real.cos ((k : ℝ) * θ) + fourierSin f k * Real.sin ((k : ℝ) * θ))
          volume (-Real.pi) Real.pi := fun k _ =>
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hiS : IntervalIntegrable
        (fun θ : ℝ => ∑ k ∈ Finset.Icc 1 N,
          (fourierCos f k * Real.cos ((k : ℝ) * θ) + fourierSin f k * Real.sin ((k : ℝ) * θ)))
        volume (-Real.pi) Real.pi := by
      refine (continuous_finset_sum _ (fun k _ => ?_)).intervalIntegrable _ _
      exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_add hi0 hiS,
        intervalIntegral.integral_const,
        intervalIntegral.integral_finset_sum hik]
    have hzero :
        (∑ k ∈ Finset.Icc 1 N,
          ∫ θ in (-Real.pi)..Real.pi,
            (fourierCos f k * Real.cos ((k : ℝ) * θ) + fourierSin f k * Real.sin ((k : ℝ) * θ))) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hc : IntervalIntegrable (fun θ : ℝ => fourierCos f k * Real.cos ((k : ℝ) * θ))
          volume (-Real.pi) Real.pi :=
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hs : IntervalIntegrable (fun θ : ℝ => fourierSin f k * Real.sin ((k : ℝ) * θ))
          volume (-Real.pi) Real.pi :=
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hc hs,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral_cos_nat_mul (Finset.mem_Icc.mp hk).1,
          intervalIntegral_sin_nat_mul k]
      ring
    rw [hzero, add_zero, smul_eq_mul]
    unfold fourierA0
    field_simp [hpi_ne]
    ring
  linarith

private lemma integral_residual_mul_cos_eq_zero (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    ∫ θ in (-Real.pi)..Real.pi,
      (f θ - fourierPartialSum N f θ) * Real.cos ((k : ℝ) * θ) = 0 := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hk0 : k ≠ 0 := by omega
  have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hP_cont : Continuous (fourierPartialSum N f) :=
    trigPoly_continuous N (fourierA0 f) (fourierCos f) (fourierSin f)
  have hsplit : (fun θ : ℝ => (f θ - fourierPartialSum N f θ) * Real.cos ((k : ℝ) * θ)) =
      fun θ : ℝ => f θ * Real.cos ((k : ℝ) * θ) - fourierPartialSum N f θ * Real.cos ((k : ℝ) * θ) := by
    funext θ; ring
  have hi_f : IntervalIntegrable (fun θ : ℝ => f θ * Real.cos ((k : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    (hf.mul hck).intervalIntegrable _ _
  have hi_P : IntervalIntegrable (fun θ : ℝ => fourierPartialSum N f θ * Real.cos ((k : ℝ) * θ))
      volume (-Real.pi) Real.pi := (hP_cont.mul hck).intervalIntegrable _ _
  rw [hsplit, intervalIntegral.integral_sub hi_f hi_P]
  have hS : ∫ θ in (-Real.pi)..Real.pi, fourierPartialSum N f θ * Real.cos ((k : ℝ) * θ) =
      ∫ θ in (-Real.pi)..Real.pi, f θ * Real.cos ((k : ℝ) * θ) := by
    have hexp : (fun θ : ℝ => fourierPartialSum N f θ * Real.cos ((k : ℝ) * θ)) =
        fun θ : ℝ =>
          fourierA0 f * Real.cos ((k : ℝ) * θ) +
            ∑ j ∈ Finset.Icc 1 N,
              (fourierCos f j * (Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) +
               fourierSin f j * (Real.cos ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ))) := by
      funext θ
      unfold fourierPartialSum
      rw [add_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hexp]
    have hi0 : IntervalIntegrable (fun θ : ℝ => fourierA0 f * Real.cos ((k : ℝ) * θ))
        volume (-Real.pi) Real.pi := (continuous_const.mul hck).intervalIntegrable _ _
    have hij : ∀ j ∈ Finset.Icc 1 N,
        IntervalIntegrable
          (fun θ : ℝ =>
            fourierCos f j * (Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) +
            fourierSin f j * (Real.cos ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)))
          volume (-Real.pi) Real.pi := by
      intro j _
      have hcj : Continuous (fun θ : ℝ => Real.cos ((j : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hsj : Continuous (fun θ : ℝ => Real.sin ((j : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      exact ((continuous_const.mul (hcj.mul hck)).add
        (continuous_const.mul (hck.mul hsj))).intervalIntegrable _ _
    have hiS : IntervalIntegrable
        (fun θ : ℝ => ∑ j ∈ Finset.Icc 1 N,
          (fourierCos f j * (Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) +
           fourierSin f j * (Real.cos ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ))))
        volume (-Real.pi) Real.pi := by
      refine (continuous_finset_sum _ (fun j _ => ?_)).intervalIntegrable _ _
      have hcj : Continuous (fun θ : ℝ => Real.cos ((j : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hsj : Continuous (fun θ : ℝ => Real.sin ((j : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      exact (continuous_const.mul (hcj.mul hck)).add (continuous_const.mul (hck.mul hsj))
    rw [intervalIntegral.integral_add hi0 hiS,
        intervalIntegral.integral_const_mul, intervalIntegral_cos_nat_mul hk1,
        mul_zero, zero_add, intervalIntegral.integral_finset_sum hij]
    have hterm : ∀ j ∈ Finset.Icc 1 N,
        (∫ θ in (-Real.pi)..Real.pi,
          (fourierCos f j * (Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)) +
           fourierSin f j * (Real.cos ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)))) =
          if j = k then Real.pi * fourierCos f k else 0 := by
      intro j _
      have hcj : Continuous (fun θ : ℝ => Real.cos ((j : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hsj : Continuous (fun θ : ℝ => Real.sin ((j : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      have hi_cc : IntervalIntegrable
          (fun θ : ℝ => fourierCos f j * (Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ)))
          volume (-Real.pi) Real.pi := (continuous_const.mul (hcj.mul hck)).intervalIntegrable _ _
      have hi_cs : IntervalIntegrable
          (fun θ : ℝ => fourierSin f j * (Real.cos ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)))
          volume (-Real.pi) Real.pi := (continuous_const.mul (hck.mul hsj)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi_cc hi_cs,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral_cos_mul_cos j k, intervalIntegral_cos_mul_sin k j]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte, hk0]
        ring
      · simp only [hjk, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hk]
    unfold fourierCos
    field_simp [hpi_ne]
  linarith

private lemma integral_residual_mul_sin_eq_zero (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    {k : ℕ} (hk : k ∈ Finset.Icc 1 N) :
    ∫ θ in (-Real.pi)..Real.pi,
      (f θ - fourierPartialSum N f θ) * Real.sin ((k : ℝ) * θ) = 0 := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hsk : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hP_cont : Continuous (fourierPartialSum N f) :=
    trigPoly_continuous N (fourierA0 f) (fourierCos f) (fourierSin f)
  have hsplit : (fun θ : ℝ => (f θ - fourierPartialSum N f θ) * Real.sin ((k : ℝ) * θ)) =
      fun θ : ℝ => f θ * Real.sin ((k : ℝ) * θ) - fourierPartialSum N f θ * Real.sin ((k : ℝ) * θ) := by
    funext θ; ring
  have hi_f : IntervalIntegrable (fun θ : ℝ => f θ * Real.sin ((k : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    (hf.mul hsk).intervalIntegrable _ _
  have hi_P : IntervalIntegrable (fun θ : ℝ => fourierPartialSum N f θ * Real.sin ((k : ℝ) * θ))
      volume (-Real.pi) Real.pi := (hP_cont.mul hsk).intervalIntegrable _ _
  rw [hsplit, intervalIntegral.integral_sub hi_f hi_P]
  have hS : ∫ θ in (-Real.pi)..Real.pi, fourierPartialSum N f θ * Real.sin ((k : ℝ) * θ) =
      ∫ θ in (-Real.pi)..Real.pi, f θ * Real.sin ((k : ℝ) * θ) := by
    have hexp : (fun θ : ℝ => fourierPartialSum N f θ * Real.sin ((k : ℝ) * θ)) =
        fun θ : ℝ =>
          fourierA0 f * Real.sin ((k : ℝ) * θ) +
            ∑ j ∈ Finset.Icc 1 N,
              (fourierCos f j * (Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) +
               fourierSin f j * (Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ))) := by
      funext θ
      unfold fourierPartialSum
      rw [add_mul, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hexp]
    have hi0 : IntervalIntegrable (fun θ : ℝ => fourierA0 f * Real.sin ((k : ℝ) * θ))
        volume (-Real.pi) Real.pi := (continuous_const.mul hsk).intervalIntegrable _ _
    have hij : ∀ j ∈ Finset.Icc 1 N,
        IntervalIntegrable
          (fun θ : ℝ =>
            fourierCos f j * (Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) +
            fourierSin f j * (Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)))
          volume (-Real.pi) Real.pi := by
      intro j _
      have hcj : Continuous (fun θ : ℝ => Real.cos ((j : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hsj : Continuous (fun θ : ℝ => Real.sin ((j : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      exact ((continuous_const.mul (hcj.mul hsk)).add
        (continuous_const.mul (hsj.mul hsk))).intervalIntegrable _ _
    have hiS : IntervalIntegrable
        (fun θ : ℝ => ∑ j ∈ Finset.Icc 1 N,
          (fourierCos f j * (Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) +
           fourierSin f j * (Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ))))
        volume (-Real.pi) Real.pi := by
      refine (continuous_finset_sum _ (fun j _ => ?_)).intervalIntegrable _ _
      have hcj : Continuous (fun θ : ℝ => Real.cos ((j : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hsj : Continuous (fun θ : ℝ => Real.sin ((j : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      exact (continuous_const.mul (hcj.mul hsk)).add (continuous_const.mul (hsj.mul hsk))
    rw [intervalIntegral.integral_add hi0 hiS,
        intervalIntegral.integral_const_mul, intervalIntegral_sin_nat_mul k,
        mul_zero, zero_add, intervalIntegral.integral_finset_sum hij]
    have hterm : ∀ j ∈ Finset.Icc 1 N,
        (∫ θ in (-Real.pi)..Real.pi,
          (fourierCos f j * (Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) +
           fourierSin f j * (Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)))) =
          if j = k then Real.pi * fourierSin f k else 0 := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hcj : Continuous (fun θ : ℝ => Real.cos ((j : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hsj : Continuous (fun θ : ℝ => Real.sin ((j : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      have hi_cs : IntervalIntegrable
          (fun θ : ℝ => fourierCos f j * (Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)))
          volume (-Real.pi) Real.pi := (continuous_const.mul (hcj.mul hsk)).intervalIntegrable _ _
      have hi_ss : IntervalIntegrable
          (fun θ : ℝ => fourierSin f j * (Real.sin ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)))
          volume (-Real.pi) Real.pi := (continuous_const.mul (hsj.mul hsk)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi_cs hi_ss,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral_cos_mul_sin j k, intervalIntegral_sin_mul_sin hj1 hk1]
      by_cases hjk : j = k
      · subst hjk
        simp only [↓reduceIte]
        ring
      · simp only [hjk, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hk]
    unfold fourierSin
    field_simp [hpi_ne]
  linarith

/-- Orthogonality of the `N`-th Fourier residual `f - S_N f` to every trigonometric
    polynomial of degree `≤ N`. -/
theorem integral_residual_mul_trigPoly_eq_zero (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (d0 : ℝ) (u v : ℕ → ℝ) :
    ∫ θ in (-Real.pi)..Real.pi,
      (f θ - fourierPartialSum N f θ) * trigPoly N d0 u v θ = 0 := by
  have hP_cont : Continuous (fourierPartialSum N f) :=
    trigPoly_continuous N (fourierA0 f) (fourierCos f) (fourierSin f)
  have hr_cont : Continuous (fun θ : ℝ => f θ - fourierPartialSum N f θ) := hf.sub hP_cont
  have hexp : (fun θ : ℝ => (f θ - fourierPartialSum N f θ) * trigPoly N d0 u v θ) =
      fun θ : ℝ =>
        d0 * (f θ - fourierPartialSum N f θ) +
          ∑ k ∈ Finset.Icc 1 N,
            (u k * ((f θ - fourierPartialSum N f θ) * Real.cos ((k : ℝ) * θ)) +
             v k * ((f θ - fourierPartialSum N f θ) * Real.sin ((k : ℝ) * θ))) := by
    funext θ
    unfold trigPoly
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro k _
      ring
  rw [hexp]
  have hi0 : IntervalIntegrable (fun θ : ℝ => d0 * (f θ - fourierPartialSum N f θ))
      volume (-Real.pi) Real.pi := (continuous_const.mul hr_cont).intervalIntegrable _ _
  have hik : ∀ k ∈ Finset.Icc 1 N,
      IntervalIntegrable
        (fun θ : ℝ =>
          u k * ((f θ - fourierPartialSum N f θ) * Real.cos ((k : ℝ) * θ)) +
          v k * ((f θ - fourierPartialSum N f θ) * Real.sin ((k : ℝ) * θ)))
        volume (-Real.pi) Real.pi := by
    intro k _
    have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hsk : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact ((continuous_const.mul (hr_cont.mul hck)).add
      (continuous_const.mul (hr_cont.mul hsk))).intervalIntegrable _ _
  have hiS : IntervalIntegrable
      (fun θ : ℝ => ∑ k ∈ Finset.Icc 1 N,
        (u k * ((f θ - fourierPartialSum N f θ) * Real.cos ((k : ℝ) * θ)) +
         v k * ((f θ - fourierPartialSum N f θ) * Real.sin ((k : ℝ) * θ))))
      volume (-Real.pi) Real.pi := by
    refine (continuous_finset_sum _ (fun k _ => ?_)).intervalIntegrable _ _
    have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hsk : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact (continuous_const.mul (hr_cont.mul hck)).add (continuous_const.mul (hr_cont.mul hsk))
  rw [intervalIntegral.integral_add hi0 hiS,
      intervalIntegral.integral_const_mul, integral_residual_eq_zero N hf,
      mul_zero, zero_add, intervalIntegral.integral_finset_sum hik]
  refine Finset.sum_eq_zero (fun k hk => ?_)
  have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsk : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hitc : IntervalIntegrable
      (fun θ : ℝ => u k * ((f θ - fourierPartialSum N f θ) * Real.cos ((k : ℝ) * θ)))
      volume (-Real.pi) Real.pi := (continuous_const.mul (hr_cont.mul hck)).intervalIntegrable _ _
  have hits : IntervalIntegrable
      (fun θ : ℝ => v k * ((f θ - fourierPartialSum N f θ) * Real.sin ((k : ℝ) * θ)))
      volume (-Real.pi) Real.pi := (continuous_const.mul (hr_cont.mul hsk)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hitc hits,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_residual_mul_cos_eq_zero N hf hk,
      integral_residual_mul_sin_eq_zero N hf hk]
  ring

/-- **Exact `L²` Pythagorean Decomposition for Degree-`N` Trigonometric Polynomials:** -/
theorem l2_pythagoras_trigPoly (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (c0 : ℝ) (a b : ℕ → ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, (f θ - trigPoly N c0 a b θ) ^ 2 =
      (∫ θ in (-Real.pi)..Real.pi, (f θ - fourierPartialSum N f θ) ^ 2) +
        (∫ θ in (-Real.pi)..Real.pi, (fourierPartialSum N f θ - trigPoly N c0 a b θ) ^ 2) := by
  have hP_cont : Continuous (fourierPartialSum N f) :=
    trigPoly_continuous N (fourierA0 f) (fourierCos f) (fourierSin f)
  have hT_cont : Continuous (trigPoly N c0 a b) := trigPoly_continuous N c0 a b
  have hdiff_poly : (fun θ : ℝ => fourierPartialSum N f θ - trigPoly N c0 a b θ) =
      trigPoly N (fourierA0 f - c0) (fun k => fourierCos f k - a k) (fun k => fourierSin f k - b k) := by
    funext θ
    unfold fourierPartialSum trigPoly
    have hsub :
        (∑ k ∈ Finset.Icc 1 N, (fourierCos f k * Real.cos ((k : ℝ) * θ) + fourierSin f k * Real.sin ((k : ℝ) * θ))) -
          (∑ k ∈ Finset.Icc 1 N, (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))) =
        ∑ k ∈ Finset.Icc 1 N, ((fourierCos f k - a k) * Real.cos ((k : ℝ) * θ) + (fourierSin f k - b k) * Real.sin ((k : ℝ) * θ)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    linarith
  have hexp : (fun θ : ℝ => (f θ - trigPoly N c0 a b θ) ^ 2) =
      fun θ : ℝ =>
        (f θ - fourierPartialSum N f θ) ^ 2 +
          2 * ((f θ - fourierPartialSum N f θ) * (fourierPartialSum N f θ - trigPoly N c0 a b θ)) +
          (fourierPartialSum N f θ - trigPoly N c0 a b θ) ^ 2 := by
    funext θ; ring
  rw [hexp]
  have hi1 : IntervalIntegrable (fun θ : ℝ => (f θ - fourierPartialSum N f θ) ^ 2)
      volume (-Real.pi) Real.pi := ((hf.sub hP_cont).pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ => 2 * ((f θ - fourierPartialSum N f θ) * (fourierPartialSum N f θ - trigPoly N c0 a b θ)))
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul ((hf.sub hP_cont).mul (hP_cont.sub hT_cont))).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ : ℝ => (fourierPartialSum N f θ - trigPoly N c0 a b θ) ^ 2)
      volume (-Real.pi) Real.pi := ((hP_cont.sub hT_cont).pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul]
  have hcross :
      ∫ θ in (-Real.pi)..Real.pi,
        (f θ - fourierPartialSum N f θ) * (fourierPartialSum N f θ - trigPoly N c0 a b θ) = 0 := by
    have hfun : (fun θ : ℝ =>
        (f θ - fourierPartialSum N f θ) * (fourierPartialSum N f θ - trigPoly N c0 a b θ)) =
        fun θ : ℝ =>
          (f θ - fourierPartialSum N f θ) *
            trigPoly N (fourierA0 f - c0) (fun k => fourierCos f k - a k) (fun k => fourierSin f k - b k) θ := by
      funext θ
      exact congrArg ((f θ - fourierPartialSum N f θ) * ·) (congrFun hdiff_poly θ)
    rw [hfun]
    exact integral_residual_mul_trigPoly_eq_zero N hf _ _ _
  rw [hcross, mul_zero, add_zero]

/-- **Best `L²[-π, π]` Trigonometric Approximation Theorem:**
    The `N`-th Fourier partial sum minimizes the `L²[-π, π]` distance to `f` over ALL
    trigonometric polynomials of degree `≤ N`. -/
theorem l2_best_approx_trigPoly (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (c0 : ℝ) (a b : ℕ → ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, (f θ - fourierPartialSum N f θ) ^ 2 ≤
      ∫ θ in (-Real.pi)..Real.pi, (f θ - trigPoly N c0 a b θ) ^ 2 := by
  rw [l2_pythagoras_trigPoly N hf c0 a b]
  have hneg_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, (fourierPartialSum N f θ - trigPoly N c0 a b θ) ^ 2 :=
    intervalIntegral.integral_nonneg hneg_le (fun θ _ => sq_nonneg _)
  linarith

/-! ## Section 3: Exact Fejér–Fourier Identity (`fejerConv N f` as Cesàro Average) -/

private lemma fejer_sum_eq_cesaro_cos (N : ℕ) (θ : ℝ) :
    ∑ n ∈ Finset.range (N + 1), dirichletKernel n θ =
      ((N : ℝ) + 1) +
        2 * ∑ k ∈ Finset.Icc 1 N, (((N : ℝ) + 1) - (k : ℝ)) * Real.cos ((k : ℝ) * θ) := by
  induction N with
  | zero =>
    simp [dirichletKernel]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold dirichletKernel
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by
      simp only [Finset.mem_Icc]
      omega
    rw [hIcc, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have hsplit :
        (∑ k ∈ Finset.Icc 1 N, ((((N + 1 : ℕ) : ℝ) + 1) - (k : ℝ)) * Real.cos ((k : ℝ) * θ)) =
          (∑ k ∈ Finset.Icc 1 N, (((N : ℝ) + 1) - (k : ℝ)) * Real.cos ((k : ℝ) * θ)) +
            ∑ k ∈ Finset.Icc 1 N, Real.cos ((k : ℝ) * θ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      push_cast
      ring
    rw [hsplit]
    push_cast
    ring

/-- **Exact Cesàro-Cosine Expansion of the Fejér Kernel:**
    `fejerKernel N θ = 1 + 2 ∑_{k=1}^N (1 - k / (N + 1)) cos(k θ)`. -/
theorem fejerKernel_eq_cesaro_cos (N : ℕ) (θ : ℝ) :
    fejerKernel N θ =
      1 + 2 * ∑ k ∈ Finset.Icc 1 N,
        (1 - (k : ℝ) / ((N : ℝ) + 1)) * Real.cos ((k : ℝ) * θ) := by
  unfold fejerKernel
  rw [fejer_sum_eq_cesaro_cos]
  have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
  rw [mul_add, ← mul_assoc, Finset.mul_sum]
  have h1 : (1 / ((N : ℝ) + 1)) * ((N : ℝ) + 1) = 1 := by field_simp [hne]
  rw [h1]
  congr 1
  have h2 : (1 / ((N : ℝ) + 1)) * 2 = 2 * (1 / ((N : ℝ) + 1)) := by ring
  rw [h2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  field_simp [hne]

private lemma periodic_integral_sub_left {g : ℝ → ℝ}
    (hg : Function.Periodic g (2 * Real.pi)) (x : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, g (x - θ) = ∫ u in (-Real.pi)..Real.pi, g u := by
  rw [intervalIntegral.integral_comp_sub_left g x]
  have hhi : x - -Real.pi = (x - Real.pi) + 2 * Real.pi := by ring
  have hhi0 : Real.pi = -Real.pi + 2 * Real.pi := by ring
  rw [hhi, hg.intervalIntegral_add_eq (x - Real.pi) (-Real.pi), ← hhi0]

private lemma periodic_convolution_cos_nat {f : ℝ → ℝ} (hf : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (k : ℕ) (x : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, f (x - θ) * Real.cos ((k : ℝ) * θ) =
      (∫ u in (-Real.pi)..Real.pi, f u * Real.cos ((k : ℝ) * u)) * Real.cos ((k : ℝ) * x) +
        (∫ u in (-Real.pi)..Real.pi, f u * Real.sin ((k : ℝ) * u)) * Real.sin ((k : ℝ) * x) := by
  let g : ℝ → ℝ := fun u => f u * Real.cos ((k : ℝ) * (x - u))
  have hg_per : Function.Periodic g (2 * Real.pi) := by
    intro u
    dsimp only [g]
    rw [hf_per u]
    congr 1
    have hang : (k : ℝ) * (x - (u + 2 * Real.pi)) =
        (k : ℝ) * (x - u) + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [hang, Real.cos_add_int_mul_two_pi]
  have hlhs : (fun θ : ℝ => f (x - θ) * Real.cos ((k : ℝ) * θ)) = fun θ : ℝ => g (x - θ) := by
    funext θ
    dsimp only [g]
    have h : x - (x - θ) = θ := by ring
    rw [h]
  rw [hlhs, periodic_integral_sub_left hg_per x]
  have hexp : g = fun u : ℝ =>
      Real.cos ((k : ℝ) * x) * (f u * Real.cos ((k : ℝ) * u)) +
        Real.sin ((k : ℝ) * x) * (f u * Real.sin ((k : ℝ) * u)) := by
    funext u
    dsimp only [g]
    have hmul : (k : ℝ) * (x - u) = (k : ℝ) * x - (k : ℝ) * u := by ring
    rw [hmul, Real.cos_sub]
    ring
  rw [hexp]
  dsimp only
  have hck : Continuous (fun u : ℝ => Real.cos ((k : ℝ) * u)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hsk : Continuous (fun u : ℝ => Real.sin ((k : ℝ) * u)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hi_c : IntervalIntegrable
      (fun u : ℝ => Real.cos ((k : ℝ) * x) * (f u * Real.cos ((k : ℝ) * u)))
      volume (-Real.pi) Real.pi := (continuous_const.mul (hf.mul hck)).intervalIntegrable _ _
  have hi_s : IntervalIntegrable
      (fun u : ℝ => Real.sin ((k : ℝ) * x) * (f u * Real.sin ((k : ℝ) * u)))
      volume (-Real.pi) Real.pi := (continuous_const.mul (hf.mul hsk)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi_c hi_s,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

/-- **Exact Fejér–Fourier Cesàro Identity (`STD-16`):**
    For any `2π`-periodic continuous `f : ℝ → ℝ`, `fejerConv N f x` equals the exact
    Cesàro trigonometric polynomial of degree `≤ N`:
    `a₀ + ∑_{k=1}^N (1 - k / (N + 1)) (a_k cos(k x) + b_k sin(k x))`. -/
theorem fejerConv_eq_cesaro_trigPoly (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (x : ℝ) :
    fejerConv N f x =
      trigPoly N (fourierA0 f)
        (fun k => (1 - (k : ℝ) / ((N : ℝ) + 1)) * fourierCos f k)
        (fun k => (1 - (k : ℝ) / ((N : ℝ) + 1)) * fourierSin f k) x := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  unfold fejerConv
  have hshift_cont : Continuous (fun θ : ℝ => f (x - θ)) :=
    hf.comp (continuous_const.sub continuous_id)
  have hexp : (fun θ : ℝ => f (x - θ) * fejerKernel N θ) =
      fun θ : ℝ =>
        f (x - θ) +
          2 * ∑ k ∈ Finset.Icc 1 N,
            (1 - (k : ℝ) / ((N : ℝ) + 1)) * (f (x - θ) * Real.cos ((k : ℝ) * θ)) := by
    funext θ
    rw [fejerKernel_eq_cesaro_cos, mul_add, mul_one, ← mul_assoc, mul_comm (f (x - θ)) 2,
        mul_assoc, Finset.mul_sum]
    congr 1
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hexp]
  have hik : ∀ k ∈ Finset.Icc 1 N,
      IntervalIntegrable
        (fun θ : ℝ => (1 - (k : ℝ) / ((N : ℝ) + 1)) * (f (x - θ) * Real.cos ((k : ℝ) * θ)))
        volume (-Real.pi) Real.pi := by
    intro k _
    have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    exact (continuous_const.mul (hshift_cont.mul hck)).intervalIntegrable _ _
  have hiS : IntervalIntegrable
      (fun θ : ℝ =>
        2 * ∑ k ∈ Finset.Icc 1 N,
          (1 - (k : ℝ) / ((N : ℝ) + 1)) * (f (x - θ) * Real.cos ((k : ℝ) * θ)))
      volume (-Real.pi) Real.pi := by
    refine (continuous_const.mul (continuous_finset_sum _ (fun k _ => ?_))).intervalIntegrable _ _
    have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    exact continuous_const.mul (hshift_cont.mul hck)
  rw [intervalIntegral.integral_add (hshift_cont.intervalIntegrable _ _) hiS,
      periodic_integral_sub_left hf_per x,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum hik]
  rw [mul_add, ← mul_assoc, Finset.mul_sum]
  unfold trigPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [intervalIntegral.integral_const_mul, periodic_convolution_cos_nat hf hf_per k x]
  unfold fourierCos fourierSin
  field_simp [hpi_ne]

/-! ## Section 4: Continuous Parseval's Identity & Fourier Uniqueness -/

/-- Every `2π`-periodic continuous function on `ℝ` is uniformly bounded on all of `ℝ`. -/
theorem periodic_continuous_bounded {f : ℝ → ℝ} (hf : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |f t| ≤ M := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, le_refl 0, by linarith [Real.pi_pos]⟩
  rcases isCompact_Icc.exists_isMaxOn hne hf.abs.continuousOn with ⟨x₀, _, hmax⟩
  refine ⟨|f x₀|, abs_nonneg _, fun t => ?_⟩
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  let k : ℤ := ⌊t / (2 * Real.pi)⌋
  let t₀ : ℝ := t - (k : ℝ) * (2 * Real.pi)
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have hlo : (k : ℝ) ≤ t / (2 * Real.pi) := Int.floor_le _
    have hhi : t / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hlo' : (k : ℝ) * (2 * Real.pi) ≤ t := (le_div_iff₀ h2pi_pos).mp hlo
    have hhi' : t < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hhi
    dsimp only [t₀]
    constructor <;> linarith
  have hft : f t = f t₀ := by
    have heq : t = t₀ + (k : ℝ) * (2 * Real.pi) := by dsimp only [t₀]; ring
    rw [heq]
    exact hf_per.int_mul k t₀
  rw [hft]
  exact hmax ht₀_mem

private lemma continuous_of_lipschitz {f : ℝ → ℝ} {L : ℝ}
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hL1 : 0 < |L| + 1 := by positivity
  refine ⟨ε / (|L| + 1), div_pos hε hL1, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 := hf_lip y x
  have hL_le : L ≤ |L| := le_abs_self L
  calc
    |f y - f x| ≤ L * |y - x| := h1
    _ ≤ (|L| + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (|L| + 1) * (ε / (|L| + 1)) := mul_lt_mul_of_pos_left hy hL1
    _ = ε := by field_simp [ne_of_gt hL1]

/-- **`L²[-π, π]` Convergence of Fourier Partial Sums for Periodic Lipschitz Functions:** -/
theorem fourierPartialSum_l2_tendsto {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    Filter.Tendsto
      (fun N : ℕ => ∫ θ in (-Real.pi)..Real.pi, (f θ - fourierPartialSum N f θ) ^ 2)
      Filter.atTop (nhds 0) := by
  have hf_cont : Continuous f := continuous_of_lipschitz hf_lip
  rcases periodic_continuous_bounded hf_cont hf_per with ⟨M, hM, hf_bdd⟩
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hneg_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := Real.sqrt (ε / (4 * Real.pi))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (div_pos hε (by linarith [Real.pi_pos]))
  have hη_sq : η ^ 2 = ε / (4 * Real.pi) :=
    Real.sq_sqrt (le_of_lt (div_pos hε (by linarith [Real.pi_pos])))
  rcases fejerConv_uniform_convergence_of_lipschitz hf_cont hL hM hf_lip hf_bdd hη_pos with
    ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN => ?_⟩
  have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, (f θ - fourierPartialSum N f θ) ^ 2 :=
    intervalIntegral.integral_nonneg hneg_le (fun θ _ => sq_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hfejer_poly :
      (fun θ : ℝ => (f θ - fejerConv N f θ) ^ 2) =
        fun θ : ℝ =>
          (f θ - trigPoly N (fourierA0 f)
            (fun k => (1 - (k : ℝ) / ((N : ℝ) + 1)) * fourierCos f k)
            (fun k => (1 - (k : ℝ) / ((N : ℝ) + 1)) * fourierSin f k) θ) ^ 2 := by
    funext θ
    rw [fejerConv_eq_cesaro_trigPoly N hf_cont hf_per θ]
  have hbest :
      (∫ θ in (-Real.pi)..Real.pi, (f θ - fourierPartialSum N f θ) ^ 2) ≤
        ∫ θ in (-Real.pi)..Real.pi, (f θ - fejerConv N f θ) ^ 2 := by
    rw [hfejer_poly]
    exact l2_best_approx_trigPoly N hf_cont _ _ _
  have hfejer_cont : Continuous (fejerConv N f) := by
    have hfun : fejerConv N f =
        trigPoly N (fourierA0 f)
          (fun k => (1 - (k : ℝ) / ((N : ℝ) + 1)) * fourierCos f k)
          (fun k => (1 - (k : ℝ) / ((N : ℝ) + 1)) * fourierSin f k) :=
      funext (fejerConv_eq_cesaro_trigPoly N hf_cont hf_per)
    rw [hfun]
    exact trigPoly_continuous N _ _ _
  have hpt_le : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, (f θ - fejerConv N f θ) ^ 2 ≤ η ^ 2 := by
    intro θ _
    have h1 := hN₀ N hN θ
    rw [abs_sub_comm] at h1
    have hsq : |f θ - fejerConv N f θ| ^ 2 ≤ η ^ 2 := by
      nlinarith [abs_nonneg (f θ - fejerConv N f θ), hη_pos]
    rwa [sq_abs] at hsq
  have hint_le :
      (∫ θ in (-Real.pi)..Real.pi, (f θ - fejerConv N f θ) ^ 2) ≤
        ∫ _θ in (-Real.pi)..Real.pi, η ^ 2 :=
    intervalIntegral.integral_mono_on hneg_le
      (((hf_cont.sub hfejer_cont).pow 2).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) hpt_le
  have hconst : (∫ _θ in (-Real.pi)..Real.pi, η ^ 2) = ε / 2 := by
    rw [intervalIntegral.integral_const, smul_eq_mul, hη_sq]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi_ne]
    ring
  linarith

/-- **Continuous Parseval's Identity for `2π`-Periodic Lipschitz Functions (`STD-11`):** -/
theorem parseval_identity_periodic_lipschitz {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    Filter.Tendsto
      (fun N : ℕ =>
        fourierA0 f ^ 2 +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2))
      Filter.atTop
      (nhds ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ ^ 2)) := by
  have hf_cont : Continuous f := continuous_of_lipschitz hf_lip
  have hl2 := fourierPartialSum_l2_tendsto hL hf_lip hf_per
  have hscaled :
      Filter.Tendsto
        (fun N : ℕ =>
          (1 / (2 * Real.pi)) *
            ∫ θ in (-Real.pi)..Real.pi, (f θ - fourierPartialSum N f θ) ^ 2)
        Filter.atTop (nhds 0) := by
    have h := hl2.const_mul (1 / (2 * Real.pi))
    simpa using h
  have hrewrite :
      (fun N : ℕ =>
        fourierA0 f ^ 2 +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2)) =
      fun N : ℕ =>
        ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ ^ 2) -
          (1 / (2 * Real.pi)) *
            ∫ θ in (-Real.pi)..Real.pi, (f θ - fourierPartialSum N f θ) ^ 2 := by
    funext N
    have hid := l2_orthogonality_identity N hf_cont
    linarith
  rw [hrewrite]
  have hsub :=
    (tendsto_const_nhds (x := (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ ^ 2)).sub
      hscaled
  simpa using hsub

/-- **Fourier Series Uniqueness for `2π`-Periodic Lipschitz Functions (`STD-11`):**
    If all Fourier coefficients of a `2π`-periodic `L`-Lipschitz function `f` vanish,
    then `f x = 0` for every `x : ℝ`. -/
theorem fourier_uniqueness_periodic_lipschitz {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (ha0 : fourierA0 f = 0)
    (hcoeff : ∀ k : ℕ, 1 ≤ k → fourierCos f k = 0 ∧ fourierSin f k = 0) :
    ∀ x : ℝ, f x = 0 := by
  have hf_cont : Continuous f := continuous_of_lipschitz hf_lip
  rcases periodic_continuous_bounded hf_cont hf_per with ⟨M, hM, hf_bdd⟩
  have hfejer_zero : ∀ (N : ℕ) (x : ℝ), fejerConv N f x = 0 := by
    intro N x
    rw [fejerConv_eq_cesaro_trigPoly N hf_cont hf_per x]
    unfold trigPoly
    rw [ha0, zero_add]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rcases hcoeff k (Finset.mem_Icc.mp hk).1 with ⟨hc, hs⟩
    dsimp only
    rw [hc, hs]
    ring
  intro x
  by_contra hne
  have hpos : 0 < |f x| := abs_pos.mpr hne
  rcases fejerConv_uniform_convergence_of_lipschitz hf_cont hL hM hf_lip hf_bdd
      (by linarith : 0 < |f x| / 2) with ⟨N₀, hN₀⟩
  have hle := hN₀ N₀ (le_refl N₀) x
  rw [hfejer_zero N₀ x, zero_sub, abs_neg] at hle
  linarith

end ProtocolC.ParsevalRiemannLebesgueSTD
