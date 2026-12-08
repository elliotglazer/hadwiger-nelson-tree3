import ProtocolC.ParsevalRiemannLebesgueSTD
import ProtocolC.StandardMathlibStatement

/-!
# Protocol C — Continuous Plancherel, Periodic Convolution-to-Product & Half-Radius Incidence Bounds

Proves two complementary cornerstones in Lean 4 + Mathlib with ZERO `sorry`, ZERO
`native_decide`, ZERO custom axioms, and ONLY `[propext, Classical.choice, Quot.sound]`:

1. **Continuous Plancherel Polarization & Spectral Cauchy–Schwarz (`STD-11`):**
   * `fourierA0_add`, `fourierA0_sub`, `fourierCos_add`, `fourierCos_sub`,
     `fourierSin_add`, `fourierSin_sub`
   * `plancherel_identity_periodic_lipschitz`: polarization of Parseval's identity for any
     pair of `2π`-periodic Lipschitz functions `f, g : ℝ → ℝ`.
   * `fourier_l2_cauchy_schwarz_spectral` and `fourier_spectral_inner_le_l2_norms`.

2. **Continuous Periodic Convolution-to-Product Fourier Theorem (`STD-16`):**
   * `periodicConv f g x := (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f (x - θ) * g θ`
   * `periodicConv_lipschitz`, `periodicConv_periodic`
   * `periodicConv_fourier_series_tendsto`: pointwise & uniform convergence of the product
     Fourier series to `periodicConv f g x` via Plancherel on `θ ↦ f (x - θ)`.
   * `fourierA0_periodicConv`, `fourierCos_periodicConv`, `fourierSin_periodicConv`, and
     `fourierCos_periodicConv_of_even`.

3. **Exact Euclidean Half-Radius (`1/2`) & Multi-Site Same-Color Incidence Bounds on
   `euclideanUnitDistGraph`:**
   * **3-site collinear half-radius bound (`≤ 1/2`):**
     `half_radius_collinear_distances`, `half_radius_collinear_at_most_one_same_color`,
     and `half_radius_finite_avg_le_half` (arbitrary color type `α`).
   * **6-site subdivided unit equilateral triangle (`≤ 5/9` on all 9 half-radius edges &
     `≤ 1/2` on the 6 outer half-radius edges):**
     `subdivTriPt`, `subdivTri_exact_distances`, `subdivided_triangle_half_radius_le_five_ninths`.
   * **12-site half-step triangular lattice (`≤ 4/9` unconditionally!):**
     `halfLattice12Pt`, `halfLattice12_diameter_distances`, `halfLattice12_extra_unit_distances`,
     `halfLattice12_cover`, `halfLattice12_pointwise_four_ninths` (pointwise `≤ 4/9` for
     EVERY proper coloring `c : euclideanUnitDistGraph.Coloring α` with arbitrary `α` at
     EVERY translate `x` and rotation `θ`!), `halfLattice12_independent_set_pointwise_bound`,
     and `halfLattice12_stationary_single_color_four_ninths` (`9 * K ≤ 4 * m`).
   * **Quarter-out (`r ≥ 1/4`) triangle decomposition (`18 * P(r) ≤ 13`):**
     `half_vector_decomp_of_ge_quarter`, `sameColorInd_triangle_bound`,
     and `quarter_out_thirteen_eighteenths`.
-/

namespace ProtocolC.PlancherelAndHalfRadiusIncidenceSTD

open ProtocolC.RealAnalyticSTD
open ProtocolC.ChebyshevAndFejerApproxSTD
open ProtocolC.BesselInequalityAndGridRecoverySTD
open ProtocolC.ParsevalRiemannLebesgueSTD
open ProtocolC.StandardMathlibStatement
open MeasureTheory

/-! ## Section 1: Continuous Plancherel Polarization & Spectral Cauchy–Schwarz (`STD-11`) -/

private lemma continuous_of_lip {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ a b : ℝ, |f a - f b| ≤ L * |a - b|) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hL1 : 0 < max L 0 + 1 := by linarith [le_max_right L 0]
  refine ⟨ε / (max L 0 + 1), div_pos hε hL1, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have h1 := hf y x
  have h2 : L * |y - x| ≤ (max L 0 + 1) * |y - x| := by
    have hLle : L ≤ max L 0 + 1 := by linarith [le_max_left L 0]
    exact mul_le_mul_of_nonneg_right hLle (abs_nonneg _)
  have h3 : (max L 0 + 1) * |y - x| < (max L 0 + 1) * (ε / (max L 0 + 1)) :=
    mul_lt_mul_of_pos_left hy hL1
  have h4 : (max L 0 + 1) * (ε / (max L 0 + 1)) = ε := mul_div_cancel₀ ε (ne_of_gt hL1)
  linarith

theorem fourierA0_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    fourierA0 (fun θ => f θ + g θ) = fourierA0 f + fourierA0 g := by
  unfold fourierA0
  have hi1 : IntervalIntegrable f volume (-Real.pi) Real.pi := hf.intervalIntegrable _ _
  have hi2 : IntervalIntegrable g volume (-Real.pi) Real.pi := hg.intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2]
  ring

theorem fourierA0_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    fourierA0 (fun θ => f θ - g θ) = fourierA0 f - fourierA0 g := by
  unfold fourierA0
  have hi1 : IntervalIntegrable f volume (-Real.pi) Real.pi := hf.intervalIntegrable _ _
  have hi2 : IntervalIntegrable g volume (-Real.pi) Real.pi := hg.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2]
  ring

theorem fourierCos_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℕ) :
    fourierCos (fun θ => f θ + g θ) k = fourierCos f k + fourierCos g k := by
  unfold fourierCos
  have hpt : (fun θ : ℝ => (f θ + g θ) * Real.cos ((k : ℝ) * θ)) =
      fun θ : ℝ => f θ * Real.cos ((k : ℝ) * θ) + g θ * Real.cos ((k : ℝ) * θ) := by
    funext θ; ring
  have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hi1 : IntervalIntegrable (fun θ : ℝ => f θ * Real.cos ((k : ℝ) * θ))
      volume (-Real.pi) Real.pi := (hf.mul hck).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => g θ * Real.cos ((k : ℝ) * θ))
      volume (-Real.pi) Real.pi := (hg.mul hck).intervalIntegrable _ _
  rw [hpt, intervalIntegral.integral_add hi1 hi2]
  ring

theorem fourierCos_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℕ) :
    fourierCos (fun θ => f θ - g θ) k = fourierCos f k - fourierCos g k := by
  unfold fourierCos
  have hpt : (fun θ : ℝ => (f θ - g θ) * Real.cos ((k : ℝ) * θ)) =
      fun θ : ℝ => f θ * Real.cos ((k : ℝ) * θ) - g θ * Real.cos ((k : ℝ) * θ) := by
    funext θ; ring
  have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hi1 : IntervalIntegrable (fun θ : ℝ => f θ * Real.cos ((k : ℝ) * θ))
      volume (-Real.pi) Real.pi := (hf.mul hck).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => g θ * Real.cos ((k : ℝ) * θ))
      volume (-Real.pi) Real.pi := (hg.mul hck).intervalIntegrable _ _
  rw [hpt, intervalIntegral.integral_sub hi1 hi2]
  ring

theorem fourierSin_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℕ) :
    fourierSin (fun θ => f θ + g θ) k = fourierSin f k + fourierSin g k := by
  unfold fourierSin
  have hpt : (fun θ : ℝ => (f θ + g θ) * Real.sin ((k : ℝ) * θ)) =
      fun θ : ℝ => f θ * Real.sin ((k : ℝ) * θ) + g θ * Real.sin ((k : ℝ) * θ) := by
    funext θ; ring
  have hsk : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hi1 : IntervalIntegrable (fun θ : ℝ => f θ * Real.sin ((k : ℝ) * θ))
      volume (-Real.pi) Real.pi := (hf.mul hsk).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => g θ * Real.sin ((k : ℝ) * θ))
      volume (-Real.pi) Real.pi := (hg.mul hsk).intervalIntegrable _ _
  rw [hpt, intervalIntegral.integral_add hi1 hi2]
  ring

theorem fourierSin_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (k : ℕ) :
    fourierSin (fun θ => f θ - g θ) k = fourierSin f k - fourierSin g k := by
  unfold fourierSin
  have hpt : (fun θ : ℝ => (f θ - g θ) * Real.sin ((k : ℝ) * θ)) =
      fun θ : ℝ => f θ * Real.sin ((k : ℝ) * θ) - g θ * Real.sin ((k : ℝ) * θ) := by
    funext θ; ring
  have hsk : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hi1 : IntervalIntegrable (fun θ : ℝ => f θ * Real.sin ((k : ℝ) * θ))
      volume (-Real.pi) Real.pi := (hf.mul hsk).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => g θ * Real.sin ((k : ℝ) * θ))
      volume (-Real.pi) Real.pi := (hg.mul hsk).intervalIntegrable _ _
  rw [hpt, intervalIntegral.integral_sub hi1 hi2]
  ring

/-- **Continuous Plancherel's Identity for `2π`-Periodic Lipschitz Functions (`STD-11`):**
    Polarizing `parseval_identity_periodic_lipschitz` via `4 f g = (f + g)² - (f - g)²` yields
    the exact `L²[-π, π]` inner product as the limit of spectral partial sums. -/
theorem plancherel_identity_periodic_lipschitz {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ Lf * |a - b|)
    (hg_lip : ∀ a b : ℝ, |g a - g b| ≤ Lg * |a - b|)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_per : Function.Periodic g (2 * Real.pi)) :
    Filter.Tendsto
      (fun N : ℕ =>
        fourierA0 f * fourierA0 g +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
            (fourierCos f k * fourierCos g k + fourierSin f k * fourierSin g k))
      Filter.atTop
      (nhds ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ * g θ)) := by
  have hf_cont : Continuous f := continuous_of_lip hf_lip
  have hg_cont : Continuous g := continuous_of_lip hg_lip
  have hadd_lip : ∀ a b : ℝ, |(f a + g a) - (f b + g b)| ≤ (Lf + Lg) * |a - b| := by
    intro a b
    have hrew : (f a + g a) - (f b + g b) = (f a - f b) + (g a - g b) := by ring
    rw [hrew]
    calc |(f a - f b) + (g a - g b)|
        ≤ |f a - f b| + |g a - g b| := abs_add_le _ _
      _ ≤ Lf * |a - b| + Lg * |a - b| := add_le_add (hf_lip a b) (hg_lip a b)
      _ = (Lf + Lg) * |a - b| := by ring
  have hsub_lip : ∀ a b : ℝ, |(f a - g a) - (f b - g b)| ≤ (Lf + Lg) * |a - b| := by
    intro a b
    have hrew : (f a - g a) - (f b - g b) = (f a - f b) - (g a - g b) := by ring
    rw [hrew]
    calc |(f a - f b) - (g a - g b)|
        ≤ |f a - f b| + |g a - g b| := abs_sub _ _
      _ ≤ Lf * |a - b| + Lg * |a - b| := add_le_add (hf_lip a b) (hg_lip a b)
      _ = (Lf + Lg) * |a - b| := by ring
  have hadd_per : Function.Periodic (fun θ => f θ + g θ) (2 * Real.pi) := fun θ => by
    dsimp only; rw [hf_per θ, hg_per θ]
  have hsub_per : Function.Periodic (fun θ => f θ - g θ) (2 * Real.pi) := fun θ => by
    dsimp only; rw [hf_per θ, hg_per θ]
  have hp_add := parseval_identity_periodic_lipschitz (add_nonneg hLf hLg) hadd_lip hadd_per
  have hp_sub := parseval_identity_periodic_lipschitz (add_nonneg hLf hLg) hsub_lip hsub_per
  have hdiff := (hp_add.sub hp_sub).const_mul (1 / 4 : ℝ)
  have hseq :
      (fun N : ℕ =>
        (1 / 4 : ℝ) *
          ((fourierA0 (fun θ => f θ + g θ) ^ 2 +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
                (fourierCos (fun θ => f θ + g θ) k ^ 2 +
                  fourierSin (fun θ => f θ + g θ) k ^ 2)) -
           (fourierA0 (fun θ => f θ - g θ) ^ 2 +
              (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
                (fourierCos (fun θ => f θ - g θ) k ^ 2 +
                  fourierSin (fun θ => f θ - g θ) k ^ 2)))) =
      fun N : ℕ =>
        fourierA0 f * fourierA0 g +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
            (fourierCos f k * fourierCos g k + fourierSin f k * fourierSin g k) := by
    funext N
    rw [fourierA0_add hf_cont hg_cont, fourierA0_sub hf_cont hg_cont]
    have hsum_sub :
        (∑ k ∈ Finset.Icc 1 N,
            (fourierCos (fun θ => f θ + g θ) k ^ 2 + fourierSin (fun θ => f θ + g θ) k ^ 2)) -
          (∑ k ∈ Finset.Icc 1 N,
            (fourierCos (fun θ => f θ - g θ) k ^ 2 + fourierSin (fun θ => f θ - g θ) k ^ 2)) =
        4 * ∑ k ∈ Finset.Icc 1 N,
            (fourierCos f k * fourierCos g k + fourierSin f k * fourierSin g k) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [fourierCos_add hf_cont hg_cont k, fourierCos_sub hf_cont hg_cont k,
          fourierSin_add hf_cont hg_cont k, fourierSin_sub hf_cont hg_cont k]
      ring
    linarith
  have hlim :
      (1 / 4 : ℝ) *
        (((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, (f θ + g θ) ^ 2) -
         ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, (f θ - g θ) ^ 2)) =
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ * g θ := by
    have hi1 : IntervalIntegrable (fun θ : ℝ => (f θ + g θ) ^ 2) volume (-Real.pi) Real.pi :=
      ((hf_cont.add hg_cont).pow 2).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun θ : ℝ => (f θ - g θ) ^ 2) volume (-Real.pi) Real.pi :=
      ((hf_cont.sub hg_cont).pow 2).intervalIntegrable _ _
    have hsub_int :
        (∫ θ in (-Real.pi)..Real.pi, (f θ + g θ) ^ 2) -
          (∫ θ in (-Real.pi)..Real.pi, (f θ - g θ) ^ 2) =
        4 * ∫ θ in (-Real.pi)..Real.pi, f θ * g θ := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      have hpt : (fun θ : ℝ => (f θ + g θ) ^ 2 - (f θ - g θ) ^ 2) =
          fun θ : ℝ => 4 * (f θ * g θ) := by
        funext θ; ring
      rw [hpt, intervalIntegral.integral_const_mul]
    rw [← mul_sub, hsub_int]
    ring
  rw [hseq, hlim] at hdiff
  exact hdiff

/-- **Spectral Cauchy–Schwarz Inequality (`STD-11`):**
    For every truncation order `N` and arbitrary `f, g : ℝ → ℝ`, the squared spectral inner
    product is bounded by the product of the two spectral energies. -/
theorem fourier_l2_cauchy_schwarz_spectral (N : ℕ) (f g : ℝ → ℝ) :
    (fourierA0 f * fourierA0 g +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
        (fourierCos f k * fourierCos g k + fourierSin f k * fourierSin g k)) ^ 2 ≤
      (fourierA0 f ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2)) *
      (fourierA0 g ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos g k ^ 2 + fourierSin g k ^ 2)) := by
  set A : ℝ := fourierA0 f ^ 2 +
    (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2)
  set B : ℝ := fourierA0 f * fourierA0 g +
    (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
      (fourierCos f k * fourierCos g k + fourierSin f k * fourierSin g k)
  set C : ℝ := fourierA0 g ^ 2 +
    (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos g k ^ 2 + fourierSin g k ^ 2)
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := by
    intro t
    have hrew :
        A + 2 * t * B + t ^ 2 * C =
          (fourierA0 f + t * fourierA0 g) ^ 2 +
            (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
              ((fourierCos f k + t * fourierCos g k) ^ 2 +
                (fourierSin f k + t * fourierSin g k) ^ 2) := by
      dsimp only [A, B, C]
      have hsum_eq :
          (∑ k ∈ Finset.Icc 1 N,
              ((fourierCos f k + t * fourierCos g k) ^ 2 +
                (fourierSin f k + t * fourierSin g k) ^ 2)) =
          (∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2)) +
            2 * t * (∑ k ∈ Finset.Icc 1 N,
              (fourierCos f k * fourierCos g k + fourierSin f k * fourierSin g k)) +
            t ^ 2 * (∑ k ∈ Finset.Icc 1 N, (fourierCos g k ^ 2 + fourierSin g k ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [hsum_eq]
      ring
    rw [hrew]
    refine add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ?_)
    exact Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
  by_cases hC : C = 0
  · have hB : B = 0 := by
      by_contra hne
      have h1 := hquad (-(A + 1) / (2 * B))
      rw [hC, mul_zero, add_zero] at h1
      have h2 : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by
        field_simp [hne]
      linarith
    rw [hB, hC]
    norm_num
  · have hC_nn : 0 ≤ C := by
      refine add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) ?_)
      exact Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hC_pos : 0 < C := lt_of_le_of_ne hC_nn (Ne.symm hC)
    have hmin := hquad (-B / C)
    have hcalc : A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C := by
      field_simp [hC]
      ring
    rw [hcalc] at hmin
    have hmul := mul_nonneg hmin hC_nn
    rw [div_mul_cancel₀ _ hC] at hmul
    linarith

/-- **Spectral-to-`L²` Cauchy–Schwarz Bound:**
    Combines `fourier_l2_cauchy_schwarz_spectral` with `bessel_inequality_continuous`. -/
theorem fourier_spectral_inner_le_l2_norms (N : ℕ) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    (fourierA0 f * fourierA0 g +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
        (fourierCos f k * fourierCos g k + fourierSin f k * fourierSin g k)) ^ 2 ≤
      ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ ^ 2) *
      ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, g θ ^ 2) := by
  have hcs := fourier_l2_cauchy_schwarz_spectral N f g
  have hbf := bessel_inequality_continuous N hf
  have hbg := bessel_inequality_continuous N hg
  have hEf_nn : 0 ≤ fourierA0 f ^ 2 +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2) :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have hEg_nn : 0 ≤ fourierA0 g ^ 2 +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos g k ^ 2 + fourierSin g k ^ 2) :=
    add_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))))
  have hIg_nn : 0 ≤ (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, g θ ^ 2 :=
    le_trans hEg_nn hbg
  exact le_trans hcs (mul_le_mul hbf hbg hEg_nn (le_trans hEf_nn hbf))

/-! ## Section 2: Continuous Periodic Convolution-to-Product Fourier Theorem (`STD-16`) -/

/-- Normalized `2π`-periodic convolution `(f * g)(x) = (1/(2π)) ∫_{-π}^π f(x - θ) g(θ) dθ`. -/
noncomputable def periodicConv (f g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f (x - θ) * g θ

private lemma periodic_integral_sub_left' {h : ℝ → ℝ}
    (hh : Function.Periodic h (2 * Real.pi)) (x : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, h (x - θ) = ∫ u in (-Real.pi)..Real.pi, h u := by
  rw [intervalIntegral.integral_comp_sub_left h x]
  have hhi : x - -Real.pi = (x - Real.pi) + 2 * Real.pi := by ring
  have hhi0 : Real.pi = -Real.pi + 2 * Real.pi := by ring
  rw [hhi, hh.intervalIntegral_add_eq (x - Real.pi) (-Real.pi), ← hhi0]

private lemma fourierA0_reflect_shift {f : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) (x : ℝ) :
    fourierA0 (fun θ => f (x - θ)) = fourierA0 f := by
  unfold fourierA0
  rw [periodic_integral_sub_left' hf_per x]

private lemma fourierCos_reflect_shift {f : ℝ → ℝ} (hf : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (k : ℕ) (x : ℝ) :
    fourierCos (fun θ => f (x - θ)) k =
      fourierCos f k * Real.cos ((k : ℝ) * x) + fourierSin f k * Real.sin ((k : ℝ) * x) := by
  unfold fourierCos fourierSin
  let h : ℝ → ℝ := fun u => f u * Real.cos ((k : ℝ) * (x - u))
  have hh_per : Function.Periodic h (2 * Real.pi) := by
    intro u
    dsimp only [h]
    rw [hf_per u]
    have harg : (k : ℝ) * (x - (u + 2 * Real.pi)) =
        (k : ℝ) * (x - u) + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hsub :
      (∫ θ in (-Real.pi)..Real.pi, f (x - θ) * Real.cos ((k : ℝ) * θ)) =
        ∫ u in (-Real.pi)..Real.pi, h u := by
    have hcongr : (fun θ : ℝ => f (x - θ) * Real.cos ((k : ℝ) * θ)) = fun θ : ℝ => h (x - θ) := by
      funext θ; dsimp only [h]; ring_nf
    rw [hcongr]
    exact periodic_integral_sub_left' hh_per x
  rw [hsub]
  have hexp : h = fun u : ℝ =>
      (f u * Real.cos ((k : ℝ) * u)) * Real.cos ((k : ℝ) * x) +
        (f u * Real.sin ((k : ℝ) * u)) * Real.sin ((k : ℝ) * x) := by
    funext u
    dsimp only [h]
    have hmul : (k : ℝ) * (x - u) = (k : ℝ) * x - (k : ℝ) * u := by ring
    rw [hmul, Real.cos_sub]
    ring
  rw [hexp]
  have hi1 : IntervalIntegrable
      (fun u : ℝ => (f u * Real.cos ((k : ℝ) * u)) * Real.cos ((k : ℝ) * x))
      volume (-Real.pi) Real.pi :=
    ((hf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      continuous_const).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun u : ℝ => (f u * Real.sin ((k : ℝ) * u)) * Real.sin ((k : ℝ) * x))
      volume (-Real.pi) Real.pi :=
    ((hf.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  ring

private lemma fourierSin_reflect_shift {f : ℝ → ℝ} (hf : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) (k : ℕ) (x : ℝ) :
    fourierSin (fun θ => f (x - θ)) k =
      fourierCos f k * Real.sin ((k : ℝ) * x) - fourierSin f k * Real.cos ((k : ℝ) * x) := by
  unfold fourierCos fourierSin
  let h : ℝ → ℝ := fun u => f u * Real.sin ((k : ℝ) * (x - u))
  have hh_per : Function.Periodic h (2 * Real.pi) := by
    intro u
    dsimp only [h]
    rw [hf_per u]
    have harg : (k : ℝ) * (x - (u + 2 * Real.pi)) =
        (k : ℝ) * (x - u) + ((-(k : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.sin_add_int_mul_two_pi]
  have hsub :
      (∫ θ in (-Real.pi)..Real.pi, f (x - θ) * Real.sin ((k : ℝ) * θ)) =
        ∫ u in (-Real.pi)..Real.pi, h u := by
    have hcongr : (fun θ : ℝ => f (x - θ) * Real.sin ((k : ℝ) * θ)) = fun θ : ℝ => h (x - θ) := by
      funext θ; dsimp only [h]; ring_nf
    rw [hcongr]
    exact periodic_integral_sub_left' hh_per x
  rw [hsub]
  have hexp : h = fun u : ℝ =>
      (f u * Real.cos ((k : ℝ) * u)) * Real.sin ((k : ℝ) * x) -
        (f u * Real.sin ((k : ℝ) * u)) * Real.cos ((k : ℝ) * x) := by
    funext u
    dsimp only [h]
    have hmul : (k : ℝ) * (x - u) = (k : ℝ) * x - (k : ℝ) * u := by ring
    rw [hmul, Real.sin_sub]
    ring
  rw [hexp]
  have hi1 : IntervalIntegrable
      (fun u : ℝ => (f u * Real.cos ((k : ℝ) * u)) * Real.sin ((k : ℝ) * x))
      volume (-Real.pi) Real.pi :=
    ((hf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).mul
      continuous_const).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun u : ℝ => (f u * Real.sin ((k : ℝ) * u)) * Real.cos ((k : ℝ) * x))
      volume (-Real.pi) Real.pi :=
    ((hf.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).mul
      continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  ring

theorem periodicConv_periodic {f g : ℝ → ℝ}
    (hf_per : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (periodicConv f g) (2 * Real.pi) := by
  intro x
  unfold periodicConv
  congr 1
  have hpt : (fun θ : ℝ => f (x + 2 * Real.pi - θ) * g θ) =
      fun θ : ℝ => f (x - θ) * g θ := by
    funext θ
    have harg : x + 2 * Real.pi - θ = (x - θ) + 2 * Real.pi := by ring
    rw [harg, hf_per (x - θ)]
  rw [hpt]

theorem periodicConv_lipschitz {f g : ℝ → ℝ} {Lf Mg : ℝ}
    (hLf : 0 ≤ Lf)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ Lf * |a - b|)
    (hg_cont : Continuous g) (hg_bdd : ∀ θ : ℝ, |g θ| ≤ Mg) :
    ∀ x y : ℝ, |periodicConv f g x - periodicConv f g y| ≤ (Lf * Mg) * |x - y| := by
  intro x y
  have hf_cont : Continuous f := continuous_of_lip hf_lip
  have hpi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hneg_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  unfold periodicConv
  rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hpi_pos)]
  have hi1 : IntervalIntegrable (fun θ : ℝ => f (x - θ) * g θ) volume (-Real.pi) Real.pi :=
    ((hf_cont.comp (continuous_const.sub continuous_id)).mul hg_cont).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => f (y - θ) * g θ) volume (-Real.pi) Real.pi :=
    ((hf_cont.comp (continuous_const.sub continuous_id)).mul hg_cont).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have hnorm_le :
      |∫ θ in (-Real.pi)..Real.pi, (f (x - θ) * g θ - f (y - θ) * g θ)| ≤
        ∫ θ in (-Real.pi)..Real.pi, |(f (x - θ) - f (y - θ)) * g θ| := by
    have hpt : (fun θ : ℝ => f (x - θ) * g θ - f (y - θ) * g θ) =
        fun θ : ℝ => (f (x - θ) - f (y - θ)) * g θ := by
      funext θ; ring
    rw [hpt]
    simpa [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm
        (f := fun θ : ℝ => (f (x - θ) - f (y - θ)) * g θ) hneg_le)
  have hpt_le : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |(f (x - θ) - f (y - θ)) * g θ| ≤ (Lf * Mg) * |x - y| := by
    intro θ _
    rw [abs_mul]
    have h1 := hf_lip (x - θ) (y - θ)
    have hdiff : (x - θ) - (y - θ) = x - y := by ring
    rw [hdiff] at h1
    have h2 := hg_bdd θ
    calc |f (x - θ) - f (y - θ)| * |g θ|
        ≤ (Lf * |x - y|) * Mg :=
          mul_le_mul h1 h2 (abs_nonneg _) (mul_nonneg hLf (abs_nonneg _))
      _ = (Lf * Mg) * |x - y| := by ring
  have hint_le :
      (∫ θ in (-Real.pi)..Real.pi, |(f (x - θ) - f (y - θ)) * g θ|) ≤
        ∫ _θ in (-Real.pi)..Real.pi, (Lf * Mg) * |x - y| := by
    refine intervalIntegral.integral_mono_on hneg_le ?_
      (continuous_const.intervalIntegrable _ _) hpt_le
    exact (((hf_cont.comp (continuous_const.sub continuous_id)).sub
      (hf_cont.comp (continuous_const.sub continuous_id))).mul hg_cont).abs.intervalIntegrable _ _
  have hconst :
      (∫ _θ in (-Real.pi)..Real.pi, (Lf * Mg) * |x - y|) =
        (2 * Real.pi) * ((Lf * Mg) * |x - y|) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [hconst] at hint_le
  have htot := le_trans hnorm_le hint_le
  calc (1 / (2 * Real.pi)) * |∫ θ in (-Real.pi)..Real.pi, (f (x - θ) * g θ - f (y - θ) * g θ)|
      ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * ((Lf * Mg) * |x - y|)) :=
        mul_le_mul_of_nonneg_left htot (le_of_lt (one_div_pos.mpr hpi_pos))
    _ = (Lf * Mg) * |x - y| := by
        have hne : 2 * Real.pi ≠ 0 := ne_of_gt hpi_pos
        field_simp [hne]

/-- **Pointwise Fourier Series of Periodic Convolution (via Plancherel):**
    For any two `2π`-periodic Lipschitz functions `f, g` and any `x : ℝ`, the convolution
    `periodicConv f g x` equals the limit of its trigonometric product series. -/
theorem periodicConv_fourier_series_tendsto {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ Lf * |a - b|)
    (hg_lip : ∀ a b : ℝ, |g a - g b| ≤ Lg * |a - b|)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_per : Function.Periodic g (2 * Real.pi)) (x : ℝ) :
    Filter.Tendsto
      (fun N : ℕ =>
        fourierA0 f * fourierA0 g +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
            ((fourierCos f k * fourierCos g k - fourierSin f k * fourierSin g k) *
                Real.cos ((k : ℝ) * x) +
              (fourierCos f k * fourierSin g k + fourierSin f k * fourierCos g k) *
                Real.sin ((k : ℝ) * x)))
      Filter.atTop (nhds (periodicConv f g x)) := by
  have hf_cont : Continuous f := continuous_of_lip hf_lip
  have hfx_lip : ∀ a b : ℝ, |f (x - a) - f (x - b)| ≤ Lf * |a - b| := by
    intro a b
    have h := hf_lip (x - a) (x - b)
    have hrew : (x - a) - (x - b) = -(a - b) := by ring
    rwa [hrew, abs_neg] at h
  have hfx_per : Function.Periodic (fun θ => f (x - θ)) (2 * Real.pi) := by
    intro θ
    have h1 := hf_per (x - θ - 2 * Real.pi)
    have harg1 : x - θ - 2 * Real.pi + 2 * Real.pi = x - θ := by ring
    have harg2 : x - (θ + 2 * Real.pi) = x - θ - 2 * Real.pi := by ring
    rw [harg1] at h1
    dsimp only
    rw [harg2, ← h1]
  have hp := plancherel_identity_periodic_lipschitz hLf hLg hfx_lip hg_lip hfx_per hg_per
  have hseq :
      (fun N : ℕ =>
        fourierA0 (fun θ => f (x - θ)) * fourierA0 g +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
            (fourierCos (fun θ => f (x - θ)) k * fourierCos g k +
              fourierSin (fun θ => f (x - θ)) k * fourierSin g k)) =
      fun N : ℕ =>
        fourierA0 f * fourierA0 g +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
            ((fourierCos f k * fourierCos g k - fourierSin f k * fourierSin g k) *
                Real.cos ((k : ℝ) * x) +
              (fourierCos f k * fourierSin g k + fourierSin f k * fourierCos g k) *
                Real.sin ((k : ℝ) * x)) := by
    funext N
    rw [fourierA0_reflect_shift hf_per x]
    congr 1; congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [fourierCos_reflect_shift hf_cont hf_per k x, fourierSin_reflect_shift hf_cont hf_per k x]
    ring
  rw [hseq] at hp
  exact hp

private noncomputable def convPartialSum (f g : ℝ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  trigPoly N (fourierA0 f * fourierA0 g)
    (fun k => (1 / 2 : ℝ) * (fourierCos f k * fourierCos g k - fourierSin f k * fourierSin g k))
    (fun k => (1 / 2 : ℝ) * (fourierCos f k * fourierSin g k + fourierSin f k * fourierCos g k)) x

private lemma convPartialSum_eq (f g : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    convPartialSum f g N x =
      fourierA0 f * fourierA0 g +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N,
          ((fourierCos f k * fourierCos g k - fourierSin f k * fourierSin g k) *
              Real.cos ((k : ℝ) * x) +
            (fourierCos f k * fourierSin g k + fourierSin f k * fourierCos g k) *
              Real.sin ((k : ℝ) * x)) := by
  unfold convPartialSum trigPoly
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma conv_term_abs_le (f g : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    |(1 / 2 : ℝ) *
        ((fourierCos f k * fourierCos g k - fourierSin f k * fourierSin g k) *
            Real.cos ((k : ℝ) * x) +
          (fourierCos f k * fourierSin g k + fourierSin f k * fourierCos g k) *
            Real.sin ((k : ℝ) * x))| ≤
      (1 / 2 : ℝ) *
        ((fourierCos f k ^ 2 + fourierSin f k ^ 2) +
          (fourierCos g k ^ 2 + fourierSin g k ^ 2)) := by
  set af := fourierCos f k
  set bf := fourierSin f k
  set ag := fourierCos g k
  set bg := fourierSin g k
  have h1 : |af * ag - bf * bg| ≤ |af * ag| + |bf * bg| := abs_sub _ _
  have h2 : |af * bg + bf * ag| ≤ |af * bg| + |bf * ag| := abs_add_le _ _
  have hc : |Real.cos ((k : ℝ) * x)| ≤ 1 := Real.abs_cos_le_one _
  have hs : |Real.sin ((k : ℝ) * x)| ≤ 1 := Real.abs_sin_le_one _
  have h3 : |(af * ag - bf * bg) * Real.cos ((k : ℝ) * x) +
      (af * bg + bf * ag) * Real.sin ((k : ℝ) * x)| ≤
      |af * ag - bf * bg| + |af * bg + bf * ag| := by
    calc |(af * ag - bf * bg) * Real.cos ((k : ℝ) * x) +
            (af * bg + bf * ag) * Real.sin ((k : ℝ) * x)|
        ≤ |(af * ag - bf * bg) * Real.cos ((k : ℝ) * x)| +
            |(af * bg + bf * ag) * Real.sin ((k : ℝ) * x)| := abs_add_le _ _
      _ = |af * ag - bf * bg| * |Real.cos ((k : ℝ) * x)| +
            |af * bg + bf * ag| * |Real.sin ((k : ℝ) * x)| := by rw [abs_mul, abs_mul]
      _ ≤ |af * ag - bf * bg| * 1 + |af * bg + bf * ag| * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hc (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
      _ = |af * ag - bf * bg| + |af * bg + bf * ag| := by ring
  have ham : |af * ag| + |bf * bg| + (|af * bg| + |bf * ag|) ≤
      (af ^ 2 + bf ^ 2) + (ag ^ 2 + bg ^ 2) := by
    have h1' : 2 * |af * ag| ≤ af ^ 2 + ag ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_abs af, sq_abs ag, sq_nonneg (|af| - |ag|)]
    have h2' : 2 * |bf * bg| ≤ bf ^ 2 + bg ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_abs bf, sq_abs bg, sq_nonneg (|bf| - |bg|)]
    have h3' : 2 * |af * bg| ≤ af ^ 2 + bg ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_abs af, sq_abs bg, sq_nonneg (|af| - |bg|)]
    have h4' : 2 * |bf * ag| ≤ bf ^ 2 + ag ^ 2 := by
      rw [abs_mul]
      nlinarith [sq_abs bf, sq_abs ag, sq_nonneg (|bf| - |ag|)]
    linarith
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  linarith

private lemma periodicConv_uniform_convPartialSum {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ Lf * |a - b|)
    (hg_lip : ∀ a b : ℝ, |g a - g b| ≤ Lg * |a - b|)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_per : Function.Periodic g (2 * Real.pi))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : ℝ, |periodicConv f g x - convPartialSum f g N x| ≤ ε := by
  have hf_cont : Continuous f := continuous_of_lip hf_lip
  have hg_cont : Continuous g := continuous_of_lip hg_lip
  let b : ℕ → ℝ := fun k =>
    (1 / 2 : ℝ) * ((fourierCos f (k + 1) ^ 2 + fourierSin f (k + 1) ^ 2) +
      (fourierCos g (k + 1) ^ 2 + fourierSin g (k + 1) ^ 2))
  have hb_sum : Summable b := by
    have hsum : Summable (fun k : ℕ =>
        (fourierCos f (k + 1) ^ 2 + fourierSin f (k + 1) ^ 2) +
          (fourierCos g (k + 1) ^ 2 + fourierSin g (k + 1) ^ 2)) :=
      (fourier_sq_summable hf_cont).add (fourier_sq_summable hg_cont)
    exact hsum.mul_left (1 / 2 : ℝ)
  have hb_nn : ∀ k : ℕ, 0 ≤ b k := fun k =>
    mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (add_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hps_tend := hb_sum.hasSum.tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hps_tend
  rcases hps_tend (ε / 2) (by linarith) with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun N hN x => ?_⟩
  have htend_x : Filter.Tendsto (fun M : ℕ => convPartialSum f g M x)
      Filter.atTop (nhds (periodicConv f g x)) := by
    have h := periodicConv_fourier_series_tendsto hLf hLg hf_lip hg_lip hf_per hg_per x
    have hcongr : (fun M : ℕ => convPartialSum f g M x) =
        fun M : ℕ =>
          fourierA0 f * fourierA0 g +
            (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 M,
              ((fourierCos f k * fourierCos g k - fourierSin f k * fourierSin g k) *
                  Real.cos ((k : ℝ) * x) +
                (fourierCos f k * fourierSin g k + fourierSin f k * fourierCos g k) *
                  Real.sin ((k : ℝ) * x)) := funext (fun M => convPartialSum_eq f g M x)
    rwa [hcongr]
  have hbound_M : ∀ M ≥ N, |convPartialSum f g M x - convPartialSum f g N x| ≤ ε := by
    intro M hMN
    have hdiff_eq :
        convPartialSum f g M x - convPartialSum f g N x =
          ∑ k ∈ Finset.Icc (N + 1) M,
            (1 / 2 : ℝ) *
              ((fourierCos f k * fourierCos g k - fourierSin f k * fourierSin g k) *
                  Real.cos ((k : ℝ) * x) +
                (fourierCos f k * fourierSin g k + fourierSin f k * fourierCos g k) *
                  Real.sin ((k : ℝ) * x)) := by
      rw [convPartialSum_eq, convPartialSum_eq]
      have hsplit : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Icc (N + 1) M := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_union]
        omega
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) M) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Icc] at hk1 hk2
        omega
      rw [hsplit, Finset.sum_union hdisj, mul_add]
      set S1 : ℝ := ∑ k ∈ Finset.Icc 1 N,
        ((fourierCos f k * fourierCos g k - fourierSin f k * fourierSin g k) *
            Real.cos ((k : ℝ) * x) +
          (fourierCos f k * fourierSin g k + fourierSin f k * fourierCos g k) *
            Real.sin ((k : ℝ) * x))
      set S2 : ℝ := ∑ k ∈ Finset.Icc (N + 1) M,
        ((fourierCos f k * fourierCos g k - fourierSin f k * fourierSin g k) *
            Real.cos ((k : ℝ) * x) +
          (fourierCos f k * fourierSin g k + fourierSin f k * fourierCos g k) *
            Real.sin ((k : ℝ) * x))
      have hcancel :
          (fourierA0 f * fourierA0 g + ((1 / 2 : ℝ) * S1 + (1 / 2 : ℝ) * S2)) -
            (fourierA0 f * fourierA0 g + (1 / 2 : ℝ) * S1) = (1 / 2 : ℝ) * S2 := by ring
      rw [hcancel, Finset.mul_sum]
    rw [hdiff_eq]
    have habs_sum :
        |∑ k ∈ Finset.Icc (N + 1) M,
            (1 / 2 : ℝ) *
              ((fourierCos f k * fourierCos g k - fourierSin f k * fourierSin g k) *
                  Real.cos ((k : ℝ) * x) +
                (fourierCos f k * fourierSin g k + fourierSin f k * fourierCos g k) *
                  Real.sin ((k : ℝ) * x))| ≤
          ∑ k ∈ Finset.Icc (N + 1) M,
            (1 / 2 : ℝ) *
              ((fourierCos f k ^ 2 + fourierSin f k ^ 2) +
                (fourierCos g k ^ 2 + fourierSin g k ^ 2)) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _)
        (Finset.sum_le_sum (fun k _ => conv_term_abs_le f g k x))
    have hshift_eq :
        (∑ k ∈ Finset.Icc (N + 1) M,
            (1 / 2 : ℝ) *
              ((fourierCos f k ^ 2 + fourierSin f k ^ 2) +
                (fourierCos g k ^ 2 + fourierSin g k ^ 2))) =
          (∑ k ∈ Finset.range M, b k) - (∑ k ∈ Finset.range N, b k) := by
      have h1 : ∀ n : ℕ,
          ∑ k ∈ Finset.range n, b k =
            ∑ k ∈ Finset.Icc 1 n,
              (1 / 2 : ℝ) *
                ((fourierCos f k ^ 2 + fourierSin f k ^ 2) +
                  (fourierCos g k ^ 2 + fourierSin g k ^ 2)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : n + 1 ∉ Finset.Icc 1 n := by simp only [Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert hnot]
          dsimp only [b]; ring
      rw [h1 M, h1 N]
      have hsplit : Finset.Icc 1 M = Finset.Icc 1 N ∪ Finset.Icc (N + 1) M := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) M) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2; simp only [Finset.mem_Icc] at hk1 hk2; omega
      rw [hsplit, Finset.sum_union hdisj]
      ring
    have hM := hN₀ M (le_trans hN hMN)
    have hN' := hN₀ N hN
    rw [Real.dist_eq] at hM hN'
    have htri : |(∑ k ∈ Finset.range M, b k) - (∑ k ∈ Finset.range N, b k)| < ε := by
      have hsub_eq : (∑ k ∈ Finset.range M, b k) - (∑ k ∈ Finset.range N, b k) =
          ((∑ k ∈ Finset.range M, b k) - ∑' k, b k) -
            ((∑ k ∈ Finset.range N, b k) - ∑' k, b k) := by ring
      rw [hsub_eq]
      exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
    have hdiff_nn : 0 ≤ (∑ k ∈ Finset.range M, b k) - (∑ k ∈ Finset.range N, b k) := by
      rw [← hshift_eq]
      exact Finset.sum_nonneg (fun k _ =>
        mul_nonneg (by norm_num)
          (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
            (add_nonneg (sq_nonneg _) (sq_nonneg _))))
    rw [abs_of_nonneg hdiff_nn] at htri
    linarith
  have hlim_abs : Filter.Tendsto (fun M : ℕ => |convPartialSum f g M x - convPartialSum f g N x|)
      Filter.atTop (nhds |periodicConv f g x - convPartialSum f g N x|) :=
    (htend_x.sub tendsto_const_nhds).abs
  exact le_of_tendsto hlim_abs (Filter.eventually_atTop.mpr ⟨N, hbound_M⟩)

private lemma fourierA0_trigPoly (N : ℕ) (c0 : ℝ) (a b : ℕ → ℝ) :
    fourierA0 (trigPoly N c0 a b) = c0 := by
  unfold fourierA0 trigPoly
  have hconst : IntervalIntegrable (fun _ : ℝ => c0) volume (-Real.pi) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hsum_int : IntervalIntegrable
      (fun θ : ℝ => ∑ k ∈ Finset.Icc 1 N,
        (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ)))
      volume (-Real.pi) Real.pi :=
    (continuous_finset_sum _ (fun k _ =>
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hconst hsum_int]
  have hzero :
      (∫ θ in (-Real.pi)..Real.pi, ∑ k ∈ Finset.Icc 1 N,
        (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))) = 0 := by
    rw [intervalIntegral.integral_finset_sum]
    · apply Finset.sum_eq_zero
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hi1 : IntervalIntegrable (fun θ : ℝ => a k * Real.cos ((k : ℝ) * θ))
          volume (-Real.pi) Real.pi :=
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun θ : ℝ => b k * Real.sin ((k : ℝ) * θ))
          volume (-Real.pi) Real.pi :=
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral_cos_nat_mul hk1, intervalIntegral_sin_nat_mul k]
      ring
    · intro k _
      exact ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  rw [hzero, add_zero, intervalIntegral.integral_const, smul_eq_mul]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi_ne]
  ring

private lemma fourierCos_trigPoly {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (c0 : ℝ) (a b : ℕ → ℝ) :
    fourierCos (trigPoly N c0 a b) m = a m := by
  unfold fourierCos trigPoly
  have hpt :
      (fun θ : ℝ =>
        (c0 + ∑ k ∈ Finset.Icc 1 N,
          (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))) *
            Real.cos ((m : ℝ) * θ)) =
      fun θ : ℝ =>
        c0 * Real.cos ((m : ℝ) * θ) +
          ∑ k ∈ Finset.Icc 1 N,
            (a k * (Real.cos ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) +
              b k * (Real.sin ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ))) := by
    funext θ
    rw [add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hpt]
  have hcm : Continuous (fun θ : ℝ => Real.cos ((m : ℝ) * θ)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hi_c0 : IntervalIntegrable (fun θ : ℝ => c0 * Real.cos ((m : ℝ) * θ))
      volume (-Real.pi) Real.pi := (continuous_const.mul hcm).intervalIntegrable _ _
  have hi_sum : IntervalIntegrable
      (fun θ : ℝ => ∑ k ∈ Finset.Icc 1 N,
        (a k * (Real.cos ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) +
          b k * (Real.sin ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ))))
      volume (-Real.pi) Real.pi :=
    (continuous_finset_sum _ (fun k _ =>
      (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hcm)).add
      (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hcm)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi_c0 hi_sum,
      intervalIntegral.integral_const_mul, intervalIntegral_cos_nat_mul hm1, mul_zero, zero_add]
  rw [intervalIntegral.integral_finset_sum]
  · have hterm : ∀ k ∈ Finset.Icc 1 N,
        (∫ θ in (-Real.pi)..Real.pi,
          (a k * (Real.cos ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) +
            b k * (Real.sin ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)))) =
        if k = m then a m * Real.pi else 0 := by
      intro k hk
      have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hsk : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      have hi1 : IntervalIntegrable
          (fun θ : ℝ => a k * (Real.cos ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)))
          volume (-Real.pi) Real.pi :=
        (continuous_const.mul (hck.mul hcm)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun θ : ℝ => b k * (Real.sin ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)))
          volume (-Real.pi) Real.pi :=
        (continuous_const.mul (hsk.mul hcm)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hsc : (∫ θ in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) = 0 := by
        have hcomm : (fun θ : ℝ => Real.sin ((k : ℝ) * θ) * Real.cos ((m : ℝ) * θ)) =
            fun θ : ℝ => Real.cos ((m : ℝ) * θ) * Real.sin ((k : ℝ) * θ) := by
          funext θ; ring
        rw [hcomm]
        exact intervalIntegral_cos_mul_sin m k
      rw [hsc, mul_zero, add_zero, intervalIntegral_cos_mul_cos k m]
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      by_cases hkm : k = m
      · subst hkm; simp [hk0]
      · simp [hkm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hm_mem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm1, hmN⟩
    simp only [hm_mem, ↓reduceIte]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi_ne]
  · intro k _
    have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hsk : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact ((continuous_const.mul (hck.mul hcm)).add
      (continuous_const.mul (hsk.mul hcm))).intervalIntegrable _ _

private lemma fourierSin_trigPoly {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N)
    (c0 : ℝ) (a b : ℕ → ℝ) :
    fourierSin (trigPoly N c0 a b) m = b m := by
  unfold fourierSin trigPoly
  have hpt :
      (fun θ : ℝ =>
        (c0 + ∑ k ∈ Finset.Icc 1 N,
          (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))) *
            Real.sin ((m : ℝ) * θ)) =
      fun θ : ℝ =>
        c0 * Real.sin ((m : ℝ) * θ) +
          ∑ k ∈ Finset.Icc 1 N,
            (a k * (Real.cos ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)) +
              b k * (Real.sin ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ))) := by
    funext θ
    rw [add_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hpt]
  have hsm : Continuous (fun θ : ℝ => Real.sin ((m : ℝ) * θ)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hi_c0 : IntervalIntegrable (fun θ : ℝ => c0 * Real.sin ((m : ℝ) * θ))
      volume (-Real.pi) Real.pi := (continuous_const.mul hsm).intervalIntegrable _ _
  have hi_sum : IntervalIntegrable
      (fun θ : ℝ => ∑ k ∈ Finset.Icc 1 N,
        (a k * (Real.cos ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)) +
          b k * (Real.sin ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ))))
      volume (-Real.pi) Real.pi :=
    (continuous_finset_sum _ (fun k _ =>
      (continuous_const.mul ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul hsm)).add
      (continuous_const.mul ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul hsm)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi_c0 hi_sum,
      intervalIntegral.integral_const_mul, intervalIntegral_sin_nat_mul m, mul_zero, zero_add]
  rw [intervalIntegral.integral_finset_sum]
  · have hterm : ∀ k ∈ Finset.Icc 1 N,
        (∫ θ in (-Real.pi)..Real.pi,
          (a k * (Real.cos ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)) +
            b k * (Real.sin ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)))) =
        if k = m then b m * Real.pi else 0 := by
      intro k hk
      have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hsk : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      have hi1 : IntervalIntegrable
          (fun θ : ℝ => a k * (Real.cos ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)))
          volume (-Real.pi) Real.pi :=
        (continuous_const.mul (hck.mul hsm)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun θ : ℝ => b k * (Real.sin ((k : ℝ) * θ) * Real.sin ((m : ℝ) * θ)))
          volume (-Real.pi) Real.pi :=
        (continuous_const.mul (hsk.mul hsm)).intervalIntegrable _ _
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [intervalIntegral.integral_add hi1 hi2,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral_cos_mul_sin k m, mul_zero, zero_add,
          intervalIntegral_sin_mul_sin hk1 hm1]
      by_cases hkm : k = m
      · subst hkm; simp
      · simp [hkm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hm_mem : m ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨hm1, hmN⟩
    simp only [hm_mem, ↓reduceIte]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi_ne]
  · intro k _
    have hck : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hsk : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
      Real.continuous_sin.comp (continuous_const.mul continuous_id)
    exact ((continuous_const.mul (hck.mul hsm)).add
      (continuous_const.mul (hsk.mul hsm))).intervalIntegrable _ _

private lemma trigPoly_cont (N : ℕ) (c0 : ℝ) (a b : ℕ → ℝ) :
    Continuous (trigPoly N c0 a b) := by
  unfold trigPoly
  refine continuous_const.add (continuous_finset_sum _ (fun k _ => ?_))
  exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

/-- **Convolution-to-Product DC Coefficient (`STD-16`):**
    `fourierA0 (periodicConv f g) = fourierA0 f * fourierA0 g`. -/
theorem fourierA0_periodicConv {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ Lf * |a - b|)
    (hg_lip : ∀ a b : ℝ, |g a - g b| ≤ Lg * |a - b|)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_per : Function.Periodic g (2 * Real.pi)) :
    fourierA0 (periodicConv f g) = fourierA0 f * fourierA0 g := by
  have hg_cont : Continuous g := continuous_of_lip hg_lip
  rcases periodic_continuous_bounded hg_cont hg_per with ⟨Mg, _, hg_bdd⟩
  have hconv_cont : Continuous (periodicConv f g) :=
    continuous_of_lip (periodicConv_lipschitz hLf hf_lip hg_cont hg_bdd)
  by_contra hne
  set δ : ℝ := |fourierA0 (periodicConv f g) - fourierA0 f * fourierA0 g|
  have hpos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases periodicConv_uniform_convPartialSum hLf hLg hf_lip hg_lip hf_per hg_per
      (by linarith : 0 < δ / 2)
      with ⟨N₀, hN₀⟩
  have hS_cont : Continuous (convPartialSum f g N₀) := trigPoly_cont N₀ _ _ _
  have hdiff : fourierA0 (periodicConv f g) - fourierA0 f * fourierA0 g =
      (1 / (2 * Real.pi)) * ∫ x in (-Real.pi)..Real.pi,
        (periodicConv f g x - convPartialSum f g N₀ x) := by
    have h0 := fourierA0_trigPoly N₀ (fourierA0 f * fourierA0 g)
      (fun k => (1 / 2 : ℝ) * (fourierCos f k * fourierCos g k - fourierSin f k * fourierSin g k))
      (fun k => (1 / 2 : ℝ) * (fourierCos f k * fourierSin g k + fourierSin f k * fourierCos g k))
    change fourierA0 (convPartialSum f g N₀) = fourierA0 f * fourierA0 g at h0
    rw [← h0, ← fourierA0_sub hconv_cont hS_cont]
    rfl
  have hneg_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hpi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hle : δ ≤ δ / 2 := by
    have hδ_eq : δ = (1 / (2 * Real.pi)) *
        |∫ x in (-Real.pi)..Real.pi, (periodicConv f g x - convPartialSum f g N₀ x)| := by
      dsimp only [δ]
      rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hpi_pos)]
    have h1 : |∫ x in (-Real.pi)..Real.pi, (periodicConv f g x - convPartialSum f g N₀ x)| ≤
        ∫ x in (-Real.pi)..Real.pi, |periodicConv f g x - convPartialSum f g N₀ x| := by
      simpa [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := fun x : ℝ => periodicConv f g x - convPartialSum f g N₀ x) hneg_le)
    have h2 : (∫ x in (-Real.pi)..Real.pi, |periodicConv f g x - convPartialSum f g N₀ x|) ≤
        ∫ _x in (-Real.pi)..Real.pi, (δ / 2) :=
      intervalIntegral.integral_mono_on hneg_le
        ((hconv_cont.sub hS_cont).abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _)
        (fun x _ => hN₀ N₀ (le_refl N₀) x)
    have hconst :
        (∫ _x in (-Real.pi)..Real.pi, (δ / 2)) = (2 * Real.pi) * (δ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst] at h2
    have htot := le_trans h1 h2
    have hne_pi : 2 * Real.pi ≠ 0 := ne_of_gt hpi_pos
    calc δ = (1 / (2 * Real.pi)) * |∫ x in (-Real.pi)..Real.pi,
            (periodicConv f g x - convPartialSum f g N₀ x)| := hδ_eq
      _ ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * (δ / 2)) :=
          mul_le_mul_of_nonneg_left htot (le_of_lt (one_div_pos.mpr hpi_pos))
      _ = δ / 2 := by field_simp [hne_pi]
  linarith

/-- **Convolution-to-Product Cosine Coefficient (`STD-16`):**
    For `1 ≤ m`, `fourierCos (periodicConv f g) m = (1/2) * (a_m(f) a_m(g) - b_m(f) b_m(g))`. -/
theorem fourierCos_periodicConv {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ Lf * |a - b|)
    (hg_lip : ∀ a b : ℝ, |g a - g b| ≤ Lg * |a - b|)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_per : Function.Periodic g (2 * Real.pi)) {m : ℕ} (hm : 1 ≤ m) :
    fourierCos (periodicConv f g) m =
      (1 / 2 : ℝ) * (fourierCos f m * fourierCos g m - fourierSin f m * fourierSin g m) := by
  have hg_cont : Continuous g := continuous_of_lip hg_lip
  rcases periodic_continuous_bounded hg_cont hg_per with ⟨Mg, _, hg_bdd⟩
  have hconv_cont : Continuous (periodicConv f g) :=
    continuous_of_lip (periodicConv_lipschitz hLf hf_lip hg_cont hg_bdd)
  set rhs : ℝ := (1 / 2 : ℝ) * (fourierCos f m * fourierCos g m - fourierSin f m * fourierSin g m)
  by_contra hne
  set δ : ℝ := |fourierCos (periodicConv f g) m - rhs|
  have hpos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases periodicConv_uniform_convPartialSum hLf hLg hf_lip hg_lip hf_per hg_per
      (by linarith : 0 < δ / 4) with ⟨N₀, hN₀⟩
  set N : ℕ := max N₀ m
  have hS_cont : Continuous (convPartialSum f g N) := trigPoly_cont N _ _ _
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hm_le : m ≤ N := le_max_right _ _
  have hSN : fourierCos (convPartialSum f g N) m = rhs :=
    fourierCos_trigPoly hm hm_le _ _ _
  have hdiff : fourierCos (periodicConv f g) m - rhs =
      (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi,
        (periodicConv f g x - convPartialSum f g N x) * Real.cos ((m : ℝ) * x) := by
    rw [← hSN, ← fourierCos_sub hconv_cont hS_cont m]
    rfl
  have hneg_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hcm : Continuous (fun x : ℝ => Real.cos ((m : ℝ) * x)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hle : δ ≤ δ / 2 := by
    have hδ_eq : δ = (1 / Real.pi) *
        |∫ x in (-Real.pi)..Real.pi,
          (periodicConv f g x - convPartialSum f g N x) * Real.cos ((m : ℝ) * x)| := by
      dsimp only [δ]
      rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    have h1 : |∫ x in (-Real.pi)..Real.pi,
          (periodicConv f g x - convPartialSum f g N x) * Real.cos ((m : ℝ) * x)| ≤
        ∫ x in (-Real.pi)..Real.pi,
          |(periodicConv f g x - convPartialSum f g N x) * Real.cos ((m : ℝ) * x)| := by
      simpa [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := fun x : ℝ => (periodicConv f g x - convPartialSum f g N x) * Real.cos ((m : ℝ) * x))
          hneg_le)
    have h2 : (∫ x in (-Real.pi)..Real.pi,
          |(periodicConv f g x - convPartialSum f g N x) * Real.cos ((m : ℝ) * x)|) ≤
        ∫ _x in (-Real.pi)..Real.pi, (δ / 4) := by
      refine intervalIntegral.integral_mono_on hneg_le
        (((hconv_cont.sub hS_cont).mul hcm).abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun x _ => ?_)
      rw [abs_mul]
      calc |periodicConv f g x - convPartialSum f g N x| * |Real.cos ((m : ℝ) * x)|
          ≤ (δ / 4) * 1 :=
            mul_le_mul (hN₀ N hN_ge x) (Real.abs_cos_le_one _) (abs_nonneg _) (by linarith)
        _ = δ / 4 := mul_one _
    have hconst :
        (∫ _x in (-Real.pi)..Real.pi, (δ / 4)) = (2 * Real.pi) * (δ / 4) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst] at h2
    have htot := le_trans h1 h2
    have hne_pi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    calc δ = (1 / Real.pi) * |∫ x in (-Real.pi)..Real.pi,
            (periodicConv f g x - convPartialSum f g N x) * Real.cos ((m : ℝ) * x)| := hδ_eq
      _ ≤ (1 / Real.pi) * ((2 * Real.pi) * (δ / 4)) :=
          mul_le_mul_of_nonneg_left htot (le_of_lt (one_div_pos.mpr Real.pi_pos))
      _ = δ / 2 := by field_simp [hne_pi]; ring
  linarith

/-- **Convolution-to-Product Sine Coefficient (`STD-16`):**
    For `1 ≤ m`, `fourierSin (periodicConv f g) m = (1/2) * (a_m(f) b_m(g) + b_m(f) a_m(g))`. -/
theorem fourierSin_periodicConv {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ Lf * |a - b|)
    (hg_lip : ∀ a b : ℝ, |g a - g b| ≤ Lg * |a - b|)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_per : Function.Periodic g (2 * Real.pi)) {m : ℕ} (hm : 1 ≤ m) :
    fourierSin (periodicConv f g) m =
      (1 / 2 : ℝ) * (fourierCos f m * fourierSin g m + fourierSin f m * fourierCos g m) := by
  have hg_cont : Continuous g := continuous_of_lip hg_lip
  rcases periodic_continuous_bounded hg_cont hg_per with ⟨Mg, _, hg_bdd⟩
  have hconv_cont : Continuous (periodicConv f g) :=
    continuous_of_lip (periodicConv_lipschitz hLf hf_lip hg_cont hg_bdd)
  set rhs : ℝ := (1 / 2 : ℝ) * (fourierCos f m * fourierSin g m + fourierSin f m * fourierCos g m)
  by_contra hne
  set δ : ℝ := |fourierSin (periodicConv f g) m - rhs|
  have hpos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
  rcases periodicConv_uniform_convPartialSum hLf hLg hf_lip hg_lip hf_per hg_per
      (by linarith : 0 < δ / 4) with ⟨N₀, hN₀⟩
  set N : ℕ := max N₀ m
  have hS_cont : Continuous (convPartialSum f g N) := trigPoly_cont N _ _ _
  have hN_ge : N₀ ≤ N := le_max_left _ _
  have hm_le : m ≤ N := le_max_right _ _
  have hSN : fourierSin (convPartialSum f g N) m = rhs :=
    fourierSin_trigPoly hm hm_le _ _ _
  have hdiff : fourierSin (periodicConv f g) m - rhs =
      (1 / Real.pi) * ∫ x in (-Real.pi)..Real.pi,
        (periodicConv f g x - convPartialSum f g N x) * Real.sin ((m : ℝ) * x) := by
    rw [← hSN, ← fourierSin_sub hconv_cont hS_cont m]
    rfl
  have hneg_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hsm : Continuous (fun x : ℝ => Real.sin ((m : ℝ) * x)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hle : δ ≤ δ / 2 := by
    have hδ_eq : δ = (1 / Real.pi) *
        |∫ x in (-Real.pi)..Real.pi,
          (periodicConv f g x - convPartialSum f g N x) * Real.sin ((m : ℝ) * x)| := by
      dsimp only [δ]
      rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    have h1 : |∫ x in (-Real.pi)..Real.pi,
          (periodicConv f g x - convPartialSum f g N x) * Real.sin ((m : ℝ) * x)| ≤
        ∫ x in (-Real.pi)..Real.pi,
          |(periodicConv f g x - convPartialSum f g N x) * Real.sin ((m : ℝ) * x)| := by
      simpa [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := fun x : ℝ => (periodicConv f g x - convPartialSum f g N x) * Real.sin ((m : ℝ) * x))
          hneg_le)
    have h2 : (∫ x in (-Real.pi)..Real.pi,
          |(periodicConv f g x - convPartialSum f g N x) * Real.sin ((m : ℝ) * x)|) ≤
        ∫ _x in (-Real.pi)..Real.pi, (δ / 4) := by
      refine intervalIntegral.integral_mono_on hneg_le
        (((hconv_cont.sub hS_cont).mul hsm).abs.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) (fun x _ => ?_)
      rw [abs_mul]
      calc |periodicConv f g x - convPartialSum f g N x| * |Real.sin ((m : ℝ) * x)|
          ≤ (δ / 4) * 1 :=
            mul_le_mul (hN₀ N hN_ge x) (Real.abs_sin_le_one _) (abs_nonneg _) (by linarith)
        _ = δ / 4 := mul_one _
    have hconst :
        (∫ _x in (-Real.pi)..Real.pi, (δ / 4)) = (2 * Real.pi) * (δ / 4) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [hconst] at h2
    have htot := le_trans h1 h2
    have hne_pi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    calc δ = (1 / Real.pi) * |∫ x in (-Real.pi)..Real.pi,
            (periodicConv f g x - convPartialSum f g N x) * Real.sin ((m : ℝ) * x)| := hδ_eq
      _ ≤ (1 / Real.pi) * ((2 * Real.pi) * (δ / 4)) :=
          mul_le_mul_of_nonneg_left htot (le_of_lt (one_div_pos.mpr Real.pi_pos))
      _ = δ / 2 := by field_simp [hne_pi]; ring
  linarith

/-- **Even-Kernel Convolution-to-Product Specialization:**
    If `g` is even (`∀ θ, g (-θ) = g θ`), then `fourierSin g m = 0`, so convolution acts
    diagonally on every cosine and sine mode:
    `fourierCos (periodicConv f g) m = (1/2) * fourierCos f m * fourierCos g m` and
    `fourierSin (periodicConv f g) m = (1/2) * fourierSin f m * fourierCos g m`. -/
theorem fourier_periodicConv_of_even {f g : ℝ → ℝ} {Lf Lg : ℝ}
    (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg)
    (hf_lip : ∀ a b : ℝ, |f a - f b| ≤ Lf * |a - b|)
    (hg_lip : ∀ a b : ℝ, |g a - g b| ≤ Lg * |a - b|)
    (hf_per : Function.Periodic f (2 * Real.pi))
    (hg_per : Function.Periodic g (2 * Real.pi))
    (hg_even : ∀ θ : ℝ, g (-θ) = g θ) {m : ℕ} (hm : 1 ≤ m) :
    fourierCos (periodicConv f g) m = (1 / 2 : ℝ) * fourierCos f m * fourierCos g m ∧
    fourierSin (periodicConv f g) m = (1 / 2 : ℝ) * fourierSin f m * fourierCos g m := by
  have hsg0 : fourierSin g m = 0 := by
    unfold fourierSin
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun θ : ℝ => g θ * Real.sin ((m : ℝ) * θ)) (a := -Real.pi) (b := Real.pi)
    simp only [neg_neg] at hcomp
    have hodd : (fun θ : ℝ => g (-θ) * Real.sin ((m : ℝ) * (-θ))) =
        fun θ : ℝ => -(g θ * Real.sin ((m : ℝ) * θ)) := by
      funext θ
      rw [hg_even θ, mul_neg, Real.sin_neg]
      ring
    rw [hodd, intervalIntegral.integral_neg] at hcomp
    have hzero : ∫ θ in (-Real.pi)..Real.pi, g θ * Real.sin ((m : ℝ) * θ) = 0 := by linarith
    rw [hzero, mul_zero]
  refine ⟨?_, ?_⟩
  · rw [fourierCos_periodicConv hLf hLg hf_lip hg_lip hf_per hg_per hm, hsg0]
    ring
  · rw [fourierSin_periodicConv hLf hLg hf_lip hg_lip hf_per hg_per hm, hsg0]
    ring

/-! ## Section 3: Exact Euclidean Half-Radius (`1/2`) & Multi-Site Same-Color Incidence Bounds -/

/-- Same-color `{0, 1}` indicator for a coloring `c : ℝ² → α` of the Euclidean plane. -/
def sameColorInd {α : Type*} [DecidableEq α]
    (c : EuclideanSpace ℝ (Fin 2) → α) (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if c p = c q then 1 else 0

/-- Rotate `(a, b) ∈ ℝ²` counterclockwise by angle `θ` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rotVec (θ a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a * Real.cos θ - b * Real.sin θ, a * Real.sin θ + b * Real.cos θ]

private lemma dist_sq_translate_rotVec (x : EuclideanSpace ℝ (Fin 2)) (θ a₁ b₁ a₂ b₂ : ℝ) :
    dist (x + rotVec θ a₁ b₁) (x + rotVec θ a₂ b₂) ^ 2 = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rw [dist_add_left, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [rotVec, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsc := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂)]

private lemma dist_eq_of_sq_eq {p q : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 ≤ r) (hsq : dist p q ^ 2 = r ^ 2) : dist p q = r := by
  have hd : 0 ≤ dist p q := dist_nonneg
  nlinarith only [hsq, hr, hd]

/-! ### Subsection 3A: Universal 3-Site Collinear Half-Radius Bound (`≤ 1/2`) -/

/-- **Exact 3-Site Collinear Half-Radius Distances:**
    For any `x ∈ ℝ²` and unit vector `u` (`‖u‖ = 1`), the three collinear points
    `{x, x + (1/2)•u, x + u}` have two exact half-radius edges and one exact unit edge. -/
theorem half_radius_collinear_distances (x u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    dist x (x + (1 / 2 : ℝ) • u) = 1 / 2 ∧
    dist (x + (1 / 2 : ℝ) • u) (x + u) = 1 / 2 ∧
    dist x (x + u) = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_eq_norm]
    have hsub : x - (x + (1 / 2 : ℝ) • u) = -((1 / 2 : ℝ) • u) := by abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hu,
        mul_one]
  · rw [dist_eq_norm]
    have hsub : x + (1 / 2 : ℝ) • u - (x + u) = -((1 / 2 : ℝ) • u) := by
      have h1 : (1 / 2 : ℝ) • u - u = -((1 / 2 : ℝ) • u) := by
        calc (1 / 2 : ℝ) • u - u = (1 / 2 : ℝ) • u - (1 : ℝ) • u := by rw [one_smul]
          _ = ((1 / 2 : ℝ) - 1) • u := by rw [sub_smul]
          _ = -((1 / 2 : ℝ) • u) := by norm_num
      calc x + (1 / 2 : ℝ) • u - (x + u) = (1 / 2 : ℝ) • u - u := by abel
        _ = -((1 / 2 : ℝ) • u) := h1
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hu,
        mul_one]
  · rw [dist_eq_norm]
    have hsub : x - (x + u) = -u := by abel
    rw [hsub, norm_neg, hu]

/-- **Universal 3-Site Collinear Half-Radius Bound (`≤ 1/2`):**
    For EVERY proper coloring `c : euclideanUnitDistGraph.Coloring α` (arbitrary color type `α`!),
    any basepoint `x ∈ ℝ²`, and any unit vector `u`, at most ONE of the two half-radius edges
    `(x, x + (1/2)•u)` and `(x + (1/2)•u, x + u)` can be monochromatic. -/
theorem half_radius_collinear_at_most_one_same_color {α : Type*} [DecidableEq α]
    (c : euclideanUnitDistGraph.Coloring α)
    (x u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    sameColorInd c x (x + (1 / 2 : ℝ) • u) +
      sameColorInd c (x + (1 / 2 : ℝ) • u) (x + u) ≤ 1 := by
  have hunit : euclideanUnitDistGraph.Adj x (x + u) :=
    (half_radius_collinear_distances x u hu).2.2
  have hne : c x ≠ c (x + u) := c.valid hunit
  unfold sameColorInd
  split_ifs with h1 h2 h2
  · exact False.elim (hne (h1.trans h2))
  · norm_num
  · norm_num
  · norm_num

/-- **Finite-Average Universal `P_same(1/2) ≤ 1/2` Bound:**
    Over ANY nonempty finite family of basepoints `p i` and unit directions `u i`, the
    monochromatic fraction across the `2 |s|` collinear half-radius edges is `≤ 1/2`. -/
theorem half_radius_finite_avg_le_half {α ι : Type*} [DecidableEq α]
    (c : euclideanUnitDistGraph.Coloring α)
    (s : Finset ι) (hs : s.Nonempty)
    (p u : ι → EuclideanSpace ℝ (Fin 2)) (hu : ∀ i ∈ s, ‖u i‖ = 1) :
    (1 / (2 * (s.card : ℝ))) *
      ∑ i ∈ s, (sameColorInd c (p i) (p i + (1 / 2 : ℝ) • u i) +
        sameColorInd c (p i + (1 / 2 : ℝ) • u i) (p i + u i)) ≤ 1 / 2 := by
  have hsum :
      (∑ i ∈ s, (sameColorInd c (p i) (p i + (1 / 2 : ℝ) • u i) +
        sameColorInd c (p i + (1 / 2 : ℝ) • u i) (p i + u i))) ≤ (s.card : ℝ) := by
    calc (∑ i ∈ s, (sameColorInd c (p i) (p i + (1 / 2 : ℝ) • u i) +
            sameColorInd c (p i + (1 / 2 : ℝ) • u i) (p i + u i)))
        ≤ ∑ _i ∈ s, (1 : ℝ) :=
          Finset.sum_le_sum (fun i hi =>
            half_radius_collinear_at_most_one_same_color c (p i) (u i) (hu i hi))
      _ = (s.card : ℝ) := by simp
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hden_pos : (0 : ℝ) < 2 * (s.card : ℝ) := by linarith
  calc (1 / (2 * (s.card : ℝ))) *
        ∑ i ∈ s, (sameColorInd c (p i) (p i + (1 / 2 : ℝ) • u i) +
          sameColorInd c (p i + (1 / 2 : ℝ) • u i) (p i + u i))
      ≤ (1 / (2 * (s.card : ℝ))) * (s.card : ℝ) :=
        mul_le_mul_of_nonneg_left hsum (le_of_lt (one_div_pos.mpr hden_pos))
    _ = 1 / 2 := by
        have hne : (s.card : ℝ) ≠ 0 := ne_of_gt hcard_pos
        field_simp [hne]

/-! ### Subsection 3B: Exact 6-Site Subdivided Unit Equilateral Triangle (`≤ 5/9` & `≤ 1/2`) -/

/-- Six vertices of a unit equilateral triangle `{0, 1, 2}` together with its three edge
    midpoints `{3, 4, 5}`, rotated by `θ` and translated by `x`. -/
noncomputable def subdivTriPt (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Fin 6 → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩ => x + rotVec θ 0 0
  | ⟨1, _⟩ => x + rotVec θ 1 0
  | ⟨2, _⟩ => x + rotVec θ (1 / 2) (Real.sqrt 3 / 2)
  | ⟨3, _⟩ => x + rotVec θ (1 / 2) 0
  | ⟨4, _⟩ => x + rotVec θ (3 / 4) (Real.sqrt 3 / 4)
  | ⟨5, _⟩ => x + rotVec θ (1 / 4) (Real.sqrt 3 / 4)

/-- **Exact Distances of the 6-Site Subdivided Unit Equilateral Triangle:**
    All 3 outer edges have exact Euclidean distance `1`, and all 9 half-radius edges
    (6 outer + 3 inner medial triangle edges) have exact Euclidean distance `1/2`. -/
theorem subdivTri_exact_distances (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    let p := subdivTriPt x θ
    (dist (p 0) (p 1) = 1 ∧ dist (p 1) (p 2) = 1 ∧ dist (p 2) (p 0) = 1) ∧
    (dist (p 0) (p 3) = 1 / 2 ∧ dist (p 3) (p 1) = 1 / 2 ∧
     dist (p 1) (p 4) = 1 / 2 ∧ dist (p 4) (p 2) = 1 / 2 ∧
     dist (p 2) (p 5) = 1 / 2 ∧ dist (p 5) (p 0) = 1 / 2 ∧
     dist (p 3) (p 4) = 1 / 2 ∧ dist (p 4) (p 5) = 1 / 2 ∧
     dist (p 5) (p 3) = 1 / 2) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply dist_eq_of_sq_eq (by norm_num) <;>
    simp only [subdivTriPt, dist_sq_translate_rotVec] <;>
    nlinarith [hsq3]

/-- **Subdivided Unit Equilateral Triangle Incidence Bound (`≤ 5/9` on all 9 edges, `≤ 1/2` on
    the 6 outer edges):**
    Holds unconditionally for EVERY proper coloring `c : euclideanUnitDistGraph.Coloring α`
    with arbitrary color type `α`, at every basepoint `x` and rotation `θ`. -/
theorem subdivided_triangle_half_radius_le_five_ninths {α : Type*} [DecidableEq α]
    (c : euclideanUnitDistGraph.Coloring α)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    let p := subdivTriPt x θ
    (1 / 9 : ℝ) *
      (sameColorInd c (p 0) (p 3) + sameColorInd c (p 3) (p 1) +
       sameColorInd c (p 1) (p 4) + sameColorInd c (p 4) (p 2) +
       sameColorInd c (p 2) (p 5) + sameColorInd c (p 5) (p 0) +
       sameColorInd c (p 3) (p 4) + sameColorInd c (p 4) (p 5) +
       sameColorInd c (p 5) (p 3)) ≤ 5 / 9 ∧
    (1 / 6 : ℝ) *
      (sameColorInd c (p 0) (p 3) + sameColorInd c (p 3) (p 1) +
       sameColorInd c (p 1) (p 4) + sameColorInd c (p 4) (p 2) +
       sameColorInd c (p 2) (p 5) + sameColorInd c (p 5) (p 0)) ≤ 1 / 2 := by
  dsimp only
  set p := subdivTriPt x θ
  have hd := subdivTri_exact_distances x θ
  have h01 : c (p 0) ≠ c (p 1) := c.valid hd.1.1
  have h12 : c (p 1) ≠ c (p 2) := c.valid hd.1.2.1
  have h20 : c (p 2) ≠ c (p 0) := c.valid hd.1.2.2
  have hpair : ∀ a b m : EuclideanSpace ℝ (Fin 2), c a ≠ c b →
      sameColorInd c a m + sameColorInd c m b ≤ 1 := by
    intro a b m hab
    unfold sameColorInd
    split_ifs with h1 h2 h2
    · exact False.elim (hab (h1.trans h2))
    · norm_num
    · norm_num
    · norm_num
  have he01 : sameColorInd c (p 0) (p 3) + sameColorInd c (p 3) (p 1) ≤ 1 := hpair _ _ _ h01
  have he12 : sameColorInd c (p 1) (p 4) + sameColorInd c (p 4) (p 2) ≤ 1 := hpair _ _ _ h12
  have he20 : sameColorInd c (p 2) (p 5) + sameColorInd c (p 5) (p 0) ≤ 1 := hpair _ _ _ h20
  have houter :
      sameColorInd c (p 0) (p 3) + sameColorInd c (p 3) (p 1) +
      sameColorInd c (p 1) (p 4) + sameColorInd c (p 4) (p 2) +
      sameColorInd c (p 2) (p 5) + sameColorInd c (p 5) (p 0) ≤ 3 := by linarith
  refine ⟨?_, by linarith⟩
  have htot :
      sameColorInd c (p 0) (p 3) + sameColorInd c (p 3) (p 1) +
      sameColorInd c (p 1) (p 4) + sameColorInd c (p 4) (p 2) +
      sameColorInd c (p 2) (p 5) + sameColorInd c (p 5) (p 0) +
      sameColorInd c (p 3) (p 4) + sameColorInd c (p 4) (p 5) +
      sameColorInd c (p 5) (p 3) ≤ 5 := by
    by_cases h34 : c (p 3) = c (p 4)
    · by_cases h45 : c (p 4) = c (p 5)
      · -- All 3 midpoints share a single color `m = c (p 3)`.
        -- Since `c (p 0), c (p 1), c (p 2)` are pairwise distinct, at most ONE of them equals `m`.
        have h35 : c (p 5) = c (p 3) := (h34.trans h45).symm
        have h43 : c (p 4) = c (p 3) := h34.symm
        have hsym : ∀ a b : EuclideanSpace ℝ (Fin 2), sameColorInd c a b = sameColorInd c b a := by
          intro a b; unfold sameColorInd
          by_cases h : c a = c b
          · rw [if_pos h, if_pos h.symm]
          · rw [if_neg h, if_neg (fun h' => h h'.symm)]
        have h0_eq : sameColorInd c (p 0) (p 3) + sameColorInd c (p 5) (p 0) =
            2 * sameColorInd c (p 0) (p 3) := by
          rw [hsym (p 5) (p 0)]; unfold sameColorInd; rw [h35]; ring
        have h1_eq : sameColorInd c (p 3) (p 1) + sameColorInd c (p 1) (p 4) =
            2 * sameColorInd c (p 1) (p 3) := by
          rw [hsym (p 3) (p 1)]; unfold sameColorInd; rw [h43]; ring
        have h2_eq : sameColorInd c (p 4) (p 2) + sameColorInd c (p 2) (p 5) =
            2 * sameColorInd c (p 2) (p 3) := by
          rw [hsym (p 4) (p 2)]; unfold sameColorInd; rw [h43, h35]; ring
        have hinner : sameColorInd c (p 3) (p 4) + sameColorInd c (p 4) (p 5) +
            sameColorInd c (p 5) (p 3) = 3 := by
          unfold sameColorInd; rw [if_pos h34, if_pos h45, if_pos h35]; norm_num
        have hv_sum : sameColorInd c (p 0) (p 3) + sameColorInd c (p 1) (p 3) +
            sameColorInd c (p 2) (p 3) ≤ 1 := by
          unfold sameColorInd
          by_cases hv0 : c (p 0) = c (p 3)
          · have hv1 : c (p 1) ≠ c (p 3) := fun h => h01 (hv0.trans h.symm)
            have hv2 : c (p 2) ≠ c (p 3) := fun h => h20 (h.trans hv0.symm)
            rw [if_pos hv0, if_neg hv1, if_neg hv2]; norm_num
          · by_cases hv1 : c (p 1) = c (p 3)
            · have hv2 : c (p 2) ≠ c (p 3) := fun h => h12 (hv1.trans h.symm)
              rw [if_neg hv0, if_pos hv1, if_neg hv2]; norm_num
            · rw [if_neg hv0, if_neg hv1]; split_ifs <;> norm_num
        linarith
      · have h53 : c (p 5) ≠ c (p 3) := fun h => h45 (h34.symm.trans h.symm)
        have hinner :
            sameColorInd c (p 3) (p 4) + sameColorInd c (p 4) (p 5) +
              sameColorInd c (p 5) (p 3) = 1 := by
          unfold sameColorInd
          rw [if_pos h34, if_neg h45, if_neg h53]
          norm_num
        linarith
    · by_cases h45 : c (p 4) = c (p 5)
      · have h53 : c (p 5) ≠ c (p 3) := fun h => h34 (h.symm.trans h45.symm)
        have hinner :
            sameColorInd c (p 3) (p 4) + sameColorInd c (p 4) (p 5) +
              sameColorInd c (p 5) (p 3) = 1 := by
          unfold sameColorInd
          rw [if_neg h34, if_pos h45, if_neg h53]
          norm_num
        linarith
      · have hinner :
            sameColorInd c (p 3) (p 4) + sameColorInd c (p 4) (p 5) +
              sameColorInd c (p 5) (p 3) ≤ 1 := by
          unfold sameColorInd
          rw [if_neg h34, if_neg h45]
          split_ifs <;> norm_num
        linarith
  linarith

/-! ### Subsection 3C: Exact 12-Site Half-Step Triangular Lattice (`P_same(1/2) ≤ 4/9`) -/

/-- Twelve half-step triangular lattice coordinates `(a, b) ∈ ℤ × ℤ`, representing
    `((2a + b)/4, b√3/4) ∈ ℝ²`. -/
def halfLattice12Coords : Fin 12 → ℤ × ℤ :=
  ![(0, 0), (-2, 1), (-1, -1), (-1, 0), (-1, 1), (-1, 2),
    (0, -1), (0, 1), (1, -2), (1, -1), (1, 0), (2, -1)]

/-- Nine collinear half-radius diameters `(left i, mid i, right i)` inside the 12-site
    half-step triangular lattice. -/
def halfLatticeMid : Fin 9 → Fin 12 := ![0, 0, 6, 3, 4, 7, 9, 0, 4]
def halfLatticeLeft : Fin 9 → Fin 12 := ![4, 3, 3, 2, 3, 5, 6, 6, 1]
def halfLatticeRight : Fin 9 → Fin 12 := ![9, 10, 8, 4, 5, 10, 11, 7, 7]

/-- Seven unit-distance exclusion pairs among the 12 lattice sites. -/
def halfLatticeUnit0 : Fin 7 → Fin 12 := ![1, 3, 2, 3, 5, 8, 7]
def halfLatticeUnit1 : Fin 7 → Fin 12 := ![6, 5, 9, 10, 10, 10, 11]

/-- Exact isometric embedding of the 12 half-step triangular lattice sites into
    `EuclideanSpace ℝ (Fin 2)` at arbitrary basepoint `x` and rotation `θ`. -/
noncomputable def halfLattice12Pt (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (j : Fin 12) :
    EuclideanSpace ℝ (Fin 2) :=
  let ab := halfLattice12Coords j
  x + rotVec θ ((2 * (ab.1 : ℝ) + (ab.2 : ℝ)) / 4) ((ab.2 : ℝ) * Real.sqrt 3 / 4)

private def halfLatticeNormSq (i j : Fin 12) : ℤ :=
  let a := (halfLattice12Coords i).1 - (halfLattice12Coords j).1
  let b := (halfLattice12Coords i).2 - (halfLattice12Coords j).2
  a * a + a * b + b * b

private lemma halfLattice12_dist_sq (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (i j : Fin 12) :
    dist (halfLattice12Pt x θ i) (halfLattice12Pt x θ j) ^ 2 =
      ((halfLatticeNormSq i j : ℤ) : ℝ) / 4 := by
  unfold halfLattice12Pt halfLatticeNormSq
  rw [dist_sq_translate_rotVec]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  nlinarith [hsq3]

/-- **Exact Diameter Distances of the 12-Site Lattice:**
    Every one of the 9 diameters `(left i, mid i, right i)` has exact Euclidean distances
    `1/2`, `1/2`, and `1` at every basepoint `x` and rotation `θ`. -/
theorem halfLattice12_diameter_distances (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (i : Fin 9) :
    let p := halfLattice12Pt x θ
    dist (p (halfLatticeMid i)) (p (halfLatticeLeft i)) = 1 / 2 ∧
    dist (p (halfLatticeMid i)) (p (halfLatticeRight i)) = 1 / 2 ∧
    dist (p (halfLatticeLeft i)) (p (halfLatticeRight i)) = 1 := by
  have hML : halfLatticeNormSq (halfLatticeMid i) (halfLatticeLeft i) = 1 := by
    revert i; decide
  have hMR : halfLatticeNormSq (halfLatticeMid i) (halfLatticeRight i) = 1 := by
    revert i; decide
  have hLR : halfLatticeNormSq (halfLatticeLeft i) (halfLatticeRight i) = 4 := by
    revert i; decide
  refine ⟨dist_eq_of_sq_eq (by norm_num) ?_,
          dist_eq_of_sq_eq (by norm_num) ?_,
          dist_eq_of_sq_eq (by norm_num) ?_⟩
  · rw [halfLattice12_dist_sq, hML]; norm_num
  · rw [halfLattice12_dist_sq, hMR]; norm_num
  · rw [halfLattice12_dist_sq, hLR]; norm_num

/-- **Exact Extra Unit-Distance Exclusions of the 12-Site Lattice:**
    Every one of the 7 exclusion pairs `(e0 e, e1 e)` has exact Euclidean distance `1` at
    every basepoint `x` and rotation `θ`. -/
theorem halfLattice12_extra_unit_distances (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (e : Fin 7) :
    let p := halfLattice12Pt x θ
    dist (p (halfLatticeUnit0 e)) (p (halfLatticeUnit1 e)) = 1 := by
  have hU : halfLatticeNormSq (halfLatticeUnit0 e) (halfLatticeUnit1 e) = 4 := by
    revert e; decide
  apply dist_eq_of_sq_eq (by norm_num)
  rw [halfLattice12_dist_sq, hU]
  norm_num

/-- **12-Site Half-Step Lattice Cover Lemma:**
    If site `0` is marked and none of the 7 unit-distance pairs is simultaneously marked,
    then at least one of the 9 diameter midpoints is marked with NEITHER endpoint marked. -/
theorem halfLattice12_cover (P : Fin 12 → Prop) (h0 : P 0)
    (hproper : ∀ e : Fin 7, ¬ (P (halfLatticeUnit0 e) ∧ P (halfLatticeUnit1 e))) :
    ∃ i : Fin 9, P (halfLatticeMid i) ∧ ¬ P (halfLatticeLeft i) ∧ ¬ P (halfLatticeRight i) := by
  by_contra hno
  push Not at hno
  have e0 : ¬ (P 1 ∧ P 6) := hproper 0
  have e1 : ¬ (P 3 ∧ P 5) := hproper 1
  have e2 : ¬ (P 2 ∧ P 9) := hproper 2
  have e3 : ¬ (P 3 ∧ P 10) := hproper 3
  have e4 : ¬ (P 5 ∧ P 10) := hproper 4
  have e5 : ¬ (P 8 ∧ P 10) := hproper 5
  have e6 : ¬ (P 7 ∧ P 11) := hproper 6
  have t0 (ha : P 0) : P 4 ∨ P 9 := by
    by_cases h : P 4
    · exact Or.inl h
    · exact Or.inr (hno 0 ha h)
  have t1 (ha : P 0) : P 3 ∨ P 10 := by
    by_cases h : P 3
    · exact Or.inl h
    · exact Or.inr (hno 1 ha h)
  have t2 (ha : P 6) : P 3 ∨ P 8 := by
    by_cases h : P 3
    · exact Or.inl h
    · exact Or.inr (hno 2 ha h)
  have t3 (ha : P 3) : P 2 ∨ P 4 := by
    by_cases h : P 2
    · exact Or.inl h
    · exact Or.inr (hno 3 ha h)
  have t4 (ha : P 4) : P 3 ∨ P 5 := by
    by_cases h : P 3
    · exact Or.inl h
    · exact Or.inr (hno 4 ha h)
  have t5 (ha : P 7) : P 5 ∨ P 10 := by
    by_cases h : P 5
    · exact Or.inl h
    · exact Or.inr (hno 5 ha h)
  have t6 (ha : P 9) : P 6 ∨ P 11 := by
    by_cases h : P 6
    · exact Or.inl h
    · exact Or.inr (hno 6 ha h)
  have t7 (ha : P 0) : P 6 ∨ P 7 := by
    by_cases h : P 6
    · exact Or.inl h
    · exact Or.inr (hno 7 ha h)
  have t8 (ha : P 4) : P 1 ∨ P 7 := by
    by_cases h : P 1
    · exact Or.inl h
    · exact Or.inr (hno 8 ha h)
  rcases t0 h0 with h4 | h9
  · rcases t1 h0 with h3 | h10
    · rcases t7 h0 with h6 | h7
      · rcases t8 h4 with h1 | h7
        · exact e0 ⟨h1, h6⟩
        · rcases t5 h7 with h5 | h10
          · exact e1 ⟨h3, h5⟩
          · exact e3 ⟨h3, h10⟩
      · rcases t5 h7 with h5 | h10
        · exact e1 ⟨h3, h5⟩
        · exact e3 ⟨h3, h10⟩
    · rcases t4 h4 with h3 | h5
      · exact e3 ⟨h3, h10⟩
      · exact e4 ⟨h5, h10⟩
  · rcases t1 h0 with h3 | h10
    · rcases t3 h3 with h2 | h4
      · exact e2 ⟨h2, h9⟩
      · rcases t6 h9 with h6 | h11
        · rcases t8 h4 with h1 | h7
          · exact e0 ⟨h1, h6⟩
          · rcases t5 h7 with h5 | h10
            · exact e1 ⟨h3, h5⟩
            · exact e3 ⟨h3, h10⟩
        · rcases t7 h0 with h6 | h7
          · rcases t8 h4 with h1 | h7
            · exact e0 ⟨h1, h6⟩
            · exact e6 ⟨h7, h11⟩
          · exact e6 ⟨h7, h11⟩
    · rcases t6 h9 with h6 | h11
      · rcases t2 h6 with h3 | h8
        · exact e3 ⟨h3, h10⟩
        · exact e5 ⟨h8, h10⟩
      · rcases t7 h0 with h6 | h7
        · rcases t2 h6 with h3 | h8
          · exact e3 ⟨h3, h10⟩
          · exact e5 ⟨h8, h10⟩
        · exact e6 ⟨h7, h11⟩

/-- **Unconditional Pointwise 12-Site `P_same(1/2) ≤ 4/9` Theorem on `euclideanUnitDistGraph`:**
    For EVERY proper coloring `c : euclideanUnitDistGraph.Coloring α` (with ARBITRARY color
    type `α`, finite or infinite!), EVERY basepoint `x ∈ ℝ²`, and EVERY rotation angle `θ ∈ ℝ`,
    at most `8` of the `18` half-radius edges across the 9 diameters of `halfLattice12Pt x θ`
    are monochromatic — hence their monochromatic average is `≤ 8/18 = 4/9`. -/
theorem halfLattice12_pointwise_four_ninths {α : Type*} [DecidableEq α]
    (c : euclideanUnitDistGraph.Coloring α)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    let p := halfLattice12Pt x θ
    (1 / 18 : ℝ) *
      ∑ i : Fin 9,
        (sameColorInd c (p (halfLatticeMid i)) (p (halfLatticeLeft i)) +
          sameColorInd c (p (halfLatticeMid i)) (p (halfLatticeRight i))) ≤ 4 / 9 := by
  dsimp only
  set p := halfLattice12Pt x θ
  have hdiam_le : ∀ i : Fin 9,
      sameColorInd c (p (halfLatticeMid i)) (p (halfLatticeLeft i)) +
        sameColorInd c (p (halfLatticeMid i)) (p (halfLatticeRight i)) ≤ 1 := by
    intro i
    have hunit : euclideanUnitDistGraph.Adj (p (halfLatticeLeft i)) (p (halfLatticeRight i)) :=
      (halfLattice12_diameter_distances x θ i).2.2
    have hne : c (p (halfLatticeLeft i)) ≠ c (p (halfLatticeRight i)) := c.valid hunit
    unfold sameColorInd
    split_ifs with h1 h2 h2
    · exact False.elim (hne (h1.symm.trans h2))
    · norm_num
    · norm_num
    · norm_num
  have hcover := halfLattice12_cover (fun j => c (p j) = c (p 0)) rfl (fun e h => by
    have hunit : euclideanUnitDistGraph.Adj (p (halfLatticeUnit0 e)) (p (halfLatticeUnit1 e)) :=
      halfLattice12_extra_unit_distances x θ e
    exact c.valid hunit (h.1.trans h.2.symm))
  rcases hcover with ⟨i₀, hmid, hleft, hright⟩
  have hi₀_zero :
      sameColorInd c (p (halfLatticeMid i₀)) (p (halfLatticeLeft i₀)) +
        sameColorInd c (p (halfLatticeMid i₀)) (p (halfLatticeRight i₀)) = 0 := by
    unfold sameColorInd
    have hneL : c (p (halfLatticeMid i₀)) ≠ c (p (halfLatticeLeft i₀)) := by
      rw [hmid]; exact fun h => hleft h.symm
    have hneR : c (p (halfLatticeMid i₀)) ≠ c (p (halfLatticeRight i₀)) := by
      rw [hmid]; exact fun h => hright h.symm
    simp [hneL, hneR]
  have hsum_le :
      (∑ i : Fin 9,
        (sameColorInd c (p (halfLatticeMid i)) (p (halfLatticeLeft i)) +
          sameColorInd c (p (halfLatticeMid i)) (p (halfLatticeRight i)))) ≤ 8 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hi₀_zero, zero_add]
    calc (∑ i ∈ Finset.univ.erase i₀,
            (sameColorInd c (p (halfLatticeMid i)) (p (halfLatticeLeft i)) +
              sameColorInd c (p (halfLatticeMid i)) (p (halfLatticeRight i))))
        ≤ ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) :=
          Finset.sum_le_sum (fun i _ => hdiam_le i)
      _ = ((Finset.univ.erase i₀).card : ℝ) := by simp
      _ = 8 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
          norm_num
  linarith

/-- `{0, 1}` membership indicator for a subset `S ⊆ ℝ²`. -/
noncomputable def setInd (S : Set (EuclideanSpace ℝ (Fin 2))) (q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  by classical exact if q ∈ S then 1 else 0

/-- **Pointwise Single-Color (Independent-Set) 12-Site Inequality:**
    For ANY independent set `S ⊆ ℝ²` of `euclideanUnitDistGraph`, ANY basepoint `x`, and
    ANY rotation `θ`, letting `I(q) := setInd S q`, we have
    `I(p 0) + ∑_{i=0}^8 (I(mid i) I(left i) + I(mid i) I(right i)) ≤ ∑_{i=0}^8 I(mid i)`. -/
theorem halfLattice12_independent_set_pointwise_bound
    (S : Set (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ euclideanUnitDistGraph.Adj a b)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    let p := halfLattice12Pt x θ
    setInd S (p 0) +
      ∑ i : Fin 9,
        (setInd S (p (halfLatticeMid i)) * setInd S (p (halfLatticeLeft i)) +
          setInd S (p (halfLatticeMid i)) * setInd S (p (halfLatticeRight i))) ≤
      ∑ i : Fin 9, setInd S (p (halfLatticeMid i)) := by
  dsimp only
  set p := halfLattice12Pt x θ
  have hterm_le : ∀ i : Fin 9,
      setInd S (p (halfLatticeMid i)) * setInd S (p (halfLatticeLeft i)) +
        setInd S (p (halfLatticeMid i)) * setInd S (p (halfLatticeRight i)) ≤
        setInd S (p (halfLatticeMid i)) := by
    intro i
    have hunit : euclideanUnitDistGraph.Adj (p (halfLatticeLeft i)) (p (halfLatticeRight i)) :=
      (halfLattice12_diameter_distances x θ i).2.2
    unfold setInd
    split_ifs with hm hl hr hr
    · exact False.elim (hS _ hl _ hr hunit)
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  by_cases h0 : p 0 ∈ S
  · have hcover := halfLattice12_cover (fun j => p j ∈ S) h0 (fun e h =>
      hS _ h.1 _ h.2 (halfLattice12_extra_unit_distances x θ e))
    rcases hcover with ⟨i₀, hmid, hleft, hright⟩
    have hi₀_eq :
        setInd S (p (halfLatticeMid i₀)) * setInd S (p (halfLatticeLeft i₀)) +
          setInd S (p (halfLatticeMid i₀)) * setInd S (p (halfLatticeRight i₀)) + 1 =
          setInd S (p (halfLatticeMid i₀)) := by
      unfold setInd
      simp [hmid, hleft, hright]
    have h0_eq : setInd S (p 0) = 1 := by unfold setInd; simp [h0]
    rw [h0_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hrest :
        (∑ i ∈ Finset.univ.erase i₀,
          (setInd S (p (halfLatticeMid i)) * setInd S (p (halfLatticeLeft i)) +
            setInd S (p (halfLatticeMid i)) * setInd S (p (halfLatticeRight i)))) ≤
        ∑ i ∈ Finset.univ.erase i₀, setInd S (p (halfLatticeMid i)) :=
      Finset.sum_le_sum (fun i _ => hterm_le i)
    linarith
  · have h0_eq : setInd S (p 0) = 0 := by unfold setInd; simp [h0]
    rw [h0_eq, zero_add]
    exact Finset.sum_le_sum (fun i _ => hterm_le i)

/-- **Stationary Single-Color `9 K ≤ 4 m` Bound (from the 12-Site Independent-Set Inequality):**
    For any nonnegative weighted ensemble of independent sets of `euclideanUnitDistGraph`
    whose 1-site averages equal `m` and whose half-radius 2-site averages equal `K`,
    we have `9 * K ≤ 4 * m`. -/
theorem halfLattice12_stationary_single_color_four_ninths {ι : Type*}
    (Ω : Finset ι) (w : ι → ℝ) (hw : ∀ ω ∈ Ω, 0 ≤ w ω)
    (S : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ ω ∈ Ω, ∀ a ∈ S ω, ∀ b ∈ S ω, ¬ euclideanUnitDistGraph.Adj a b)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (θ : ι → ℝ) (m K : ℝ)
    (hm : ∀ j : Fin 12,
      (∑ ω ∈ Ω, w ω * setInd (S ω) (halfLattice12Pt (x ω) (θ ω) j)) = m)
    (hKL : ∀ i : Fin 9,
      (∑ ω ∈ Ω, w ω *
        (setInd (S ω) (halfLattice12Pt (x ω) (θ ω) (halfLatticeMid i)) *
         setInd (S ω) (halfLattice12Pt (x ω) (θ ω) (halfLatticeLeft i)))) = K)
    (hKR : ∀ i : Fin 9,
      (∑ ω ∈ Ω, w ω *
        (setInd (S ω) (halfLattice12Pt (x ω) (θ ω) (halfLatticeMid i)) *
         setInd (S ω) (halfLattice12Pt (x ω) (θ ω) (halfLatticeRight i)))) = K) :
    9 * K ≤ 4 * m := by
  let ind : ι → Fin 12 → ℝ := fun ω j => setInd (S ω) (halfLattice12Pt (x ω) (θ ω) j)
  have hpt : ∀ ω ∈ Ω,
      w ω * (ind ω 0 + ∑ i : Fin 9,
        (ind ω (halfLatticeMid i) * ind ω (halfLatticeLeft i) +
          ind ω (halfLatticeMid i) * ind ω (halfLatticeRight i))) ≤
      w ω * ∑ i : Fin 9, ind ω (halfLatticeMid i) := by
    intro ω hω
    exact mul_le_mul_of_nonneg_left
      (halfLattice12_independent_set_pointwise_bound (S ω) (hS ω hω) (x ω) (θ ω)) (hw ω hω)
  have hsum := Finset.sum_le_sum hpt
  have hLHS :
      (∑ ω ∈ Ω, w ω * (ind ω 0 + ∑ i : Fin 9,
        (ind ω (halfLatticeMid i) * ind ω (halfLatticeLeft i) +
          ind ω (halfLatticeMid i) * ind ω (halfLatticeRight i)))) =
      m + 18 * K := by
    have hsplit :
        (∑ ω ∈ Ω, w ω * (ind ω 0 + ∑ i : Fin 9,
          (ind ω (halfLatticeMid i) * ind ω (halfLatticeLeft i) +
            ind ω (halfLatticeMid i) * ind ω (halfLatticeRight i)))) =
        (∑ ω ∈ Ω, w ω * ind ω 0) +
          ∑ i : Fin 9,
            ((∑ ω ∈ Ω, w ω * (ind ω (halfLatticeMid i) * ind ω (halfLatticeLeft i))) +
             (∑ ω ∈ Ω, w ω * (ind ω (halfLatticeMid i) * ind ω (halfLatticeRight i)))) := by
      trans (∑ ω ∈ Ω, (w ω * ind ω 0 +
          ∑ i : Fin 9,
            (w ω * (ind ω (halfLatticeMid i) * ind ω (halfLatticeLeft i)) +
              w ω * (ind ω (halfLatticeMid i) * ind ω (halfLatticeRight i)))))
      · apply Finset.sum_congr rfl
        intro ω _
        rw [mul_add, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
      · rw [Finset.sum_add_distrib, Finset.sum_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_add_distrib]
    rw [hsplit]
    have h0 : (∑ ω ∈ Ω, w ω * ind ω 0) = m := hm 0
    have hpair : ∀ i : Fin 9,
        (∑ ω ∈ Ω, w ω * (ind ω (halfLatticeMid i) * ind ω (halfLatticeLeft i))) +
        (∑ ω ∈ Ω, w ω * (ind ω (halfLatticeMid i) * ind ω (halfLatticeRight i))) = 2 * K := by
      intro i
      rw [hKL i, hKR i]; ring
    rw [h0, Finset.sum_congr rfl (fun i _ => hpair i)]
    simp [Finset.sum_const, Fintype.card_fin]
    ring
  have hRHS :
      (∑ ω ∈ Ω, w ω * ∑ i : Fin 9, ind ω (halfLatticeMid i)) = 9 * m := by
    trans (∑ i : Fin 9, ∑ ω ∈ Ω, w ω * ind ω (halfLatticeMid i))
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro ω _
      rw [Finset.mul_sum]
    · have hterm : ∀ i : Fin 9, (∑ ω ∈ Ω, w ω * ind ω (halfLatticeMid i)) = m :=
        fun i => hm (halfLatticeMid i)
      rw [Finset.sum_congr rfl (fun i _ => hterm i)]
      simp [Finset.sum_const, Fintype.card_fin]
  rw [hLHS, hRHS] at hsum
  linarith

/-! ### Subsection 3D: Exact `r ≥ 1/4` Vector Decomposition & `18 * P(r) ≤ 13` -/

/-- **Exact Length-`1/2` Decomposition into Two Length-`r` Vectors (for `r ≥ 1/4`):**
    Any vector of length `1/2` in `ℝ²` (`rotVec θ (1/2) 0`) decomposes as `u + v` with
    `‖u‖ = r` and `‖v‖ = r`. -/
theorem half_vector_decomp_of_ge_quarter {r : ℝ} (hr : 1 / 4 ≤ r) (θ : ℝ) :
    ∃ u v : EuclideanSpace ℝ (Fin 2),
      ‖u‖ = r ∧ ‖v‖ = r ∧ u + v = rotVec θ (1 / 2) 0 := by
  have hr_nn : 0 ≤ r := by linarith
  have hrad_nn : 0 ≤ r ^ 2 - 1 / 16 := by nlinarith
  let h : ℝ := Real.sqrt (r ^ 2 - 1 / 16)
  have hh_sq : h ^ 2 = r ^ 2 - 1 / 16 := Real.sq_sqrt hrad_nn
  refine ⟨rotVec θ (1 / 4) h, rotVec θ (1 / 4) (-h), ?_, ?_, ?_⟩
  · have hnorm_sq : ‖rotVec θ (1 / 4) h‖ ^ 2 = r ^ 2 := by
      have hd := dist_sq_translate_rotVec 0 θ (1 / 4) h 0 0
      have h0 : rotVec θ 0 0 = 0 := by
        ext i; fin_cases i <;> simp [rotVec]
      rw [zero_add, zero_add, h0, dist_zero_right] at hd
      nlinarith [hd, hh_sq]
    have hnn : 0 ≤ ‖rotVec θ (1 / 4) h‖ := norm_nonneg _
    nlinarith [hnorm_sq, hnn, hr_nn]
  · have hnorm_sq : ‖rotVec θ (1 / 4) (-h)‖ ^ 2 = r ^ 2 := by
      have hd := dist_sq_translate_rotVec 0 θ (1 / 4) (-h) 0 0
      have h0 : rotVec θ 0 0 = 0 := by
        ext i; fin_cases i <;> simp [rotVec]
      rw [zero_add, zero_add, h0, dist_zero_right] at hd
      nlinarith [hd, hh_sq]
    have hnn : 0 ≤ ‖rotVec θ (1 / 4) (-h)‖ := norm_nonneg _
    nlinarith [hnorm_sq, hnn, hr_nn]
  · ext i
    fin_cases i <;> simp [rotVec] <;> ring

/-- **Pointwise Color-Disagreement Triangle Inequality:**
    For any coloring `c : ℝ² → α` and any three points `x, y, z`:
    `1 - sameColorInd c x z ≤ (1 - sameColorInd c x y) + (1 - sameColorInd c y z)`. -/
theorem sameColorInd_triangle_bound {α : Type*} [DecidableEq α]
    (c : EuclideanSpace ℝ (Fin 2) → α)
    (x y z : EuclideanSpace ℝ (Fin 2)) :
    1 - sameColorInd c x z ≤ (1 - sameColorInd c x y) + (1 - sameColorInd c y z) := by
  unfold sameColorInd
  by_cases h1 : c x = c y <;> by_cases h2 : c y = c z
  · rw [if_pos (h1.trans h2), if_pos h1, if_pos h2]; norm_num
  · rw [if_pos h1, if_neg h2]; split_ifs <;> norm_num
  · rw [if_neg h1, if_pos h2]; split_ifs <;> norm_num
  · rw [if_neg h1, if_neg h2]; split_ifs <;> norm_num

/-- **Quarter-Out Universal Upper Bound (`18 * P(r) ≤ 13` for all `r ≥ 1/4`):**
    Combining `9 * P(1/2) ≤ 4` with the triangle inequality `1 - P(1/2) ≤ 2 * (1 - P(r))`
    gives `18 * P(r) ≤ 13` for every radius `r ≥ 1/4`. -/
theorem quarter_out_thirteen_eighteenths (P : ℝ → ℝ)
    (hhalf : 9 * P (1 / 2) ≤ 4)
    (htri : ∀ r : ℝ, 1 / 4 ≤ r → 1 - P (1 / 2) ≤ 2 * (1 - P r)) :
    ∀ r : ℝ, 1 / 4 ≤ r → 18 * P r ≤ 13 := by
  intro r hr
  have h := htri r hr
  linarith

end ProtocolC.PlancherelAndHalfRadiusIncidenceSTD
