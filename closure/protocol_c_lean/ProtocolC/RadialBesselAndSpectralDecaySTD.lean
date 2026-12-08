import ProtocolC.BochnerAndPositiveDefiniteSTD
import ProtocolC.PlancherelAndHalfRadiusIncidenceSTD
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Protocol C — 2D Radial Bessel Function `J₀(r)`, Bochner Positive-Definiteness & Certified Negativity

Formalizes the continuous 2D radial Bessel function `J₀(r)`, its exact 2D circle-average
and Bochner positive-definiteness identities on `EuclideanSpace ℝ (Fin 2)`, Delsarte/Hoffman
spectral independence and chromatic bounds, the global alternating Taylor series bracket via
Wallis integrals, and rigorous certified numerical bounds (`J₀(383/100) < -2/5 < -7/20` and
first-zero enclosure `j₀₁ ∈ (12/5, 5/2)`), with ZERO `sorry`, ZERO `native_decide`, ZERO
custom axioms, and ONLY `[propext, Classical.choice, Quot.sound]`:

1. **Exact Integral Bessel Function `J₀(r)` & Continuous 2D Circle Average:**
   * `besselJ0`, `contCircleAvg`
   * `besselJ0_zero`, `besselJ0_even`, `abs_besselJ0_le_one`, `besselJ0_lipschitz`,
     `besselJ0_continuous`, `besselJ0_eq_half_interval`
   * `contCircleAvg_cos_inner`, `contCircleAvg_cos_inner_centered`,
     `besselJ0_eq_freq_circle_integral`
2. **Exact Positive-Definiteness of `J₀(k ‖xᵢ - xⱼ‖)` & Spectral Chromatic Ratio Bounds:**
   * `besselJ0_quadForm_eq_integral_sq`, `besselJ0_quadForm_nonneg`
   * `besselJ0_radial_isPositiveDefinite`, `besselJ0_radial_mixture_isPositiveDefinite`
   * `besselJ0_bochner_indep_set_bound`, `besselJ0_bochner_chromatic_lower_bound`
   * `besselJ0_stationary_density_bound`, `besselJ0_stationary_chromatic_bound`
3. **Global Alternating Taylor Series via Wallis Integrals & Certified Negativity Bounds:**
   * `cosTaylor`, `cos_taylor_alternating_sign`
   * `wallis_cos_pow_two_mul`
   * `besselJ0Taylor`, `besselJ0_taylor_alternating_sign`, `besselJ0_le_taylor_even`,
     `besselJ0_taylor_odd_le`, `besselJ0_taylor_error_bound`
   * `besselJ0_nineteen_fifths_lt_neg_seven_twentieths` (`J₀(19/5) < -7/20`)
   * `besselJ0_383_100_lt_neg_two_fifths` (`J₀(383/100) < -2/5`)
   * `besselJ0_383_100_gt_neg_408_1000` (`-408/1000 < J₀(383/100)`)
   * `besselJ0_exists_neg_lt_neg_two_fifths`
   * `besselJ0_first_zero_bracket` (`∃ r ∈ (12/5, 5/2), J₀(r) = 0`)
   * `besselJ0_unit_dist_neg_kernel`
-/

namespace ProtocolC.RadialBesselAndSpectralDecaySTD

open ProtocolC.StandardMathlibStatement
open ProtocolC.FourierAndPlaneGeometrySTD
open ProtocolC.BochnerAndPositiveDefiniteSTD
open MeasureTheory
open scoped InnerProductSpace

/-! ## Section 1: Exact Integral Bessel Function `J₀(r)` & Continuous 2D Circle Average -/

/-- Exact integral representation of the order-0 Bessel function of the first kind:
    `J₀(r) = (1 / (2π)) ∫_{-π}^π cos(r cos θ) dθ`. -/
noncomputable def besselJ0 (r : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos (r * Real.cos θ)

/-- Continuous 2D circle average of `f : ℝ² → ℝ` on the circle of radius `r` around `center`. -/
noncomputable def contCircleAvg (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (center : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f (center + r • unitCirclePt θ)

/-- Normalization at the origin: `besselJ0 0 = 1`. -/
theorem besselJ0_zero : besselJ0 0 = 1 := by
  unfold besselJ0
  simp only [zero_mul, Real.cos_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp [hpi_ne]
  ring

/-- Evenness of `besselJ0`: `besselJ0 (-r) = besselJ0 r`. -/
theorem besselJ0_even (r : ℝ) : besselJ0 (-r) = besselJ0 r := by
  unfold besselJ0
  congr 1
  have hpt : (fun θ : ℝ => Real.cos ((-r) * Real.cos θ)) =
      fun θ : ℝ => Real.cos (r * Real.cos θ) := by
    funext θ
    rw [neg_mul, Real.cos_neg]
  rw [hpt]

/-- Uniform magnitude bound: `|besselJ0 r| ≤ 1` for every `r : ℝ`. -/
theorem abs_besselJ0_le_one (r : ℝ) : |besselJ0 r| ≤ 1 := by
  unfold besselJ0
  have hpi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hneg_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hpi_pos)]
  have h1 : |∫ θ in (-Real.pi)..Real.pi, Real.cos (r * Real.cos θ)| ≤
      ∫ θ in (-Real.pi)..Real.pi, |Real.cos (r * Real.cos θ)| := by
    simpa [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm
        (f := fun θ : ℝ => Real.cos (r * Real.cos θ)) hneg_le)
  have h2 : (∫ θ in (-Real.pi)..Real.pi, |Real.cos (r * Real.cos θ)|) ≤
      ∫ _θ in (-Real.pi)..Real.pi, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hneg_le
      ((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).abs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
      (fun θ _ => Real.abs_cos_le_one _)
  have hconst : (∫ _θ in (-Real.pi)..Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
  rw [hconst] at h2
  have htot := le_trans h1 h2
  calc (1 / (2 * Real.pi)) * |∫ θ in (-Real.pi)..Real.pi, Real.cos (r * Real.cos θ)|
      ≤ (1 / (2 * Real.pi)) * (2 * Real.pi) :=
        mul_le_mul_of_nonneg_left htot (le_of_lt (one_div_pos.mpr hpi_pos))
    _ = 1 := by
        have hne : 2 * Real.pi ≠ 0 := ne_of_gt hpi_pos
        field_simp [hne]

private lemma abs_cos_sub_cos_le' (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have h := Real.cos_sub_cos a b
  rw [h, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |Real.sin ((a + b) / 2)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  have h3 : |(a - b) / 2| = |a - b| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h3] at h2
  calc 2 * |Real.sin ((a + b) / 2)| * |Real.sin ((a - b) / 2)|
      ≤ 2 * 1 * (|a - b| / 2) := by
        have hm1 : 2 * |Real.sin ((a + b) / 2)| ≤ 2 * 1 := by linarith
        exact mul_le_mul hm1 h2 (abs_nonneg _) (by norm_num)
    _ = |a - b| := by ring

/-- **Global 1-Lipschitz Continuity of `besselJ0`:**
    `|besselJ0 r - besselJ0 s| ≤ |r - s|` for all `r, s : ℝ`. -/
theorem besselJ0_lipschitz (r s : ℝ) : |besselJ0 r - besselJ0 s| ≤ |r - s| := by
  unfold besselJ0
  have hpi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hneg_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hpi_pos)]
  have hi1 : IntervalIntegrable (fun θ : ℝ => Real.cos (r * Real.cos θ))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => Real.cos (s * Real.cos θ))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_sub hi1 hi2]
  have h1 : |∫ θ in (-Real.pi)..Real.pi, (Real.cos (r * Real.cos θ) - Real.cos (s * Real.cos θ))| ≤
      ∫ θ in (-Real.pi)..Real.pi, |Real.cos (r * Real.cos θ) - Real.cos (s * Real.cos θ)| := by
    simpa [Real.norm_eq_abs] using
      (intervalIntegral.norm_integral_le_integral_norm
        (f := fun θ : ℝ => Real.cos (r * Real.cos θ) - Real.cos (s * Real.cos θ)) hneg_le)
  have hpt : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      |Real.cos (r * Real.cos θ) - Real.cos (s * Real.cos θ)| ≤ |r - s| := by
    intro θ _
    calc |Real.cos (r * Real.cos θ) - Real.cos (s * Real.cos θ)|
        ≤ |r * Real.cos θ - s * Real.cos θ| := abs_cos_sub_cos_le' _ _
      _ = |r - s| * |Real.cos θ| := by rw [← sub_mul, abs_mul]
      _ ≤ |r - s| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |r - s| := mul_one _
  have h2 : (∫ θ in (-Real.pi)..Real.pi, |Real.cos (r * Real.cos θ) - Real.cos (s * Real.cos θ)|) ≤
      ∫ _θ in (-Real.pi)..Real.pi, |r - s| :=
    intervalIntegral.integral_mono_on hneg_le
      (((Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).sub
        (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos))).abs.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) hpt
  have hconst : (∫ _θ in (-Real.pi)..Real.pi, |r - s|) = (2 * Real.pi) * |r - s| := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [hconst] at h2
  have htot := le_trans h1 h2
  calc (1 / (2 * Real.pi)) *
        |∫ θ in (-Real.pi)..Real.pi, (Real.cos (r * Real.cos θ) - Real.cos (s * Real.cos θ))|
      ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * |r - s|) :=
        mul_le_mul_of_nonneg_left htot (le_of_lt (one_div_pos.mpr hpi_pos))
    _ = |r - s| := by
        have hne : 2 * Real.pi ≠ 0 := ne_of_gt hpi_pos
        field_simp [hne]

/-- Continuity of `besselJ0 : ℝ → ℝ`. -/
theorem besselJ0_continuous : Continuous besselJ0 := by
  rw [Metric.continuous_iff]
  intro r ε hε
  refine ⟨ε, hε, fun s hs => ?_⟩
  rw [Real.dist_eq] at hs ⊢
  exact lt_of_le_of_lt (besselJ0_lipschitz s r) hs

/-- Half-interval symmetry of `besselJ0`:
    `besselJ0 r = (1 / π) * ∫ θ in 0..π, cos(r cos θ)`. -/
theorem besselJ0_eq_half_interval (r : ℝ) :
    besselJ0 r = (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (r * Real.cos θ) := by
  unfold besselJ0
  have hcont : Continuous (fun θ : ℝ => Real.cos (r * Real.cos θ)) :=
    Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := -Real.pi) (b := 0) (c := Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  rw [← hsplit]
  have hneg : (∫ θ in (-Real.pi)..0, Real.cos (r * Real.cos θ)) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (r * Real.cos θ) := by
    have hc := intervalIntegral.integral_comp_neg
      (f := fun θ : ℝ => Real.cos (r * Real.cos θ)) (a := -Real.pi) (b := 0)
    simp only [neg_zero, neg_neg] at hc
    have heven : (fun θ : ℝ => Real.cos (r * Real.cos (-θ))) =
        fun θ : ℝ => Real.cos (r * Real.cos θ) := by
      funext θ; rw [Real.cos_neg]
    rw [heven] at hc
    exact hc
  rw [hneg]
  ring

private lemma exists_angle_unit_vec (ξ : EuclideanSpace ℝ (Fin 2)) (hξ : ξ ≠ 0) :
    ∃ φ : ℝ, ξ 0 = ‖ξ‖ * Real.cos φ ∧ ξ 1 = ‖ξ‖ * Real.sin φ := by
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hnorm_ne : ‖ξ‖ ≠ 0 := ne_of_gt hnorm_pos
  have hsq : ξ 0 ^ 2 + ξ 1 ^ 2 = ‖ξ‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq ξ
    rw [Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hle1 : |ξ 0 / ‖ξ‖| ≤ 1 := by
    rw [abs_div, abs_of_pos hnorm_pos, div_le_one hnorm_pos]
    have h0sq : ξ 0 ^ 2 ≤ ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (ξ 1)]
    have habs : |ξ 0| ^ 2 ≤ ‖ξ‖ ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (ξ 0), hnorm_pos]
  have hmem : ξ 0 / ‖ξ‖ ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hle1
  let φ₀ : ℝ := Real.arccos (ξ 0 / ‖ξ‖)
  have hcos : Real.cos φ₀ = ξ 0 / ‖ξ‖ := Real.cos_arccos hmem.1 hmem.2
  have hsin_sq : Real.sin φ₀ ^ 2 = (ξ 1 / ‖ξ‖) ^ 2 := by
    have h1 := Real.sin_sq_add_cos_sq φ₀
    rw [hcos] at h1
    have hdiv : (ξ 0 / ‖ξ‖) ^ 2 + (ξ 1 / ‖ξ‖) ^ 2 = 1 := by
      field_simp [hnorm_ne]
      exact hsq
    linarith
  have hsin_nn : 0 ≤ Real.sin φ₀ := Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  by_cases h1 : 0 ≤ ξ 1
  · refine ⟨φ₀, ?_, ?_⟩
    · rw [hcos]; field_simp [hnorm_ne]
    · have hdiv_nn : 0 ≤ ξ 1 / ‖ξ‖ := div_nonneg h1 (le_of_lt hnorm_pos)
      have hsin : Real.sin φ₀ = ξ 1 / ‖ξ‖ := by nlinarith [hsin_sq, hsin_nn, hdiv_nn]
      rw [hsin]; field_simp [hnorm_ne]
  · refine ⟨-φ₀, ?_, ?_⟩
    · rw [Real.cos_neg, hcos]; field_simp [hnorm_ne]
    · have hdiv_le : ξ 1 / ‖ξ‖ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hnorm_pos)
      have hsin : Real.sin φ₀ = -(ξ 1 / ‖ξ‖) := by nlinarith [hsin_sq, hsin_nn, hdiv_le]
      rw [Real.sin_neg, hsin, neg_neg]; field_simp [hnorm_ne]

private lemma inner_unitCirclePt' (ξ : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ⟪ξ, unitCirclePt θ⟫_ℝ = ξ 0 * Real.cos θ + ξ 1 * Real.sin θ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [unitCirclePt_zero, unitCirclePt_one]
  change Real.cos θ * ξ 0 + Real.sin θ * ξ 1 = ξ 0 * Real.cos θ + ξ 1 * Real.sin θ
  ring

/-- **Exact 2D Circle-Average Identity for Plane Waves:**
    `contCircleAvg (fun x => Real.cos ⟪ξ, x⟫_ℝ) 0 r = besselJ0 (‖ξ‖ * r)`. -/
theorem contCircleAvg_cos_inner (ξ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    contCircleAvg (fun x => Real.cos ⟪ξ, x⟫_ℝ) 0 r = besselJ0 (‖ξ‖ * r) := by
  by_cases hξ : ξ = 0
  · subst hξ
    unfold contCircleAvg
    simp only [zero_add, inner_zero_left, Real.cos_zero, norm_zero, zero_mul, besselJ0_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi_ne]
    ring
  · rcases exists_angle_unit_vec ξ hξ with ⟨φ, hξ0, hξ1⟩
    unfold contCircleAvg besselJ0
    congr 1
    have hpt : (fun θ : ℝ => Real.cos ⟪ξ, 0 + r • unitCirclePt θ⟫_ℝ) =
        fun θ : ℝ => Real.cos ((‖ξ‖ * r) * Real.cos (θ - φ)) := by
      funext θ
      rw [zero_add, inner_smul_right, inner_unitCirclePt', hξ0, hξ1, Real.cos_sub]
      congr 1
      ring
    rw [hpt]
    let g : ℝ → ℝ := fun u => Real.cos ((‖ξ‖ * r) * Real.cos u)
    have hg_per : Function.Periodic g (2 * Real.pi) := by
      intro u
      dsimp only [g]
      rw [Real.cos_add_two_pi]
    change ∫ θ in (-Real.pi)..Real.pi, g (θ - φ) = ∫ u in (-Real.pi)..Real.pi, g u
    rw [intervalIntegral.integral_comp_sub_right g φ]
    have hhi : Real.pi - φ = (-Real.pi - φ) + 2 * Real.pi := by ring
    have hhi0 : Real.pi = -Real.pi + 2 * Real.pi := by ring
    rw [hhi, hg_per.intervalIntegral_add_eq (-Real.pi - φ) (-Real.pi), ← hhi0]

/-- Centered 2D circle-average identity around an arbitrary center `x₀ ∈ ℝ²`. -/
theorem contCircleAvg_cos_inner_centered (ξ x₀ : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    contCircleAvg (fun x => Real.cos ⟪ξ, x - x₀⟫_ℝ) x₀ r = besselJ0 (‖ξ‖ * r) := by
  have hfun : (fun θ : ℝ => Real.cos ⟪ξ, (x₀ + r • unitCirclePt θ) - x₀⟫_ℝ) =
      fun θ : ℝ => Real.cos ⟪ξ, 0 + r • unitCirclePt θ⟫_ℝ := by
    funext θ
    have hsub : (x₀ + r • unitCirclePt θ) - x₀ = 0 + r • unitCirclePt θ := by abel
    rw [hsub]
  unfold contCircleAvg
  rw [hfun]
  exact contCircleAvg_cos_inner ξ r

/-- **Frequency-Circle Integral Representation of `J₀(k ‖v‖)`:**
    `besselJ0 (k * ‖v‖) = (1 / (2π)) ∫_{-π}^π cos ⟪k • unitCirclePt θ, v⟫_ℝ dθ`. -/
theorem besselJ0_eq_freq_circle_integral (v : EuclideanSpace ℝ (Fin 2)) (k : ℝ) :
    besselJ0 (k * ‖v‖) =
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos ⟪k • unitCirclePt θ, v⟫_ℝ := by
  have hcomm : k * ‖v‖ = ‖v‖ * k := mul_comm _ _
  rw [hcomm, ← contCircleAvg_cos_inner v k]
  unfold contCircleAvg
  congr 1
  have hpt : (fun θ : ℝ => Real.cos ⟪v, 0 + k • unitCirclePt θ⟫_ℝ) =
      fun θ : ℝ => Real.cos ⟪k • unitCirclePt θ, v⟫_ℝ := by
    funext θ
    rw [zero_add, real_inner_comm]
  rw [hpt]

/-! ## Section 2: Exact Positive-Definiteness of `J₀(k ‖xᵢ - xⱼ‖)` & Spectral Chromatic Bounds -/

/-- **Exact Sum-of-Squares Integral Identity for the Radial Bessel Quadratic Form:**
    For any finite point set `x : Fin n → ℝ²`, weights `w : Fin n → ℝ`, and frequency `k : ℝ`:
    `∑_{i,j} wᵢ wⱼ J₀(k dist(xᵢ, xⱼ)) = (1/(2π)) ∫_{-π}^π ((∑ᵢ wᵢ cos ⟪k e_θ, xᵢ⟫)² + (∑ᵢ wᵢ sin ⟪k e_θ, xᵢ⟫)²) dθ`. -/
theorem besselJ0_quadForm_eq_integral_sq (k : ℝ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, w i * w j * besselJ0 (k * dist (x i) (x j))) =
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
        ((∑ i : Fin n, w i * Real.cos ⟪k • unitCirclePt θ, x i⟫_ℝ) ^ 2 +
         (∑ i : Fin n, w i * Real.sin ⟪k • unitCirclePt θ, x i⟫_ℝ) ^ 2) := by
  have hcont_term : ∀ i j : Fin n,
      Continuous (fun θ : ℝ => w i * w j * Real.cos ⟪k • unitCirclePt θ, x i - x j⟫_ℝ) := by
    intro i j
    have hinner : ∀ θ : ℝ, ⟪k • unitCirclePt θ, x i - x j⟫_ℝ =
        k * ((x i - x j) 0 * Real.cos θ + (x i - x j) 1 * Real.sin θ) := by
      intro θ
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_comm, inner_unitCirclePt']
    simp_rw [hinner]
    exact continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
      ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin))))
  have hrewrite :
      (∑ i : Fin n, ∑ j : Fin n, w i * w j * besselJ0 (k * dist (x i) (x j))) =
        (1 / (2 * Real.pi)) *
          ∑ i : Fin n, ∑ j : Fin n,
            ∫ θ in (-Real.pi)..Real.pi,
              w i * w j * Real.cos ⟪k • unitCirclePt θ, x i - x j⟫_ℝ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [dist_eq_norm, besselJ0_eq_freq_circle_integral (x i - x j) k,
        intervalIntegral.integral_const_mul]
    ring
  rw [hrewrite]
  congr 1
  have hsum_j : ∀ i : Fin n,
      (∑ j : Fin n, ∫ θ in (-Real.pi)..Real.pi,
        w i * w j * Real.cos ⟪k • unitCirclePt θ, x i - x j⟫_ℝ) =
      ∫ θ in (-Real.pi)..Real.pi,
        ∑ j : Fin n, w i * w j * Real.cos ⟪k • unitCirclePt θ, x i - x j⟫_ℝ := by
    intro i
    symm
    exact intervalIntegral.integral_finset_sum (fun j _ => (hcont_term i j).intervalIntegrable _ _)
  rw [Finset.sum_congr rfl (fun i _ => hsum_j i)]
  have hsum_i :
      (∑ i : Fin n, ∫ θ in (-Real.pi)..Real.pi,
        ∑ j : Fin n, w i * w j * Real.cos ⟪k • unitCirclePt θ, x i - x j⟫_ℝ) =
      ∫ θ in (-Real.pi)..Real.pi,
        ∑ i : Fin n, ∑ j : Fin n, w i * w j * Real.cos ⟪k • unitCirclePt θ, x i - x j⟫_ℝ := by
    symm
    refine intervalIntegral.integral_finset_sum (fun i _ => ?_)
    exact (continuous_finset_sum _ (fun j _ => hcont_term i j)).intervalIntegrable _ _
  rw [hsum_i]
  have hpt :
      (fun θ : ℝ => ∑ i : Fin n, ∑ j : Fin n,
        w i * w j * Real.cos ⟪k • unitCirclePt θ, x i - x j⟫_ℝ) =
      fun θ : ℝ =>
        (∑ i : Fin n, w i * Real.cos ⟪k • unitCirclePt θ, x i⟫_ℝ) ^ 2 +
         (∑ i : Fin n, w i * Real.sin ⟪k • unitCirclePt θ, x i⟫_ℝ) ^ 2 := by
    funext θ
    exact cos_inner_quadForm_eq_sum_sq (k • unitCirclePt θ) x w
  rw [hpt]

/-- **Exact Positive-Definiteness of `J₀(k dist(xᵢ, xⱼ))` on `ℝ²`:**
    For EVERY finite point set `x : Fin n → ℝ²`, EVERY real weight vector `w : Fin n → ℝ`,
    and EVERY frequency `k : ℝ`, `0 ≤ ∑ᵢ ∑ⱼ wᵢ wⱼ J₀(k dist(xᵢ, xⱼ))`. -/
theorem besselJ0_quadForm_nonneg (k : ℝ) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, w i * w j * besselJ0 (k * dist (x i) (x j)) := by
  rw [besselJ0_quadForm_eq_integral_sq]
  have hpi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hneg_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine mul_nonneg (le_of_lt (one_div_pos.mpr hpi_pos)) ?_
  exact intervalIntegral.integral_nonneg hneg_le (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- **`IsPositiveDefinite` Certification for `v ↦ J₀(k ‖v‖)`:**
    For every `k : ℝ`, the radial Bessel kernel `v ↦ besselJ0 (k * ‖v‖)` is Bochner
    positive definite on `EuclideanSpace ℝ (Fin 2)`. -/
theorem besselJ0_radial_isPositiveDefinite (k : ℝ) :
    IsPositiveDefinite (fun v => besselJ0 (k * ‖v‖)) := by
  intro n x w
  have h := besselJ0_quadForm_nonneg k x w
  simpa only [dist_eq_norm] using h

/-- **Positive-Definiteness of Nonnegative Finite Radial Bessel Mixtures:**
    Any finite nonnegative spectral mixture `v ↦ ∑ m ∈ s, c m * besselJ0 (k m * ‖v‖)` is
    Bochner positive definite on `EuclideanSpace ℝ (Fin 2)`. -/
theorem besselJ0_radial_mixture_isPositiveDefinite {ι : Type*} (s : Finset ι)
    (c k : ι → ℝ) (hc : ∀ m ∈ s, 0 ≤ c m) :
    IsPositiveDefinite (fun v => ∑ m ∈ s, c m * besselJ0 (k m * ‖v‖)) :=
  isPositiveDefinite_finset_sum s (fun m v => c m * besselJ0 (k m * ‖v‖))
    (fun m hm => isPositiveDefinite_smul (hc m hm) (besselJ0_radial_isPositiveDefinite (k m)))

/-- **Bessel-Bochner Independent-Set Bound on `ℝ²`:**
    Any radial Bessel mixture `K(v) = ∑ c_m J₀(k_m ‖v‖)` (`c_m ≥ 0`) with `K(xᵢ - xⱼ) ≤ -m₀`
    (`m₀ > 0`) on distinct pairs of `I : Finset (Fin n)` bounds `|I| ≤ 1 + (∑ c_m) / m₀`. -/
theorem besselJ0_bochner_indep_set_bound {ι : Type*} (s : Finset ι)
    (c k : ι → ℝ) (hc : ∀ m ∈ s, 0 ≤ c m)
    {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) (I : Finset (Fin n))
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hoff : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ∑ m ∈ s, c m * besselJ0 (k m * ‖x i - x j‖) ≤ -m₀) :
    (I.card : ℝ) ≤ 1 + (∑ m ∈ s, c m) / m₀ := by
  have hK0 : (∑ m ∈ s, c m * besselJ0 (k m * ‖(0 : EuclideanSpace ℝ (Fin 2))‖)) = ∑ m ∈ s, c m := by
    simp [besselJ0_zero]
  have hb := bochner_indep_set_bound (besselJ0_radial_mixture_isPositiveDefinite s c k hc)
    x I hm₀ hoff
  rwa [hK0] at hb

/-- **Bessel-Bochner Chromatic Lower Bound on `euclideanUnitDistGraph`:**
    For any finite point set `x : Fin n → ℝ²` with a proper `r`-coloring `col` and any radial
    Bessel mixture `K(v) = ∑ c_m J₀(k_m ‖v‖)` (`c_m ≥ 0`) with `K(xᵢ - xⱼ) ≤ -m₀` (`m₀ > 0`)
    on all distinct non-unit pairs, we have `n / (1 + (∑ c_m) / m₀) ≤ r`. -/
theorem besselJ0_bochner_chromatic_lower_bound {ι : Type*} (s : Finset ι)
    (c k : ι → ℝ) (hc : ∀ m ∈ s, 0 ≤ c m)
    {n r : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (col : Fin n → Fin r)
    (hcol : ∀ i j : Fin n, dist (x i) (x j) = 1 → col i ≠ col j)
    {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hoff : ∀ i j : Fin n, i ≠ j → dist (x i) (x j) ≠ 1 →
      ∑ m ∈ s, c m * besselJ0 (k m * ‖x i - x j‖) ≤ -m₀) :
    (n : ℝ) / (1 + (∑ m ∈ s, c m) / m₀) ≤ (r : ℝ) := by
  have hK0 : (∑ m ∈ s, c m * besselJ0 (k m * ‖(0 : EuclideanSpace ℝ (Fin 2))‖)) = ∑ m ∈ s, c m := by
    simp [besselJ0_zero]
  have hb := bochner_chromatic_lower_bound (besselJ0_radial_mixture_isPositiveDefinite s c k hc)
    x col hcol hm₀ hoff
  rwa [hK0] at hb

/-- **Bessel Spectral Hoffman/Delsarte Density Bound (Stationary Radial Correlation):**
    If a radial independent-set correlation `f(r) = w₀ + ∑_{m ∈ s} w_m J₀(k_m r)` satisfies
    `0 ≤ α`, `α² ≤ w₀`, `w_m ≥ 0`, `f(0) = α`, unit-distance exclusion `f(1) = 0`, and
    spectral lower bound `-M ≤ J₀(k_m)` (`0 < M`), then `α ≤ M / (1 + M)`. -/
theorem besselJ0_stationary_density_bound {ι : Type*} (s : Finset ι)
    (w k : ι → ℝ) (hw : ∀ m ∈ s, 0 ≤ w m)
    {α w₀ M : ℝ} (hα : 0 ≤ α) (hw₀ : α ^ 2 ≤ w₀) (hM : 0 < M)
    (hf0 : w₀ + ∑ m ∈ s, w m = α)
    (hf1 : w₀ + ∑ m ∈ s, w m * besselJ0 (k m) = 0)
    (hmin : ∀ m ∈ s, -M ≤ besselJ0 (k m)) :
    α ≤ M / (1 + M) := by
  have hsum_lb : -M * ∑ m ∈ s, w m ≤ ∑ m ∈ s, w m * besselJ0 (k m) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun m hm => by
      have h1 := mul_le_mul_of_nonneg_left (hmin m hm) (hw m hm)
      linarith)
  have hsum_eq : ∑ m ∈ s, w m = α - w₀ := by linarith
  rw [hsum_eq] at hsum_lb
  have hquad : (1 + M) * α ^ 2 ≤ M * α := by
    have h1 : 0 ≥ w₀ - M * (α - w₀) := by linarith
    have h2 : (1 + M) * w₀ ≤ M * α := by linarith
    nlinarith
  have hden : 0 < 1 + M := by linarith
  rw [le_div_iff₀ hden]
  by_cases hα0 : α = 0
  · subst hα0; linarith
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    nlinarith

/-- **Bessel Spectral Chromatic Ratio Lower Bound:**
    If `r` color classes have densities `α : Fin r → ℝ` summing to `1` with each
    `α c ≤ M / (1 + M)` (`0 < M`), then `1 + 1 / M ≤ r`. -/
theorem besselJ0_stationary_chromatic_bound {r : ℕ} (α : Fin r → ℝ) {M : ℝ} (hM : 0 < M)
    (hsum : ∑ c : Fin r, α c = 1)
    (hbound : ∀ c : Fin r, α c ≤ M / (1 + M)) :
    1 + 1 / M ≤ (r : ℝ) := by
  have h1 : (1 : ℝ) ≤ (r : ℝ) * (M / (1 + M)) := by
    calc (1 : ℝ) = ∑ c : Fin r, α c := hsum.symm
      _ ≤ ∑ _c : Fin r, (M / (1 + M)) := Finset.sum_le_sum (fun c _ => hbound c)
      _ = (r : ℝ) * (M / (1 + M)) := by simp [Finset.sum_const, Fintype.card_fin]
  have hden : 0 < 1 + M := by linarith
  have h2 : 1 + M ≤ (r : ℝ) * M := by
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hden)
    have hne : 1 + M ≠ 0 := ne_of_gt hden
    have hcalc : (r : ℝ) * (M / (1 + M)) * (1 + M) = (r : ℝ) * M := by field_simp [hne]
    linarith
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hdiv := (div_le_iff₀ hM).mpr h2
  have hrew : (1 + M) / M = 1 + 1 / M := by field_simp [hM_ne]; ring
  linarith

/-! ## Section 3: Global Alternating Taylor Series for `J₀(r)` & Certified Negativity Bounds -/

/-- Even-degree Taylor partial sum of `Real.cos x`:
    `cosTaylor N x = ∑_{m=0}^N (-1)^m x^{2m} / (2m)!`. -/
noncomputable def cosTaylor (N : ℕ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), ((-1 : ℝ) ^ m) * x ^ (2 * m) / ((2 * m).factorial : ℝ)

private lemma cosTaylor_even (N : ℕ) (x : ℝ) : cosTaylor N (-x) = cosTaylor N x := by
  unfold cosTaylor
  apply Finset.sum_congr rfl
  intro m _
  have hpow : (-x) ^ (2 * m) = x ^ (2 * m) := by
    rw [pow_mul, neg_sq, ← pow_mul]
  rw [hpow]

private lemma cosTaylor_zero_arg (N : ℕ) : cosTaylor N 0 = 1 := by
  unfold cosTaylor
  rw [Finset.sum_range_succ']
  simp only [Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
  have hrest :
      (∑ m ∈ Finset.range N,
        ((-1 : ℝ) ^ (m + 1)) * (0 : ℝ) ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro m _
    have hpos : 2 * (m + 1) ≠ 0 := by omega
    rw [zero_pow hpos]
    ring
  rw [hrest, zero_add]

private lemma hasDerivAt_cosTaylor_sub (N : ℕ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => cosTaylor (N + 1) t - Real.cos t)
      ((∑ j ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ (j + 1)) * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) +
        Real.sin x) x := by
  have hsplit : (fun t : ℝ => cosTaylor (N + 1) t - Real.cos t) =
      fun t : ℝ =>
        (1 + ∑ j ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ (j + 1)) * t ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ)) - Real.cos t := by
    funext t
    unfold cosTaylor
    rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    ring_nf
  rw [hsplit]
  have hterm : ∀ j ∈ Finset.range (N + 1),
      HasDerivAt (fun t : ℝ => ((-1 : ℝ) ^ (j + 1)) * t ^ (2 * j + 2) / ((2 * j + 2).factorial : ℝ))
        (((-1 : ℝ) ^ (j + 1)) * x ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) x := by
    intro j _
    have hp := (hasDerivAt_pow (2 * j + 2) x).const_mul ((-1 : ℝ) ^ (j + 1)) |>.div_const
      (((2 * j + 2).factorial : ℝ))
    convert hp using 1
    have hfac : ((2 * j + 2).factorial : ℝ) = ((2 * j + 2 : ℕ) : ℝ) * ((2 * j + 1).factorial : ℝ) := by
      have h1 : 2 * j + 2 = (2 * j + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ]
      push_cast
      ring
    have hne1 : ((2 * j + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((2 * j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]
    have hsub : 2 * j + 2 - 1 = 2 * j + 1 := by omega
    rw [hsub]
    field_simp [hne1, hne2]
  have hsum := HasDerivAt.fun_sum hterm
  have h1 := (hasDerivAt_const x (1 : ℝ)).add hsum
  have hcos := Real.hasDerivAt_cos x
  convert h1.sub hcos using 1
  ring

private lemma hasDerivAt_sinAux (N : ℕ) (x : ℝ) :
    HasDerivAt
      (fun t : ℝ =>
        (∑ j ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ (j + 1)) * t ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) +
        Real.sin t)
      (-(cosTaylor N x - Real.cos x)) x := by
  have hterm : ∀ j ∈ Finset.range (N + 1),
      HasDerivAt (fun t : ℝ => ((-1 : ℝ) ^ (j + 1)) * t ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
        (((-1 : ℝ) ^ (j + 1)) * x ^ (2 * j) / ((2 * j).factorial : ℝ)) x := by
    intro j _
    have hp := (hasDerivAt_pow (2 * j + 1) x).const_mul ((-1 : ℝ) ^ (j + 1)) |>.div_const
      (((2 * j + 1).factorial : ℝ))
    convert hp using 1
    have hfac : ((2 * j + 1).factorial : ℝ) = ((2 * j + 1 : ℕ) : ℝ) * ((2 * j).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hne1 : ((2 * j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac]
    have hsub : 2 * j + 1 - 1 = 2 * j := by omega
    rw [hsub]
    field_simp [hne1, hne2]
  have hsum := (HasDerivAt.fun_sum hterm).add (Real.hasDerivAt_sin x)
  convert hsum using 1
  unfold cosTaylor
  have hneg :
      (∑ j ∈ Finset.range (N + 1), ((-1 : ℝ) ^ (j + 1)) * x ^ (2 * j) / ((2 * j).factorial : ℝ)) =
      -(∑ j ∈ Finset.range (N + 1), ((-1 : ℝ) ^ j) * x ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  rw [hneg]
  ring

/-- **Global Alternating Taylor Sign Theorem for `Real.cos`:**
    For ALL `N : ℕ` and ALL `x : ℝ`, `0 ≤ (-1)^N * (cosTaylor N x - Real.cos x)`.
    In particular, even `N` gives a global upper bound on `cos x` and odd `N` gives a
    global lower bound on `cos x`. -/
theorem cos_taylor_alternating_sign (N : ℕ) (x : ℝ) :
    0 ≤ (-1 : ℝ) ^ N * (cosTaylor N x - Real.cos x) := by
  induction N generalizing x with
  | zero =>
    unfold cosTaylor
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.mul_zero,
      Nat.factorial_zero, Nat.cast_one, one_mul, div_one]
    linarith [Real.cos_le_one x]
  | succ N ih =>
    suffices hnn : ∀ y : ℝ, 0 ≤ y → 0 ≤ (-1 : ℝ) ^ (N + 1) * (cosTaylor (N + 1) y - Real.cos y) by
      by_cases hx : 0 ≤ x
      · exact hnn x hx
      · have hpos : 0 ≤ -x := by linarith
        have h := hnn (-x) hpos
        rwa [cosTaylor_even, Real.cos_neg] at h
    intro y hy
    let D : ℝ → ℝ := fun t =>
      (-1 : ℝ) ^ (N + 1) *
        ((∑ j ∈ Finset.range (N + 1),
          ((-1 : ℝ) ^ (j + 1)) * t ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) + Real.sin t)
    have hD_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ D t := by
      intro t ht
      have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt D ((-1 : ℝ) ^ N * (cosTaylor N u - Real.cos u)) u := by
        intro u _
        have hd := (hasDerivAt_sinAux N u).const_mul ((-1 : ℝ) ^ (N + 1))
        convert hd using 1
        rw [pow_succ]; ring
      have hcont : Continuous (fun u : ℝ => (-1 : ℝ) ^ N * (cosTaylor N u - Real.cos u)) := by
        refine continuous_const.mul ((continuous_finset_sum _ (fun m _ => ?_)).sub Real.continuous_cos)
        exact (continuous_const.mul (continuous_pow _)).div_const _
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
      have hD0 : D 0 = 0 := by
        dsimp only [D]
        have hzero : (∑ j ∈ Finset.range (N + 1),
            ((-1 : ℝ) ^ (j + 1)) * (0 : ℝ) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          rw [zero_pow (by omega : 2 * j + 1 ≠ 0)]
          ring
        rw [hzero, Real.sin_zero]; ring
      rw [hD0, sub_zero] at hftc
      rw [← hftc]
      exact intervalIntegral.integral_nonneg ht (fun u _ => ih u)
    let R : ℝ → ℝ := fun t => (-1 : ℝ) ^ (N + 1) * (cosTaylor (N + 1) t - Real.cos t)
    have hR_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) y, HasDerivAt R (D t) t := by
      intro t _
      exact (hasDerivAt_cosTaylor_sub N t).const_mul ((-1 : ℝ) ^ (N + 1))
    have hD_cont : Continuous D := by
      refine continuous_const.mul ((continuous_finset_sum _ (fun j _ => ?_)).add Real.continuous_sin)
      exact (continuous_const.mul (continuous_pow _)).div_const _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hR_deriv (hD_cont.intervalIntegrable _ _)
    have hR0 : R 0 = 0 := by
      dsimp only [R]
      rw [cosTaylor_zero_arg, Real.cos_zero]
      ring
    rw [hR0, sub_zero] at hftc
    change 0 ≤ R y
    rw [← hftc]
    exact intervalIntegral.integral_nonneg hy (fun t ht => hD_nn t ht.1)

/-- **Exact Wallis Cosine-Power Integral Formula:**
    `(1 / (2π)) ∫_{-π}^π (cos θ)^{2m} dθ = (2m)! / (4^m * (m!)²)`. -/
theorem wallis_cos_pow_two_mul (m : ℕ) :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * m) =
      ((2 * m).factorial : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2) := by
  induction m with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one, div_one,
      intervalIntegral.integral_const, smul_eq_mul]
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    field_simp [hpi_ne]
    ring
  | succ m ih =>
    let F : ℝ → ℝ := fun θ => Real.cos θ ^ (2 * m + 1) * Real.sin θ
    have hderiv : ∀ θ : ℝ,
        HasDerivAt F
          (((2 * m + 2 : ℕ) : ℝ) * Real.cos θ ^ (2 * (m + 1)) -
            ((2 * m + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * m)) θ := by
      intro θ
      have hd1 : HasDerivAt (fun t : ℝ => Real.cos t ^ (2 * m + 1))
          (((2 * m + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * m) * (-Real.sin θ)) θ := by
        simpa [Nat.add_sub_cancel] using (Real.hasDerivAt_cos θ).pow (2 * m + 1)
      have hd2 : HasDerivAt Real.sin (Real.cos θ) θ := Real.hasDerivAt_sin θ
      convert hd1.mul hd2 using 1
      have hsc : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      have hpow : Real.cos θ ^ (2 * (m + 1)) = Real.cos θ ^ (2 * m) * Real.cos θ ^ 2 := by
        have he : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [he, pow_add]
      have hpow1 : Real.cos θ ^ (2 * m + 1) * Real.cos θ = Real.cos θ ^ (2 * (m + 1)) := by
        have he : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [he]
        exact (pow_succ (Real.cos θ) (2 * m + 1)).symm
      have hsin : -Real.sin θ * Real.sin θ = -(Real.sin θ ^ 2) := by ring
      push_cast
      rw [hpow1, mul_assoc, hsin, hsc]
      rw [hpow]
      ring
    have hcont1 : Continuous (fun θ : ℝ => ((2 * m + 2 : ℕ) : ℝ) * Real.cos θ ^ (2 * (m + 1))) :=
      continuous_const.mul (Real.continuous_cos.pow _)
    have hcont2 : Continuous (fun θ : ℝ => ((2 * m + 1 : ℕ) : ℝ) * Real.cos θ ^ (2 * m)) :=
      continuous_const.mul (Real.continuous_cos.pow _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -Real.pi) (b := Real.pi)
      (fun θ _ => hderiv θ) ((hcont1.sub hcont2).intervalIntegrable (-Real.pi) Real.pi)
    have hFpi : F Real.pi = 0 := by dsimp only [F]; rw [Real.sin_pi, mul_zero]
    have hFnpi : F (-Real.pi) = 0 := by dsimp only [F]; rw [Real.sin_neg, Real.sin_pi, neg_zero, mul_zero]
    rw [hFpi, hFnpi, sub_self,
        intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hrec :
        ((2 * m + 2 : ℕ) : ℝ) * ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * (m + 1))) =
        ((2 * m + 1 : ℕ) : ℝ) * ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * m)) := by
      have h1 : ((2 * m + 2 : ℕ) : ℝ) * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * (m + 1)) =
          ((2 * m + 1 : ℕ) : ℝ) * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * m) := by linarith
      calc ((2 * m + 2 : ℕ) : ℝ) * ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * (m + 1)))
          = (1 / (2 * Real.pi)) * (((2 * m + 2 : ℕ) : ℝ) * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * (m + 1))) := by ring
        _ = (1 / (2 * Real.pi)) * (((2 * m + 1 : ℕ) : ℝ) * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * m)) := by rw [h1]
        _ = ((2 * m + 1 : ℕ) : ℝ) * ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * m)) := by ring
    rw [ih] at hrec
    have hne_2m2 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hstep :
        (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * (m + 1)) =
          (((2 * m + 1 : ℕ) : ℝ) / ((2 * m + 2 : ℕ) : ℝ)) *
            (((2 * m).factorial : ℝ) / ((4 : ℝ) ^ m * (m.factorial : ℝ) ^ 2)) := by
      field_simp [hne_2m2] at hrec ⊢
      linarith
    rw [hstep]
    have hfac_num : ((2 * (m + 1)).factorial : ℝ) =
        ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * ((2 * m).factorial : ℝ) := by
      have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    have hfac_den : (((m + 1).factorial : ℝ)) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [hfac_num, hfac_den, pow_succ]
    have hne_m : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne_4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hne_m1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2m2 : ((2 * m + 2 : ℕ) : ℝ) = 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [h2m2]
    field_simp [hne_m, hne_4m, hne_m1]
    ring

/-- Power-series Taylor partial sum of `besselJ0 r`:
    `besselJ0Taylor N r = ∑_{m=0}^N (-1)^m (r/2)^{2m} / (m!)²`. -/
noncomputable def besselJ0Taylor (N : ℕ) (r : ℝ) : ℝ :=
  ∑ m ∈ Finset.range (N + 1), ((-1 : ℝ) ^ m) * (r / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2)

private lemma besselJ0Taylor_eq_integral_cosTaylor (N : ℕ) (r : ℝ) :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, cosTaylor N (r * Real.cos θ) =
      besselJ0Taylor N r := by
  unfold cosTaylor besselJ0Taylor
  rw [intervalIntegral.integral_finset_sum]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    have hpt :
        (fun θ : ℝ => ((-1 : ℝ) ^ m) * (r * Real.cos θ) ^ (2 * m) / ((2 * m).factorial : ℝ)) =
        fun θ : ℝ => (((-1 : ℝ) ^ m) * r ^ (2 * m) / ((2 * m).factorial : ℝ)) * Real.cos θ ^ (2 * m) := by
      funext θ
      rw [mul_pow]
      ring
    rw [hpt, intervalIntegral.integral_const_mul]
    have hassoc :
        (1 / (2 * Real.pi)) *
          ((((-1 : ℝ) ^ m) * r ^ (2 * m) / ((2 * m).factorial : ℝ)) *
            ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * m)) =
        (((-1 : ℝ) ^ m) * r ^ (2 * m) / ((2 * m).factorial : ℝ)) *
          ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ (2 * m)) := by ring
    rw [hassoc, wallis_cos_pow_two_mul m]
    have hfac_ne : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h4_ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    have hpow2 : (r / 2) ^ (2 * m) = r ^ (2 * m) / (4 : ℝ) ^ m := by
      rw [div_pow]
      have h24 : (2 : ℝ) ^ (2 * m) = (4 : ℝ) ^ m := by rw [pow_mul]; norm_num
      rw [h24]
    rw [hpow2]
    field_simp [hfac_ne, hm_ne, h4_ne]
  · intro m _
    exact ((continuous_const.mul ((continuous_const.mul Real.continuous_cos).pow _)).div_const _).intervalIntegrable _ _

/-- **Global Alternating Taylor Sign Theorem for `besselJ0`:**
    For ALL `N : ℕ` and ALL `r : ℝ`, `0 ≤ (-1)^N * (besselJ0Taylor N r - besselJ0 r)`. -/
theorem besselJ0_taylor_alternating_sign (N : ℕ) (r : ℝ) :
    0 ≤ (-1 : ℝ) ^ N * (besselJ0Taylor N r - besselJ0 r) := by
  rw [← besselJ0Taylor_eq_integral_cosTaylor N r]
  unfold besselJ0
  have hi1 : IntervalIntegrable (fun θ : ℝ => cosTaylor N (r * Real.cos θ))
      volume (-Real.pi) Real.pi := by
    unfold cosTaylor
    exact (continuous_finset_sum _ (fun m _ =>
      (continuous_const.mul ((continuous_const.mul Real.continuous_cos).pow _)).div_const _)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => Real.cos (r * Real.cos θ))
      volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)).intervalIntegrable _ _
  have hrew :
      (-1 : ℝ) ^ N *
        (((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, cosTaylor N (r * Real.cos θ)) -
         ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, Real.cos (r * Real.cos θ))) =
      (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi,
          (-1 : ℝ) ^ N * (cosTaylor N (r * Real.cos θ) - Real.cos (r * Real.cos θ)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hi1 hi2]
    ring
  rw [hrew]
  have hpi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hneg_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  refine mul_nonneg (le_of_lt (one_div_pos.mpr hpi_pos)) ?_
  exact intervalIntegral.integral_nonneg hneg_le (fun θ _ => cos_taylor_alternating_sign N (r * Real.cos θ))

/-- Even-order global Taylor upper bound: `besselJ0 r ≤ besselJ0Taylor (2 * k) r`. -/
theorem besselJ0_le_taylor_even (k : ℕ) (r : ℝ) :
    besselJ0 r ≤ besselJ0Taylor (2 * k) r := by
  have h := besselJ0_taylor_alternating_sign (2 * k) r
  have hpow : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  rw [hpow, one_mul] at h
  linarith

/-- Odd-order global Taylor lower bound: `besselJ0Taylor (2 * k + 1) r ≤ besselJ0 r`. -/
theorem besselJ0_taylor_odd_le (k : ℕ) (r : ℝ) :
    besselJ0Taylor (2 * k + 1) r ≤ besselJ0 r := by
  have h := besselJ0_taylor_alternating_sign (2 * k + 1) r
  have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hpow] at h
  linarith

/-- **Global Alternating Remainder Error Bound for `besselJ0`:**
    For ALL `N : ℕ` and ALL `r : ℝ`,
    `|besselJ0 r - besselJ0Taylor N r| ≤ (r / 2)^{2(N + 1)} / ((N + 1)!)²`. -/
theorem besselJ0_taylor_error_bound (N : ℕ) (r : ℝ) :
    |besselJ0 r - besselJ0Taylor N r| ≤
      (r / 2) ^ (2 * (N + 1)) / (((N + 1).factorial : ℝ) ^ 2) := by
  have hstep : besselJ0Taylor (N + 1) r =
      besselJ0Taylor N r +
        ((-1 : ℝ) ^ (N + 1)) * (r / 2) ^ (2 * (N + 1)) / (((N + 1).factorial : ℝ) ^ 2) := by
    unfold besselJ0Taylor
    rw [Finset.sum_range_succ]
  rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k] at hstep ⊢
    have hup := besselJ0_le_taylor_even k r
    have hlo := besselJ0_taylor_odd_le k r
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hpow] at hstep
    have hstep' : besselJ0Taylor (2 * k + 1) r =
        besselJ0Taylor (2 * k) r - (r / 2) ^ (2 * (2 * k + 1)) / (((2 * k + 1).factorial : ℝ) ^ 2) := by
      rw [hstep]; ring
    have hnn : 0 ≤ (r / 2) ^ (2 * (2 * k + 1)) / (((2 * k + 1).factorial : ℝ) ^ 2) := by
      refine div_nonneg ?_ (sq_nonneg _)
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    rw [abs_le]
    constructor <;> linarith
  · have hlo := besselJ0_taylor_odd_le k r
    have hup := besselJ0_le_taylor_even (k + 1) r
    have h2k2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [h2k2] at hup
    have hpow : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
      have : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
      rw [this, pow_mul]; norm_num
    rw [hpow] at hstep
    have hstep' : besselJ0Taylor (2 * k + 1 + 1) r =
        besselJ0Taylor (2 * k + 1) r +
          (r / 2) ^ (2 * (2 * k + 1 + 1)) / (((2 * k + 1 + 1).factorial : ℝ) ^ 2) := by
      rw [hstep]; ring
    have hnn : 0 ≤ (r / 2) ^ (2 * (2 * k + 1 + 1)) / (((2 * k + 1 + 1).factorial : ℝ) ^ 2) := by
      refine div_nonneg ?_ (sq_nonneg _)
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    rw [abs_le]
    constructor <;> linarith

/-- **Certified Negative Bound at `r = 19/5` (`3.8`):**
    `besselJ0 (19 / 5) < -7 / 20` (`-0.35`), verified purely via the degree-8 Taylor upper bound
    (ZERO `native_decide`). -/
theorem besselJ0_nineteen_fifths_lt_neg_seven_twentieths :
    besselJ0 (19 / 5) < -(7 / 20 : ℝ) := by
  have h := besselJ0_le_taylor_even 2 (19 / 5)
  have hval : besselJ0Taylor 4 (19 / 5) < -(7 / 20 : ℝ) := by
    unfold besselJ0Taylor
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- **Sharp Certified Negative Bound at `r = 383/100` (`3.83`):**
    `besselJ0 (383 / 100) < -2 / 5` (`-0.40`), beating `-0.35` with huge margin via the
    degree-12 Taylor upper bound (ZERO `native_decide`). -/
theorem besselJ0_383_100_lt_neg_two_fifths :
    besselJ0 (383 / 100) < -(2 / 5 : ℝ) := by
  have h := besselJ0_le_taylor_even 3 (383 / 100)
  have hval : besselJ0Taylor 6 (383 / 100) < -(2 / 5 : ℝ) := by
    unfold besselJ0Taylor
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- **Matching Lower Enclosure at `r = 383/100` (`3.83`):**
    `-408/1000 < besselJ0 (383 / 100)` (`-0.408 < J₀(3.83) < -0.400`), pinning the minimum
    value to within `0.008` (ZERO `native_decide`). -/
theorem besselJ0_383_100_gt_neg_408_1000 :
    -(408 / 1000 : ℝ) < besselJ0 (383 / 100) := by
  have h := besselJ0_taylor_odd_le 2 (383 / 100)
  have hval : -(408 / 1000 : ℝ) < besselJ0Taylor 5 (383 / 100) := by
    unfold besselJ0Taylor
    norm_num [Finset.sum_range_succ, Nat.factorial]
  linarith

/-- **Existence of Strong Bessel Negativity (`min J₀ < -2/5 < -7/20`):** -/
theorem besselJ0_exists_neg_lt_neg_two_fifths :
    ∃ r : ℝ, 0 < r ∧ besselJ0 r < -(2 / 5 : ℝ) :=
  ⟨383 / 100, by norm_num, besselJ0_383_100_lt_neg_two_fifths⟩

/-- **Rigorous First-Zero Enclosure (`j₀₁ ∈ (12/5, 5/2)`):**
    Using `besselJ0 (12/5) > 0`, `besselJ0 (5/2) < 0`, and the intermediate value theorem,
    certifies the existence of the first Bessel zero in `(2.4, 2.5)`. -/
theorem besselJ0_first_zero_bracket :
    ∃ r : ℝ, (12 / 5 : ℝ) < r ∧ r < (5 / 2 : ℝ) ∧ besselJ0 r = 0 := by
  have hpos : (0 : ℝ) < besselJ0 (12 / 5) := by
    have h := besselJ0_taylor_odd_le 2 (12 / 5)
    have hval : (0 : ℝ) < besselJ0Taylor 5 (12 / 5) := by
      unfold besselJ0Taylor
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hneg : besselJ0 (5 / 2) < 0 := by
    have h := besselJ0_le_taylor_even 2 (5 / 2)
    have hval : besselJ0Taylor 4 (5 / 2) < 0 := by
      unfold besselJ0Taylor
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith
  have hab : (12 / 5 : ℝ) ≤ (5 / 2 : ℝ) := by norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Icc (besselJ0 (5 / 2)) (besselJ0 (12 / 5)) :=
    ⟨le_of_lt hneg, le_of_lt hpos⟩
  rcases intermediate_value_Icc' hab besselJ0_continuous.continuousOn h0_mem with ⟨r, hr_mem, hr0⟩
  have hlt1 : (12 / 5 : ℝ) < r := lt_of_le_of_ne hr_mem.1 (fun heq => by
    rw [← heq] at hr0; linarith)
  have hlt2 : r < (5 / 2 : ℝ) := lt_of_le_of_ne hr_mem.2 (fun heq => by
    rw [heq] at hr0; linarith)
  exact ⟨r, hlt1, hlt2, hr0⟩

/-- **Certified Negative Unit-Distance Radial Bessel Kernel on `ℝ²`:**
    At frequency `k₀ = 383/100`, the Bochner positive-definite radial kernel
    `v ↦ besselJ0 ((383/100) * ‖v‖)` satisfies `K(0) = 1` and `K(x - y) < -2/5` on every
    unit-distance pair `{x, y}` (`dist x y = 1`). -/
theorem besselJ0_unit_dist_neg_kernel :
    IsPositiveDefinite (fun v => besselJ0 ((383 / 100 : ℝ) * ‖v‖)) ∧
    besselJ0 ((383 / 100 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖) = 1 ∧
    ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y = 1 →
      besselJ0 ((383 / 100 : ℝ) * dist x y) < -(2 / 5 : ℝ) := by
  refine ⟨besselJ0_radial_isPositiveDefinite (383 / 100), ?_, ?_⟩
  · simp [besselJ0_zero]
  · intro x y hxy
    rw [hxy, mul_one]
    exact besselJ0_383_100_lt_neg_two_fifths

end ProtocolC.RadialBesselAndSpectralDecaySTD
