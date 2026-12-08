import ProtocolC.RadialBesselAndSpectralDecaySTD
import ProtocolC.PlancherelAndHalfRadiusIncidenceSTD
import ProtocolC.HadwigerNelsonClassicalBounds

/-!
# Protocol C — Spectral Density, Multi-Frequency / Multi-Radius LP & `M₁₃` / `H₁₉` Real Embeddings

Bridges `RadialBesselAndSpectralDecaySTD`, `PlancherelAndHalfRadiusIncidenceSTD`, and
`HadwigerNelsonClassicalBounds` in Lean 4 + Mathlib with ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms, and ONLY `[propext, Classical.choice, Quot.sound]`:

1. **Elementary `O(1/√r)` Bessel Spectral Decay & Spectral Bounds (`χ_stationary ≥ 4`):**
   * `besselJ0_ibp_bound`: integration-by-parts bound `|J₀(r)| ≤ (2/π)(δ + 2/(r sin δ))`
   * `besselJ0_decay_sqrt`: `|J₀(r)| ≤ 4 / √(π r)` for all `r ≥ 4 / π`
   * `besselJ0_tendsto_zero`: `J₀(r) → 0` as `r → ∞`
   * `besselJ0_spectral_unit_clique_le_three`: purely spectral proof from `J₀(383/100) < -2/5`
     that every unit-distance clique in `ℝ²` has size `≤ 3` (`K₄`-free!)
   * `stationary_density_le_of_bessel_floor`, `stationary_chromatic_ge_four_of_density_lt_one_third`,
     `stationary_chromatic_ge_four_from_bessel_floor` (instantiated explicitly at `M = 408/1000`
     giving `α ≤ 51/176 < 1/3` and `4 ≤ r`, and at `M = 2/5` giving `α ≤ 2/7` and `4 ≤ r`)

2. **Multi-Frequency & Multi-Radius Radial Spectral Linear Programming (Delsarte / Oliveira–Vallentin):**
   * `besselJ0_multi_freq_pd_kernel`: general `m`-frequency positive-definite kernel theorem
   * `besselJ0_two_freq_certified_kernel`: certified 2-frequency kernel `f₂(r)` with `f₂(0) = 1`
     and `f₂(1) < -39/100`
   * `besselJ0_multi_radius_spectral_lp`: general `m`-radius spectral LP bound
     `α ≤ (M + U) / (A + M)`
   * `besselJ0_half_radius_lp_breaks_two_sevenths`: combining `K(1) = 0` with the 12-site
     half-radius bound `9 * K(1/2) ≤ 4 * α` (`a₁ = 1, a₂ = 1/5`) breaks the `2/7` barrier
     (`α ≤ 799 / 2799 < 2 / 7`, `7 * α < 2`, and `4 ≤ r`!)
   * `besselJ0_half_radius_lp_from_ensemble`: end-to-end bridge from `halfLattice12_stationary_single_color_four_ninths`

3. **Exact `EuclideanSpace ℝ (Fin 2)` Unit-Distance Embeddings of `M₁₃` & `H₁₉`:**
   * **`M₁₃` (13-vertex twin Moser spindle, 22 unit edges, `χ = 4`):**
     `doubleMoser13Real`, `doubleMoser13Real_injective`, `doubleMoser13Real_edges_unit`,
     `doubleMoser13Finset_card`, `doubleMoser13_isometry_embedding`,
     `doubleMoser13_not_3_colorable`, `doubleMoser13_four_colorable`,
     `doubleMoser13_chromaticNumber_eq_four`
   * **`H₁₉` (19-vertex radius-2 Eisenstein hexagonal patch, 42 unit edges, `χ = 3`):**
     `eisensteinReal`, `eisensteinReal_injective`, `dist_sq_eisensteinReal`,
     `hexPatch19Real`, `hexPatch19Real_injective`, `hexPatch19Finset_card`,
     `hexPatch19_edges_count`, `hexPatch19Real_edges_unit`, `hexPatch19Real_adj_iff`,
     `hexPatch19_three_colorable`, `hexPatch19_chromaticNumber_eq_three`
-/

namespace ProtocolC.SpectralDensityAndMoserChromaticSTD

open ProtocolC.StandardMathlibStatement
open ProtocolC.BochnerAndPositiveDefiniteSTD
open ProtocolC.RadialBesselAndSpectralDecaySTD
open ProtocolC.PlancherelAndHalfRadiusIncidenceSTD
open ProtocolC.HadwigerNelsonClassicalBounds
open ProtocolC.AlgebraicPlaneAndPolynomialArith
open ProtocolC.GolombAndDeGreyCores
open MeasureTheory

/-! ## Section 1: Elementary `O(1/√r)` Bessel Spectral Decay & Spectral Chromatic Bounds -/

/-- **Elementary Integration-by-Parts Decay Bound for `besselJ0`:**
    For every `r > 0` and every `0 < δ < π / 2`,
    `|besselJ0 r| ≤ (2 / π) * (δ + 2 / (r * Real.sin δ))`. -/
theorem besselJ0_ibp_bound {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2) :
    |besselJ0 r| ≤ (2 / Real.pi) * (δ + 2 / (r * Real.sin δ)) := by
  rw [besselJ0_eq_half_interval, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hδ_le_pi : δ ≤ Real.pi - δ := by linarith
  have hcont : Continuous (fun θ : ℝ => Real.cos (r * Real.cos θ)) :=
    Real.continuous_cos.comp (continuous_const.mul Real.continuous_cos)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (0 : ℝ)) (b := δ) (c := Real.pi - δ)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (0 : ℝ)) (b := Real.pi - δ) (c := Real.pi)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have htotal :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (r * Real.cos θ)) =
        (∫ θ in (0 : ℝ)..δ, Real.cos (r * Real.cos θ)) +
        (∫ θ in δ..(Real.pi - δ), Real.cos (r * Real.cos θ)) +
        (∫ θ in (Real.pi - δ)..Real.pi, Real.cos (r * Real.cos θ)) := by
    rw [← hsplit2, ← hsplit1]
  have hcap1 : |∫ θ in (0 : ℝ)..δ, Real.cos (r * Real.cos θ)| ≤ δ := by
    have h1 : |∫ θ in (0 : ℝ)..δ, Real.cos (r * Real.cos θ)| ≤
        ∫ θ in (0 : ℝ)..δ, |Real.cos (r * Real.cos θ)| := by
      simpa [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := fun θ : ℝ => Real.cos (r * Real.cos θ)) (le_of_lt hδ0))
    have h2 : (∫ θ in (0 : ℝ)..δ, |Real.cos (r * Real.cos θ)|) ≤ ∫ _θ in (0 : ℝ)..δ, (1 : ℝ) :=
      intervalIntegral.integral_mono_on (le_of_lt hδ0)
        (hcont.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun θ _ => Real.abs_cos_le_one _)
    have h3 : (∫ _θ in (0 : ℝ)..δ, (1 : ℝ)) = δ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
    linarith
  have hcap3 : |∫ θ in (Real.pi - δ)..Real.pi, Real.cos (r * Real.cos θ)| ≤ δ := by
    have hle : Real.pi - δ ≤ Real.pi := by linarith
    have h1 : |∫ θ in (Real.pi - δ)..Real.pi, Real.cos (r * Real.cos θ)| ≤
        ∫ θ in (Real.pi - δ)..Real.pi, |Real.cos (r * Real.cos θ)| := by
      simpa [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm
          (f := fun θ : ℝ => Real.cos (r * Real.cos θ)) hle)
    have h2 : (∫ θ in (Real.pi - δ)..Real.pi, |Real.cos (r * Real.cos θ)|) ≤
        ∫ _θ in (Real.pi - δ)..Real.pi, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hle
        (hcont.abs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun θ _ => Real.abs_cos_le_one _)
    have h3 : (∫ _θ in (Real.pi - δ)..Real.pi, (1 : ℝ)) = δ := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]; ring
    linarith
  -- Integration by parts on `[δ, π - δ]` using `F(θ) = -sin(r cos θ) / (r sin θ)`.
  have hsin_pos : ∀ θ ∈ Set.Icc δ (Real.pi - δ), 0 < Real.sin θ := by
    intro θ hθ
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  have hsinδ_pos : 0 < Real.sin δ := hsin_pos δ ⟨le_refl _, hδ_le_pi⟩
  let F : ℝ → ℝ := fun θ => -Real.sin (r * Real.cos θ) / (r * Real.sin θ)
  let G : ℝ → ℝ := fun θ => Real.sin (r * Real.cos θ) * Real.cos θ / (r * Real.sin θ ^ 2)
  have hF_deriv : ∀ θ ∈ Set.uIcc δ (Real.pi - δ),
      HasDerivAt F (Real.cos (r * Real.cos θ) + G θ) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le hδ_le_pi] at hθ
    have hs_ne : Real.sin θ ≠ 0 := ne_of_gt (hsin_pos θ hθ)
    have hr_ne : r ≠ 0 := ne_of_gt hr
    have hden_ne : r * Real.sin θ ≠ 0 := mul_ne_zero hr_ne hs_ne
    have hnum : HasDerivAt (fun t : ℝ => -Real.sin (r * Real.cos t))
        (-Real.cos (r * Real.cos θ) * (r * (-Real.sin θ))) θ := by
      have hd1 : HasDerivAt (fun t : ℝ => r * Real.cos t) (r * (-Real.sin θ)) θ :=
        (Real.hasDerivAt_cos θ).const_mul r
      have hd2 := (Real.hasDerivAt_sin (r * Real.cos θ)).comp θ hd1
      simpa [mul_assoc] using hd2.neg
    have hden : HasDerivAt (fun t : ℝ => r * Real.sin t) (r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul r
    convert hnum.div hden hden_ne using 1
    dsimp only [G]
    field_simp [hr_ne, hs_ne]
    ring
  have hG_contOn : ContinuousOn G (Set.uIcc δ (Real.pi - δ)) := by
    rw [Set.uIcc_of_le hδ_le_pi]
    refine ContinuousOn.div
      ((Real.continuous_sin.comp (continuous_const.mul Real.continuous_cos)).mul
        Real.continuous_cos).continuousOn
      (continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn ?_
    intro θ hθ
    exact mul_ne_zero (ne_of_gt hr) (pow_ne_zero 2 (ne_of_gt (hsin_pos θ hθ)))
  have hG_int : IntervalIntegrable G volume δ (Real.pi - δ) :=
    hG_contOn.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    ((hcont.intervalIntegrable _ _).add hG_int)
  rw [intervalIntegral.integral_add (hcont.intervalIntegrable _ _) hG_int] at hftc
  have hibp_eq :
      (∫ θ in δ..(Real.pi - δ), Real.cos (r * Real.cos θ)) =
        (F (Real.pi - δ) - F δ) - ∫ θ in δ..(Real.pi - δ), G θ := by linarith
  have hF_bd : |F (Real.pi - δ) - F δ| ≤ 2 / (r * Real.sin δ) := by
    have hF1 : |F (Real.pi - δ)| ≤ 1 / (r * Real.sin δ) := by
      dsimp only [F]
      rw [Real.sin_pi_sub, abs_div, abs_neg, abs_of_pos (mul_pos hr hsinδ_pos)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (le_of_lt (mul_pos hr hsinδ_pos))
    have hF2 : |F δ| ≤ 1 / (r * Real.sin δ) := by
      dsimp only [F]
      rw [abs_div, abs_neg, abs_of_pos (mul_pos hr hsinδ_pos)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (le_of_lt (mul_pos hr hsinδ_pos))
    calc |F (Real.pi - δ) - F δ|
        ≤ |F (Real.pi - δ)| + |F δ| := abs_sub _ _
      _ ≤ 1 / (r * Real.sin δ) + 1 / (r * Real.sin δ) := add_le_add hF1 hF2
      _ = 2 / (r * Real.sin δ) := by ring
  have hG_bd : |∫ θ in δ..(Real.pi - δ), G θ| ≤ 2 / (r * Real.sin δ) := by
    have h1 : |∫ θ in δ..(Real.pi - δ), G θ| ≤ ∫ θ in δ..(Real.pi - δ), |G θ| := by
      simpa [Real.norm_eq_abs] using
        (intervalIntegral.norm_integral_le_integral_norm (f := G) hδ_le_pi)
    have hG_split := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := δ) (b := Real.pi / 2) (c := Real.pi - δ)
      (hG_contOn.abs.mono (by
        rw [Set.uIcc_of_le (le_of_lt hδpi), Set.uIcc_of_le hδ_le_pi]
        exact fun θ hθ => ⟨hθ.1, by linarith [hθ.2]⟩)).intervalIntegrable
      (hG_contOn.abs.mono (by
        rw [Set.uIcc_of_le (by linarith : Real.pi / 2 ≤ Real.pi - δ), Set.uIcc_of_le hδ_le_pi]
        exact fun θ hθ => ⟨by linarith [hθ.1], hθ.2⟩)).intervalIntegrable
    -- Left half `[δ, π/2]`: `|G θ| ≤ cos θ / (r sin² θ) = d/dθ (-1 / (r sin θ))`
    have hleft : (∫ θ in δ..(Real.pi / 2), |G θ|) ≤ 1 / (r * Real.sin δ) := by
      let H₁ : ℝ → ℝ := fun θ => -1 / (r * Real.sin θ)
      let g₁ : ℝ → ℝ := fun θ => Real.cos θ / (r * Real.sin θ ^ 2)
      have hg₁_cont : ContinuousOn g₁ (Set.uIcc δ (Real.pi / 2)) := by
        rw [Set.uIcc_of_le (le_of_lt hδpi)]
        refine ContinuousOn.div Real.continuous_cos.continuousOn
          (continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn (fun θ hθ => ?_)
        exact mul_ne_zero (ne_of_gt hr) (pow_ne_zero 2 (ne_of_gt (hsin_pos θ ⟨hθ.1, by linarith [hθ.2]⟩)))
      have hH₁_deriv : ∀ θ ∈ Set.uIcc δ (Real.pi / 2), HasDerivAt H₁ (g₁ θ) θ := by
        intro θ hθ
        rw [Set.uIcc_of_le (le_of_lt hδpi)] at hθ
        have hs_ne : Real.sin θ ≠ 0 := ne_of_gt (hsin_pos θ ⟨hθ.1, by linarith [hθ.2]⟩)
        have hr_ne : r ≠ 0 := ne_of_gt hr
        have hd := (hasDerivAt_const θ (-1 : ℝ)).div ((Real.hasDerivAt_sin θ).const_mul r)
          (mul_ne_zero hr_ne hs_ne)
        convert hd using 1
        dsimp only [g₁]
        field_simp [hr_ne, hs_ne]
        ring
      have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hH₁_deriv hg₁_cont.intervalIntegrable
      have hmono1 : (∫ θ in δ..(Real.pi / 2), |G θ|) ≤ ∫ θ in δ..(Real.pi / 2), g₁ θ := by
        refine intervalIntegral.integral_mono_on (le_of_lt hδpi)
          (hG_contOn.abs.mono (by
            rw [Set.uIcc_of_le (le_of_lt hδpi), Set.uIcc_of_le hδ_le_pi]
            exact fun θ hθ => ⟨hθ.1, by linarith [hθ.2]⟩)).intervalIntegrable
          hg₁_cont.intervalIntegrable (fun θ hθ => ?_)
        dsimp only [G, g₁]
        have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩
        have hden_pos : 0 < r * Real.sin θ ^ 2 :=
          mul_pos hr (sq_pos_of_pos (hsin_pos θ ⟨hθ.1, by linarith [hθ.2]⟩))
        rw [abs_div, abs_mul, abs_of_nonneg hcos_nn, abs_of_pos hden_pos]
        exact div_le_div_of_nonneg_right
          (by nlinarith [Real.abs_sin_le_one (r * Real.cos θ), hcos_nn]) (le_of_lt hden_pos)
      rw [hftc1] at hmono1
      have hval1 : H₁ (Real.pi / 2) - H₁ δ = 1 / (r * Real.sin δ) - 1 / r := by
        dsimp only [H₁]; rw [Real.sin_pi_div_two]; ring
      have h1r_nn : 0 ≤ 1 / r := le_of_lt (one_div_pos.mpr hr)
      linarith
    -- Right half `[π/2, π - δ]`: `|G θ| ≤ -cos θ / (r sin² θ) = d/dθ (1 / (r sin θ))`
    have hright : (∫ θ in (Real.pi / 2)..(Real.pi - δ), |G θ|) ≤ 1 / (r * Real.sin δ) := by
      have hle2 : Real.pi / 2 ≤ Real.pi - δ := by linarith
      let H₂ : ℝ → ℝ := fun θ => 1 / (r * Real.sin θ)
      let g₂ : ℝ → ℝ := fun θ => -Real.cos θ / (r * Real.sin θ ^ 2)
      have hg₂_cont : ContinuousOn g₂ (Set.uIcc (Real.pi / 2) (Real.pi - δ)) := by
        rw [Set.uIcc_of_le hle2]
        refine ContinuousOn.div Real.continuous_cos.neg.continuousOn
          (continuous_const.mul (Real.continuous_sin.pow 2)).continuousOn (fun θ hθ => ?_)
        exact mul_ne_zero (ne_of_gt hr) (pow_ne_zero 2 (ne_of_gt (hsin_pos θ ⟨by linarith [hθ.1], hθ.2⟩)))
      have hH₂_deriv : ∀ θ ∈ Set.uIcc (Real.pi / 2) (Real.pi - δ), HasDerivAt H₂ (g₂ θ) θ := by
        intro θ hθ
        rw [Set.uIcc_of_le hle2] at hθ
        have hs_ne : Real.sin θ ≠ 0 := ne_of_gt (hsin_pos θ ⟨by linarith [hθ.1], hθ.2⟩)
        have hr_ne : r ≠ 0 := ne_of_gt hr
        have hd := (hasDerivAt_const θ (1 : ℝ)).div ((Real.hasDerivAt_sin θ).const_mul r)
          (mul_ne_zero hr_ne hs_ne)
        convert hd using 1
        dsimp only [g₂]
        field_simp [hr_ne, hs_ne]
        ring
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt hH₂_deriv hg₂_cont.intervalIntegrable
      have hmono2 : (∫ θ in (Real.pi / 2)..(Real.pi - δ), |G θ|) ≤
          ∫ θ in (Real.pi / 2)..(Real.pi - δ), g₂ θ := by
        refine intervalIntegral.integral_mono_on hle2
          (hG_contOn.abs.mono (by
            rw [Set.uIcc_of_le hle2, Set.uIcc_of_le hδ_le_pi]
            exact fun θ hθ => ⟨by linarith [hθ.1], hθ.2⟩)).intervalIntegrable
          hg₂_cont.intervalIntegrable (fun θ hθ => ?_)
        dsimp only [G, g₂]
        have hcos_np : Real.cos θ ≤ 0 := by
          have h1 := Real.cos_nonneg_of_mem_Icc
            (show Real.pi - θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) by
              constructor <;> linarith [hθ.1, hθ.2])
          rw [Real.cos_pi_sub] at h1
          linarith
        have hden_pos : 0 < r * Real.sin θ ^ 2 :=
          mul_pos hr (sq_pos_of_pos (hsin_pos θ ⟨by linarith [hθ.1], hθ.2⟩))
        rw [abs_div, abs_mul, abs_of_nonpos hcos_np, abs_of_pos hden_pos]
        exact div_le_div_of_nonneg_right
          (by nlinarith [Real.abs_sin_le_one (r * Real.cos θ), hcos_np]) (le_of_lt hden_pos)
      rw [hftc2] at hmono2
      have hval2 : H₂ (Real.pi - δ) - H₂ (Real.pi / 2) = 1 / (r * Real.sin δ) - 1 / r := by
        dsimp only [H₂]; rw [Real.sin_pi_sub, Real.sin_pi_div_two]; ring
      have h1r_nn : 0 ≤ 1 / r := le_of_lt (one_div_pos.mpr hr)
      linarith
    rw [← hG_split] at h1
    have hadd : 1 / (r * Real.sin δ) + 1 / (r * Real.sin δ) = 2 / (r * Real.sin δ) := by ring
    linarith
  have hcap2 : |∫ θ in δ..(Real.pi - δ), Real.cos (r * Real.cos θ)| ≤ 4 / (r * Real.sin δ) := by
    rw [hibp_eq]
    calc |(F (Real.pi - δ) - F δ) - ∫ θ in δ..(Real.pi - δ), G θ|
        ≤ |F (Real.pi - δ) - F δ| + |∫ θ in δ..(Real.pi - δ), G θ| := abs_sub _ _
      _ ≤ 2 / (r * Real.sin δ) + 2 / (r * Real.sin δ) := add_le_add hF_bd hG_bd
      _ = 4 / (r * Real.sin δ) := by ring
  have hsum_bd : |∫ θ in (0 : ℝ)..Real.pi, Real.cos (r * Real.cos θ)| ≤
      2 * δ + 4 / (r * Real.sin δ) := by
    rw [htotal]
    have h1 := abs_add_le
      ((∫ θ in (0 : ℝ)..δ, Real.cos (r * Real.cos θ)) +
        ∫ θ in δ..(Real.pi - δ), Real.cos (r * Real.cos θ))
      (∫ θ in (Real.pi - δ)..Real.pi, Real.cos (r * Real.cos θ))
    have h2 := abs_add_le
      (∫ θ in (0 : ℝ)..δ, Real.cos (r * Real.cos θ))
      (∫ θ in δ..(Real.pi - δ), Real.cos (r * Real.cos θ))
    linarith
  calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, Real.cos (r * Real.cos θ)|
      ≤ (1 / Real.pi) * (2 * δ + 4 / (r * Real.sin δ)) :=
        mul_le_mul_of_nonneg_left hsum_bd (le_of_lt (one_div_pos.mpr hpi_pos))
    _ = (2 / Real.pi) * (δ + 2 / (r * Real.sin δ)) := by ring

/-- **Explicit `O(1 / √r)` Spectral Decay of `besselJ0`:**
    For all `r > 4 / π`, `|besselJ0 r| ≤ 4 / Real.sqrt (Real.pi * r)`. -/
theorem besselJ0_decay_sqrt {r : ℝ} (hr : 4 / Real.pi < r) :
    |besselJ0 r| ≤ 4 / Real.sqrt (Real.pi * r) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hr_pos : 0 < r := lt_trans (div_pos (by norm_num) hpi_pos) hr
  let δ : ℝ := Real.sqrt (Real.pi / r)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hpi_pos hr_pos)
  have hδ_lt : δ < Real.pi / 2 := by
    rw [Real.sqrt_lt' (by linarith)]
    have h1 : Real.pi / r < Real.pi ^ 2 / 4 := by
      have hmul : 4 < r * Real.pi := by
        have h := (div_lt_iff₀ hpi_pos).mp hr
        linarith
      rw [div_lt_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 4)]
      nlinarith
    linarith
  have hjordan : (2 / Real.pi) * δ ≤ Real.sin δ :=
    Real.mul_le_sin (le_of_lt hδ_pos) (le_of_lt hδ_lt)
  have hibp := besselJ0_ibp_bound hr_pos hδ_pos hδ_lt
  have hsin_pos : 0 < Real.sin δ := lt_of_lt_of_le (mul_pos (div_pos (by norm_num) hpi_pos) hδ_pos) hjordan
  have hinv_le : 2 / (r * Real.sin δ) ≤ δ := by
    have hmul : 2 ≤ δ * (r * Real.sin δ) := by
      have hδ_sq : δ ^ 2 = Real.pi / r := Real.sq_sqrt (le_of_lt (div_pos hpi_pos hr_pos))
      have hprod : δ * (r * ((2 / Real.pi) * δ)) = 2 := by
        have h1 : δ * (r * ((2 / Real.pi) * δ)) = (2 / Real.pi) * r * δ ^ 2 := by ring
        rw [h1, hδ_sq]
        have hr_ne : r ≠ 0 := ne_of_gt hr_pos
        have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
        field_simp [hr_ne, hpi_ne]
      have hle : δ * (r * ((2 / Real.pi) * δ)) ≤ δ * (r * Real.sin δ) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hjordan (le_of_lt hr_pos)) (le_of_lt hδ_pos)
      linarith
    exact (div_le_iff₀ (mul_pos hr_pos hsin_pos)).mpr hmul
  have hcomb : (2 / Real.pi) * (δ + 2 / (r * Real.sin δ)) ≤ (4 / Real.pi) * δ := by
    calc (2 / Real.pi) * (δ + 2 / (r * Real.sin δ))
        ≤ (2 / Real.pi) * (δ + δ) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 2) hpi_pos))
      _ = (4 / Real.pi) * δ := by ring
  have heq : (4 / Real.pi) * δ = 4 / Real.sqrt (Real.pi * r) := by
    dsimp only [δ]
    have hsqrt_div : Real.sqrt (Real.pi / r) = Real.sqrt Real.pi / Real.sqrt r :=
      Real.sqrt_div (le_of_lt hpi_pos) r
    have hsqrt_mul : Real.sqrt (Real.pi * r) = Real.sqrt Real.pi * Real.sqrt r :=
      Real.sqrt_mul (le_of_lt hpi_pos) r
    rw [hsqrt_div, hsqrt_mul]
    have hsp_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpi_pos)
    have hsr_ne : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr_pos)
    have hpi_ne : Real.pi ≠ 0 := ne_of_gt hpi_pos
    field_simp [hsp_ne, hsr_ne, hpi_ne]
    rw [Real.sq_sqrt (le_of_lt hpi_pos)]
  linarith

/-- **Asymptotic Decay of `besselJ0`:** `besselJ0 r → 0` as `r → ∞`. -/
theorem besselJ0_tendsto_zero : Filter.Tendsto besselJ0 Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max (4 / Real.pi + 1) (16 / (Real.pi * ε ^ 2) + 1), fun r hr => ?_⟩
  rw [Real.dist_eq, sub_zero]
  have hr1 : 4 / Real.pi < r := by linarith [le_max_left (4 / Real.pi + 1) (16 / (Real.pi * ε ^ 2) + 1)]
  have hr2 : 16 / (Real.pi * ε ^ 2) < r := by
    linarith [le_max_right (4 / Real.pi + 1) (16 / (Real.pi * ε ^ 2) + 1)]
  have hdec := besselJ0_decay_sqrt hr1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hr_pos : 0 < r := lt_trans (div_pos (by norm_num) hpi_pos) hr1
  have hlt : 4 / Real.sqrt (Real.pi * r) < ε := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr (mul_pos hpi_pos hr_pos))]
    have hsq : 16 < ε ^ 2 * (Real.pi * r) := by
      have h := (div_lt_iff₀ (mul_pos hpi_pos (sq_pos_of_pos hε))).mp hr2
      linarith
    have h1 : (4 : ℝ) ^ 2 < (ε * Real.sqrt (Real.pi * r)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt (mul_pos hpi_pos hr_pos))]
      linarith
    have hprod_nn : 0 ≤ ε * Real.sqrt (Real.pi * r) :=
      mul_nonneg (le_of_lt hε) (Real.sqrt_nonneg _)
    nlinarith
  exact lt_of_le_of_lt hdec hlt

/-- **Purely Spectral `K₄`-Freeness of `euclideanUnitDistGraph` (from `J₀(383/100) < -2/5`):**
    For ANY finite unit-distance clique `C` in `ℝ²` (`∀ i ≠ j, dist (x i) (x j) = 1`),
    the certified Bessel Bochner kernel at `k₀ = 383/100` forces `|C| < 7/2`, hence `|C| ≤ 3`. -/
theorem besselJ0_spectral_unit_clique_le_three {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (C : Finset (Fin n))
    (hclique : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → dist (x i) (x j) = 1) :
    C.card ≤ 3 := by
  have hneg : besselJ0 (383 / 100) < -(2 / 5 : ℝ) := besselJ0_383_100_lt_neg_two_fifths
  have hK := besselJ0_radial_isPositiveDefinite (383 / 100)
  have hb := bochner_indep_set_bound hK x C (by norm_num : (0 : ℝ) < 2 / 5) (fun i hi j hj hij => by
    have hd : ‖x i - x j‖ = 1 := by rw [← dist_eq_norm]; exact hclique i hi j hj hij
    rw [hd, mul_one]
    exact le_of_lt hneg)
  have hK0 : besselJ0 ((383 / 100 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2))‖) = 1 := by
    simp [besselJ0_zero]
  rw [hK0] at hb
  have hcard_lt : (C.card : ℝ) < 4 := by linarith
  have hnat : C.card < 4 := by exact_mod_cast hcard_lt
  omega

/-- **Stationary Spectral Density & Chromatic Floor (`χ_stationary ≥ 4`):**
    If every color class `c : Fin r` of a stationary proper `r`-coloring has density `α c < 1/3`
    (with `∑ α c = 1`), then `4 ≤ r`. -/
theorem stationary_chromatic_ge_four_of_density_lt_one_third {r : ℕ} (α : Fin r → ℝ)
    (hsum : ∑ c : Fin r, α c = 1)
    (hbound : ∀ c : Fin r, α c < 1 / 3) :
    4 ≤ r := by
  by_cases hr0 : r = 0
  · subst hr0; simp at hsum
  · have hlt : (1 : ℝ) < (r : ℝ) * (1 / 3) := by
      have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hr0⟩⟩
      calc (1 : ℝ) = ∑ c : Fin r, α c := hsum.symm
        _ < ∑ _c : Fin r, (1 / 3 : ℝ) := Finset.sum_lt_sum_of_nonempty hne (fun c _ => hbound c)
        _ = (r : ℝ) * (1 / 3) := by simp [Finset.sum_const, Fintype.card_fin]
    have hr_gt : (3 : ℝ) < (r : ℝ) := by linarith
    have hr_nat : 3 < r := by exact_mod_cast hr_gt
    omega

/-- **Stationary Spectral Chromatic Lower Bound `4 ≤ r` from Any Spectral Floor `0 < M < 1/2`:**
    In particular, instantiates at `M = 408/1000` (matching `-408/1000 < J₀(383/100) < -2/5`,
    yielding `α ≤ 51/176 < 1/3` and `4 ≤ r`) and at `M = 2/5` (yielding `α ≤ 2/7` and `4 ≤ r`). -/
theorem stationary_chromatic_ge_four_from_bessel_floor {r : ℕ} (α : Fin r → ℝ) {M : ℝ}
    (hM0 : 0 < M) (hMhalf : M < 1 / 2)
    (hsum : ∑ c : Fin r, α c = 1)
    (hbound : ∀ c : Fin r, α c ≤ M / (1 + M)) :
    (∀ c : Fin r, α c < 1 / 3) ∧ 4 ≤ r := by
  have hlt : M / (1 + M) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hα : ∀ c : Fin r, α c < 1 / 3 := fun c => lt_of_le_of_lt (hbound c) hlt
  exact ⟨hα, stationary_chromatic_ge_four_of_density_lt_one_third α hsum hα⟩

/-- **Explicit `M = 408/1000` Bessel Spectral Density & Chromatic Corollary:**
    At `M = 408/1000` (certified lower enclosure at `k = 383/100`), every spectral-bounded
    independent set satisfies `α ≤ 51 / 176 < 1 / 3`, forcing `4 ≤ r` colors. -/
theorem stationary_bessel_408_density_and_chromatic {r : ℕ} (α : Fin r → ℝ)
    (hsum : ∑ c : Fin r, α c = 1)
    (hbound : ∀ c : Fin r, α c ≤ (408 / 1000 : ℝ) / (1 + 408 / 1000)) :
    (∀ c : Fin r, α c ≤ 51 / 176) ∧ 4 ≤ r := by
  have hfrac : (408 / 1000 : ℝ) / (1 + 408 / 1000) = 51 / 176 := by norm_num
  have hmain := stationary_chromatic_ge_four_from_bessel_floor α (by norm_num) (by norm_num) hsum hbound
  exact ⟨fun c => by linarith [hbound c], hmain.2⟩

/-! ## Section 2: Multi-Frequency & Multi-Radius Radial Spectral Linear Programming -/

/-- **General `m`-Frequency Radial Positive-Definite Kernel Theorem:**
    For any finite frequencies `k : Fin m → ℝ` and nonnegative weights `c : Fin m → ℝ`
    summing to `1`, the radial mixture `f(r) = ∑ j, c j * J₀(k j * r)` satisfies `f(0) = 1`,
    is Bochner positive definite on `ℝ²`, and if `f(1) ≤ -M < 0` then every unit-distance
    clique `C` has `(C.card : ℝ) ≤ 1 + 1 / M`. -/
theorem besselJ0_multi_freq_pd_kernel {m : ℕ} (c k : Fin m → ℝ)
    (hc : ∀ j : Fin m, 0 ≤ c j) (hsum : ∑ j : Fin m, c j = 1) :
    let f : ℝ → ℝ := fun r => ∑ j : Fin m, c j * besselJ0 (k j * r)
    f 0 = 1 ∧
    IsPositiveDefinite (fun v => f ‖v‖) ∧
    (∀ {M : ℝ}, 0 < M → f 1 ≤ -M →
      ∀ {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) (C : Finset (Fin n)),
        (∀ i ∈ C, ∀ j ∈ C, i ≠ j → dist (x i) (x j) = 1) →
        (C.card : ℝ) ≤ 1 + 1 / M) := by
  dsimp only
  have hf0 : (∑ j : Fin m, c j * besselJ0 (k j * 0)) = 1 := by
    simp only [mul_zero, besselJ0_zero, mul_one, hsum]
  have hpd : IsPositiveDefinite (fun v => ∑ j : Fin m, c j * besselJ0 (k j * ‖v‖)) :=
    besselJ0_radial_mixture_isPositiveDefinite Finset.univ c k (fun j _ => hc j)
  refine ⟨hf0, hpd, ?_⟩
  intro M hM hf1 n x C hclique
  have hb := besselJ0_bochner_indep_set_bound Finset.univ c k (fun j _ => hc j) x C hM
    (fun i hi j hj hij => by
      have hd : ‖x i - x j‖ = 1 := by rw [← dist_eq_norm]; exact hclique i hi j hj hij
      rw [hd]
      exact hf1)
  rwa [hsum] at hb

/-- **Certified 2-Frequency Positive-Definite Radial Bessel Kernel:**
    `f₂(r) = (4/5) J₀((383/100) r) + (1/5) J₀((19/5) r)` satisfies `f₂(0) = 1`, is Bochner
    positive definite on `ℝ²`, and satisfies `f₂(1) < -39/100` (certifying `< -7/20`). -/
theorem besselJ0_two_freq_certified_kernel :
    let c : Fin 2 → ℝ := ![4 / 5, 1 / 5]
    let k : Fin 2 → ℝ := ![383 / 100, 19 / 5]
    let f : ℝ → ℝ := fun r => ∑ j : Fin 2, c j * besselJ0 (k j * r)
    f 0 = 1 ∧
    IsPositiveDefinite (fun v => f ‖v‖) ∧
    f 1 < -(39 / 100 : ℝ) := by
  dsimp only
  set c : Fin 2 → ℝ := ![4 / 5, 1 / 5]
  set k : Fin 2 → ℝ := ![383 / 100, 19 / 5]
  have hc : ∀ j : Fin 2, 0 ≤ c j := by intro j; fin_cases j <;> norm_num [c]
  have hsum : ∑ j : Fin 2, c j = 1 := by simp [Fin.sum_univ_two, c]; norm_num
  have hgen := besselJ0_multi_freq_pd_kernel c k hc hsum
  refine ⟨hgen.1, hgen.2.1, ?_⟩
  simp only [Fin.sum_univ_two, c, k, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
  linarith [besselJ0_383_100_lt_neg_two_fifths, besselJ0_nineteen_fifths_lt_neg_seven_twentieths]

/-- **General `m`-Radius Delsarte / Oliveira–Vallentin Spectral LP Theorem on `ℝ²`:**
    Given any finite family of constraint radii `r : ι → ℝ` (`j ∈ R`) with weights `a : ι → ℝ`,
    correlation bounds `u : ι → ℝ`, and a radial correlation
    `K(t) = w₀ + ∑_{m ∈ S} w_m J₀(k_m t)` (`0 ≤ α`, `α² ≤ w₀`, `w_m ≥ 0`, `w₀ + ∑ w_m = α`)
    satisfying the weighted correlation inequality `∑_{j ∈ R} a_j K(r_j) ≤ (∑_{j ∈ R} a_j u_j) * α`,
    and the spectral lower bound `∀ m ∈ S, -M ≤ ∑_{j ∈ R} a_j J₀(k_m r_j)` (`0 < A + M`),
    we have `α ≤ (M + U) / (A + M)`. -/
theorem besselJ0_multi_radius_spectral_lp {ι σ : Type*} (R : Finset ι) (S : Finset σ)
    (a r u : ι → ℝ) (w k : σ → ℝ) (hw : ∀ m ∈ S, 0 ≤ w m)
    {α w₀ M : ℝ} (hα : 0 ≤ α) (hw₀ : α ^ 2 ≤ w₀)
    (hf0 : w₀ + ∑ m ∈ S, w m = α)
    (hcorr : ∑ j ∈ R, a j * (w₀ + ∑ m ∈ S, w m * besselJ0 (k m * r j)) ≤
      (∑ j ∈ R, a j * u j) * α)
    (hspec : ∀ m ∈ S, -M ≤ ∑ j ∈ R, a j * besselJ0 (k m * r j))
    (hden : 0 < (∑ j ∈ R, a j) + M)
    (hnum : 0 ≤ M + ∑ j ∈ R, a j * u j) :
    α ≤ (M + ∑ j ∈ R, a j * u j) / ((∑ j ∈ R, a j) + M) := by
  set A : ℝ := ∑ j ∈ R, a j
  set U : ℝ := ∑ j ∈ R, a j * u j
  have hswap :
      (∑ j ∈ R, a j * (w₀ + ∑ m ∈ S, w m * besselJ0 (k m * r j))) =
        A * w₀ + ∑ m ∈ S, w m * (∑ j ∈ R, a j * besselJ0 (k m * r j)) := by
    have h1 :
        (∑ j ∈ R, a j * (w₀ + ∑ m ∈ S, w m * besselJ0 (k m * r j))) =
          (∑ j ∈ R, a j * w₀) + ∑ j ∈ R, ∑ m ∈ S, a j * (w m * besselJ0 (k m * r j)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_add, Finset.mul_sum]
    rw [h1, ← Finset.sum_mul, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hswap] at hcorr
  have hspec_sum : -M * ∑ m ∈ S, w m ≤ ∑ m ∈ S, w m * (∑ j ∈ R, a j * besselJ0 (k m * r j)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun m hm => by
      have h1 := mul_le_mul_of_nonneg_left (hspec m hm) (hw m hm)
      linarith)
  have hsum_w : ∑ m ∈ S, w m = α - w₀ := by linarith
  rw [hsum_w] at hspec_sum
  have hlin : (A + M) * w₀ ≤ (M + U) * α := by linarith
  have hquad : (A + M) * α ^ 2 ≤ (M + U) * α := by
    have hmul := mul_le_mul_of_nonneg_left hw₀ (le_of_lt hden)
    linarith
  rw [le_div_iff₀ hden]
  by_cases hα0 : α = 0
  · subst hα0
    linarith
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    nlinarith

/-- **2-Radius Spectral LP Breaking the `2/7` Barrier (`K(1) = 0` + `9 * K(1/2) ≤ 4 * α`):**
    Combining unit-distance exclusion `K(1) = 0` (`a₁ = 1`) with the 12-site half-radius bound
    `9 * K(1/2) ≤ 4 * α` (`a₂ = 1/5`, from `halfLattice12_stationary_single_color_four_ninths`),
    whenever every active spectral mode satisfies `-(355/1000) ≤ J₀(k_m) + (1/5) J₀(k_m / 2)`,
    we obtain:
    1. `α ≤ 799 / 2799 < 2 / 7` (`7 * α < 2`), strictly breaking the `2/7` barrier!
    2. For any stationary `r`-coloring where every color class satisfies these bounds,
       `(7 / 2 : ℝ) < r`, hence `4 ≤ r`. -/
theorem besselJ0_half_radius_lp_breaks_two_sevenths {σ : Type*} (S : Finset σ)
    (w k : σ → ℝ) (hw : ∀ m ∈ S, 0 ≤ w m)
    {α w₀ : ℝ} (hα : 0 ≤ α) (hw₀ : α ^ 2 ≤ w₀)
    (hf0 : w₀ + ∑ m ∈ S, w m = α)
    (hf1 : w₀ + ∑ m ∈ S, w m * besselJ0 (k m) = 0)
    (hfhalf : 9 * (w₀ + ∑ m ∈ S, w m * besselJ0 (k m * (1 / 2))) ≤ 4 * α)
    (hspec : ∀ m ∈ S, -(355 / 1000 : ℝ) ≤ besselJ0 (k m) + (1 / 5 : ℝ) * besselJ0 (k m * (1 / 2))) :
    α ≤ 799 / 2799 ∧ 7 * α < 2 := by
  let a : Fin 2 → ℝ := ![1, 1 / 5]
  let r : Fin 2 → ℝ := ![1, 1 / 2]
  let u : Fin 2 → ℝ := ![0, 4 / 9]
  have hcorr : ∑ j : Fin 2, a j * (w₀ + ∑ m ∈ S, w m * besselJ0 (k m * r j)) ≤
      (∑ j : Fin 2, a j * u j) * α := by
    simp only [Fin.sum_univ_two, a, r, u, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    linarith
  have hspec' : ∀ m ∈ S, -(355 / 1000 : ℝ) ≤ ∑ j : Fin 2, a j * besselJ0 (k m * r j) := by
    intro m hm
    simp only [Fin.sum_univ_two, a, r, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_mul]
    exact hspec m hm
  have hden : 0 < (∑ j : Fin 2, a j) + (355 / 1000 : ℝ) := by
    simp only [Fin.sum_univ_two, a, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hnum : 0 ≤ (355 / 1000 : ℝ) + ∑ j : Fin 2, a j * u j := by
    simp only [Fin.sum_univ_two, a, u, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hlp := besselJ0_multi_radius_spectral_lp Finset.univ S a r u w k hw hα hw₀ hf0 hcorr hspec' hden hnum
  have hval : ((355 / 1000 : ℝ) + ∑ j : Fin 2, a j * u j) /
      ((∑ j : Fin 2, a j) + (355 / 1000 : ℝ)) = 799 / 2799 := by
    simp only [Fin.sum_univ_two, a, u, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  rw [hval] at hlp
  exact ⟨hlp, by linarith⟩

/-- **Chromatic Corollary of the `2`-Radius Half-Radius LP (`(7/2) < r` → `4 ≤ r`):** -/
theorem besselJ0_half_radius_lp_chromatic_ge_four {r : ℕ} (α : Fin r → ℝ)
    (hsum : ∑ c : Fin r, α c = 1)
    (hbound : ∀ c : Fin r, α c ≤ 799 / 2799) :
    (7 / 2 : ℝ) < (r : ℝ) ∧ 4 ≤ r := by
  have hlt : ∀ c : Fin r, α c < 2 / 7 := fun c => lt_of_le_of_lt (hbound c) (by norm_num)
  by_cases hr0 : r = 0
  · subst hr0; simp at hsum
  · have hne : (Finset.univ : Finset (Fin r)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hr0⟩⟩
    have h1 : (1 : ℝ) < (r : ℝ) * (2 / 7) := by
      calc (1 : ℝ) = ∑ c : Fin r, α c := hsum.symm
        _ < ∑ _c : Fin r, (2 / 7 : ℝ) := Finset.sum_lt_sum_of_nonempty hne (fun c _ => hlt c)
        _ = (r : ℝ) * (2 / 7) := by simp [Finset.sum_const, Fintype.card_fin]
    have h72 : (7 / 2 : ℝ) < (r : ℝ) := by linarith
    have hnat : 3 < r := by exact_mod_cast (by linarith : (3 : ℝ) < (r : ℝ))
    exact ⟨h72, by omega⟩

/-- **End-to-End Ensemble Bridge (`halfLattice12_stationary_single_color_four_ninths` → `< 2/7`):**
    Any stationary weighted ensemble of independent sets of `euclideanUnitDistGraph` whose
    1-site density is `α` and whose half-radius 2-site density `K_half` matches a spectral
    representation satisfying the 2-radius LP floor automatically satisfies `α ≤ 799/2799 < 2/7`. -/
theorem besselJ0_half_radius_lp_from_ensemble {ι σ : Type*}
    (Ω : Finset ι) (wt : ι → ℝ) (hwt : ∀ ω ∈ Ω, 0 ≤ wt ω)
    (Iset : ι → Set (EuclideanSpace ℝ (Fin 2)))
    (hIset : ∀ ω ∈ Ω, ∀ a ∈ Iset ω, ∀ b ∈ Iset ω, ¬ euclideanUnitDistGraph.Adj a b)
    (x : ι → EuclideanSpace ℝ (Fin 2)) (θ : ι → ℝ)
    (S : Finset σ) (w k : σ → ℝ) (hw : ∀ m ∈ S, 0 ≤ w m)
    {α w₀ : ℝ} (hα : 0 ≤ α) (hw₀ : α ^ 2 ≤ w₀)
    (hf0 : w₀ + ∑ m ∈ S, w m = α)
    (hf1 : w₀ + ∑ m ∈ S, w m * besselJ0 (k m) = 0)
    (hm : ∀ j : Fin 12,
      (∑ ω ∈ Ω, wt ω * setInd (Iset ω) (halfLattice12Pt (x ω) (θ ω) j)) = α)
    (hKL : ∀ i : Fin 9,
      (∑ ω ∈ Ω, wt ω *
        (setInd (Iset ω) (halfLattice12Pt (x ω) (θ ω) (halfLatticeMid i)) *
         setInd (Iset ω) (halfLattice12Pt (x ω) (θ ω) (halfLatticeLeft i)))) =
      w₀ + ∑ m ∈ S, w m * besselJ0 (k m * (1 / 2)))
    (hKR : ∀ i : Fin 9,
      (∑ ω ∈ Ω, wt ω *
        (setInd (Iset ω) (halfLattice12Pt (x ω) (θ ω) (halfLatticeMid i)) *
         setInd (Iset ω) (halfLattice12Pt (x ω) (θ ω) (halfLatticeRight i)))) =
      w₀ + ∑ m ∈ S, w m * besselJ0 (k m * (1 / 2)))
    (hspec : ∀ m ∈ S, -(355 / 1000 : ℝ) ≤ besselJ0 (k m) + (1 / 5 : ℝ) * besselJ0 (k m * (1 / 2))) :
    α ≤ 799 / 2799 ∧ 7 * α < 2 := by
  have hfhalf := halfLattice12_stationary_single_color_four_ninths Ω wt hwt Iset hIset x θ α
    (w₀ + ∑ m ∈ S, w m * besselJ0 (k m * (1 / 2))) hm hKL hKR
  exact besselJ0_half_radius_lp_breaks_two_sevenths S w k hw hα hw₀ hf0 hf1 hfhalf hspec

/-! ## Section 3: Exact `EuclideanSpace ℝ (Fin 2)` Embeddings of `M₁₃` & `H₁₉` -/

/-! ### Subsection 3A: Exact `ℝ²` Embedding of the 13-Vertex Twin Moser Spindle `M₁₃` (`χ = 4`) -/

private lemma sqrt3_bounds' : (17 / 10 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 18 / 10 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt11_bounds' : (33 / 10 : ℝ) < Real.sqrt 11 ∧ Real.sqrt 11 < 34 / 10 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt3_mul_sqrt11_bounds' :
    (57 / 10 : ℝ) < Real.sqrt 3 * Real.sqrt 11 ∧ Real.sqrt 3 * Real.sqrt 11 < 58 / 10 := by
  have heq : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  rw [heq]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-- Exact embedding of the 13-vertex twin Moser spindle `M₁₃` into `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doubleMoser13Real (i : Fin 13) : EuclideanSpace ℝ (Fin 2) :=
  biquad311PointToEuclidean 12 (doubleMoser13Vertex i)

private def m13Order : Fin 13 → Fin 13
  | ⟨0, _⟩ => ⟨12, by decide⟩
  | ⟨1, _⟩ => ⟨9, by decide⟩
  | ⟨2, _⟩ => ⟨7, by decide⟩
  | ⟨3, _⟩ => ⟨10, by decide⟩
  | ⟨4, _⟩ => ⟨11, by decide⟩
  | ⟨5, _⟩ => ⟨8, by decide⟩
  | ⟨6, _⟩ => ⟨0, by decide⟩
  | ⟨7, _⟩ => ⟨2, by decide⟩
  | ⟨8, _⟩ => ⟨5, by decide⟩
  | ⟨9, _⟩ => ⟨4, by decide⟩
  | ⟨10, _⟩ => ⟨1, by decide⟩
  | ⟨11, _⟩ => ⟨3, by decide⟩
  | ⟨12, _⟩ => ⟨6, by decide⟩

private def m13OrderInv : Fin 13 → Fin 13
  | ⟨0, _⟩ => ⟨6, by decide⟩
  | ⟨1, _⟩ => ⟨10, by decide⟩
  | ⟨2, _⟩ => ⟨7, by decide⟩
  | ⟨3, _⟩ => ⟨11, by decide⟩
  | ⟨4, _⟩ => ⟨9, by decide⟩
  | ⟨5, _⟩ => ⟨8, by decide⟩
  | ⟨6, _⟩ => ⟨12, by decide⟩
  | ⟨7, _⟩ => ⟨2, by decide⟩
  | ⟨8, _⟩ => ⟨5, by decide⟩
  | ⟨9, _⟩ => ⟨1, by decide⟩
  | ⟨10, _⟩ => ⟨3, by decide⟩
  | ⟨11, _⟩ => ⟨4, by decide⟩
  | ⟨12, _⟩ => ⟨0, by decide⟩

private lemma m13Order_leftInv : ∀ i : Fin 13, m13Order (m13OrderInv i) = i := by decide

/-- All 13 vertices of `M₁₃` are pairwise distinct in `EuclideanSpace ℝ (Fin 2)`. -/
theorem doubleMoser13Real_injective : Function.Injective doubleMoser13Real := by
  have h3 := sqrt3_bounds'
  have h11 := sqrt11_bounds'
  have h33 := sqrt3_mul_sqrt11_bounds'
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => 12 * v 0 + 120 * v 1
  have hstrict : StrictMono (fun k : Fin 13 => proj (doubleMoser13Real (m13Order k))) := by
    refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro k
    fin_cases k <;>
      · dsimp [proj, doubleMoser13Real, m13Order, doubleMoser13Vertex,
          biquad311PointToEuclidean, biquad311ToReal, toEuclidean_zero, toEuclidean_one,
          Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ]
        norm_num
        try linarith
  intro i j hij
  have heq :
      proj (doubleMoser13Real (m13Order (m13OrderInv i))) =
        proj (doubleMoser13Real (m13Order (m13OrderInv j))) := by
    rw [m13Order_leftInv i, m13Order_leftInv j, hij]
  have hinv := hstrict.injective heq
  rw [← m13Order_leftInv i, ← m13Order_leftInv j, hinv]

/-- All 22 edges of `M₁₃` have exact Euclidean distance `1` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem doubleMoser13Real_edges_unit :
    ∀ e ∈ doubleMoser13Edges,
      euclideanUnitDistGraph.Adj (doubleMoser13Real e.1) (doubleMoser13Real e.2) := by
  intro e he
  change dist (doubleMoser13Real e.1) (doubleMoser13Real e.2) = 1
  have hsq : dist (doubleMoser13Real e.1) (doubleMoser13Real e.2) ^ 2 = 1 := by
    rw [doubleMoser13Real, doubleMoser13Real, dist_sq_biquad311PointToEuclidean,
        doubleMoser13_all_22_edges_unit_distance e he]
    simp [biquad311ToReal]
    norm_num
  nlinarith [dist_nonneg (x := doubleMoser13Real e.1) (y := doubleMoser13Real e.2)]

/-- The 13-vertex `M₁₃` Finset in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def doubleMoser13Finset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image doubleMoser13Real

theorem doubleMoser13Finset_card : doubleMoser13Finset.card = 13 := by
  rw [doubleMoser13Finset, Finset.card_image_of_injective _ doubleMoser13Real_injective,
      Finset.card_univ, Fintype.card_fin]

/-- **Universal Isometry-Transported `M₁₃` Embedding in `euclideanUnitDistGraph`:**
    For EVERY Euclidean isometry `Φ : ℝ² ≃ᵢ ℝ²`, `Φ ∘ doubleMoser13Real` is injective and
    preserves all 22 unit-distance edges of `M₁₃`. -/
theorem doubleMoser13_isometry_embedding
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    Function.Injective (fun i : Fin 13 => Φ (doubleMoser13Real i)) ∧
    (∀ e ∈ doubleMoser13Edges,
      euclideanUnitDistGraph.Adj (Φ (doubleMoser13Real e.1)) (Φ (doubleMoser13Real e.2))) := by
  refine ⟨Φ.injective.comp doubleMoser13Real_injective, fun e he => ?_⟩
  exact (isometry_aut_unitDistGraph Φ).map_rel_iff.mpr (doubleMoser13Real_edges_unit e he)

/-- The induced unit-distance subgraph on `doubleMoser13Finset` is NOT 3-colorable. -/
theorem doubleMoser13_not_3_colorable :
    IsEmpty ((euclideanUnitDistGraph.induce (doubleMoser13Finset : Set _)).Coloring (Fin 3)) := by
  refine ⟨fun col => deGrey_M_spindle_13_forcing.1 ⟨fun i =>
    col ⟨doubleMoser13Real i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩, ?_⟩⟩
  intro e he
  exact col.valid (doubleMoser13Real_edges_unit e he)

private def m13FourCol : Fin 13 → Fin 4 :=
  ![0, 1, 2, 0, 1, 2, 3, 1, 2, 0, 1, 2, 3]

private lemma m13_same_color_not_unit :
    ∀ i j : Fin 13, m13FourCol i = m13FourCol j →
      ¬ euclideanUnitDistGraph.Adj (doubleMoser13Real i) (doubleMoser13Real j) := by
  have h3 := sqrt3_bounds'
  have h11 := sqrt11_bounds'
  have h33 := sqrt3_mul_sqrt11_bounds'
  intro i j hcol hadj
  have hsq : dist (doubleMoser13Real i) (doubleMoser13Real j) ^ 2 = 1 := by
    have hd : dist (doubleMoser13Real i) (doubleMoser13Real j) = 1 := hadj
    rw [hd]; norm_num
  rw [doubleMoser13Real, doubleMoser13Real, dist_sq_biquad311PointToEuclidean] at hsq
  have h144 : biquad311ToReal (Biquad311.sqDist (doubleMoser13Vertex i) (doubleMoser13Vertex j)) = 144 := by
    linarith
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd hcol (by decide)
    | (dsimp [doubleMoser13Vertex, Biquad311.sqDist, Biquad311.sub, Biquad311.mul, Biquad311.add,
        biquad311ToReal] at h144
       norm_num at h144
       try linarith)

/-- The induced unit-distance subgraph on `doubleMoser13Finset` IS 4-colorable. -/
theorem doubleMoser13_four_colorable :
    Nonempty ((euclideanUnitDistGraph.induce (doubleMoser13Finset : Set _)).Coloring (Fin 4)) := by
  classical
  have hidx : ∀ v : (doubleMoser13Finset : Set _), ∃ i : Fin 13, doubleMoser13Real i = v.1 := by
    intro v
    rcases Finset.mem_image.mp (Finset.mem_coe.mp v.2) with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v => m13FourCol (Classical.choose (hidx v))) ?_⟩
  intro v w hadj hceq
  set i := Classical.choose (hidx v)
  set j := Classical.choose (hidx w)
  have hi : doubleMoser13Real i = v.1 := Classical.choose_spec (hidx v)
  have hj : doubleMoser13Real j = w.1 := Classical.choose_spec (hidx w)
  have hadj' : euclideanUnitDistGraph.Adj (doubleMoser13Real i) (doubleMoser13Real j) := by
    rw [hi, hj]; exact hadj
  exact m13_same_color_not_unit i j hceq hadj'

/-- **Exact Chromatic Number of `M₁₃` in `EuclideanSpace ℝ (Fin 2)`:** `χ(M₁₃) = 4`. -/
theorem doubleMoser13_chromaticNumber_eq_four :
    (euclideanUnitDistGraph.induce (doubleMoser13Finset : Set _)).chromaticNumber = 4 := by
  have hcol4 : (euclideanUnitDistGraph.induce (doubleMoser13Finset : Set _)).Colorable 4 :=
    doubleMoser13_four_colorable
  have h := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := euclideanUnitDistGraph.induce (doubleMoser13Finset : Set _)) (n := 3)).mpr
    ⟨hcol4, not_nonempty_iff.mpr doubleMoser13_not_3_colorable⟩
  simpa using h

/-! ### Subsection 3B: Exact `ℝ²` Embedding of the 19-Vertex Eisenstein Patch `H₁₉` (`χ = 3`) -/

/-- Exact embedding of the unit Eisenstein triangular lattice `ℤ[e^{iπ/3}]` into
    `EuclideanSpace ℝ (Fin 2)`: `(a, b) ↦ (a + b / 2, b √3 / 2)`. -/
noncomputable def eisensteinReal (ab : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  toEuclidean ((ab.1 : ℝ) + (ab.2 : ℝ) / 2, (ab.2 : ℝ) * Real.sqrt 3 / 2)

/-- Integer Eisenstein squared norm `(a₁ - a₂)² + (a₁ - a₂)(b₁ - b₂) + (b₁ - b₂)²`. -/
def eisensteinNormSq (p q : ℤ × ℤ) : ℤ :=
  let da := p.1 - q.1
  let db := p.2 - q.2
  da * da + da * db + db * db

theorem eisensteinReal_injective : Function.Injective eisensteinReal := by
  intro p q h
  have h0 : (p.1 : ℝ) + (p.2 : ℝ) / 2 = (q.1 : ℝ) + (q.2 : ℝ) / 2 := by
    simpa [eisensteinReal] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 : (p.2 : ℝ) * Real.sqrt 3 / 2 = (q.2 : ℝ) * Real.sqrt 3 / 2 := by
    simpa [eisensteinReal] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  have hs3_ne : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hbR : (p.2 : ℝ) = (q.2 : ℝ) := by
    have hmul : (p.2 : ℝ) * Real.sqrt 3 = (q.2 : ℝ) * Real.sqrt 3 := by linarith
    exact mul_right_cancel₀ hs3_ne hmul
  have haR : (p.1 : ℝ) = (q.1 : ℝ) := by linarith
  exact Prod.ext (by exact_mod_cast haR) (by exact_mod_cast hbR)

theorem dist_sq_eisensteinReal (p q : ℤ × ℤ) :
    dist (eisensteinReal p) (eisensteinReal q) ^ 2 = ((eisensteinNormSq p q : ℤ) : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [eisensteinReal, toEuclidean_zero, toEuclidean_one, Real.dist_eq, sq_abs, eisensteinNormSq]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  nlinarith [hsq3]

/-- The 19 Eisenstein integer coordinates `(a, b)` of the radius-2 hexagonal patch `H₁₉`
    (`a² + a b + b² ≤ 4`). -/
def hexPatch19Coords : Fin 19 → ℤ × ℤ :=
  ![(-2, 0), (-2, 1), (-2, 2), (-1, -1), (-1, 0), (-1, 1), (-1, 2),
    (0, -2), (0, -1), (0, 0), (0, 1), (0, 2),
    (1, -2), (1, -1), (1, 0), (1, 1),
    (2, -2), (2, -1), (2, 0)]

/-- All 42 undirected unit-distance edges `(i < j)` of `H₁₉`. -/
def hexPatch19Edges : List (Fin 19 × Fin 19) :=
  (List.finRange 19).flatMap fun i =>
    (List.finRange 19).filterMap fun j =>
      if i.val < j.val ∧ eisensteinNormSq (hexPatch19Coords i) (hexPatch19Coords j) = 1 then
        some (i, j)
      else none

/-- Exact `EuclideanSpace ℝ (Fin 2)` embedding of the 19-vertex Eisenstein patch `H₁₉`. -/
noncomputable def hexPatch19Real (i : Fin 19) : EuclideanSpace ℝ (Fin 2) :=
  eisensteinReal (hexPatch19Coords i)

/-- All 19 vertices of `H₁₉` are pairwise distinct in `EuclideanSpace ℝ (Fin 2)`. -/
theorem hexPatch19Real_injective : Function.Injective hexPatch19Real := by
  have hcoords : Function.Injective hexPatch19Coords := by decide
  exact eisensteinReal_injective.comp hcoords

/-- The 19-vertex `H₁₉` Finset in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def hexPatch19Finset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image hexPatch19Real

theorem hexPatch19Finset_card : hexPatch19Finset.card = 19 := by
  rw [hexPatch19Finset, Finset.card_image_of_injective _ hexPatch19Real_injective,
      Finset.card_univ, Fintype.card_fin]

theorem hexPatch19_edges_count : hexPatch19Edges.length = 42 := by decide

/-- **Exact Induced Adjacency Characterization of `H₁₉` in `euclideanUnitDistGraph`:**
    Two vertices `i, j : Fin 19` are adjacent in `euclideanUnitDistGraph` iff their
    integer Eisenstein norm squared equals `1`. -/
theorem hexPatch19Real_adj_iff (i j : Fin 19) :
    euclideanUnitDistGraph.Adj (hexPatch19Real i) (hexPatch19Real j) ↔
      eisensteinNormSq (hexPatch19Coords i) (hexPatch19Coords j) = 1 := by
  change dist (hexPatch19Real i) (hexPatch19Real j) = 1 ↔ _
  constructor
  · intro hd
    unfold hexPatch19Real at hd
    have hsq : ((eisensteinNormSq (hexPatch19Coords i) (hexPatch19Coords j) : ℤ) : ℝ) = (1 : ℤ) := by
      rw [← dist_sq_eisensteinReal, hd]; norm_num
    exact_mod_cast hsq
  · intro h1
    have hsq : dist (hexPatch19Real i) (hexPatch19Real j) ^ 2 = 1 := by
      rw [hexPatch19Real, hexPatch19Real, dist_sq_eisensteinReal, h1]; norm_num
    nlinarith [dist_nonneg (x := hexPatch19Real i) (y := hexPatch19Real j)]

/-- All 42 edges of `H₁₉` lie at exact Euclidean distance `1`. -/
theorem hexPatch19Real_edges_unit :
    ∀ e ∈ hexPatch19Edges,
      euclideanUnitDistGraph.Adj (hexPatch19Real e.1) (hexPatch19Real e.2) := by
  intro e he
  rw [hexPatch19Real_adj_iff]
  simp only [hexPatch19Edges, List.mem_flatMap, List.mem_filterMap] at he
  rcases he with ⟨i, _, j, _, hopt⟩
  split_ifs at hopt with hcond
  cases hopt
  exact hcond.2

private def hexPatch19Col3 (i : Fin 19) : Fin 3 :=
  let ab := hexPatch19Coords i
  ⟨((ab.1 - ab.2).emod 3).toNat, by
    have h1 : 0 ≤ (ab.1 - ab.2).emod 3 := Int.emod_nonneg _ (by omega)
    have h2 : (ab.1 - ab.2).emod 3 < 3 := Int.emod_lt_of_pos _ (by omega)
    omega⟩

private lemma hexPatch19Col3_valid :
    ∀ i j : Fin 19, eisensteinNormSq (hexPatch19Coords i) (hexPatch19Coords j) = 1 →
      hexPatch19Col3 i ≠ hexPatch19Col3 j := by decide

/-- `H₁₉` admits a proper 3-coloring in `euclideanUnitDistGraph` (Eisenstein mod-3 coloring). -/
theorem hexPatch19_three_colorable :
    Nonempty ((euclideanUnitDistGraph.induce (hexPatch19Finset : Set _)).Coloring (Fin 3)) := by
  classical
  have hidx : ∀ v : (hexPatch19Finset : Set _), ∃ i : Fin 19, hexPatch19Real i = v.1 := by
    intro v
    rcases Finset.mem_image.mp (Finset.mem_coe.mp v.2) with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  refine ⟨SimpleGraph.Coloring.mk (fun v => hexPatch19Col3 (Classical.choose (hidx v))) ?_⟩
  intro v w hadj
  set i := Classical.choose (hidx v)
  set j := Classical.choose (hidx w)
  have hi : hexPatch19Real i = v.1 := Classical.choose_spec (hidx v)
  have hj : hexPatch19Real j = w.1 := Classical.choose_spec (hidx w)
  have hadj' : euclideanUnitDistGraph.Adj (hexPatch19Real i) (hexPatch19Real j) := by
    rw [hi, hj]; exact hadj
  exact hexPatch19Col3_valid i j ((hexPatch19Real_adj_iff i j).mp hadj')

/-- **Exact Chromatic Number of `H₁₉` in `EuclideanSpace ℝ (Fin 2)`:** `χ(H₁₉) = 3`. -/
theorem hexPatch19_chromaticNumber_eq_three :
    (euclideanUnitDistGraph.induce (hexPatch19Finset : Set _)).chromaticNumber = 3 := by
  have hnot2 : ¬ (euclideanUnitDistGraph.induce (hexPatch19Finset : Set _)).Colorable 2 := by
    rintro ⟨col⟩
    -- Unit equilateral triangle `9:(0,0), 14:(1,0), 10:(0,1)` inside `H₁₉` forces 3 colors.
    let v0 : (hexPatch19Finset : Set _) :=
      ⟨hexPatch19Real ⟨9, by decide⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    let v1 : (hexPatch19Finset : Set _) :=
      ⟨hexPatch19Real ⟨14, by decide⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    let v2 : (hexPatch19Finset : Set _) :=
      ⟨hexPatch19Real ⟨10, by decide⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    have h01 : col v0 ≠ col v1 := col.valid ((hexPatch19Real_adj_iff ⟨9, by decide⟩ ⟨14, by decide⟩).mpr (by decide))
    have h12 : col v1 ≠ col v2 := col.valid ((hexPatch19Real_adj_iff ⟨14, by decide⟩ ⟨10, by decide⟩).mpr (by decide))
    have h20 : col v2 ≠ col v0 := col.valid ((hexPatch19Real_adj_iff ⟨10, by decide⟩ ⟨9, by decide⟩).mpr (by decide))
    have c0 := (col v0).isLt
    have c1 := (col v1).isLt
    have c2 := (col v2).isLt
    have hv01 : (col v0).val ≠ (col v1).val := fun h => h01 (Fin.ext h)
    have hv12 : (col v1).val ≠ (col v2).val := fun h => h12 (Fin.ext h)
    have hv20 : (col v2).val ≠ (col v0).val := fun h => h20 (Fin.ext h)
    omega
  have hcol3 : (euclideanUnitDistGraph.induce (hexPatch19Finset : Set _)).Colorable 3 :=
    hexPatch19_three_colorable
  have h := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := euclideanUnitDistGraph.induce (hexPatch19Finset : Set _)) (n := 2)).mpr
    ⟨hcol3, hnot2⟩
  simpa using h

end ProtocolC.SpectralDensityAndMoserChromaticSTD
