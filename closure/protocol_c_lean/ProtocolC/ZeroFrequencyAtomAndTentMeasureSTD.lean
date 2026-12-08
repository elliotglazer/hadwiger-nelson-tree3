import ProtocolC.MeasureAndRadialAveragingSTD
import ProtocolC.RadialBesselAndSpectralDecaySTD

/-!
# Protocol C — Zero-Frequency Fourier Atom, Continuous Tent Kernel & Precision-`p` Box-Splitting

Formalizes the continuous real-analytic companion to the zero-frequency atom dichotomy,
positive-definite triangular tent kernel, and precision-`p` box-splitting certification in
Lean 4 + Mathlib with ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
and ONLY `[propext, Classical.choice, Quot.sound]`:

1. **Zero-Frequency Fourier Atom & 5-Color Mass-Split Dichotomy:**
   * `zero_atom_sum_ge_inv`, `five_color_zero_atom_sum_ge_one_fifth` (`1 / 5 ≤ ∑ A c`)
   * `five_color_zero_atom_sum_le_of_ratio` (`∑ A c ≤ θ` when `A c ≤ θ * m c`)
   * `zero_atom_nonconstant_mass_lower_bound`, `zero_atom_half_cap_nonconstant_mass`,
     `zero_atom_four_ninths_cap_nonconstant_mass`
   * `zero_atom_le_half_from_unit_exclusion` (unconditional `A ≤ m / 2` from unit exclusion
     `A + ∑ wⱼ J₀(kⱼ) = 0` via `|J₀| ≤ 1`)
   * `five_color_coexistence_forcing` & `five_color_coexistence_quantitative` (positive wild
     mass `W = ∑ w c > 0` forces a colour `c : Fin 5` with BOTH `A c > 0` (`m c > 0`) AND `w c > 0`)

2. **Continuous Triangular Tent Kernel & Nonnegative Fourier Transform:**
   * `tentKernel x := max 0 (1 - |x|)`
   * `tentKernel_nonneg`, `tentKernel_even`, `tentKernel_zero`, `tentKernel_le_one`,
     `tentKernel_support`, `tentKernel_continuous`
   * `tentKernel_integral_eq_one` (`∫ x in (-1)..1, tentKernel x = 1`)
   * `tentKernel_fourier_cos_zero`, `tentKernel_fourier_cos_eq` (`2 * (1 - cos ξ) / ξ²`),
     `tentKernel_fourier_eq_sinc_sq` (`(sin(ξ/2) / (ξ/2))²`), `tentKernel_fourier_cos_nonneg`

3. **Continuous All-Thickness Box Splitting & Precision-`p` Strict Crossing Certification:**
   * `continuous_nonneg_integral_pos_iff_exists_pos`
   * `box_bisection_pos_iff` & `dyadic_box_split_pos_iff`
   * `precision_p_strict_crossing_sound`, `precision_p_strict_crossing_complete`,
     `precision_p_strict_crossing_iff`
   * `box_bisection_precision_p_decision`
-/

namespace ProtocolC.ZeroFrequencyAtomAndTentMeasureSTD

open ProtocolC.MeasureAndRadialAveragingSTD
open ProtocolC.RadialBesselAndSpectralDecaySTD
open MeasureTheory

/-! ## Section 1: Zero-Frequency Fourier Atom & 5-Color Mass-Split Dichotomy -/

/-- **General `k`-Color Zero-Frequency Atom Floor (`1 / k ≤ ∑ A c`):**
    If `k ≥ 1`, `∑ c, m c = 1`, and `∀ c, m c ^ 2 ≤ A c`, then `1 / k ≤ ∑ c, A c`. -/
theorem zero_atom_sum_ge_inv {k : ℕ} (hk : 0 < k) (m A : Fin k → ℝ)
    (hsum : ∑ c : Fin k, m c = 1) (hsq : ∀ c : Fin k, m c ^ 2 ≤ A c) :
    1 / (k : ℝ) ≤ ∑ c : Fin k, A c :=
  le_trans (color_density_sum_sq_ge_inv hk m hsum) (Finset.sum_le_sum (fun c _ => hsq c))

/-- **5-Color Zero-Frequency Atom Floor (`1 / 5 ≤ ∑ A c`):**
    For any 5-color density vector `m : Fin 5 → ℝ` (`∑ m c = 1`) and zero-frequency atom
    vector `A : Fin 5 → ℝ` satisfying `m c ^ 2 ≤ A c`, we have `1 / 5 ≤ ∑ c, A c`. -/
theorem five_color_zero_atom_sum_ge_one_fifth (m A : Fin 5 → ℝ)
    (hsum : ∑ c : Fin 5, m c = 1) (hsq : ∀ c : Fin 5, m c ^ 2 ≤ A c) :
    (1 / 5 : ℝ) ≤ ∑ c : Fin 5, A c := by
  simpa using zero_atom_sum_ge_inv (by omega : 0 < 5) m A hsum hsq

/-- **5-Color Zero-Frequency Atom Sum Upper Bound (`∑ A c ≤ θ`):**
    If `∑ m c = 1` and `∀ c, A c ≤ θ * m c` (e.g. `θ = 1/2`, `4/9`, or `5/12`), then
    `∑ c, A c ≤ θ`. -/
theorem five_color_zero_atom_sum_le_of_ratio (m A : Fin 5 → ℝ) {θ : ℝ}
    (hsum : ∑ c : Fin 5, m c = 1) (hcap : ∀ c : Fin 5, A c ≤ θ * m c) :
    ∑ c : Fin 5, A c ≤ θ := by
  calc (∑ c : Fin 5, A c)
      ≤ ∑ c : Fin 5, θ * m c := Finset.sum_le_sum (fun c _ => hcap c)
    _ = θ * ∑ c : Fin 5, m c := by rw [← Finset.mul_sum]
    _ = θ := by rw [hsum, mul_one]

/-- **Non-Constant Spectral Mass Lower Bound (`(1 - θ) * m c ≤ m c - A c`):**
    Whenever `A c ≤ θ * m c`, the non-constant spectral mass `m c - A c` is at least
    `(1 - θ) * m c` (strictly positive whenever `θ < 1` and `0 < m c`). -/
theorem zero_atom_nonconstant_mass_lower_bound {m A θ : ℝ} (hcap : A ≤ θ * m) :
    (1 - θ) * m ≤ m - A := by
  linarith

/-- Half-cap non-constant spectral mass bound: `A ≤ m / 2 → m / 2 ≤ m - A`. -/
theorem zero_atom_half_cap_nonconstant_mass {m A : ℝ} (hcap : A ≤ m / 2) :
    m / 2 ≤ m - A := by
  linarith

/-- Half-radius `4/9`-cap non-constant spectral mass bound: `A ≤ (4/9) * m → (5/9) * m ≤ m - A`. -/
theorem zero_atom_four_ninths_cap_nonconstant_mass {m A : ℝ} (hcap : A ≤ (4 / 9 : ℝ) * m) :
    (5 / 9 : ℝ) * m ≤ m - A := by
  linarith

/-- **Unconditional `A ≤ m / 2` Cap from Unit-Distance Exclusion (`|J₀| ≤ 1`):**
    If a colour class has spectral decomposition `m = A + ∑_{j ∈ S} wⱼ` (`wⱼ ≥ 0`) and
    satisfies unit-distance exclusion `A + ∑_{j ∈ S} wⱼ J₀(kⱼ) = 0`, then `A ≤ m / 2`
    unconditionally (purely from `|besselJ0 (k j)| ≤ 1`). -/
theorem zero_atom_le_half_from_unit_exclusion {ι : Type*} (S : Finset ι)
    (w k : ι → ℝ) (hw : ∀ j ∈ S, 0 ≤ w j) {m A : ℝ}
    (hf0 : A + ∑ j ∈ S, w j = m)
    (hf1 : A + ∑ j ∈ S, w j * besselJ0 (k j) = 0) :
    A ≤ m / 2 := by
  have hlb : -(∑ j ∈ S, w j) ≤ ∑ j ∈ S, w j * besselJ0 (k j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun j hj => by
      have h1 : -1 ≤ besselJ0 (k j) := (abs_le.mp (abs_besselJ0_le_one (k j))).1
      have h2 := mul_le_mul_of_nonneg_left h1 (hw j hj)
      linarith)
  linarith

/-- **5-Color Coexistence Forcing Lemma:**
    If `m, A, w : Fin 5 → ℝ` satisfy `m c ^ 2 ≤ A c`, `0 ≤ w c ≤ m c - A c`, and strictly
    positive total wild mass `0 < ∑ c, w c`, then there exists a colour `c : Fin 5` with
    SIMULTANEOUSLY `0 < m c`, `0 < A c`, AND `0 < w c`! -/
theorem five_color_coexistence_forcing (m A w : Fin 5 → ℝ)
    (hsq : ∀ c : Fin 5, m c ^ 2 ≤ A c)
    (hw_le : ∀ c : Fin 5, w c ≤ m c - A c)
    (hW_pos : 0 < ∑ c : Fin 5, w c) :
    ∃ c : Fin 5, 0 < m c ∧ 0 < A c ∧ 0 < w c := by
  have hex : ∃ c : Fin 5, 0 < w c := by
    by_contra hall
    push Not at hall
    have hle : ∑ c : Fin 5, w c ≤ 0 := Finset.sum_nonpos (fun c _ => hall c)
    linarith
  rcases hex with ⟨c, hwc⟩
  have hA_nn : 0 ≤ A c := le_trans (sq_nonneg (m c)) (hsq c)
  have hmc_pos : 0 < m c := by linarith [hw_le c]
  have hAc_pos : 0 < A c := lt_of_lt_of_le (sq_pos_of_pos hmc_pos) (hsq c)
  exact ⟨c, hmc_pos, hAc_pos, hwc⟩

/-- **Quantitative 5-Color Coexistence Forcing Lemma:**
    Under `m c ^ 2 ≤ A c`, `w c ≤ m c - A c`, and `W = ∑ c, w c > 0`, there exists a colour
    `c : Fin 5` achieving `W / 5 ≤ w c`, `W / 5 ≤ m c`, and `(W / 5) ^ 2 ≤ A c`. -/
theorem five_color_coexistence_quantitative (m A w : Fin 5 → ℝ) {W : ℝ}
    (hsq : ∀ c : Fin 5, m c ^ 2 ≤ A c)
    (hw_le : ∀ c : Fin 5, w c ≤ m c - A c)
    (hW : ∑ c : Fin 5, w c = W) (hW_pos : 0 < W) :
    ∃ c : Fin 5, W / 5 ≤ w c ∧ W / 5 ≤ m c ∧ (W / 5) ^ 2 ≤ A c := by
  have hex : ∃ c : Fin 5, W / 5 ≤ w c := by
    by_contra hall
    push Not at hall
    have hlt : ∑ c : Fin 5, w c < ∑ _c : Fin 5, (W / 5) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun c _ => hall c)
    have hconst : ∑ _c : Fin 5, (W / 5) = W := by
      simp [Finset.sum_const, Fintype.card_fin]; ring
    linarith
  rcases hex with ⟨c, hwc⟩
  have hA_nn : 0 ≤ A c := le_trans (sq_nonneg (m c)) (hsq c)
  have hmc : W / 5 ≤ m c := by linarith [hw_le c]
  have hW5_nn : 0 ≤ W / 5 := by linarith
  have hsq_le : (W / 5) ^ 2 ≤ m c ^ 2 := by nlinarith
  exact ⟨c, hwc, hmc, le_trans hsq_le (hsq c)⟩

/-! ## Section 2: Continuous Triangular Tent Kernel & Nonnegative Fourier Transform -/

/-- Continuous triangular tent kernel on `ℝ`: `tentKernel x = max 0 (1 - |x|)`. -/
def tentKernel (x : ℝ) : ℝ := max 0 (1 - |x|)

theorem tentKernel_nonneg (x : ℝ) : 0 ≤ tentKernel x := le_max_left _ _

theorem tentKernel_even (x : ℝ) : tentKernel (-x) = tentKernel x := by
  unfold tentKernel; rw [abs_neg]

theorem tentKernel_zero : tentKernel 0 = 1 := by
  unfold tentKernel; norm_num

theorem tentKernel_le_one (x : ℝ) : tentKernel x ≤ 1 := by
  unfold tentKernel
  exact max_le (by norm_num) (by linarith [abs_nonneg x])

theorem tentKernel_support {x : ℝ} (hx : 1 ≤ |x|) : tentKernel x = 0 := by
  unfold tentKernel
  exact max_eq_left (by linarith)

theorem tentKernel_continuous : Continuous tentKernel :=
  continuous_const.max (continuous_const.sub continuous_abs)

private lemma tentKernel_eq_on_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    tentKernel x = 1 - x := by
  unfold tentKernel
  rw [abs_of_nonneg hx0]
  exact max_eq_right (by linarith)

/-- **Probability Normalization of `tentKernel`:** `∫ x in (-1)..1, tentKernel x = 1`. -/
theorem tentKernel_integral_eq_one :
    ∫ x in (-1 : ℝ)..1, tentKernel x = 1 := by
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (-1 : ℝ)) (b := 0) (c := 1)
    (tentKernel_continuous.intervalIntegrable _ _)
    (tentKernel_continuous.intervalIntegrable _ _)
  rw [← hsplit]
  have hneg : (∫ x in (-1 : ℝ)..0, tentKernel x) = ∫ x in (0 : ℝ)..1, tentKernel x := by
    have hc := intervalIntegral.integral_comp_neg (f := tentKernel) (a := (-1 : ℝ)) (b := 0)
    simp only [neg_zero, neg_neg] at hc
    have hev : (fun x : ℝ => tentKernel (-x)) = tentKernel := funext tentKernel_even
    rw [hev] at hc
    exact hc
  have hhalf : (∫ x in (0 : ℝ)..1, tentKernel x) = 1 / 2 := by
    have hcongr : (∫ x in (0 : ℝ)..1, tentKernel x) = ∫ x in (0 : ℝ)..1, (1 - x) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      exact tentKernel_eq_on_unit hx.1 hx.2
    rw [hcongr]
    let F : ℝ → ℝ := fun x => x - x ^ 2 / 2
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (1 - x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have hd2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
        simpa [mul_comm] using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
      exact hd1.sub hd2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)
    rw [hftc]
    dsimp only [F]
    norm_num
  linarith

/-- Fourier cosine transform of `tentKernel` at `ξ = 0` equals `1`. -/
theorem tentKernel_fourier_cos_zero :
    ∫ x in (-1 : ℝ)..1, tentKernel x * Real.cos (0 * x) = 1 := by
  simp only [zero_mul, Real.cos_zero, mul_one, tentKernel_integral_eq_one]

/-- **Exact Closed-Form Fourier Cosine Transform of the Tent Kernel:**
    For every `ξ ≠ 0`,
    `∫ x in (-1)..1, tentKernel x * Real.cos (ξ * x) = 2 * (1 - Real.cos ξ) / ξ ^ 2`. -/
theorem tentKernel_fourier_cos_eq {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ x in (-1 : ℝ)..1, tentKernel x * Real.cos (ξ * x) =
      2 * (1 - Real.cos ξ) / ξ ^ 2 := by
  have hcont : Continuous (fun x : ℝ => tentKernel x * Real.cos (ξ * x)) :=
    tentKernel_continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := (-1 : ℝ)) (b := 0) (c := 1)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  rw [← hsplit]
  have hneg :
      (∫ x in (-1 : ℝ)..0, tentKernel x * Real.cos (ξ * x)) =
        ∫ x in (0 : ℝ)..1, tentKernel x * Real.cos (ξ * x) := by
    have hc := intervalIntegral.integral_comp_neg
      (f := fun x : ℝ => tentKernel x * Real.cos (ξ * x)) (a := (-1 : ℝ)) (b := 0)
    simp only [neg_zero, neg_neg] at hc
    have hev : (fun x : ℝ => tentKernel (-x) * Real.cos (ξ * (-x))) =
        fun x : ℝ => tentKernel x * Real.cos (ξ * x) := by
      funext x
      rw [tentKernel_even, mul_neg, Real.cos_neg]
    rw [hev] at hc
    exact hc
  have hhalf :
      (∫ x in (0 : ℝ)..1, tentKernel x * Real.cos (ξ * x)) = (1 - Real.cos ξ) / ξ ^ 2 := by
    have hcongr :
        (∫ x in (0 : ℝ)..1, tentKernel x * Real.cos (ξ * x)) =
          ∫ x in (0 : ℝ)..1, (1 - x) * Real.cos (ξ * x) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      rw [tentKernel_eq_on_unit hx.1 hx.2]
    rw [hcongr]
    let F : ℝ → ℝ := fun x => (1 - x) * Real.sin (ξ * x) / ξ - Real.cos (ξ * x) / ξ ^ 2
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - x) * Real.cos (ξ * x)) x := by
      intro x _
      have hd_lin : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      have hd_arg : HasDerivAt (fun t : ℝ => ξ * t) ξ x := by
        simpa using (hasDerivAt_id x).const_mul ξ
      have hd_sin : HasDerivAt (fun t : ℝ => Real.sin (ξ * t)) (Real.cos (ξ * x) * ξ) x :=
        (Real.hasDerivAt_sin (ξ * x)).comp x hd_arg
      have hd_cos : HasDerivAt (fun t : ℝ => Real.cos (ξ * t)) (-Real.sin (ξ * x) * ξ) x :=
        (Real.hasDerivAt_cos (ξ * x)).comp x hd_arg
      have hd1 := (hd_lin.mul hd_sin).div_const ξ
      have hd2 := hd_cos.div_const (ξ ^ 2)
      convert hd1.sub hd2 using 1
      field_simp [hξ]
      ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (((continuous_const.sub continuous_id).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
    rw [hftc]
    dsimp only [F]
    simp only [sub_self, zero_mul, zero_div, mul_zero, mul_one, Real.sin_zero, Real.cos_zero]
    ring
  rw [hneg, hhalf]
  ring

/-- **Fejér `sinc²` Identity for the Tent Kernel Fourier Transform:**
    For every `ξ ≠ 0`, `2 * (1 - Real.cos ξ) / ξ ^ 2 = (Real.sin (ξ / 2) / (ξ / 2)) ^ 2`. -/
theorem tentKernel_fourier_eq_sinc_sq {ξ : ℝ} (hξ : ξ ≠ 0) :
    ∫ x in (-1 : ℝ)..1, tentKernel x * Real.cos (ξ * x) =
      (Real.sin (ξ / 2) / (ξ / 2)) ^ 2 := by
  rw [tentKernel_fourier_cos_eq hξ]
  have hcos : 1 - Real.cos ξ = 2 * Real.sin (ξ / 2) ^ 2 := by
    have h1 : Real.cos ξ = Real.cos (2 * (ξ / 2)) := by congr 1; ring
    rw [h1, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq (ξ / 2)
    linarith
  rw [hcos, div_pow]
  field_simp [hξ]

/-- **Nonnegativity of the Continuous Tent Kernel Fourier Transform (for ALL `ξ : ℝ`):** -/
theorem tentKernel_fourier_cos_nonneg (ξ : ℝ) :
    0 ≤ ∫ x in (-1 : ℝ)..1, tentKernel x * Real.cos (ξ * x) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [tentKernel_fourier_cos_zero]
    norm_num
  · rw [tentKernel_fourier_eq_sinc_sq hξ]
    exact sq_nonneg _

/-! ## Section 3: Continuous All-Thickness Box Splitting & Precision-`p` Strict Crossing -/

/-- **Continuous Nonnegative Integral Positivity Criterion:**
    For continuous `f : ℝ → ℝ` with `f ≥ 0` on `[a, b]` (`a < b`),
    `0 < ∫ x in a..b, f x ↔ ∃ x ∈ Set.Icc a b, 0 < f x`. -/
theorem continuous_nonneg_integral_pos_iff_exists_pos {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : Continuous f) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    0 < ∫ x in a..b, f x ↔ ∃ x ∈ Set.Icc a b, 0 < f x := by
  constructor
  · intro hpos
    by_contra hall
    push Not at hall
    have hzero : ∫ x in a..b, f x = 0 := by
      have hcongr : (∫ x in a..b, f x) = ∫ _x in a..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [Set.uIcc_of_le (le_of_lt hab)] at hx
        exact le_antisymm (hall x hx) (hnn x hx)
      rw [hcongr, intervalIntegral.integral_zero]
    linarith
  · rintro ⟨x₀, hx₀, hfx₀⟩
    have hfc := Metric.continuous_iff.mp hf
    rcases hfc x₀ (f x₀ / 2) (by linarith) with ⟨δ, hδ, hball⟩
    let c : ℝ := max a (x₀ - δ / 2)
    let d : ℝ := min b (x₀ + δ / 2)
    have hcd : c < d := by
      dsimp only [c, d]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hab, by linarith [hx₀.1]⟩, ⟨by linarith [hx₀.2], by linarith⟩⟩
    have hac : a ≤ c := le_max_left _ _
    have hdb : d ≤ b := min_le_left _ _
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := a) (b := c) (c := d)
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := a) (b := d) (c := b)
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
    have htotal : (∫ x in a..b, f x) =
        (∫ x in a..c, f x) + (∫ x in c..d, f x) + (∫ x in d..b, f x) := by
      rw [← hsplit2, ← hsplit1]
    have h1 : 0 ≤ ∫ x in a..c, f x :=
      intervalIntegral.integral_nonneg hac (fun x hx => hnn x ⟨hx.1, by linarith [hx.2]⟩)
    have h3 : 0 ≤ ∫ x in d..b, f x :=
      intervalIntegral.integral_nonneg hdb (fun x hx => hnn x ⟨by linarith [hx.1], hx.2⟩)
    have h2 : (d - c) * (f x₀ / 2) ≤ ∫ x in c..d, f x := by
      have hconst : (∫ _x in c..d, (f x₀ / 2)) = (d - c) * (f x₀ / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on (le_of_lt hcd)
        (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) (fun x hx => ?_)
      have hdist : dist x x₀ < δ := by
        rw [Real.dist_eq, abs_lt]
        have hlo : x₀ - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
        have hhi : x ≤ x₀ + δ / 2 := le_trans hx.2 (min_le_right _ _)
        constructor <;> linarith
      have hclose := hball x hdist
      rw [Real.dist_eq, abs_lt] at hclose
      linarith
    have hpos_mid : 0 < (d - c) * (f x₀ / 2) := mul_pos (by linarith) (by linarith)
    linarith

/-- **Continuous Box-Bisection Positivity Equivalence:**
    For continuous `f ≥ 0` on `[a, b]` (`a < b`) with midpoint `m = (a + b) / 2`,
    `0 < ∫_a^b f ↔ 0 < ∫_a^m f ∨ 0 < ∫_m^b f`. -/
theorem box_bisection_pos_iff {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : Continuous f) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    0 < ∫ x in a..b, f x ↔
      0 < ∫ x in a..((a + b) / 2), f x ∨ 0 < ∫ x in ((a + b) / 2)..b, f x := by
  let m : ℝ := (a + b) / 2
  have ham : a ≤ m := by dsimp only [m]; linarith
  have hmb : m ≤ b := by dsimp only [m]; linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (μ := volume) (a := a) (b := m) (c := b)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)
  have hL : 0 ≤ ∫ x in a..m, f x :=
    intervalIntegral.integral_nonneg ham (fun x hx => hnn x ⟨hx.1, le_trans hx.2 hmb⟩)
  have hR : 0 ≤ ∫ x in m..b, f x :=
    intervalIntegral.integral_nonneg hmb (fun x hx => hnn x ⟨le_trans ham hx.1, hx.2⟩)
  constructor
  · intro hpos
    by_contra hboth
    push Not at hboth
    linarith
  · rintro (h | h) <;> linarith

/-- **Iterated `n`-Level Dyadic Box-Splitting Equivalence:**
    Bisecting `[a, b]` `n` times into `2^n` equal sub-boxes preserves strict positivity:
    `0 < ∫_a^b f` iff at least one of the `2^n` dyadic sub-boxes has strictly positive integral! -/
theorem dyadic_box_split_pos_iff (n : ℕ) {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : Continuous f) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    0 < ∫ x in a..b, f x ↔
      ∃ k : Fin (2 ^ n),
        0 < ∫ x in (a + (k.val : ℝ) * (b - a) / (2 : ℝ) ^ n)..
          (a + ((k.val : ℝ) + 1) * (b - a) / (2 : ℝ) ^ n), f x := by
  induction n generalizing a b with
  | zero =>
    constructor
    · intro hpos
      refine ⟨⟨0, by decide⟩, ?_⟩
      simpa using hpos
    · rintro ⟨k, hk⟩
      have hk0 : k.val = 0 := by have := k.isLt; omega
      rw [hk0] at hk
      simpa using hk
  | succ n ih =>
    let m : ℝ := (a + b) / 2
    have ham : a < m := by dsimp only [m]; linarith
    have hmb : m < b := by dsimp only [m]; linarith
    have hnnL : ∀ x ∈ Set.Icc a m, 0 ≤ f x := fun x hx => hnn x ⟨hx.1, le_trans hx.2 (le_of_lt hmb)⟩
    have hnnR : ∀ x ∈ Set.Icc m b, 0 ≤ f x := fun x hx => hnn x ⟨le_trans (le_of_lt ham) hx.1, hx.2⟩
    rw [box_bisection_pos_iff hab hf hnn, ih ham hnnL, ih hmb hnnR]
    constructor
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      · refine ⟨⟨k.val, by have := k.isLt; rw [pow_succ]; omega⟩, ?_⟩
        have hlo : a + (k.val : ℝ) * (m - a) / (2 : ℝ) ^ n =
            a + (k.val : ℝ) * (b - a) / (2 : ℝ) ^ (n + 1) := by
          dsimp only [m]; rw [pow_succ]; ring
        have hhi : a + ((k.val : ℝ) + 1) * (m - a) / (2 : ℝ) ^ n =
            a + ((k.val : ℝ) + 1) * (b - a) / (2 : ℝ) ^ (n + 1) := by
          dsimp only [m]; rw [pow_succ]; ring
        rwa [hlo, hhi] at hk
      · refine ⟨⟨2 ^ n + k.val, by have := k.isLt; rw [pow_succ]; omega⟩, ?_⟩
        have hlo : m + (k.val : ℝ) * (b - m) / (2 : ℝ) ^ n =
            a + (((2 ^ n + k.val : ℕ) : ℝ)) * (b - a) / (2 : ℝ) ^ (n + 1) := by
          dsimp only [m]; push_cast; rw [pow_succ]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n]; ring
        have hhi : m + ((k.val : ℝ) + 1) * (b - m) / (2 : ℝ) ^ n =
            a + ((((2 ^ n + k.val : ℕ) : ℝ)) + 1) * (b - a) / (2 : ℝ) ^ (n + 1) := by
          dsimp only [m]; push_cast; rw [pow_succ]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n]; ring
        rwa [hlo, hhi] at hk
    · rintro ⟨⟨kv, hkv⟩, hk⟩
      dsimp only at hk
      by_cases hlt : kv < 2 ^ n
      · left
        refine ⟨⟨kv, hlt⟩, ?_⟩
        have hlo : a + (kv : ℝ) * (m - a) / (2 : ℝ) ^ n =
            a + (kv : ℝ) * (b - a) / (2 : ℝ) ^ (n + 1) := by
          dsimp only [m]; rw [pow_succ]; ring
        have hhi : a + ((kv : ℝ) + 1) * (m - a) / (2 : ℝ) ^ n =
            a + ((kv : ℝ) + 1) * (b - a) / (2 : ℝ) ^ (n + 1) := by
          dsimp only [m]; rw [pow_succ]; ring
        rwa [hlo, hhi]
      · right
        have hsub_lt : kv - 2 ^ n < 2 ^ n := by
          rw [pow_succ] at hkv; omega
        refine ⟨⟨kv - 2 ^ n, hsub_lt⟩, ?_⟩
        have hk_cast : ((kv - 2 ^ n : ℕ) : ℝ) = (kv : ℝ) - (2 : ℝ) ^ n := by
          rw [Nat.cast_sub (by omega : 2 ^ n ≤ kv)]; push_cast; rfl
        have hlo : m + ((kv - 2 ^ n : ℕ) : ℝ) * (b - m) / (2 : ℝ) ^ n =
            a + (kv : ℝ) * (b - a) / (2 : ℝ) ^ (n + 1) := by
          dsimp only [m]; rw [hk_cast, pow_succ]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n]; ring
        have hhi : m + (((kv - 2 ^ n : ℕ) : ℝ) + 1) * (b - m) / (2 : ℝ) ^ n =
            a + ((kv : ℝ) + 1) * (b - a) / (2 : ℝ) ^ (n + 1) := by
          dsimp only [m]; rw [hk_cast, pow_succ]
          have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
          field_simp [h2n]; ring
        rwa [hlo, hhi]

/-- **Precision-`p` Strict Crossing Soundness:**
    If `|approx - I| ≤ 1 / 2^p` and `1 / 2^p < approx`, then `0 < I`. -/
theorem precision_p_strict_crossing_sound {I approx : ℝ} {p : ℕ}
    (herr : |approx - I| ≤ 1 / (2 : ℝ) ^ p) (hcross : 1 / (2 : ℝ) ^ p < approx) :
    0 < I := by
  have h1 := (abs_le.mp herr).2
  linarith

/-- **Precision-`p` Strict Crossing Completeness:**
    If `0 < I` and `approx : ℕ → ℝ` satisfies `∀ p, |approx p - I| ≤ 1 / 2^p`, then there
    exists a finite precision `p : ℕ` where `1 / 2^p < approx p`. -/
theorem precision_p_strict_crossing_complete {I : ℝ} (hI : 0 < I)
    (approx : ℕ → ℝ) (herr : ∀ p : ℕ, |approx p - I| ≤ 1 / (2 : ℝ) ^ p) :
    ∃ p : ℕ, 1 / (2 : ℝ) ^ p < approx p := by
  rcases exists_pow_lt_of_lt_one (by linarith : 0 < I / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) with ⟨p, hp⟩
  refine ⟨p, ?_⟩
  have hpow : (1 / 2 : ℝ) ^ p = 1 / (2 : ℝ) ^ p := by rw [one_div_pow]
  rw [hpow] at hp
  have h1 := (abs_le.mp (herr p)).1
  linarith

/-- **Exact Precision-`p` Strict Crossing Decision Equivalence:**
    For any convergent precision-`p` oracle `approx : ℕ → ℝ` (`|approx p - I| ≤ 1 / 2^p`),
    `0 < I ↔ ∃ p : ℕ, 1 / 2^p < approx p`. -/
theorem precision_p_strict_crossing_iff {I : ℝ}
    (approx : ℕ → ℝ) (herr : ∀ p : ℕ, |approx p - I| ≤ 1 / (2 : ℝ) ^ p) :
    0 < I ↔ ∃ p : ℕ, 1 / (2 : ℝ) ^ p < approx p :=
  ⟨fun hI => precision_p_strict_crossing_complete hI approx herr,
   fun ⟨p, hp⟩ => precision_p_strict_crossing_sound (herr p) hp⟩

/-- **Combined Box-Bisection & Precision-`p` Strict Crossing Decision Theorem:**
    For continuous `f ≥ 0` on `[a, b]` (`a < b`) with precision-`p` approximators `approxL`
    and `approxR` for the left and right half-box integrals, `0 < ∫_a^b f` iff some finite
    precision `p` certifies strict crossing `1 / 2^p < approxL p` or `1 / 2^p < approxR p`. -/
theorem box_bisection_precision_p_decision {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hf : Continuous f) (hnn : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (approxL approxR : ℕ → ℝ)
    (herrL : ∀ p : ℕ, |approxL p - ∫ x in a..((a + b) / 2), f x| ≤ 1 / (2 : ℝ) ^ p)
    (herrR : ∀ p : ℕ, |approxR p - ∫ x in ((a + b) / 2)..b, f x| ≤ 1 / (2 : ℝ) ^ p) :
    0 < ∫ x in a..b, f x ↔
      ∃ p : ℕ, 1 / (2 : ℝ) ^ p < approxL p ∨ 1 / (2 : ℝ) ^ p < approxR p := by
  rw [box_bisection_pos_iff hab hf hnn,
      precision_p_strict_crossing_iff approxL herrL,
      precision_p_strict_crossing_iff approxR herrR]
  exact ⟨fun h => by rcases h with ⟨p, hp⟩ | ⟨p, hp⟩; exact ⟨p, Or.inl hp⟩; exact ⟨p, Or.inr hp⟩,
         fun ⟨p, hp⟩ => hp.elim (fun h => Or.inl ⟨p, h⟩) (fun h => Or.inr ⟨p, h⟩)⟩

end ProtocolC.ZeroFrequencyAtomAndTentMeasureSTD
