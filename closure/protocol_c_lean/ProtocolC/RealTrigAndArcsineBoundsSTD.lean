import ProtocolC.RealAnalyticSTD
import ProtocolC.FourierAndPlaneGeometrySTD
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Protocol C — Real Trigonometric Taylor Bounds, `arcsin` Secant Velocity & Fejér Tail Decay

Kernel-verifies quantitative real-analytic `sin`/`cos` Taylor remainder inequalities,
bilateral `Real.arcsin` Lipschitz and secant-velocity bounds, exact `60°` unit-circle
determinant / inner-product identities, and uniform Fejér kernel `O(1 / (N θ²))` tail decay
in Lean 4 + Mathlib with ZERO `sorry`, ZERO `native_decide`, and ONLY the standard Lean
axioms `[propext, Classical.choice, Quot.sound]`:

1. **Quantitative `sin`/`cos` Taylor Remainder Bounds (`B5` / `C1` / `E8`):**
   * `abs_sin_le_abs`: `|Real.sin x| ≤ |x|`
   * `one_sub_sq_div_two_le_cos`: `1 - x^2 / 2 ≤ Real.cos x`
   * `cos_le_one_sub_sq_div_two_add_fourth`: `Real.cos x ≤ 1 - x^2 / 2 + x^4 / 24`
   * `abs_sin_sub_self_le_cube_div_six`: `|Real.sin x - x| ≤ |x|^3 / 6`
   * `abs_cos_sub_quad_le_fourth_div_24`: `|Real.cos x - (1 - x^2 / 2)| ≤ x^4 / 24`
2. **Bilateral `Real.arcsin` Lipschitz & Secant-Velocity Bounds via MVT (`E8` Phase 13):**
   * `arcsin_secant_velocity_bounds`: for `0 ≤ r < 1` and `x ≠ y` in `[-r, r]`,
     `1 ≤ (Real.arcsin y - Real.arcsin x) / (y - x) ≤ 1 / √(1 - r^2)`
   * `arcsin_lower_lip`: `|x - y| ≤ |Real.arcsin x - Real.arcsin y|`
   * `arcsin_lower_lip_unit`: unconditional on `[-1, 1]`
   * `arcsin_upper_lip`: `|Real.arcsin x - Real.arcsin y| ≤ (1 / √(1 - r^2)) * |x - y|`
3. **Exact `60°` Rotation Determinant & Unit-Circle Secant Geometry (`E8` / `E11`):**
   * `det2`, `det2_unitCirclePt`, `det2_unitCirclePt_pi_div_three`,
     `det2_unitCirclePt_pi_div_three_pos`
   * `dot2_unitCirclePt`, `dot2_unitCirclePt_pi_div_three`
4. **Uniform Fejér Kernel `O(1 / (N θ²))` Tail Decay (`STD-16` / `C1–C9`):**
   * `jordan_abs_sin_ge`: `(2 / π) * |t| ≤ |Real.sin t|` on `|t| ≤ π / 2`
   * `fejer_kernel_tail_bound`: `fejerKernel N θ ≤ π^2 / ((N + 1) * θ^2)` for `0 < |θ| ≤ π`
   * `fejer_kernel_tail_small`: explicit `N`-threshold yielding `fejerKernel N θ ≤ ε` on `δ ≤ |θ| ≤ π`
-/

namespace ProtocolC.RealTrigAndArcsineBoundsSTD

open ProtocolC.RealAnalyticSTD
open ProtocolC.FourierAndPlaneGeometrySTD
open scoped InnerProductSpace

/-! ## Section 1: Quantitative `sin`/`cos` Taylor Remainder Bounds (`B5` / `C1` / `E8`) -/

/-- Fundamental sine linear bound: `|Real.sin x| ≤ |x|`. -/
theorem abs_sin_le_abs (x : ℝ) : |Real.sin x| ≤ |x| :=
  Real.abs_sin_le_abs

/-- Quadratic lower bound on cosine: `1 - x^2 / 2 ≤ Real.cos x` for all `x : ℝ`. -/
theorem one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have h := Real.cos_two_mul' (x / 2)
    have h2 : 2 * (x / 2) = x := by ring
    rw [h2] at h
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  have habs : |Real.sin (x / 2)| ≤ |x / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by
    have h1 : |Real.sin (x / 2)| ^ 2 ≤ |x / 2| ^ 2 := by
      nlinarith [abs_nonneg (Real.sin (x / 2)), abs_nonneg (x / 2)]
    simpa [sq_abs] using h1
  linarith

private lemma sin_ge_sub_cube_div_six_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  let g : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hderiv : ∀ t : ℝ, HasDerivAt g (Real.cos t - (1 - t ^ 2 / 2)) t := by
    intro t
    have h1 : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun s : ℝ => s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      have hpow : HasDerivAt (fun s : ℝ => s ^ 3) (3 * t ^ 2) t := by
        simpa using (hasDerivAt_pow 3 t)
      have hdiv : HasDerivAt (fun s : ℝ => s ^ 3 / 6) (3 * t ^ 2 / 6) t := hpow.div_const 6
      have hsub := (hasDerivAt_id t).sub hdiv
      convert hsub using 1
      ring
    exact h1.sub h2
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t _
      rw [(hderiv t).deriv]
      linarith [one_sub_sq_div_two_le_cos t]
  have hle : g 0 ≤ g x := hmono Set.self_mem_Ici hx hx
  have h0 : g 0 = 0 := by simp [g]
  rw [h0] at hle
  dsimp only [g] at hle
  linarith

/-- Quartic upper bound on cosine: `Real.cos x ≤ 1 - x^2 / 2 + x^4 / 24` for all `x : ℝ`. -/
theorem cos_le_one_sub_sq_div_two_add_fourth (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := by
    intro y hy
    let h : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
    have hderiv : ∀ t : ℝ, HasDerivAt h (Real.sin t - (t - t ^ 3 / 6)) t := by
      intro t
      have hp2 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) (2 * t / 2) t := by
        have h' : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          simpa using (hasDerivAt_pow 2 t)
        exact h'.div_const 2
      have hp4 : HasDerivAt (fun s : ℝ => s ^ 4 / 24) (4 * t ^ 3 / 24) t := by
        have h' : HasDerivAt (fun s : ℝ => s ^ 4) (4 * t ^ 3) t := by
          simpa using (hasDerivAt_pow 4 t)
        exact h'.div_const 24
      have hpoly : HasDerivAt (fun s : ℝ => 1 - s ^ 2 / 2 + s ^ 4 / 24)
          (0 - 2 * t / 2 + 4 * t ^ 3 / 24) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub hp2).add hp4
      have hsub := hpoly.sub (Real.hasDerivAt_cos t)
      convert hsub using 1
      ring
    have hmono : MonotoneOn h (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t _ => (hderiv t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [(hderiv t).deriv]
        have ht0 : 0 ≤ t := interior_subset ht
        linarith [sin_ge_sub_cube_div_six_nonneg ht0]
    have hle : h 0 ≤ h y := hmono Set.self_mem_Ici hy hy
    have h0 : h 0 = 0 := by simp [h]
    rw [h0] at hle
    dsimp only [h] at hle
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have hneg := hnonneg (-x) (by linarith)
    rw [Real.cos_neg] at hneg
    have h2 : (-x) ^ 2 = x ^ 2 := by ring
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    rw [h2, h4] at hneg
    exact hneg

/-- Cubic sine Taylor remainder bound: `|Real.sin x - x| ≤ |x|^3 / 6` for all `x : ℝ`. -/
theorem abs_sin_sub_self_le_cube_div_six (x : ℝ) :
    |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |Real.sin y - y| ≤ y ^ 3 / 6 := by
    intro y hy
    have hlo : y - y ^ 3 / 6 ≤ Real.sin y := sin_ge_sub_cube_div_six_nonneg hy
    have hhi : Real.sin y ≤ y := by
      have habs : |Real.sin y| ≤ |y| := Real.abs_sin_le_abs
      rw [abs_of_nonneg hy] at habs
      exact le_trans (le_abs_self (Real.sin y)) habs
    have hcube_nn : 0 ≤ y ^ 3 / 6 := by positivity
    rw [abs_le]
    constructor <;> linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact hnonneg x hx
  · have hneg := hnonneg (-x) (by linarith)
    rw [Real.sin_neg] at hneg
    have habs_eq : |-Real.sin x - -x| = |Real.sin x - x| := by
      have : -Real.sin x - -x = -(Real.sin x - x) := by ring
      rw [this, abs_neg]
    rw [habs_eq, ← abs_of_nonpos hx] at hneg
    exact hneg

/-- Quartic cosine Taylor remainder bound: `|Real.cos x - (1 - x^2 / 2)| ≤ x^4 / 24`. -/
theorem abs_cos_sub_quad_le_fourth_div_24 (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  have hlo : 1 - x ^ 2 / 2 ≤ Real.cos x := one_sub_sq_div_two_le_cos x
  have hhi : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 :=
    cos_le_one_sub_sq_div_two_add_fourth x
  have hnn : 0 ≤ x ^ 4 / 24 := by
    have : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [this]
    positivity
  rw [abs_le]
  constructor <;> linarith

/-! ## Section 2: Bilateral `Real.arcsin` Lipschitz & Secant-Velocity Bounds (`E8` Phase 13) -/

private lemma arcsin_lower_slope_ordered {r x y : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc (-r) r) (hy : y ∈ Set.Icc (-r) r) (hxy : x ≤ y) :
    y - x ≤ Real.arcsin y - Real.arcsin x := by
  let g : ℝ → ℝ := fun t => Real.arcsin t - t
  have hderiv : ∀ t ∈ Set.Icc (-r) r, HasDerivAt g (1 / Real.sqrt (1 - t ^ 2) - 1) t := by
    intro t ht
    have ht1 : t ≠ -1 := by linarith [ht.1]
    have ht2 : t ≠ 1 := by linarith [ht.2]
    exact (Real.hasDerivAt_arcsin ht1 ht2).sub (hasDerivAt_id t)
  have hmono : MonotoneOn g (Set.Icc (-r) r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-r) r)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (-r) r := interior_subset ht
      rw [(hderiv t ht').deriv]
      have ht_sq : t ^ 2 ≤ r ^ 2 := by nlinarith [ht'.1, ht'.2]
      have hrad_pos : 0 < 1 - t ^ 2 := by nlinarith
      have hsqrt_pos : 0 < Real.sqrt (1 - t ^ 2) := Real.sqrt_pos.mpr hrad_pos
      have hsqrt_le : Real.sqrt (1 - t ^ 2) ≤ 1 := by
        calc
          Real.sqrt (1 - t ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg t])
          _ = 1 := Real.sqrt_one
      have hge : 1 ≤ 1 / Real.sqrt (1 - t ^ 2) := by
        rw [le_div_iff₀ hsqrt_pos, one_mul]
        exact hsqrt_le
      linarith
  have hle : g x ≤ g y := hmono hx hy hxy
  dsimp only [g] at hle
  linarith

private lemma arcsin_upper_slope_ordered {r x y : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc (-r) r) (hy : y ∈ Set.Icc (-r) r) (hxy : x ≤ y) :
    Real.arcsin y - Real.arcsin x ≤ (1 / Real.sqrt (1 - r ^ 2)) * (y - x) := by
  let L : ℝ := 1 / Real.sqrt (1 - r ^ 2)
  let g : ℝ → ℝ := fun t => L * t - Real.arcsin t
  have hderiv : ∀ t ∈ Set.Icc (-r) r, HasDerivAt g (L - 1 / Real.sqrt (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : t ≠ -1 := by linarith [ht.1]
    have ht2 : t ≠ 1 := by linarith [ht.2]
    have hlin : HasDerivAt (fun s : ℝ => L * s) L t := by
      simpa using (hasDerivAt_id t).const_mul L
    exact hlin.sub (Real.hasDerivAt_arcsin ht1 ht2)
  have hmono : MonotoneOn g (Set.Icc (-r) r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (-r) r)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Icc (-r) r := interior_subset ht
      rw [(hderiv t ht').deriv]
      have ht_sq : t ^ 2 ≤ r ^ 2 := by nlinarith [ht'.1, ht'.2]
      have hr_rad_pos : 0 < 1 - r ^ 2 := by nlinarith
      have hsqrt_r_pos : 0 < Real.sqrt (1 - r ^ 2) := Real.sqrt_pos.mpr hr_rad_pos
      have hsqrt_le : Real.sqrt (1 - r ^ 2) ≤ Real.sqrt (1 - t ^ 2) :=
        Real.sqrt_le_sqrt (by linarith)
      have hdiv_le : 1 / Real.sqrt (1 - t ^ 2) ≤ 1 / Real.sqrt (1 - r ^ 2) :=
        one_div_le_one_div_of_le hsqrt_r_pos hsqrt_le
      dsimp only [L]
      linarith
  have hle : g x ≤ g y := hmono hx hy hxy
  dsimp only [g, L] at hle
  linarith

/-- **Bilateral `Real.arcsin` Secant-Velocity Bounds (`E8` Phase 13):**
    For `0 ≤ r < 1` and distinct `x, y ∈ [-r, r]`,
    `1 ≤ (Real.arcsin y - Real.arcsin x) / (y - x) ≤ 1 / √(1 - r^2)`. -/
theorem arcsin_secant_velocity_bounds {r x y : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc (-r) r) (hy : y ∈ Set.Icc (-r) r) (hne : x ≠ y) :
    1 ≤ (Real.arcsin y - Real.arcsin x) / (y - x) ∧
      (Real.arcsin y - Real.arcsin x) / (y - x) ≤ 1 / Real.sqrt (1 - r ^ 2) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpos : 0 < y - x := by linarith
    have hlo := arcsin_lower_slope_ordered hr0 hr1 hx hy (le_of_lt hlt)
    have hhi := arcsin_upper_slope_ordered hr0 hr1 hx hy (le_of_lt hlt)
    constructor
    · rw [le_div_iff₀ hpos, one_mul]
      exact hlo
    · rw [div_le_iff₀ hpos]
      linarith
  · have hpos : 0 < x - y := by linarith
    have hlo := arcsin_lower_slope_ordered hr0 hr1 hy hx (le_of_lt hgt)
    have hhi := arcsin_upper_slope_ordered hr0 hr1 hy hx (le_of_lt hgt)
    have heq : (Real.arcsin y - Real.arcsin x) / (y - x) =
        (Real.arcsin x - Real.arcsin y) / (x - y) := by
      have h1 : Real.arcsin y - Real.arcsin x = -(Real.arcsin x - Real.arcsin y) := by ring
      have h2 : y - x = -(x - y) := by ring
      rw [h1, h2, neg_div_neg_eq]
    rw [heq]
    constructor
    · rw [le_div_iff₀ hpos, one_mul]
      exact hlo
    · rw [div_le_iff₀ hpos]
      linarith

/-- **Lower Lipschitz Bound on `Real.arcsin` on `[-r, r]`:**
    `|x - y| ≤ |Real.arcsin x - Real.arcsin y|`. -/
theorem arcsin_lower_lip {r x y : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc (-r) r) (hy : y ∈ Set.Icc (-r) r) :
    |x - y| ≤ |Real.arcsin x - Real.arcsin y| := by
  rcases le_total x y with hxy | hyx
  · have hlo := arcsin_lower_slope_ordered hr0 hr1 hx hy hxy
    rw [abs_sub_comm x y, abs_sub_comm (Real.arcsin x) (Real.arcsin y),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact hlo
  · have hlo := arcsin_lower_slope_ordered hr0 hr1 hy hx hyx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact hlo

/-- Unconditional lower Lipschitz bound on `Real.arcsin` across all of `[-1, 1]`:
    `|x - y| ≤ |Real.arcsin x - Real.arcsin y|`. -/
theorem arcsin_lower_lip_unit {x y : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) (hy : y ∈ Set.Icc (-1) 1) :
    |x - y| ≤ |Real.arcsin x - Real.arcsin y| := by
  set a := Real.arcsin x
  set b := Real.arcsin y
  have hsinx : Real.sin a = x := Real.sin_arcsin hx.1 hx.2
  have hsiny : Real.sin b = y := Real.sin_arcsin hy.1 hy.2
  conv_lhs => rw [← hsinx, ← hsiny]
  have hdiff : Real.sin a - Real.sin b = 2 * Real.sin ((a - b) / 2) * Real.cos ((a + b) / 2) :=
    Real.sin_sub_sin a b
  rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcos : |Real.cos ((a + b) / 2)| ≤ 1 := Real.abs_cos_le_one _
  have hsin : |Real.sin ((a - b) / 2)| ≤ |(a - b) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  calc
    2 * |Real.sin ((a - b) / 2)| * |Real.cos ((a + b) / 2)|
        ≤ 2 * |Real.sin ((a - b) / 2)| * 1 :=
      mul_le_mul_of_nonneg_left hcos (by positivity)
    _ ≤ |a - b| := by linarith

/-- **Upper Lipschitz Bound on `Real.arcsin` on `[-r, r]` (`0 ≤ r < 1`):**
    `|Real.arcsin x - Real.arcsin y| ≤ (1 / √(1 - r^2)) * |x - y|`. -/
theorem arcsin_upper_lip {r x y : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hx : x ∈ Set.Icc (-r) r) (hy : y ∈ Set.Icc (-r) r) :
    |Real.arcsin x - Real.arcsin y| ≤ (1 / Real.sqrt (1 - r ^ 2)) * |x - y| := by
  rcases le_total x y with hxy | hyx
  · have hlo := arcsin_lower_slope_ordered hr0 hr1 hx hy hxy
    have hhi := arcsin_upper_slope_ordered hr0 hr1 hx hy hxy
    rw [abs_sub_comm x y, abs_sub_comm (Real.arcsin x) (Real.arcsin y),
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact hhi
  · have hlo := arcsin_lower_slope_ordered hr0 hr1 hy hx hyx
    have hhi := arcsin_upper_slope_ordered hr0 hr1 hy hx hyx
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    exact hhi

/-! ## Section 3: Exact `60°` Rotation Determinant & Unit-Circle Secant Geometry (`E8` / `E11`) -/

/-- Oriented 2D determinant `det2 u v = u₀ v₁ - u₁ v₀` on `EuclideanSpace ℝ (Fin 2)`. -/
def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Exact determinant of two unit-circle points:
    `det2 (unitCirclePt θ) (unitCirclePt φ) = Real.sin (φ - θ)`. -/
theorem det2_unitCirclePt (θ φ : ℝ) :
    det2 (unitCirclePt θ) (unitCirclePt φ) = Real.sin (φ - θ) := by
  unfold det2
  simp only [unitCirclePt_zero, unitCirclePt_one, Real.sin_sub]
  ring

/-- **Exact `60°` Rotation Determinant (`E8` / `E11`):**
    `det2 (unitCirclePt θ) (unitCirclePt (θ + π / 3)) = √3 / 2` for every angle `θ`. -/
theorem det2_unitCirclePt_pi_div_three (θ : ℝ) :
    det2 (unitCirclePt θ) (unitCirclePt (θ + Real.pi / 3)) = Real.sqrt 3 / 2 := by
  rw [det2_unitCirclePt]
  have hang : θ + Real.pi / 3 - θ = Real.pi / 3 := by ring
  rw [hang, Real.sin_pi_div_three]

/-- Uniform strict positivity of the `60°`-rotated unit-circle determinant for all `θ`. -/
theorem det2_unitCirclePt_pi_div_three_pos (θ : ℝ) :
    0 < det2 (unitCirclePt θ) (unitCirclePt (θ + Real.pi / 3)) := by
  rw [det2_unitCirclePt_pi_div_three]
  positivity

/-- Exact inner product of two unit-circle points:
    `⟪unitCirclePt θ, unitCirclePt φ⟫_ℝ = Real.cos (φ - θ)`. -/
theorem dot2_unitCirclePt (θ φ : ℝ) :
    ⟪unitCirclePt θ, unitCirclePt φ⟫_ℝ = Real.cos (φ - θ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change Real.cos φ * Real.cos θ + Real.sin φ * Real.sin θ = Real.cos (φ - θ)
  rw [Real.cos_sub]

/-- Exact `60°` unit-circle inner product:
    `⟪unitCirclePt θ, unitCirclePt (θ + π / 3)⟫_ℝ = 1 / 2`. -/
theorem dot2_unitCirclePt_pi_div_three (θ : ℝ) :
    ⟪unitCirclePt θ, unitCirclePt (θ + Real.pi / 3)⟫_ℝ = 1 / 2 := by
  rw [dot2_unitCirclePt]
  have hang : θ + Real.pi / 3 - θ = Real.pi / 3 := by ring
  rw [hang, Real.cos_pi_div_three]

/-! ## Section 4: Uniform Fejér Kernel `O(1 / (N θ²))` Tail Decay (`STD-16` / `C1–C9`) -/

/-- Symmetric Jordan inequality: for `|t| ≤ π / 2`, `(2 / π) * |t| ≤ |Real.sin t|`. -/
theorem jordan_abs_sin_ge {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    (2 / Real.pi) * |t| ≤ |Real.sin t| := by
  have hjordan : 2 / Real.pi * |t| ≤ Real.sin |t| :=
    Real.mul_le_sin (abs_nonneg t) ht
  have habs_eq : Real.sin |t| = |Real.sin t| := by
    by_cases hsign : 0 ≤ t
    · rw [abs_of_nonneg hsign]
      have hnn : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_nonneg_of_le_pi hsign (by
          have := abs_of_nonneg hsign
          linarith [Real.pi_pos])
      exact (abs_of_nonneg hnn).symm
    · push Not at hsign
      have hneg : |t| = -t := abs_of_neg hsign
      rw [hneg, Real.sin_neg]
      have hnn : 0 ≤ Real.sin (-t) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      have hnonpos : Real.sin t ≤ 0 := by
        rw [Real.sin_neg] at hnn
        linarith
      rw [abs_of_nonpos hnonpos]
  rwa [habs_eq] at hjordan

/-- **`STD-16` (Uniform Fejér Kernel `O(1 / (N θ²))` Tail Bound):**
    For all `N : ℕ` and `θ : ℝ` with `0 < |θ| ≤ π`,
    `fejerKernel N θ ≤ π^2 / ((N + 1) * θ^2)`. -/
theorem fejer_kernel_tail_bound (N : ℕ) {θ : ℝ} (hθ0 : 0 < |θ|) (hθpi : |θ| ≤ Real.pi) :
    fejerKernel N θ ≤ Real.pi ^ 2 / (((N : ℝ) + 1) * θ ^ 2) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hhalf_le : |θ / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hjordan : (2 / Real.pi) * |θ / 2| ≤ |Real.sin (θ / 2)| := jordan_abs_sin_ge hhalf_le
  have hjordan' : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hjordan
    have hsimp : (2 / Real.pi) * (|θ| / 2) = |θ| / Real.pi := by
      field_simp [ne_of_gt hpi_pos]
    linarith
  have hsin_sq_ge : θ ^ 2 / Real.pi ^ 2 ≤ Real.sin (θ / 2) ^ 2 := by
    have h1 : (|θ| / Real.pi) ^ 2 ≤ |Real.sin (θ / 2)| ^ 2 := by
      have hnn1 : 0 ≤ |θ| / Real.pi := div_nonneg (abs_nonneg θ) (le_of_lt hpi_pos)
      have hnn2 : 0 ≤ |Real.sin (θ / 2)| := abs_nonneg _
      nlinarith
    rw [div_pow, sq_abs, sq_abs] at h1
    exact h1
  have hid := fejer_kernel_sin_sq_identity N θ
  have hsin_le_one : Real.sin (((N : ℝ) + 1) * θ / 2) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hF_nn : 0 ≤ fejerKernel N θ := fejer_kernel_nonneg N θ
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hNF_nn : 0 ≤ ((N : ℝ) + 1) * fejerKernel N θ := mul_nonneg (le_of_lt hN1_pos) hF_nn
  have hprod_le : ((N : ℝ) + 1) * fejerKernel N θ * (θ ^ 2 / Real.pi ^ 2) ≤ 1 := by
    calc
      ((N : ℝ) + 1) * fejerKernel N θ * (θ ^ 2 / Real.pi ^ 2)
          ≤ ((N : ℝ) + 1) * fejerKernel N θ * Real.sin (θ / 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hsin_sq_ge hNF_nn
      _ = Real.sin (((N : ℝ) + 1) * θ / 2) ^ 2 := hid
      _ ≤ 1 := hsin_le_one
  have hθ2_pos : 0 < θ ^ 2 := by
    have : 0 < |θ| ^ 2 := sq_pos_of_pos hθ0
    rwa [sq_abs] at this
  have hden_pos : 0 < ((N : ℝ) + 1) * θ ^ 2 := mul_pos hN1_pos hθ2_pos
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos hpi_pos
  rw [le_div_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_right hprod_le (le_of_lt hpi2_pos)
  have hcancel :
      ((N : ℝ) + 1) * fejerKernel N θ * (θ ^ 2 / Real.pi ^ 2) * Real.pi ^ 2 =
        fejerKernel N θ * (((N : ℝ) + 1) * θ ^ 2) := by
    field_simp [ne_of_gt hpi2_pos]
  linarith

/-- **`STD-16` (Explicit Quantitative Fejér Tail Smallness):**
    For any `δ > 0` and `ε > 0`, if `π^2 / (ε * δ^2) ≤ N + 1`, then
    `fejerKernel N θ ≤ ε` uniformly for all `θ` with `δ ≤ |θ| ≤ π`. -/
theorem fejer_kernel_tail_small (N : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hN : Real.pi ^ 2 / (ε * δ ^ 2) ≤ (N : ℝ) + 1) :
    ∀ θ : ℝ, δ ≤ |θ| → |θ| ≤ Real.pi → fejerKernel N θ ≤ ε := by
  intro θ hθ_lo hθ_hi
  have hθ0 : 0 < |θ| := lt_of_lt_of_le hδ hθ_lo
  have htail := fejer_kernel_tail_bound N hθ0 hθ_hi
  have hδ2_le : δ ^ 2 ≤ θ ^ 2 := by
    have h1 : δ ^ 2 ≤ |θ| ^ 2 := by nlinarith
    rwa [sq_abs] at h1
  have hδ2_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ
  have hθ2_pos : 0 < θ ^ 2 := lt_of_lt_of_le hδ2_pos hδ2_le
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hden_pos : 0 < ((N : ℝ) + 1) * θ ^ 2 := mul_pos hN1_pos hθ2_pos
  have hεδ2_pos : 0 < ε * δ ^ 2 := mul_pos hε hδ2_pos
  have hpi2_le : Real.pi ^ 2 ≤ ((N : ℝ) + 1) * (ε * δ ^ 2) := by
    rwa [div_le_iff₀ hεδ2_pos] at hN
  have hstep : ((N : ℝ) + 1) * (ε * δ ^ 2) ≤ ε * (((N : ℝ) + 1) * θ ^ 2) := by
    have h1 : ε * δ ^ 2 ≤ ε * θ ^ 2 := mul_le_mul_of_nonneg_left hδ2_le (le_of_lt hε)
    have h2 : ((N : ℝ) + 1) * (ε * δ ^ 2) ≤ ((N : ℝ) + 1) * (ε * θ ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hN1_pos)
    linarith
  have hdiv_le : Real.pi ^ 2 / (((N : ℝ) + 1) * θ ^ 2) ≤ ε := by
    rw [div_le_iff₀ hden_pos]
    linarith
  exact le_trans htail hdiv_le

end ProtocolC.RealTrigAndArcsineBoundsSTD
