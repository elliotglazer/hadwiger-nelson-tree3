import ProtocolC.ChebyshevAndFejerApproxSTD
import ProtocolC.MeasureAndRadialAveragingSTD

/-!
# Protocol C — 2D Square-Grid Recovery & Continuous `L²[-π, π]` Bessel Inequality

Kernel-verifies 2D square-grid averaging & ordinary-coefficient recovery from small wild
mean-square error (`D4`), together with complete continuous `L²[-π, π]` trigonometric
orthogonality, the exact `L²` Fourier-projection orthogonality identity, and Bessel's
inequality (`STD-10` / `STD-11`) in Lean 4 + Mathlib with ZERO `sorry`, ZERO `native_decide`,
and ONLY `[propext, Classical.choice, Quot.sound]`:

1. **2D Square-Grid Averaging & Ordinary-Coefficient Recovery (`D4`):**
   * `gridPt2D`, `gridAvg2D`
   * `gridAvg2D_const`, `gridAvg2D_add`, `gridAvg2D_smul`
   * `dist_gridPt2D_le`: `dist (gridPt2D M h p i j) p ≤ √2 * h`
   * `gridAvg2D_lipschitz_anchor_approx`: `|gridAvg2D M h p g - g p| ≤ L * √2 * h`
   * `abs_gridAvg2D_le_sqrt_mean_sq`: `|gridAvg2D M h p g| ≤ √(gridAvg2D M h p (g^2))`
   * `ordinary_recovery_from_small_wild_mean_sq`:
     `|gridAvg2D M h p (g_ord + g_wild) - g_ord p| ≤ L * √2 * h + ε`
2. **Continuous `L²[-π, π]` Trigonometric Orthogonality & Bessel's Inequality (`STD-10`/`STD-11`):**
   * `intervalIntegral_sin_nat_mul`, `intervalIntegral_cos_mul_sin`,
     `intervalIntegral_cos_mul_cos`, `intervalIntegral_sin_mul_sin`
   * `fourierA0`, `fourierCos`, `fourierSin`, `fourierPartialSum`
   * `l2_orthogonality_identity`
   * `bessel_inequality_continuous`
-/

namespace ProtocolC.BesselInequalityAndGridRecoverySTD

open ProtocolC.ChebyshevAndFejerApproxSTD
open MeasureTheory

/-! ## Section 1: 2D Square-Grid Averaging & Ordinary-Coefficient Recovery (`D4`) -/

/-- `(i, j)`-th sample point of the `M × M` square grid anchored at `p ∈ ℝ²` of side `h`. -/
noncomputable def gridPt2D (M : ℕ) (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin M) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p 0 + (i.val : ℝ) * h / (M : ℝ), p 1 + (j.val : ℝ) * h / (M : ℝ)]

/-- Uniform average of `g : ℝ² → ℝ` over the `M × M` square grid anchored at `p` of side `h`. -/
noncomputable def gridAvg2D (M : ℕ) (h : ℝ) (p : EuclideanSpace ℝ (Fin 2))
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (1 / (M : ℝ) ^ 2) * ∑ i : Fin M, ∑ j : Fin M, g (gridPt2D M h p i j)

/-- Constant preservation of `gridAvg2D` for `M ≥ 1`. -/
theorem gridAvg2D_const {M : ℕ} (hM : 0 < M) (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (c : ℝ) :
    gridAvg2D M h p (fun _ => c) = c := by
  unfold gridAvg2D
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hM)
  field_simp [hMR]

/-- Additivity of `gridAvg2D`. -/
theorem gridAvg2D_add (M : ℕ) (h : ℝ) (p : EuclideanSpace ℝ (Fin 2))
    (g₁ g₂ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    gridAvg2D M h p (fun x => g₁ x + g₂ x) = gridAvg2D M h p g₁ + gridAvg2D M h p g₂ := by
  unfold gridAvg2D
  simp only [Finset.sum_add_distrib, mul_add]

/-- Homogeneity (scalar multiplication) of `gridAvg2D`. -/
theorem gridAvg2D_smul (M : ℕ) (h : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (a : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    gridAvg2D M h p (fun x => a * g x) = a * gridAvg2D M h p g := by
  unfold gridAvg2D
  simp only [← Finset.mul_sum]
  ring

/-- Every point in the `M × M` grid of side `h ≥ 0` anchored at `p` lies within
    Euclidean distance `≤ √2 * h` of `p`. -/
theorem dist_gridPt2D_le {M : ℕ} (hM : 0 < M) {h : ℝ} (hh : 0 ≤ h)
    (p : EuclideanSpace ℝ (Fin 2)) (i j : Fin M) :
    dist (gridPt2D M h p i j) p ≤ Real.sqrt 2 * h := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hi_le : (i.val : ℝ) * h / (M : ℝ) ≤ h := by
    have hi : (i.val : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_of_lt i.isLt)
    rw [div_le_iff₀ hMR]
    have := mul_le_mul_of_nonneg_right hi hh
    linarith
  have hj_le : (j.val : ℝ) * h / (M : ℝ) ≤ h := by
    have hj : (j.val : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_of_lt j.isLt)
    rw [div_le_iff₀ hMR]
    have := mul_le_mul_of_nonneg_right hj hh
    linarith
  have hi_nn : 0 ≤ (i.val : ℝ) * h / (M : ℝ) := by positivity
  have hj_nn : 0 ≤ (j.val : ℝ) * h / (M : ℝ) := by positivity
  have hdist_sq : dist (gridPt2D M h p i j) p ^ 2 =
      ((i.val : ℝ) * h / (M : ℝ)) ^ 2 + ((j.val : ℝ) * h / (M : ℝ)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp only [Real.dist_eq, sq_abs]
    change (p 0 + (i.val : ℝ) * h / (M : ℝ) - p 0) ^ 2 +
        (p 1 + (j.val : ℝ) * h / (M : ℝ) - p 1) ^ 2 = _
    ring
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_le : dist (gridPt2D M h p i j) p ^ 2 ≤ (Real.sqrt 2 * h) ^ 2 := by
    rw [hdist_sq, mul_pow, hsq2]
    nlinarith
  have hnn1 : 0 ≤ dist (gridPt2D M h p i j) p := dist_nonneg
  have hnn2 : 0 ≤ Real.sqrt 2 * h := mul_nonneg (Real.sqrt_nonneg 2) hh
  nlinarith

/-- Anchor approximation bound for `L`-Lipschitz functions on the `M × M` grid:
    `|gridAvg2D M h p g - g p| ≤ L * √2 * h`. -/
theorem gridAvg2D_lipschitz_anchor_approx {M : ℕ} (hM : 0 < M) {h L : ℝ}
    (hh : 0 ≤ h) (hL : 0 ≤ L) (p : EuclideanSpace ℝ (Fin 2))
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hlip : ∀ x y, |g x - g y| ≤ L * dist x y) :
    |gridAvg2D M h p g - g p| ≤ L * Real.sqrt 2 * h := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdiff : gridAvg2D M h p g - g p =
      (1 / (M : ℝ) ^ 2) * ∑ i : Fin M, ∑ j : Fin M, (g (gridPt2D M h p i j) - g p) := by
    have hconst := gridAvg2D_const hM h p (g p)
    conv_lhs => rw [← hconst]
    unfold gridAvg2D
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
  rw [hdiff, abs_mul, abs_of_pos (div_pos one_pos (sq_pos_of_pos hMR))]
  have hterm : ∀ (i j : Fin M), |g (gridPt2D M h p i j) - g p| ≤ L * Real.sqrt 2 * h := by
    intro i j
    calc
      |g (gridPt2D M h p i j) - g p| ≤ L * dist (gridPt2D M h p i j) p := hlip _ _
      _ ≤ L * (Real.sqrt 2 * h) := mul_le_mul_of_nonneg_left (dist_gridPt2D_le hM hh p i j) hL
      _ = L * Real.sqrt 2 * h := by ring
  calc
    (1 / (M : ℝ) ^ 2) * |∑ i : Fin M, ∑ j : Fin M, (g (gridPt2D M h p i j) - g p)|
        ≤ (1 / (M : ℝ) ^ 2) * ∑ i : Fin M, |∑ j : Fin M, (g (gridPt2D M h p i j) - g p)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / (M : ℝ) ^ 2) * ∑ i : Fin M, ∑ j : Fin M, |g (gridPt2D M h p i j) - g p| :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun i _ => Finset.abs_sum_le_sum_abs _ _)) (by positivity)
    _ ≤ (1 / (M : ℝ) ^ 2) * ∑ _i : Fin M, ∑ _j : Fin M, (L * Real.sqrt 2 * h) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j)))
            (by positivity)
    _ = L * Real.sqrt 2 * h := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [ne_of_gt hMR]

/-- Cauchy–Schwarz mean-square bound on the `M × M` grid:
    `|gridAvg2D M h p g| ≤ √(gridAvg2D M h p (fun x => (g x)^2))`. -/
theorem abs_gridAvg2D_le_sqrt_mean_sq {M : ℕ} (hM : 0 < M) (h : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    |gridAvg2D M h p g| ≤ Real.sqrt (gridAvg2D M h p (fun x => (g x) ^ 2)) := by
  have hMR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset (Fin M × Fin M))
    (fun _ => (1 : ℝ))
    (fun ij => g (gridPt2D M h p ij.1 ij.2))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hsum1 :
      (∑ ij : Fin M × Fin M, g (gridPt2D M h p ij.1 ij.2)) =
        ∑ i : Fin M, ∑ j : Fin M, g (gridPt2D M h p i j) :=
    Fintype.sum_prod_type _
  have hsum2 :
      (∑ ij : Fin M × Fin M, g (gridPt2D M h p ij.1 ij.2) ^ 2) =
        ∑ i : Fin M, ∑ j : Fin M, g (gridPt2D M h p i j) ^ 2 :=
    Fintype.sum_prod_type _
  rw [hsum1, hsum2] at hcs
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := sq_pos_of_pos hMR
  have hM4_pos : (0 : ℝ) < (M : ℝ) ^ 4 := by positivity
  have hsq : |gridAvg2D M h p g| ^ 2 ≤ gridAvg2D M h p (fun x => (g x) ^ 2) := by
    rw [sq_abs]
    unfold gridAvg2D
    rw [mul_pow, one_div_pow, ← pow_mul]
    have hmul :
        (∑ i : Fin M, ∑ j : Fin M, g (gridPt2D M h p i j)) ^ 2 ≤
          (M : ℝ) ^ 2 * ∑ i : Fin M, ∑ j : Fin M, g (gridPt2D M h p i j) ^ 2 := by
      have hcast : ((M * M : ℕ) : ℝ) = (M : ℝ) ^ 2 := by push_cast; ring
      rwa [hcast] at hcs
    have hdiv := mul_le_mul_of_nonneg_left hmul (le_of_lt (div_pos one_pos hM4_pos))
    have hsimp :
        (1 / (M : ℝ) ^ 4) * ((M : ℝ) ^ 2 * ∑ i : Fin M, ∑ j : Fin M, g (gridPt2D M h p i j) ^ 2) =
          (1 / (M : ℝ) ^ 2) * ∑ i : Fin M, ∑ j : Fin M, g (gridPt2D M h p i j) ^ 2 := by
      field_simp [ne_of_gt hMR]
    have hpow : (M : ℝ) ^ (2 * 2) = (M : ℝ) ^ 4 := by norm_num
    rw [hpow]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

/-- **2D Square-Grid Ordinary-Coefficient Recovery (`D4`):**
    If `g_ord` is `L`-Lipschitz and `g_wild` has grid mean-square `≤ ε^2` (`ε ≥ 0`), then
    `|gridAvg2D M h p (g_ord + g_wild) - g_ord p| ≤ L * √2 * h + ε`. -/
theorem ordinary_recovery_from_small_wild_mean_sq {M : ℕ} (hM : 0 < M)
    {h L ε : ℝ} (hh : 0 ≤ h) (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (p : EuclideanSpace ℝ (Fin 2))
    {g_ord g_wild : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hlip : ∀ x y, |g_ord x - g_ord y| ≤ L * dist x y)
    (hwild : gridAvg2D M h p (fun x => (g_wild x) ^ 2) ≤ ε ^ 2) :
    |gridAvg2D M h p (fun x => g_ord x + g_wild x) - g_ord p| ≤
      L * Real.sqrt 2 * h + ε := by
  rw [gridAvg2D_add]
  have hsplit : gridAvg2D M h p g_ord + gridAvg2D M h p g_wild - g_ord p =
      (gridAvg2D M h p g_ord - g_ord p) + gridAvg2D M h p g_wild := by ring
  rw [hsplit]
  have htri := abs_add_le (gridAvg2D M h p g_ord - g_ord p) (gridAvg2D M h p g_wild)
  have hord := gridAvg2D_lipschitz_anchor_approx hM hh hL p hlip
  have hwild_abs : |gridAvg2D M h p g_wild| ≤ ε := by
    calc
      |gridAvg2D M h p g_wild| ≤ Real.sqrt (gridAvg2D M h p (fun x => (g_wild x) ^ 2)) :=
        abs_gridAvg2D_le_sqrt_mean_sq hM h p g_wild
      _ ≤ ε := Real.sqrt_le_iff.mpr ⟨hε, hwild⟩
  linarith

/-! ## Section 2: Continuous `L²[-π, π]` Trigonometric Orthogonality & Bessel's Inequality -/

/-- **Continuous Sine Orthogonality (`STD-10`):**
    `∫ θ in (-π)..π, Real.sin (k * θ) = 0` for all `k : ℕ`. -/
theorem intervalIntegral_sin_nat_mul (k : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin ((k : ℝ) * θ) = 0 := by
  cases k with
  | zero =>
    simp
  | succ k =>
    have hkR : (((k + 1 : ℕ) : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    let F : ℝ → ℝ := fun θ => -(Real.cos (((k + 1 : ℕ) : ℝ) * θ) / ((k + 1 : ℕ) : ℝ))
    have hderiv : ∀ θ : ℝ, HasDerivAt F (Real.sin (((k + 1 : ℕ) : ℝ) * θ)) θ := by
      intro θ
      have h1 : HasDerivAt (fun s : ℝ => ((k + 1 : ℕ) : ℝ) * s) ((k + 1 : ℕ) : ℝ) θ := by
        simpa using (hasDerivAt_id θ).const_mul ((k + 1 : ℕ) : ℝ)
      have h2 := (Real.hasDerivAt_cos (((k + 1 : ℕ) : ℝ) * θ)).comp θ h1
      have h3 := (h2.div_const ((k + 1 : ℕ) : ℝ)).neg
      convert h3 using 1
      field_simp [hkR]
    have hint : IntervalIntegrable
        (fun θ : ℝ => Real.sin (((k + 1 : ℕ) : ℝ) * θ)) volume (-Real.pi) Real.pi :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) hint]
    dsimp only [F]
    rw [mul_neg, Real.cos_neg]
    ring

private lemma intervalIntegral_cos_int_mul {z : ℤ} (hz : z ≠ 0) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((z : ℝ) * θ) = 0 := by
  cases z with
  | ofNat k =>
    have hk0 : k ≠ 0 := fun h => hz (by rw [h]; rfl)
    have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    simpa using intervalIntegral_cos_nat_mul hk
  | negSucc k =>
    have hcongr : (fun θ : ℝ => Real.cos (((Int.negSucc k : ℤ) : ℝ) * θ)) =
        fun θ : ℝ => Real.cos (((k + 1 : ℕ) : ℝ) * θ) := by
      funext θ
      have hcast : (((Int.negSucc k : ℤ) : ℝ) * θ) = -(((k + 1 : ℕ) : ℝ) * θ) := by
        simp [Int.cast_negSucc]; ring
      rw [hcast, Real.cos_neg]
    rw [hcongr]
    exact intervalIntegral_cos_nat_mul (by omega)

private lemma intervalIntegral_sin_int_mul (z : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin ((z : ℝ) * θ) = 0 := by
  cases z with
  | ofNat k =>
    simpa using intervalIntegral_sin_nat_mul k
  | negSucc k =>
    have hcongr : (fun θ : ℝ => Real.sin (((Int.negSucc k : ℤ) : ℝ) * θ)) =
        fun θ : ℝ => -Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
      funext θ
      have hcast : (((Int.negSucc k : ℤ) : ℝ) * θ) = -(((k + 1 : ℕ) : ℝ) * θ) := by
        simp [Int.cast_negSucc]; ring
      rw [hcast, Real.sin_neg]
    rw [hcongr, intervalIntegral.integral_neg, intervalIntegral_sin_nat_mul (k + 1), neg_zero]

/-- **Continuous Cosine-Sine Orthogonality (`STD-10`):**
    `∫ θ in (-π)..π, Real.cos (m * θ) * Real.sin (n * θ) = 0` for all `m, n : ℕ`. -/
theorem intervalIntegral_cos_mul_sin (m n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) = 0 := by
  have hpt : (fun θ : ℝ => Real.cos ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) =
      fun θ : ℝ =>
        (1 / 2 : ℝ) *
          (Real.sin (((m + n : ℕ) : ℝ) * θ) - Real.sin ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) := by
    funext θ
    have h1 : ((m + n : ℕ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
    have h2 : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ = (m : ℝ) * θ - (n : ℝ) * θ := by
      push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  rw [hpt, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable
      (fun θ : ℝ => Real.sin (((m + n : ℕ) : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ => Real.sin ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral_sin_nat_mul,
      intervalIntegral_sin_int_mul]
  ring

/-- **Continuous Cosine-Cosine Orthogonality (`STD-10`):**
    `∫ θ in (-π)..π, Real.cos (m * θ) * Real.cos (n * θ) = if m = n then (if m = 0 then 2π else π) else 0`. -/
theorem intervalIntegral_cos_mul_cos (m n : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      if m = n then (if m = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have hpt : (fun θ : ℝ => Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) =
      fun θ : ℝ =>
        (1 / 2 : ℝ) *
          (Real.cos (((m + n : ℕ) : ℝ) * θ) + Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) := by
    funext θ
    have h1 : ((m + n : ℕ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
    have h2 : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ = (m : ℝ) * θ - (n : ℝ) * θ := by
      push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  rw [hpt, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable
      (fun θ : ℝ => Real.cos (((m + n : ℕ) : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ => Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hi1 hi2]
  by_cases hmn : m = n
  · subst hmn
    rw [if_pos rfl]
    have hsub0 : (∫ θ in (-Real.pi)..Real.pi,
        Real.cos ((((m : ℤ) - (m : ℤ) : ℤ) : ℝ) * θ)) = 2 * Real.pi := by
      simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    rw [hsub0]
    by_cases hm0 : m = 0
    · subst hm0
      rw [if_pos rfl]
      simp only [Nat.add_zero, Nat.cast_zero, zero_mul, Real.cos_zero,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    · rw [if_neg hm0, intervalIntegral_cos_nat_mul (by omega)]
      ring
  · rw [if_neg hmn, intervalIntegral_cos_nat_mul (by omega),
        intervalIntegral_cos_int_mul (by omega)]
    ring

/-- **Continuous Sine-Sine Orthogonality (`STD-10`):**
    For `m ≥ 1, n ≥ 1`, `∫ θ in (-π)..π, Real.sin (m * θ) * Real.sin (n * θ) = if m = n then π else 0`. -/
theorem intervalIntegral_sin_mul_sin {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      if m = n then Real.pi else 0 := by
  have hpt : (fun θ : ℝ => Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ)) =
      fun θ : ℝ =>
        (1 / 2 : ℝ) *
          (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) - Real.cos (((m + n : ℕ) : ℝ) * θ)) := by
    funext θ
    have h1 : ((m + n : ℕ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
    have h2 : (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ = (m : ℝ) * θ - (n : ℝ) * θ := by
      push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  rw [hpt, intervalIntegral.integral_const_mul]
  have hi1 : IntervalIntegrable
      (fun θ : ℝ => Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable
      (fun θ : ℝ => Real.cos (((m + n : ℕ) : ℝ) * θ)) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral_cos_nat_mul (by omega)]
  by_cases hmn : m = n
  · subst hmn
    rw [if_pos rfl]
    simp only [sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  · rw [if_neg hmn, intervalIntegral_cos_int_mul (by omega)]
    ring

/-- Zeroth Fourier coefficient `a₀(f) = (1 / (2 π)) ∫_{-π}^π f(θ) dθ`. -/
noncomputable def fourierA0 (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ

/-- `k`-th Fourier cosine coefficient `a_k(f) = (1 / π) ∫_{-π}^π f(θ) cos(k θ) dθ`. -/
noncomputable def fourierCos (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, f θ * Real.cos ((k : ℝ) * θ)

/-- `k`-th Fourier sine coefficient `b_k(f) = (1 / π) ∫_{-π}^π f(θ) sin(k θ) dθ`. -/
noncomputable def fourierSin (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / Real.pi) * ∫ θ in (-Real.pi)..Real.pi, f θ * Real.sin ((k : ℝ) * θ)

/-- `N`-th Fourier trigonometric partial sum of `f`. -/
noncomputable def fourierPartialSum (N : ℕ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  fourierA0 f +
    ∑ k ∈ Finset.Icc 1 N,
      (fourierCos f k * Real.cos ((k : ℝ) * θ) + fourierSin f k * Real.sin ((k : ℝ) * θ))

private lemma fourierPartialSum_continuous (N : ℕ) (f : ℝ → ℝ) :
    Continuous (fourierPartialSum N f) := by
  unfold fourierPartialSum
  refine continuous_const.add (continuous_finset_sum _ (fun k _ => ?_))
  exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))

private lemma integral_mul_fourierPartialSum (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ θ in (-Real.pi)..Real.pi, f θ * fourierPartialSum N f θ =
      (2 * Real.pi) *
        (fourierA0 f ^ 2 +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2)) := by
  have hpi_ne : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hpt : (fun θ : ℝ => f θ * fourierPartialSum N f θ) =
      fun θ : ℝ =>
        fourierA0 f * f θ +
          ∑ k ∈ Finset.Icc 1 N,
            (fourierCos f k * (f θ * Real.cos ((k : ℝ) * θ)) +
              fourierSin f k * (f θ * Real.sin ((k : ℝ) * θ))) := by
    funext θ
    unfold fourierPartialSum
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro k _
      ring
  rw [hpt]
  have hi0 : IntervalIntegrable (fun θ : ℝ => fourierA0 f * f θ) volume (-Real.pi) Real.pi :=
    (continuous_const.mul hf).intervalIntegrable _ _
  have hik : ∀ k ∈ Finset.Icc 1 N,
      IntervalIntegrable
        (fun θ : ℝ =>
          fourierCos f k * (f θ * Real.cos ((k : ℝ) * θ)) +
            fourierSin f k * (f θ * Real.sin ((k : ℝ) * θ)))
        volume (-Real.pi) Real.pi := by
    intro k _
    refine ((continuous_const.mul
      (hf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
      (continuous_const.mul
        (hf.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).intervalIntegrable _ _
  have hiS : IntervalIntegrable
      (fun θ : ℝ =>
        ∑ k ∈ Finset.Icc 1 N,
          (fourierCos f k * (f θ * Real.cos ((k : ℝ) * θ)) +
            fourierSin f k * (f θ * Real.sin ((k : ℝ) * θ))))
      volume (-Real.pi) Real.pi := by
    refine (continuous_finset_sum (Finset.Icc 1 N) (fun k _ => ?_)).intervalIntegrable _ _
    exact (continuous_const.mul
      (hf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).add
      (continuous_const.mul
        (hf.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
  rw [intervalIntegral.integral_add hi0 hiS,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finset_sum hik]
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      (∫ θ in (-Real.pi)..Real.pi,
        (fourierCos f k * (f θ * Real.cos ((k : ℝ) * θ)) +
          fourierSin f k * (f θ * Real.sin ((k : ℝ) * θ)))) =
        Real.pi * (fourierCos f k ^ 2 + fourierSin f k ^ 2) := by
    intro k _
    have hc : IntervalIntegrable
        (fun θ : ℝ => fourierCos f k * (f θ * Real.cos ((k : ℝ) * θ)))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul
        (hf.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    have hs : IntervalIntegrable
        (fun θ : ℝ => fourierSin f k * (f θ * Real.sin ((k : ℝ) * θ)))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul
        (hf.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc hs,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hfc : ∫ θ in (-Real.pi)..Real.pi, f θ * Real.cos ((k : ℝ) * θ) =
        Real.pi * fourierCos f k := by
      unfold fourierCos
      field_simp [hpi_ne]
    have hfs : ∫ θ in (-Real.pi)..Real.pi, f θ * Real.sin ((k : ℝ) * θ) =
        Real.pi * fourierSin f k := by
      unfold fourierSin
      field_simp [hpi_ne]
    rw [hfc, hfs]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hf0 : ∫ θ in (-Real.pi)..Real.pi, f θ = (2 * Real.pi) * fourierA0 f := by
    unfold fourierA0
    field_simp [hpi_ne]
  rw [hf0]
  ring

private lemma integral_sq_fourierPartialSum (N : ℕ) (f : ℝ → ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, fourierPartialSum N f θ ^ 2 =
      (2 * Real.pi) *
        (fourierA0 f ^ 2 +
          (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2)) := by
  let a0 := fourierA0 f
  let a := fourierCos f
  let b := fourierSin f
  let S : ℝ → ℝ := fun θ =>
    ∑ k ∈ Finset.Icc 1 N, (a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))
  have hS_cont : Continuous S := by
    refine continuous_finset_sum _ (fun k _ => ?_)
    exact (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  have hexp : (fun θ : ℝ => fourierPartialSum N f θ ^ 2) =
      fun θ : ℝ => a0 ^ 2 + 2 * a0 * S θ + S θ * S θ := by
    funext θ
    change (a0 + S θ) ^ 2 = a0 ^ 2 + 2 * a0 * S θ + S θ * S θ
    ring
  rw [hexp]
  have hi_c : IntervalIntegrable (fun _ : ℝ => a0 ^ 2) volume (-Real.pi) Real.pi :=
    continuous_const.intervalIntegrable _ _
  have hi_cross : IntervalIntegrable (fun θ : ℝ => 2 * a0 * S θ) volume (-Real.pi) Real.pi :=
    (continuous_const.mul hS_cont).intervalIntegrable _ _
  have hi_sq : IntervalIntegrable (fun θ : ℝ => S θ * S θ) volume (-Real.pi) Real.pi :=
    (hS_cont.mul hS_cont).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi_c.add hi_cross) hi_sq,
      intervalIntegral.integral_add hi_c hi_cross,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
  have hS_int0 : ∫ θ in (-Real.pi)..Real.pi, S θ = 0 := by
    have hik : ∀ k ∈ Finset.Icc 1 N,
        IntervalIntegrable
          (fun θ : ℝ => a k * Real.cos ((k : ℝ) * θ) + b k * Real.sin ((k : ℝ) * θ))
          volume (-Real.pi) Real.pi := fun k _ =>
      ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
    dsimp only [S]
    rw [intervalIntegral.integral_finset_sum hik]
    refine Finset.sum_eq_zero (fun k hk => ?_)
    have hc : IntervalIntegrable (fun θ : ℝ => a k * Real.cos ((k : ℝ) * θ)) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    have hs : IntervalIntegrable (fun θ : ℝ => b k * Real.sin ((k : ℝ) * θ)) volume (-Real.pi) Real.pi :=
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hc hs,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral_cos_nat_mul (Finset.mem_Icc.mp hk).1,
        intervalIntegral_sin_nat_mul k]
    ring
  have hS_sq_int :
      ∫ θ in (-Real.pi)..Real.pi, S θ * S θ =
        Real.pi * ∑ k ∈ Finset.Icc 1 N, (a k ^ 2 + b k ^ 2) := by
    have hprod : (fun θ : ℝ => S θ * S θ) =
        fun θ : ℝ =>
          ∑ k ∈ Finset.Icc 1 N, ∑ j ∈ Finset.Icc 1 N,
            (a k * a j * (Real.cos ((k : ℝ) * θ) * Real.cos ((j : ℝ) * θ)) +
             a k * b j * (Real.cos ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)) +
             b k * a j * (Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) +
             b k * b j * (Real.sin ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ))) := by
      funext θ
      dsimp only [S]
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hprod]
    have hij_int : ∀ k ∈ Finset.Icc 1 N, ∀ j ∈ Finset.Icc 1 N,
        IntervalIntegrable
          (fun θ : ℝ =>
            a k * a j * (Real.cos ((k : ℝ) * θ) * Real.cos ((j : ℝ) * θ)) +
            a k * b j * (Real.cos ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)) +
            b k * a j * (Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) +
            b k * b j * (Real.sin ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)))
          volume (-Real.pi) Real.pi := by
      intro k _ j _
      have c1 : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have c2 : Continuous (fun θ : ℝ => Real.cos ((j : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have s1 : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      have s2 : Continuous (fun θ : ℝ => Real.sin ((j : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      exact ((((continuous_const.mul (c1.mul c2)).add (continuous_const.mul (c1.mul s2))).add
        (continuous_const.mul (c2.mul s1))).add (continuous_const.mul (s1.mul s2))).intervalIntegrable _ _
    have hk_int : ∀ k ∈ Finset.Icc 1 N,
        IntervalIntegrable
          (fun θ : ℝ => ∑ j ∈ Finset.Icc 1 N,
            (a k * a j * (Real.cos ((k : ℝ) * θ) * Real.cos ((j : ℝ) * θ)) +
             a k * b j * (Real.cos ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)) +
             b k * a j * (Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) +
             b k * b j * (Real.sin ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ))))
          volume (-Real.pi) Real.pi := fun k _ => by
      refine (continuous_finset_sum (Finset.Icc 1 N) (fun j _ => ?_)).intervalIntegrable _ _
      have c1 : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have c2 : Continuous (fun θ : ℝ => Real.cos ((j : ℝ) * θ)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have s1 : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      have s2 : Continuous (fun θ : ℝ => Real.sin ((j : ℝ) * θ)) :=
        Real.continuous_sin.comp (continuous_const.mul continuous_id)
      exact (((continuous_const.mul (c1.mul c2)).add (continuous_const.mul (c1.mul s2))).add
        (continuous_const.mul (c2.mul s1))).add (continuous_const.mul (s1.mul s2))
    rw [intervalIntegral.integral_finset_sum hk_int]
    have houter : ∀ k ∈ Finset.Icc 1 N,
        (∫ θ in (-Real.pi)..Real.pi, ∑ j ∈ Finset.Icc 1 N,
          (a k * a j * (Real.cos ((k : ℝ) * θ) * Real.cos ((j : ℝ) * θ)) +
           a k * b j * (Real.cos ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)) +
           b k * a j * (Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) +
           b k * b j * (Real.sin ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)))) =
          Real.pi * (a k ^ 2 + b k ^ 2) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [intervalIntegral.integral_finset_sum (hij_int k hk)]
      have hinner : ∀ j ∈ Finset.Icc 1 N,
          (∫ θ in (-Real.pi)..Real.pi,
            (a k * a j * (Real.cos ((k : ℝ) * θ) * Real.cos ((j : ℝ) * θ)) +
             a k * b j * (Real.cos ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)) +
             b k * a j * (Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)) +
             b k * b j * (Real.sin ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)))) =
            if k = j then Real.pi * (a k ^ 2 + b k ^ 2) else 0 := by
        intro j hj
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have c1 : Continuous (fun θ : ℝ => Real.cos ((k : ℝ) * θ)) :=
          Real.continuous_cos.comp (continuous_const.mul continuous_id)
        have c2 : Continuous (fun θ : ℝ => Real.cos ((j : ℝ) * θ)) :=
          Real.continuous_cos.comp (continuous_const.mul continuous_id)
        have s1 : Continuous (fun θ : ℝ => Real.sin ((k : ℝ) * θ)) :=
          Real.continuous_sin.comp (continuous_const.mul continuous_id)
        have s2 : Continuous (fun θ : ℝ => Real.sin ((j : ℝ) * θ)) :=
          Real.continuous_sin.comp (continuous_const.mul continuous_id)
        have it1 : IntervalIntegrable
            (fun θ : ℝ => a k * a j * (Real.cos ((k : ℝ) * θ) * Real.cos ((j : ℝ) * θ)))
            volume (-Real.pi) Real.pi := (continuous_const.mul (c1.mul c2)).intervalIntegrable _ _
        have it2 : IntervalIntegrable
            (fun θ : ℝ => a k * b j * (Real.cos ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)))
            volume (-Real.pi) Real.pi := (continuous_const.mul (c1.mul s2)).intervalIntegrable _ _
        have it3 : IntervalIntegrable
            (fun θ : ℝ => b k * a j * (Real.cos ((j : ℝ) * θ) * Real.sin ((k : ℝ) * θ)))
            volume (-Real.pi) Real.pi := (continuous_const.mul (c2.mul s1)).intervalIntegrable _ _
        have it4 : IntervalIntegrable
            (fun θ : ℝ => b k * b j * (Real.sin ((k : ℝ) * θ) * Real.sin ((j : ℝ) * θ)))
            volume (-Real.pi) Real.pi := (continuous_const.mul (s1.mul s2)).intervalIntegrable _ _
        rw [intervalIntegral.integral_add ((it1.add it2).add it3) it4,
            intervalIntegral.integral_add (it1.add it2) it3,
            intervalIntegral.integral_add it1 it2,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral_cos_mul_cos k j, intervalIntegral_cos_mul_sin k j,
            intervalIntegral_cos_mul_sin j k, intervalIntegral_sin_mul_sin hk1 hj1]
        by_cases hkj : k = j
        · subst hkj
          have hk0 : k ≠ 0 := by omega
          simp only [↓reduceIte, hk0]
          ring
        · simp only [hkj, ↓reduceIte]
          ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq, if_pos hk]
    rw [Finset.sum_congr rfl houter, ← Finset.mul_sum]
  rw [hS_int0, hS_sq_int, smul_eq_mul]
  ring

/-- **Exact Continuous `L²[-π, π]` Orthogonality Identity (`STD-11`):**
    For any continuous `f : ℝ → ℝ` and every `N : ℕ`:
    `(1 / (2 π)) ∫_{-π}^π (f θ - S_N f θ)^2 dθ = (1 / (2 π)) ∫_{-π}^π (f θ)^2 dθ - a₀^2 - (1/2) ∑_{k=1}^N (a_k^2 + b_k^2)`. -/
theorem l2_orthogonality_identity (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    (1 / (2 * Real.pi)) *
        (∫ θ in (-Real.pi)..Real.pi, (f θ - fourierPartialSum N f θ) ^ 2) =
      ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ ^ 2) -
        fourierA0 f ^ 2 -
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2) := by
  have h2pi_ne : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)
  have hP_cont : Continuous (fourierPartialSum N f) := fourierPartialSum_continuous N f
  have hexp : (fun θ : ℝ => (f θ - fourierPartialSum N f θ) ^ 2) =
      fun θ : ℝ =>
        f θ ^ 2 - 2 * (f θ * fourierPartialSum N f θ) + fourierPartialSum N f θ ^ 2 := by
    funext θ
    ring
  rw [hexp]
  have hi1 : IntervalIntegrable (fun θ : ℝ => f θ ^ 2) volume (-Real.pi) Real.pi :=
    (hf.pow 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => 2 * (f θ * fourierPartialSum N f θ))
      volume (-Real.pi) Real.pi :=
    (continuous_const.mul (hf.mul hP_cont)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ : ℝ => fourierPartialSum N f θ ^ 2)
      volume (-Real.pi) Real.pi :=
    (hP_cont.pow 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hi1.sub hi2) hi3,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul,
      integral_mul_fourierPartialSum N hf,
      integral_sq_fourierPartialSum N f]
  field_simp [h2pi_ne]
  ring

/-- **Continuous Bessel's Inequality on `L²[-π, π]` (`STD-11`):**
    For any continuous `f : ℝ → ℝ` and every `N : ℕ`:
    `a₀(f)^2 + (1 / 2) ∑_{k=1}^N (a_k(f)^2 + b_k(f)^2) ≤ (1 / (2 π)) ∫_{-π}^π f(θ)^2 dθ`. -/
theorem bessel_inequality_continuous (N : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    fourierA0 f ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (fourierCos f k ^ 2 + fourierSin f k ^ 2) ≤
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, f θ ^ 2 := by
  have hneg_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hnonneg :
      0 ≤ ∫ θ in (-Real.pi)..Real.pi, (f θ - fourierPartialSum N f θ) ^ 2 :=
    intervalIntegral.integral_nonneg hneg_le (fun θ _ => sq_nonneg _)
  have hscaled :
      0 ≤ (1 / (2 * Real.pi)) *
        ∫ θ in (-Real.pi)..Real.pi, (f θ - fourierPartialSum N f θ) ^ 2 :=
    mul_nonneg (by positivity) hnonneg
  rw [l2_orthogonality_identity N hf] at hscaled
  linarith

end ProtocolC.BesselInequalityAndGridRecoverySTD
