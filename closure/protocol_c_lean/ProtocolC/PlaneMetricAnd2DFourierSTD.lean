import ProtocolC.FourierAndPlaneGeometrySTD
import ProtocolC.SpectralBesselAndCircleAverageSTD

/-!
# Protocol C — 2D Discrete Torus Fourier, Two-Unit-Circle Intersection & Perturbation Stability

Kernel-verifies the 2D discrete Fourier analysis on `Fin M × Fin M`, exact Euclidean
two-unit-circle intersection geometry in `ℝ²`, and finite unit-distance graph perturbation
stability in Lean 4 + Mathlib with ZERO `sorry`, ZERO `native_decide`, and ONLY the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **2D Discrete Torus Fourier Analysis on `Fin M × Fin M` (`D4` / `B4` / `C1–C9`):**
   * `char2D`, `dft2D`
   * `dft2D_orthogonality`, `dft2D_orthogonality_sub`, `dft2D_inversion`, `dft2D_parseval`
   * `dft2D_zero_mode`, `dft2D_max_mode_lower_bound`, `dft2D_max_nonzero_mode_lower_bound`
2. **Exact Two-Unit-Circle Intersection Geometry in `ℝ²` (`E8` / `E11`):**
   * `midPt`, `unitAxis`, `perpVec`, `circleAlt`, `circleInterPlus`, `circleInterMinus`
   * `two_unit_circles_intersection_witnesses`
   * `two_unit_circles_at_most_two_intersections`
   * `two_unit_circles_inter_card_le_two`
   * `two_unit_circles_tangent_unique`
   * `two_unit_circles_disjoint_of_dist_gt_two`
3. **Unit-Distance Graph Perturbation & Minimum Non-Unit Separation (`A1` Metric Core):**
   * `nonUnitPairs`, `minNonUnitGap`, `nonUnitPairs_nonempty_of_pos`,
     `minNonUnitGap_pos`, `minNonUnitGap_le`
   * `dist_perturbation_bound`
   * `unit_distance_perturbation_preserves_nonedges_of_gap`
   * `unit_distance_perturbation_preserves_nonedges`
   * `unit_distance_perturbation_preserves_distinct`
-/

namespace ProtocolC.PlaneMetricAnd2DFourierSTD

open ProtocolC.FourierAndPlaneGeometrySTD

/-! ## Section 1: 2D Discrete Torus Fourier Analysis on `Fin M × Fin M` (`D4` / `B4` / `C1–C9`) -/

/-- 2D discrete torus character `exp (2 π i (x₁ k₁ + x₂ k₂) / M)`. -/
noncomputable def char2D (M : ℕ) (x k : Fin M × Fin M) : ℂ :=
  Complex.exp
    (2 * (Real.pi : ℂ) * Complex.I *
      ((x.1.val * k.1.val + x.2.val * k.2.val : ℕ) : ℂ) / (M : ℂ))

/-- 2D discrete Fourier transform on `Fin M × Fin M`:
    `dft2D M f k = ∑ x, f x * exp (-2 π i (x₁ k₁ + x₂ k₂) / M)`. -/
noncomputable def dft2D (M : ℕ) (f : Fin M × Fin M → ℂ) (k : Fin M × Fin M) : ℂ :=
  ∑ x : Fin M × Fin M,
    f x *
      Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I *
          ((x.1.val * k.1.val + x.2.val * k.2.val : ℕ) : ℂ) / (M : ℂ))

lemma char2D_eq_rootOfUnity (M : ℕ) (x k : Fin M × Fin M) :
    char2D M x k =
      rootOfUnity M ((x.1.val : ℤ) * (k.1.val : ℤ)) *
        rootOfUnity M ((x.2.val : ℤ) * (k.2.val : ℤ)) := by
  rw [char2D, ← rootOfUnity_add, rootOfUnity]
  simp only [Nat.cast_add, Nat.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast]

lemma exp_neg_2D_eq_rootOfUnity (M : ℕ) (x k : Fin M × Fin M) :
    Complex.exp
        (-2 * (Real.pi : ℂ) * Complex.I *
          ((x.1.val * k.1.val + x.2.val * k.2.val : ℕ) : ℂ) / (M : ℂ)) =
      rootOfUnity M (-((x.1.val : ℤ) * (k.1.val : ℤ))) *
        rootOfUnity M (-((x.2.val : ℤ) * (k.2.val : ℤ))) := by
  rw [← rootOfUnity_add, rootOfUnity]
  congr 1
  push_cast
  ring

private lemma fin_dvd_iff_eq_zero {M : ℕ} (hM : 0 < M) (a : Fin M) :
    ((M : ℤ) ∣ (a.val : ℤ)) ↔ a = ⟨0, hM⟩ := by
  constructor
  · rintro ⟨q, hq⟩
    have ha := a.isLt
    have hq0 : q = 0 := by nlinarith
    subst hq0
    apply Fin.ext
    dsimp only
    omega
  · intro h
    subst h
    simp

/-- **2D Character Orthogonality on `Fin M × Fin M`:**
    `∑ x : Fin M × Fin M, char2D M x k = if k = (0, 0) then M^2 else 0`. -/
theorem dft2D_orthogonality {M : ℕ} (hM : 0 < M) (k : Fin M × Fin M) :
    ∑ x : Fin M × Fin M, char2D M x k =
      if k = (⟨0, hM⟩, ⟨0, hM⟩) then (M : ℂ) ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  have hfact :
      (∑ x₁ : Fin M, ∑ x₂ : Fin M, char2D M (x₁, x₂) k) =
        (∑ x₁ : Fin M, rootOfUnity M ((k.1.val : ℤ) * (x₁.val : ℤ))) *
          (∑ x₂ : Fin M, rootOfUnity M ((k.2.val : ℤ) * (x₂.val : ℤ))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x₂ _
    rw [char2D_eq_rootOfUnity]
    simp only [mul_comm]
  rw [hfact, rootOfUnity_sum_eq hM, rootOfUnity_sum_eq hM]
  by_cases hk1 : k.1 = ⟨0, hM⟩
  · by_cases hk2 : k.2 = ⟨0, hM⟩
    · have hk : k = (⟨0, hM⟩, ⟨0, hM⟩) := Prod.ext hk1 hk2
      rw [if_pos ((fin_dvd_iff_eq_zero hM k.1).mpr hk1),
          if_pos ((fin_dvd_iff_eq_zero hM k.2).mpr hk2), if_pos hk]
      ring
    · have hk : k ≠ (⟨0, hM⟩, ⟨0, hM⟩) := fun h => hk2 (congrArg Prod.snd h)
      rw [if_pos ((fin_dvd_iff_eq_zero hM k.1).mpr hk1),
          if_neg (fun h => hk2 ((fin_dvd_iff_eq_zero hM k.2).mp h)), if_neg hk, mul_zero]
  · have hk : k ≠ (⟨0, hM⟩, ⟨0, hM⟩) := fun h => hk1 (congrArg Prod.fst h)
    rw [if_neg (fun h => hk1 ((fin_dvd_iff_eq_zero hM k.1).mp h)), if_neg hk, zero_mul]

/-- **2D Difference-Character Orthogonality:**
    `∑ k, ω_M((x₁ - y₁) k₁) ω_M((x₂ - y₂) k₂) = if x = y then M^2 else 0`. -/
theorem dft2D_orthogonality_sub {M : ℕ} (hM : 0 < M) (x y : Fin M × Fin M) :
    ∑ k : Fin M × Fin M,
        rootOfUnity M (((x.1.val : ℤ) - (y.1.val : ℤ)) * (k.1.val : ℤ)) *
          rootOfUnity M (((x.2.val : ℤ) - (y.2.val : ℤ)) * (k.2.val : ℤ)) =
      if x = y then (M : ℂ) ^ 2 else 0 := by
  rw [Fintype.sum_prod_type]
  have hfact :
      (∑ k₁ : Fin M, ∑ k₂ : Fin M,
          rootOfUnity M (((x.1.val : ℤ) - (y.1.val : ℤ)) * (k₁.val : ℤ)) *
            rootOfUnity M (((x.2.val : ℤ) - (y.2.val : ℤ)) * (k₂.val : ℤ))) =
        (∑ k₁ : Fin M, rootOfUnity M (((x.1.val : ℤ) - (y.1.val : ℤ)) * (k₁.val : ℤ))) *
          (∑ k₂ : Fin M, rootOfUnity M (((x.2.val : ℤ) - (y.2.val : ℤ)) * (k₂.val : ℤ))) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k₁ _
    rw [Finset.mul_sum]
  rw [hfact, dft_orthogonality hM x.1 y.1, dft_orthogonality hM x.2 y.2]
  by_cases h1 : x.1 = y.1
  · by_cases h2 : x.2 = y.2
    · have hxy : x = y := Prod.ext h1 h2
      rw [if_pos h1, if_pos h2, if_pos hxy]
      ring
    · have hxy : x ≠ y := fun h => h2 (congrArg Prod.snd h)
      rw [if_pos h1, if_neg h2, if_neg hxy, mul_zero]
  · have hxy : x ≠ y := fun h => h1 (congrArg Prod.fst h)
    rw [if_neg h1, if_neg hxy, zero_mul]

/-- **2D Discrete Fourier Inversion on `Fin M × Fin M`:**
    `∑ k : Fin M × Fin M, dft2D M f k * char2D M x k = M^2 * f x`. -/
theorem dft2D_inversion {M : ℕ} (hM : 0 < M) (f : Fin M × Fin M → ℂ) (x : Fin M × Fin M) :
    ∑ k : Fin M × Fin M, dft2D M f k * char2D M x k = (M : ℂ) ^ 2 * f x := by
  unfold dft2D
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ y : Fin M × Fin M,
      ∑ k : Fin M × Fin M,
          f y *
            Complex.exp
              (-2 * (Real.pi : ℂ) * Complex.I *
                ((y.1.val * k.1.val + y.2.val * k.2.val : ℕ) : ℂ) / (M : ℂ)) *
            char2D M x k =
        f y * (if x = y then (M : ℂ) ^ 2 else 0) := by
    intro y
    have hmul : ∀ k : Fin M × Fin M,
        f y *
            Complex.exp
              (-2 * (Real.pi : ℂ) * Complex.I *
                ((y.1.val * k.1.val + y.2.val * k.2.val : ℕ) : ℂ) / (M : ℂ)) *
            char2D M x k =
          f y *
            (rootOfUnity M (((x.1.val : ℤ) - (y.1.val : ℤ)) * (k.1.val : ℤ)) *
              rootOfUnity M (((x.2.val : ℤ) - (y.2.val : ℤ)) * (k.2.val : ℤ))) := by
      intro k
      rw [exp_neg_2D_eq_rootOfUnity, char2D_eq_rootOfUnity]
      have h1 :
          rootOfUnity M (-((y.1.val : ℤ) * (k.1.val : ℤ))) *
              rootOfUnity M ((x.1.val : ℤ) * (k.1.val : ℤ)) =
            rootOfUnity M (((x.1.val : ℤ) - (y.1.val : ℤ)) * (k.1.val : ℤ)) := by
        rw [← rootOfUnity_add]
        congr 1
        ring
      have h2 :
          rootOfUnity M (-((y.2.val : ℤ) * (k.2.val : ℤ))) *
              rootOfUnity M ((x.2.val : ℤ) * (k.2.val : ℤ)) =
            rootOfUnity M (((x.2.val : ℤ) - (y.2.val : ℤ)) * (k.2.val : ℤ)) := by
        rw [← rootOfUnity_add]
        congr 1
        ring
      calc
        f y *
              (rootOfUnity M (-((y.1.val : ℤ) * (k.1.val : ℤ))) *
                rootOfUnity M (-((y.2.val : ℤ) * (k.2.val : ℤ)))) *
              (rootOfUnity M ((x.1.val : ℤ) * (k.1.val : ℤ)) *
                rootOfUnity M ((x.2.val : ℤ) * (k.2.val : ℤ)))
            = f y *
                ((rootOfUnity M (-((y.1.val : ℤ) * (k.1.val : ℤ))) *
                    rootOfUnity M ((x.1.val : ℤ) * (k.1.val : ℤ))) *
                  (rootOfUnity M (-((y.2.val : ℤ) * (k.2.val : ℤ))) *
                    rootOfUnity M ((x.2.val : ℤ) * (k.2.val : ℤ)))) := by ring
        _ = f y *
              (rootOfUnity M (((x.1.val : ℤ) - (y.1.val : ℤ)) * (k.1.val : ℤ)) *
                rootOfUnity M (((x.2.val : ℤ) - (y.2.val : ℤ)) * (k.2.val : ℤ))) := by
              rw [h1, h2]
    rw [Finset.sum_congr rfl (fun k _ => hmul k), ← Finset.mul_sum,
        dft2D_orthogonality_sub hM x y]
  rw [Finset.sum_congr rfl (fun y _ => hinner y)]
  rw [Finset.sum_eq_single x]
  · simp [mul_comm]
  · intro y _ hyx
    rw [if_neg (Ne.symm hyx), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ x) hnot

/-- **2D Discrete Parseval / Plancherel Identity on `Fin M × Fin M`:**
    `∑ k : Fin M × Fin M, ‖dft2D M f k‖^2 = M^2 * ∑ x : Fin M × Fin M, ‖f x‖^2`. -/
theorem dft2D_parseval {M : ℕ} (hM : 0 < M) (f : Fin M × Fin M → ℂ) :
    ∑ k : Fin M × Fin M, ‖dft2D M f k‖ ^ 2 =
      (M : ℝ) ^ 2 * ∑ x : Fin M × Fin M, ‖f x‖ ^ 2 := by
  have hC : (∑ k : Fin M × Fin M, (‖dft2D M f k‖ ^ 2 : ℂ)) =
      (M : ℂ) ^ 2 * ∑ x : Fin M × Fin M, (‖f x‖ ^ 2 : ℂ) := by
    have hsq : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    simp only [hsq]
    have hexp : ∀ k : Fin M × Fin M,
        dft2D M f k * starRingEnd ℂ (dft2D M f k) =
          ∑ x : Fin M × Fin M, ∑ y : Fin M × Fin M,
            f x * starRingEnd ℂ (f y) *
              (rootOfUnity M (((y.1.val : ℤ) - (x.1.val : ℤ)) * (k.1.val : ℤ)) *
                rootOfUnity M (((y.2.val : ℤ) - (x.2.val : ℤ)) * (k.2.val : ℤ))) := by
      intro k
      unfold dft2D
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [exp_neg_2D_eq_rootOfUnity, exp_neg_2D_eq_rootOfUnity,
          map_mul, map_mul, rootOfUnity_conj, rootOfUnity_conj, neg_neg, neg_neg]
      have h1 :
          rootOfUnity M (-((x.1.val : ℤ) * (k.1.val : ℤ))) *
              rootOfUnity M ((y.1.val : ℤ) * (k.1.val : ℤ)) =
            rootOfUnity M (((y.1.val : ℤ) - (x.1.val : ℤ)) * (k.1.val : ℤ)) := by
        rw [← rootOfUnity_add]
        congr 1
        ring
      have h2 :
          rootOfUnity M (-((x.2.val : ℤ) * (k.2.val : ℤ))) *
              rootOfUnity M ((y.2.val : ℤ) * (k.2.val : ℤ)) =
            rootOfUnity M (((y.2.val : ℤ) - (x.2.val : ℤ)) * (k.2.val : ℤ)) := by
        rw [← rootOfUnity_add]
        congr 1
        ring
      calc
        f x *
              (rootOfUnity M (-((x.1.val : ℤ) * (k.1.val : ℤ))) *
                rootOfUnity M (-((x.2.val : ℤ) * (k.2.val : ℤ)))) *
              (starRingEnd ℂ (f y) *
                (rootOfUnity M ((y.1.val : ℤ) * (k.1.val : ℤ)) *
                  rootOfUnity M ((y.2.val : ℤ) * (k.2.val : ℤ))))
            = f x * starRingEnd ℂ (f y) *
                ((rootOfUnity M (-((x.1.val : ℤ) * (k.1.val : ℤ))) *
                    rootOfUnity M ((y.1.val : ℤ) * (k.1.val : ℤ))) *
                  (rootOfUnity M (-((x.2.val : ℤ) * (k.2.val : ℤ))) *
                    rootOfUnity M ((y.2.val : ℤ) * (k.2.val : ℤ)))) := by ring
        _ = f x * starRingEnd ℂ (f y) *
              (rootOfUnity M (((y.1.val : ℤ) - (x.1.val : ℤ)) * (k.1.val : ℤ)) *
                rootOfUnity M (((y.2.val : ℤ) - (x.2.val : ℤ)) * (k.2.val : ℤ))) := by
              rw [h1, h2]
    rw [Finset.sum_congr rfl (fun k _ => hexp k), Finset.sum_comm]
    have hinner : ∀ x : Fin M × Fin M,
        ∑ k : Fin M × Fin M, ∑ y : Fin M × Fin M,
            f x * starRingEnd ℂ (f y) *
              (rootOfUnity M (((y.1.val : ℤ) - (x.1.val : ℤ)) * (k.1.val : ℤ)) *
                rootOfUnity M (((y.2.val : ℤ) - (x.2.val : ℤ)) * (k.2.val : ℤ))) =
          (M : ℂ) ^ 2 * (f x * starRingEnd ℂ (f x)) := by
      intro x
      rw [Finset.sum_comm]
      have hterm : ∀ y : Fin M × Fin M,
          ∑ k : Fin M × Fin M,
              f x * starRingEnd ℂ (f y) *
                (rootOfUnity M (((y.1.val : ℤ) - (x.1.val : ℤ)) * (k.1.val : ℤ)) *
                  rootOfUnity M (((y.2.val : ℤ) - (x.2.val : ℤ)) * (k.2.val : ℤ))) =
            f x * starRingEnd ℂ (f y) * (if y = x then (M : ℂ) ^ 2 else 0) := by
        intro y
        rw [← Finset.mul_sum, dft2D_orthogonality_sub hM y x]
      rw [Finset.sum_congr rfl (fun y _ => hterm y)]
      rw [Finset.sum_eq_single x]
      · simp [mul_comm]
      · intro y _ hyx
        rw [if_neg hyx, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ x) hnot
    rw [Finset.sum_congr rfl (fun x _ => hinner x), ← Finset.mul_sum]
  have hC_cast :
      (((∑ k : Fin M × Fin M, ‖dft2D M f k‖ ^ 2 : ℝ) : ℂ)) =
        (((M : ℝ) ^ 2 * ∑ x : Fin M × Fin M, ‖f x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact hC
  exact Complex.ofReal_injective hC_cast

/-- Zero-frequency mode equals the spatial sum: `dft2D M f (0, 0) = ∑ x, f x`. -/
theorem dft2D_zero_mode {M : ℕ} (hM : 0 < M) (f : Fin M × Fin M → ℂ) :
    dft2D M f (⟨0, hM⟩, ⟨0, hM⟩) = ∑ x : Fin M × Fin M, f x := by
  simp [dft2D]

/-- **2D Wild-Mode / Max-Mode Lower Bound (`D4` / `B4` / `C1–C9`):**
    If `‖f‖₂² = ∑ x, ‖f x‖^2 ≥ c ≥ 0`, then there exists a frequency `k : Fin M × Fin M`
    with `‖dft2D M f k‖ ≥ √c`. -/
theorem dft2D_max_mode_lower_bound {M : ℕ} (hM : 0 < M) (f : Fin M × Fin M → ℂ)
    {c : ℝ} (hc : 0 ≤ c) (hf : c ≤ ∑ x : Fin M × Fin M, ‖f x‖ ^ 2) :
    ∃ k : Fin M × Fin M, Real.sqrt c ≤ ‖dft2D M f k‖ := by
  by_contra hnone
  push Not at hnone
  have hsq_lt : ∀ k : Fin M × Fin M, ‖dft2D M f k‖ ^ 2 < c := by
    intro k
    have hk := hnone k
    have hnn : 0 ≤ ‖dft2D M f k‖ := norm_nonneg _
    have hsqrt_pos : 0 < Real.sqrt c := lt_of_le_of_lt hnn hk
    have hsq : ‖dft2D M f k‖ ^ 2 < Real.sqrt c ^ 2 := by nlinarith
    rwa [Real.sq_sqrt hc] at hsq
  have hne : (Finset.univ : Finset (Fin M × Fin M)).Nonempty :=
    ⟨(⟨0, hM⟩, ⟨0, hM⟩), Finset.mem_univ _⟩
  have hsum_lt :
      (∑ k : Fin M × Fin M, ‖dft2D M f k‖ ^ 2) <
        ∑ _k : Fin M × Fin M, c :=
    Finset.sum_lt_sum_of_nonempty hne (fun k _ => hsq_lt k)
  have hcard : (∑ _k : Fin M × Fin M, c) = (M : ℝ) ^ 2 * c := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [dft2D_parseval hM f, hcard] at hsum_lt
  have hM2_nonneg : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg (M : ℝ)
  have hge : (M : ℝ) ^ 2 * c ≤ (M : ℝ) ^ 2 * ∑ x : Fin M × Fin M, ‖f x‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hf hM2_nonneg
  linarith

/-- **Mean-Zero 2D Nonzero-Mode Lower Bound:**
    If `f : Fin M × Fin M → ℂ` has mean zero (`∑ x, f x = 0`) and `‖f‖₂² ≥ c > 0`,
    then there exists a nonzero frequency `k ≠ (0, 0)` with `‖dft2D M f k‖ ≥ √c`. -/
theorem dft2D_max_nonzero_mode_lower_bound {M : ℕ} (hM : 0 < M) (f : Fin M × Fin M → ℂ)
    (hmean : ∑ x : Fin M × Fin M, f x = 0) {c : ℝ} (hc : 0 < c)
    (hf : c ≤ ∑ x : Fin M × Fin M, ‖f x‖ ^ 2) :
    ∃ k : Fin M × Fin M, k ≠ (⟨0, hM⟩, ⟨0, hM⟩) ∧ Real.sqrt c ≤ ‖dft2D M f k‖ := by
  obtain ⟨k, hk⟩ := dft2D_max_mode_lower_bound hM f (le_of_lt hc) hf
  refine ⟨k, ?_, hk⟩
  intro hk0
  subst hk0
  rw [dft2D_zero_mode hM f, hmean, norm_zero] at hk
  have hsqrt_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  linarith

/-! ## Section 2: Exact Two-Unit-Circle Intersection Geometry in `ℝ²` (`E8` / `E11`) -/

private lemma euclid2_ext {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma euclid2_norm_sq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma euclid2_dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, euclid2_norm_sq]
  rfl

/-- Midpoint `m = (1 / 2) • (p + q)` in `ℝ²`. -/
noncomputable def midPt (p q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (p + q)

/-- Unit axis vector `u = (1 / dist p q) • (q - p)` along `p → q`. -/
noncomputable def unitAxis (p q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / dist p q) • (q - p)

/-- Counterclockwise 90° perpendicular vector `u⊥ = (-u₁, u₀)` in `ℝ²`. -/
noncomputable def perpVec (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(u 1), u 0]

/-- Perpendicular altitude `h = √(1 - (dist p q / 2)²)` of the intersection points. -/
noncomputable def circleAlt (p q : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.sqrt (1 - (dist p q / 2) ^ 2)

/-- First (`+h • u⊥`) intersection point of the unit circles centered at `p` and `q`. -/
noncomputable def circleInterPlus (p q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  midPt p q + circleAlt p q • perpVec (unitAxis p q)

/-- Second (`-h • u⊥`) intersection point of the unit circles centered at `p` and `q`. -/
noncomputable def circleInterMinus (p q : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  midPt p q - circleAlt p q • perpVec (unitAxis p q)

private lemma unitAxis_sq_sum {p q : EuclideanSpace ℝ (Fin 2)} (hd : 0 < dist p q) :
    unitAxis p q 0 ^ 2 + unitAxis p q 1 ^ 2 = 1 := by
  have hd_ne : dist p q ≠ 0 := ne_of_gt hd
  have hdsq : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = dist p q ^ 2 := by
    rw [dist_comm, euclid2_dist_sq]
  change ((1 / dist p q) * (q 0 - p 0)) ^ 2 + ((1 / dist p q) * (q 1 - p 1)) ^ 2 = 1
  field_simp [hd_ne]
  linarith

private lemma unitAxis_mul_dist_0 {p q : EuclideanSpace ℝ (Fin 2)} (hd : 0 < dist p q) :
    dist p q * unitAxis p q 0 = q 0 - p 0 := by
  have hd_ne : dist p q ≠ 0 := ne_of_gt hd
  change dist p q * ((1 / dist p q) * (q 0 - p 0)) = q 0 - p 0
  field_simp [hd_ne]

private lemma unitAxis_mul_dist_1 {p q : EuclideanSpace ℝ (Fin 2)} (hd : 0 < dist p q) :
    dist p q * unitAxis p q 1 = q 1 - p 1 := by
  have hd_ne : dist p q ≠ 0 := ne_of_gt hd
  change dist p q * ((1 / dist p q) * (q 1 - p 1)) = q 1 - p 1
  field_simp [hd_ne]

/-- **Exact Two-Unit-Circle Intersection Witnesses (`E8` / `E11`):**
    Whenever `0 < dist p q < 2`, both `m + h • u⊥` and `m - h • u⊥` lie at exact
    Euclidean distance `1` from both `p` and `q`, and are distinct. -/
theorem two_unit_circles_intersection_witnesses {p q : EuclideanSpace ℝ (Fin 2)}
    (hd0 : 0 < dist p q) (hd2 : dist p q < 2) :
    dist (circleInterPlus p q) p = 1 ∧
      dist (circleInterPlus p q) q = 1 ∧
      dist (circleInterMinus p q) p = 1 ∧
      dist (circleInterMinus p q) q = 1 ∧
      circleInterPlus p q ≠ circleInterMinus p q := by
  set d := dist p q
  set u := unitAxis p q
  set h := circleAlt p q
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := unitAxis_sq_sum hd0
  have hdu0 : d * u 0 = q 0 - p 0 := unitAxis_mul_dist_0 hd0
  have hdu1 : d * u 1 = q 1 - p 1 := unitAxis_mul_dist_1 hd0
  have hrad : 0 < 1 - (d / 2) ^ 2 := by nlinarith
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hrad
  have hh2 : h ^ 2 = 1 - (d / 2) ^ 2 := Real.sq_sqrt (le_of_lt hrad)
  have hm0 : midPt p q 0 = (1 / 2 : ℝ) * (p 0 + q 0) := rfl
  have hm1 : midPt p q 1 = (1 / 2 : ℝ) * (p 1 + q 1) := rfl
  have hperp0 : perpVec u 0 = -(u 1) := rfl
  have hperp1 : perpVec u 1 = u 0 := rfl
  have hdist_of_sq : ∀ x y : EuclideanSpace ℝ (Fin 2), dist x y ^ 2 = 1 → dist x y = 1 := by
    intro x y hsq
    nlinarith [dist_nonneg (x := x) (y := y)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply hdist_of_sq
    rw [euclid2_dist_sq]
    change (midPt p q 0 + h * perpVec u 0 - p 0) ^ 2 +
        (midPt p q 1 + h * perpVec u 1 - p 1) ^ 2 = 1
    rw [hm0, hm1, hperp0, hperp1]
    have hx0 : (1 / 2 : ℝ) * (p 0 + q 0) + h * -(u 1) - p 0 = (d / 2) * u 0 - h * u 1 := by
      linarith
    have hx1 : (1 / 2 : ℝ) * (p 1 + q 1) + h * u 0 - p 1 = (d / 2) * u 1 + h * u 0 := by
      linarith
    rw [hx0, hx1]
    linear_combination ((d / 2) ^ 2 + h ^ 2) * hu2 + hh2
  · apply hdist_of_sq
    rw [euclid2_dist_sq]
    change (midPt p q 0 + h * perpVec u 0 - q 0) ^ 2 +
        (midPt p q 1 + h * perpVec u 1 - q 1) ^ 2 = 1
    rw [hm0, hm1, hperp0, hperp1]
    have hx0 : (1 / 2 : ℝ) * (p 0 + q 0) + h * -(u 1) - q 0 = -(d / 2) * u 0 - h * u 1 := by
      linarith
    have hx1 : (1 / 2 : ℝ) * (p 1 + q 1) + h * u 0 - q 1 = -(d / 2) * u 1 + h * u 0 := by
      linarith
    rw [hx0, hx1]
    linear_combination ((d / 2) ^ 2 + h ^ 2) * hu2 + hh2
  · apply hdist_of_sq
    rw [euclid2_dist_sq]
    change (midPt p q 0 - h * perpVec u 0 - p 0) ^ 2 +
        (midPt p q 1 - h * perpVec u 1 - p 1) ^ 2 = 1
    rw [hm0, hm1, hperp0, hperp1]
    have hx0 : (1 / 2 : ℝ) * (p 0 + q 0) - h * -(u 1) - p 0 = (d / 2) * u 0 + h * u 1 := by
      linarith
    have hx1 : (1 / 2 : ℝ) * (p 1 + q 1) - h * u 0 - p 1 = (d / 2) * u 1 - h * u 0 := by
      linarith
    rw [hx0, hx1]
    linear_combination ((d / 2) ^ 2 + h ^ 2) * hu2 + hh2
  · apply hdist_of_sq
    rw [euclid2_dist_sq]
    change (midPt p q 0 - h * perpVec u 0 - q 0) ^ 2 +
        (midPt p q 1 - h * perpVec u 1 - q 1) ^ 2 = 1
    rw [hm0, hm1, hperp0, hperp1]
    have hx0 : (1 / 2 : ℝ) * (p 0 + q 0) - h * -(u 1) - q 0 = -(d / 2) * u 0 + h * u 1 := by
      linarith
    have hx1 : (1 / 2 : ℝ) * (p 1 + q 1) - h * u 0 - q 1 = -(d / 2) * u 1 - h * u 0 := by
      linarith
    rw [hx0, hx1]
    linear_combination ((d / 2) ^ 2 + h ^ 2) * hu2 + hh2
  · intro heq
    have h0 : circleInterPlus p q 0 = circleInterMinus p q 0 := congrArg (fun v => v 0) heq
    have h1 : circleInterPlus p q 1 = circleInterMinus p q 1 := congrArg (fun v => v 1) heq
    change midPt p q 0 + h * perpVec u 0 = midPt p q 0 - h * perpVec u 0 at h0
    change midPt p q 1 + h * perpVec u 1 = midPt p q 1 - h * perpVec u 1 at h1
    rw [hperp0] at h0
    rw [hperp1] at h1
    have hu1_zero : u 1 = 0 := by nlinarith
    have hu0_zero : u 0 = 0 := by nlinarith
    rw [hu0_zero, hu1_zero] at hu2
    norm_num at hu2

/-- **Exact Two-Unit-Circle Intersection Classification (`E8` / `E11` Rigidity):**
    If `0 < dist p q < 2`, ANY point `r ∈ ℝ²` satisfying `dist r p = 1 ∧ dist r q = 1`
    must equal either `circleInterPlus p q` (`m + h • u⊥`) or `circleInterMinus p q` (`m - h • u⊥`). -/
theorem two_unit_circles_at_most_two_intersections {p q r : EuclideanSpace ℝ (Fin 2)}
    (hd0 : 0 < dist p q) (hd2 : dist p q < 2)
    (hrp : dist r p = 1) (hrq : dist r q = 1) :
    r = circleInterPlus p q ∨ r = circleInterMinus p q := by
  set d := dist p q
  set u := unitAxis p q
  set h := circleAlt p q
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := unitAxis_sq_sum hd0
  have hdu0 : d * u 0 = q 0 - p 0 := unitAxis_mul_dist_0 hd0
  have hdu1 : d * u 1 = q 1 - p 1 := unitAxis_mul_dist_1 hd0
  have hrad : 0 < 1 - (d / 2) ^ 2 := by nlinarith
  have hh2 : h ^ 2 = 1 - (d / 2) ^ 2 := Real.sq_sqrt (le_of_lt hrad)
  set w0 : ℝ := r 0 - midPt p q 0
  set w1 : ℝ := r 1 - midPt p q 1
  have hm0 : midPt p q 0 = (1 / 2 : ℝ) * (p 0 + q 0) := rfl
  have hm1 : midPt p q 1 = (1 / 2 : ℝ) * (p 1 + q 1) := rfl
  have hp_sq : (w0 + (d / 2) * u 0) ^ 2 + (w1 + (d / 2) * u 1) ^ 2 = 1 := by
    have h1 : dist r p ^ 2 = 1 := by rw [hrp]; norm_num
    rw [euclid2_dist_sq] at h1
    have h0eq : r 0 - p 0 = w0 + (d / 2) * u 0 := by linarith
    have h1eq : r 1 - p 1 = w1 + (d / 2) * u 1 := by linarith
    rw [h0eq, h1eq] at h1
    exact h1
  have hq_sq : (w0 - (d / 2) * u 0) ^ 2 + (w1 - (d / 2) * u 1) ^ 2 = 1 := by
    have h1 : dist r q ^ 2 = 1 := by rw [hrq]; norm_num
    rw [euclid2_dist_sq] at h1
    have h0eq : r 0 - q 0 = w0 - (d / 2) * u 0 := by linarith
    have h1eq : r 1 - q 1 = w1 - (d / 2) * u 1 := by linarith
    rw [h0eq, h1eq] at h1
    exact h1
  set a : ℝ := w0 * u 0 + w1 * u 1
  set b : ℝ := -w0 * u 1 + w1 * u 0
  have ha_mul : 2 * d * a = 0 := by
    linear_combination hp_sq - hq_sq
  have h2d_ne : 2 * d ≠ 0 := by linarith
  have ha : a = 0 := (mul_eq_zero.mp ha_mul).resolve_left h2d_ne
  have hw2 : w0 ^ 2 + w1 ^ 2 = h ^ 2 := by
    linear_combination (1 / 2 : ℝ) * hp_sq + (1 / 2 : ℝ) * hq_sq - (d / 2) ^ 2 * hu2 - hh2
  have hb2 : b ^ 2 = h ^ 2 := by
    linear_combination (w0 ^ 2 + w1 ^ 2) * hu2 + hw2 - a * ha
  have hbfact : (b - h) * (b + h) = 0 := by
    linear_combination hb2
  have hw0 : w0 = -b * u 1 := by
    linear_combination -w0 * hu2 + u 0 * ha
  have hw1 : w1 = b * u 0 := by
    linear_combination -w1 * hu2 + u 1 * ha
  rcases mul_eq_zero.mp hbfact with hbh | hbh
  · left
    have hb_eq : b = h := by linear_combination hbh
    apply euclid2_ext
    · change r 0 = midPt p q 0 + h * -(u 1)
      linear_combination hw0 - u 1 * hb_eq
    · change r 1 = midPt p q 1 + h * u 0
      linear_combination hw1 + u 0 * hb_eq
  · right
    have hb_eq : b = -h := by linear_combination hbh
    apply euclid2_ext
    · change r 0 = midPt p q 0 - h * -(u 1)
      linear_combination hw0 - u 1 * hb_eq
    · change r 1 = midPt p q 1 - h * u 0
      linear_combination hw1 + u 0 * hb_eq

/-- Any finite set of common unit-distance neighbors of two points `p, q` with
    `0 < dist p q < 2` has cardinality at most `2`. -/
theorem two_unit_circles_inter_card_le_two {p q : EuclideanSpace ℝ (Fin 2)}
    (hd0 : 0 < dist p q) (hd2 : dist p q < 2)
    (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (hS : ∀ r ∈ S, dist r p = 1 ∧ dist r q = 1) :
    S.card ≤ 2 := by
  classical
  have hsub : S ⊆ ({circleInterPlus p q, circleInterMinus p q} : Finset _) := by
    intro r hr
    rcases hS r hr with ⟨hrp, hrq⟩
    rcases two_unit_circles_at_most_two_intersections hd0 hd2 hrp hrq with rfl | rfl
    · simp
    · simp
  calc
    S.card ≤ ({circleInterPlus p q, circleInterMinus p q} : Finset _).card :=
      Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

/-- Tangent case (`dist p q = 2`): the unique common unit-distance point is the midpoint. -/
theorem two_unit_circles_tangent_unique {p q r : EuclideanSpace ℝ (Fin 2)}
    (hd : dist p q = 2) (hrp : dist r p = 1) (hrq : dist r q = 1) :
    r = midPt p q := by
  have hp_sq : (r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2 = 1 := by
    rw [← euclid2_dist_sq, hrp]; norm_num
  have hq_sq : (r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2 = 1 := by
    rw [← euclid2_dist_sq, hrq]; norm_num
  have hpq_sq : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = 4 := by
    rw [← euclid2_dist_sq, hd]; norm_num
  have hmid_sq :
      (r 0 - (1 / 2 : ℝ) * (p 0 + q 0)) ^ 2 + (r 1 - (1 / 2 : ℝ) * (p 1 + q 1)) ^ 2 = 0 := by
    linear_combination (1 / 2 : ℝ) * hp_sq + (1 / 2 : ℝ) * hq_sq - (1 / 4 : ℝ) * hpq_sq
  apply euclid2_ext
  · change r 0 = (1 / 2 : ℝ) * (p 0 + q 0)
    nlinarith [sq_nonneg (r 0 - (1 / 2 : ℝ) * (p 0 + q 0)),
               sq_nonneg (r 1 - (1 / 2 : ℝ) * (p 1 + q 1))]
  · change r 1 = (1 / 2 : ℝ) * (p 1 + q 1)
    nlinarith [sq_nonneg (r 0 - (1 / 2 : ℝ) * (p 0 + q 0)),
               sq_nonneg (r 1 - (1 / 2 : ℝ) * (p 1 + q 1))]

/-- **Disjoint Unit Circles (`dist p q > 2`):**
    If `dist p q > 2`, there is NO point `r ∈ ℝ²` with `dist r p = 1 ∧ dist r q = 1`. -/
theorem two_unit_circles_disjoint_of_dist_gt_two {p q : EuclideanSpace ℝ (Fin 2)}
    (hd : 2 < dist p q) :
    ¬ ∃ r : EuclideanSpace ℝ (Fin 2), dist r p = 1 ∧ dist r q = 1 := by
  rintro ⟨r, hrp, hrq⟩
  have htri : dist p q ≤ dist p r + dist r q := dist_triangle p r q
  rw [dist_comm p r, hrp, hrq] at htri
  linarith

/-! ## Section 3: Unit-Distance Graph Perturbation & Minimum Non-Unit Separation (`A1` Metric Core) -/

/-- Finset of all index pairs `(i, j)` whose Euclidean distance in `V` is not equal to `1`. -/
noncomputable def nonUnitPairs {n : ℕ} (V : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Finset (Fin n × Fin n) :=
  letI := Classical.decPred (fun ij : Fin n × Fin n => dist (V ij.1) (V ij.2) ≠ 1)
  Finset.univ.filter (fun ij => dist (V ij.1) (V ij.2) ≠ 1)

/-- Minimum non-unit distance separation `δ = min_{dist(V i, V j) ≠ 1} |dist(V i, V j) - 1|`. -/
noncomputable def minNonUnitGap {n : ℕ} (V : Fin n → EuclideanSpace ℝ (Fin 2))
    (hne : (nonUnitPairs V).Nonempty) : ℝ :=
  (nonUnitPairs V).inf' hne (fun ij => |dist (V ij.1) (V ij.2) - 1|)

/-- Any nonempty finite point set (`0 < n`) has at least one non-unit pair (namely `(0, 0)`). -/
theorem nonUnitPairs_nonempty_of_pos {n : ℕ} (hn : 0 < n)
    (V : Fin n → EuclideanSpace ℝ (Fin 2)) :
    (nonUnitPairs V).Nonempty := by
  refine ⟨(⟨0, hn⟩, ⟨0, hn⟩), ?_⟩
  unfold nonUnitPairs
  simp

/-- The minimum non-unit distance gap is strictly positive. -/
theorem minNonUnitGap_pos {n : ℕ} (V : Fin n → EuclideanSpace ℝ (Fin 2))
    (hne : (nonUnitPairs V).Nonempty) :
    0 < minNonUnitGap V hne := by
  unfold minNonUnitGap
  rw [Finset.lt_inf'_iff]
  intro ij hij
  unfold nonUnitPairs at hij
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
  exact abs_pos.mpr (sub_ne_zero.mpr hij)

/-- Every non-unit pair `(i, j)` satisfies `minNonUnitGap V hne ≤ |dist (V i) (V j) - 1|`. -/
theorem minNonUnitGap_le {n : ℕ} (V : Fin n → EuclideanSpace ℝ (Fin 2))
    (hne : (nonUnitPairs V).Nonempty) (i j : Fin n) (hneq : dist (V i) (V j) ≠ 1) :
    minNonUnitGap V hne ≤ |dist (V i) (V j) - 1| := by
  have hmem : (i, j) ∈ nonUnitPairs V := by
    unfold nonUnitPairs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hneq
  exact Finset.inf'_le (f := fun ij : Fin n × Fin n => |dist (V ij.1) (V ij.2) - 1|) hmem

/-- Four-point metric perturbation inequality:
    `|dist p' q' - dist p q| ≤ dist p' p + dist q' q`. -/
theorem dist_perturbation_bound {α : Type*} [PseudoMetricSpace α] (p q p' q' : α) :
    |dist p' q' - dist p q| ≤ dist p' p + dist q' q := by
  rw [abs_le]
  constructor
  · have h1 : dist p q ≤ dist p p' + dist p' q := dist_triangle p p' q
    have h2 : dist p' q ≤ dist p' q' + dist q' q := dist_triangle p' q' q
    rw [dist_comm p p'] at h1
    linarith
  · have h1 : dist p' q' ≤ dist p' p + dist p q' := dist_triangle p' p q'
    have h2 : dist p q' ≤ dist p q + dist q q' := dist_triangle p q q'
    rw [dist_comm q q'] at h2
    linarith

/-- **Perturbation Stability of Non-Edges (Explicit Gap Form):**
    If every non-edge of `V` has `|dist (V i) (V j) - 1| ≥ δ` and every vertex is perturbed
    by strictly less than `δ / 2`, then every non-edge of `V` remains a non-edge of `V'`. -/
theorem unit_distance_perturbation_preserves_nonedges_of_gap {n : ℕ}
    (V V' : Fin n → EuclideanSpace ℝ (Fin 2)) {δ : ℝ}
    (hgap : ∀ i j : Fin n, dist (V i) (V j) ≠ 1 → δ ≤ |dist (V i) (V j) - 1|)
    (hpert : ∀ i : Fin n, dist (V' i) (V i) < δ / 2) :
    ∀ i j : Fin n, dist (V i) (V j) ≠ 1 → dist (V' i) (V' j) ≠ 1 := by
  intro i j hneq hEq
  have h1 : |dist (V' i) (V' j) - dist (V i) (V j)| ≤ dist (V' i) (V i) + dist (V' j) (V j) :=
    dist_perturbation_bound (V i) (V j) (V' i) (V' j)
  rw [hEq, abs_sub_comm] at h1
  have h2 : δ ≤ |dist (V i) (V j) - 1| := hgap i j hneq
  have hi := hpert i
  have hj := hpert j
  linarith

/-- **Unit-Distance Graph Perturbation Stability (`A1` Metric Core):**
    If `∀ i, dist (V' i) (V i) < minNonUnitGap V hne / 2`, then every non-edge of `V`
    (`dist (V i) (V j) ≠ 1`) remains a non-edge of `V'` (`dist (V' i) (V' j) ≠ 1`). -/
theorem unit_distance_perturbation_preserves_nonedges {n : ℕ}
    (V V' : Fin n → EuclideanSpace ℝ (Fin 2)) (hne : (nonUnitPairs V).Nonempty)
    (hpert : ∀ i : Fin n, dist (V' i) (V i) < minNonUnitGap V hne / 2) :
    ∀ i j : Fin n, dist (V i) (V j) ≠ 1 → dist (V' i) (V' j) ≠ 1 :=
  unit_distance_perturbation_preserves_nonedges_of_gap V V' (minNonUnitGap_le V hne) hpert

/-- Perturbations strictly smaller than half the minimum pairwise separation preserve
    injectivity (distinctness of vertices). -/
theorem unit_distance_perturbation_preserves_distinct {n : ℕ}
    (V V' : Fin n → EuclideanSpace ℝ (Fin 2)) {δ : ℝ}
    (hsep : ∀ i j : Fin n, i ≠ j → δ ≤ dist (V i) (V j))
    (hpert : ∀ i : Fin n, dist (V' i) (V i) < δ / 2) :
    Function.Injective V' := by
  intro i j hEq
  by_contra hij
  have htri : dist (V i) (V j) ≤ dist (V' i) (V i) + dist (V' j) (V j) := by
    have h0 : dist (V i) (V j) ≤ dist (V i) (V' i) + dist (V' i) (V j) :=
      dist_triangle (V i) (V' i) (V j)
    rw [dist_comm (V i) (V' i)] at h0
    have hEqDist : dist (V' i) (V j) = dist (V' j) (V j) := by rw [hEq]
    linarith
  have h1 := hsep i j hij
  have hi := hpert i
  have hj := hpert j
  linarith

end ProtocolC.PlaneMetricAnd2DFourierSTD
