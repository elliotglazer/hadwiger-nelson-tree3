import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Protocol C — Fourier, Gram-PSD & Plane Geometry Standard Theorems (`STD-09`, `STD-11`, `STD-12`, `STD-15`, `STD-18`, `STD-21`)

Kernel-verifies the remaining real-analytic Fourier, Euclidean-plane chord/rotation,
real Gram-matrix PSD, and finite-sample `L²` standard packages in Lean 4 + Mathlib
with ZERO `sorry`, ZERO `native_decide`, and ONLY the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`:

1. **Discrete Fourier Orthogonality, Inversion & Parseval (`STD-09` / `STD-11`):**
   * `rootOfUnity N k = exp (2 π i k / N)` and `dft f k = ∑ j, f j * ω_N(-(j * k))`
   * `rootOfUnity_sum_eq`, `dft_orthogonality`, `dft_inversion`, `dft_parseval`
2. **Real-Analytic Gram Matrix Positive Semidefiniteness (`B4` / `R2`, `STD-18`):**
   * `gramMatrix v i j = ⟪v i, v j⟫_ℝ` on any real inner product space (including
     `EuclideanSpace ℝ (Fin d)`)
   * `gramMatrix_symm`, `gramMatrix_diag_nonneg`, `gramMatrix_quadForm_eq_norm_sq`,
     `gramMatrix_psd`, `gramMatrix_two_by_two_det_nonneg`
3. **Euclidean Plane `S¹` Chord Geometry & 60°-Rotation Separation (`STD-12` / `STD-15` / `STD-21`):**
   * `unitCirclePt θ : EuclideanSpace ℝ (Fin 2)` = `(cos θ, sin θ)`
   * `unitCirclePt_norm_eq_one`, `unitCirclePt_dist_eq_two_sin_half`,
     `unitCirclePt_dist_pi_div_three` (`dist (unitCirclePt θ) (unitCirclePt (θ + π / 3)) = 1`),
     `unitCirclePt_dist_le_arc` (`≤ |θ - φ|`), `unitCirclePt_dist_ge_chord_margin`
     (`(2 / π) * |θ - φ| ≤ dist` for `|θ - φ| ≤ π`)
4. **Finite-Sample `L²` Cauchy–Schwarz, Triangle & Variance Identity (`STD-15`):**
   * `fin_l2_cauchy_schwarz`, `fin_l2_triangle`, `fin_l2_variance_identity`
-/

namespace ProtocolC.FourierAndPlaneGeometrySTD

/-! ## Section 1: Discrete Fourier Orthogonality, Inversion & Parseval (`STD-09` / `STD-11`) -/

/-- `N`-th root of unity `ω_N(k) = exp (2 π i k / N)`. -/
noncomputable def rootOfUnity (N : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (N : ℂ))

/-- Discrete Fourier transform `dft f k = ∑ j : Fin N, f j * ω_N(-(j * k))`. -/
noncomputable def dft {N : ℕ} (f : Fin N → ℂ) (k : Fin N) : ℂ :=
  ∑ j : Fin N, f j * rootOfUnity N (-((j.val : ℤ) * (k.val : ℤ)))

lemma rootOfUnity_zero (N : ℕ) : rootOfUnity N 0 = 1 := by
  simp [rootOfUnity]

lemma rootOfUnity_add (N : ℕ) (a b : ℤ) :
    rootOfUnity N (a + b) = rootOfUnity N a * rootOfUnity N b := by
  unfold rootOfUnity
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma rootOfUnity_pow (N : ℕ) (m : ℤ) (j : ℕ) :
    rootOfUnity N (m * (j : ℤ)) = rootOfUnity N m ^ j := by
  unfold rootOfUnity
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma rootOfUnity_conj (N : ℕ) (k : ℤ) :
    starRingEnd ℂ (rootOfUnity N k) = rootOfUnity N (-k) := by
  unfold rootOfUnity
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast, Int.cast_neg]
  ring

lemma rootOfUnity_eq_one_iff {N : ℕ} (hN : 0 < N) (m : ℤ) :
    rootOfUnity N m = 1 ↔ (N : ℤ) ∣ m := by
  unfold rootOfUnity
  rw [Complex.exp_eq_one_iff]
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
        (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (N : ℂ) := by
      have hmul := congrArg (fun z : ℂ => z * (N : ℂ)) hq
      dsimp only at hmul
      rwa [div_mul_cancel₀ _ hNC] at hmul
    have h2 : (2 * (Real.pi : ℂ) * Complex.I) * (m : ℂ) =
        (2 * (Real.pi : ℂ) * Complex.I) * ((N : ℂ) * (q : ℂ)) := by
      linear_combination h1
    have h3 : (m : ℂ) = ((N : ℤ) * q : ℤ) := by
      have hcancel := mul_left_cancel₀ h2piI h2
      push_cast
      exact hcancel
    exact_mod_cast h3
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hmC : (m : ℂ) = (N : ℂ) * (q : ℂ) := by exact_mod_cast hq
    rw [hmC]
    field_simp [hNC]

/-- **`STD-09` (Root-of-Unity Character Sum):**
    `∑ j : Fin N, ω_N(m * j) = if N ∣ m then N else 0`. -/
theorem rootOfUnity_sum_eq {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ j : Fin N, rootOfUnity N (m * (j.val : ℤ)) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  by_cases hdiv : (N : ℤ) ∣ m
  · rw [if_pos hdiv]
    have h1 : ∀ j : Fin N, rootOfUnity N (m * (j.val : ℤ)) = 1 := by
      intro j
      rw [rootOfUnity_eq_one_iff hN]
      exact dvd_mul_of_dvd_left hdiv _
    simp [h1]
  · rw [if_neg hdiv]
    set z : ℂ := rootOfUnity N m
    have hz_ne : z ≠ 1 := (rootOfUnity_eq_one_iff hN m).not.mpr hdiv
    have hzN : z ^ N = 1 := by
      rw [← rootOfUnity_pow, rootOfUnity_eq_one_iff hN]
      exact dvd_mul_left (N : ℤ) m
    have hsum : ∑ j : Fin N, rootOfUnity N (m * (j.val : ℤ)) =
        ∑ j ∈ Finset.range N, z ^ j := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro j _
      exact rootOfUnity_pow N m j.val
    rw [hsum]
    have hgeom : (∑ j ∈ Finset.range N, z ^ j) * (z - 1) = z ^ N - 1 := geom_sum_mul z N
    rw [hzN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hz_ne)

/-- **`STD-09` (Discrete Fourier Orthogonality):**
    `∑ k : Fin N, ω_N((j - l) * k) = if j = l then N else 0`. -/
theorem dft_orthogonality {N : ℕ} (hN : 0 < N) (j l : Fin N) :
    ∑ k : Fin N, rootOfUnity N (((j.val : ℤ) - (l.val : ℤ)) * (k.val : ℤ)) =
      if j = l then (N : ℂ) else 0 := by
  rw [rootOfUnity_sum_eq hN]
  have hiff : ((N : ℤ) ∣ (j.val : ℤ) - (l.val : ℤ)) ↔ j = l := by
    constructor
    · rintro ⟨q, hq⟩
      have hj := j.isLt
      have hl := l.isLt
      have hq0 : q = 0 := by nlinarith
      subst hq0
      apply Fin.ext
      omega
    · intro h
      subst h
      simp
  by_cases hjl : j = l
  · rw [if_pos hjl, if_pos (hiff.mpr hjl)]
  · rw [if_neg hjl, if_neg (fun h => hjl (hiff.mp h))]

/-- **`STD-11` (Discrete Fourier Inversion):**
    `∑ k : Fin N, dft f k * ω_N(j * k) = N * f j`. -/
theorem dft_inversion {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) (j : Fin N) :
    ∑ k : Fin N, dft f k * rootOfUnity N ((j.val : ℤ) * (k.val : ℤ)) = (N : ℂ) * f j := by
  unfold dft
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner : ∀ l : Fin N,
      ∑ k : Fin N, f l * rootOfUnity N (-((l.val : ℤ) * (k.val : ℤ))) *
          rootOfUnity N ((j.val : ℤ) * (k.val : ℤ)) =
        f l * (if j = l then (N : ℂ) else 0) := by
    intro l
    have hmul : ∀ k : Fin N,
        f l * rootOfUnity N (-((l.val : ℤ) * (k.val : ℤ))) *
            rootOfUnity N ((j.val : ℤ) * (k.val : ℤ)) =
          f l * rootOfUnity N (((j.val : ℤ) - (l.val : ℤ)) * (k.val : ℤ)) := by
      intro k
      rw [mul_assoc, ← rootOfUnity_add]
      congr 2
      ring
    rw [Finset.sum_congr rfl (fun k _ => hmul k), ← Finset.mul_sum, dft_orthogonality hN j l]
  rw [Finset.sum_congr rfl (fun l _ => hinner l)]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro l _ hlj
    rw [if_neg (Ne.symm hlj), mul_zero]
  · intro hnot; exact absurd (Finset.mem_univ j) hnot

/-- **`STD-11` (Discrete Parseval / Plancherel Identity):**
    `∑ k : Fin N, ‖dft f k‖^2 = N * ∑ j : Fin N, ‖f j‖^2`. -/
theorem dft_parseval {N : ℕ} (hN : 0 < N) (f : Fin N → ℂ) :
    ∑ k : Fin N, ‖dft f k‖ ^ 2 = (N : ℝ) * ∑ j : Fin N, ‖f j‖ ^ 2 := by
  have hC : (∑ k : Fin N, (‖dft f k‖ ^ 2 : ℂ)) =
      (N : ℂ) * ∑ j : Fin N, (‖f j‖ ^ 2 : ℂ) := by
    have hsq : ∀ z : ℂ, (‖z‖ ^ 2 : ℂ) = z * starRingEnd ℂ z := by
      intro z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    simp only [hsq]
    have hexp : ∀ k : Fin N,
        dft f k * starRingEnd ℂ (dft f k) =
          ∑ j : Fin N, ∑ l : Fin N,
            f j * starRingEnd ℂ (f l) *
              rootOfUnity N (((l.val : ℤ) - (j.val : ℤ)) * (k.val : ℤ)) := by
      intro k
      unfold dft
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [map_mul, rootOfUnity_conj]
      calc f j * rootOfUnity N (-((j.val : ℤ) * (k.val : ℤ))) *
              (starRingEnd ℂ (f l) * rootOfUnity N (- -((l.val : ℤ) * (k.val : ℤ))))
          = f j * starRingEnd ℂ (f l) *
              (rootOfUnity N (-((j.val : ℤ) * (k.val : ℤ))) *
                rootOfUnity N ((l.val : ℤ) * (k.val : ℤ))) := by
            rw [neg_neg]; ring
        _ = f j * starRingEnd ℂ (f l) *
              rootOfUnity N (((l.val : ℤ) - (j.val : ℤ)) * (k.val : ℤ)) := by
            rw [← rootOfUnity_add]
            congr 2
            ring
    rw [Finset.sum_congr rfl (fun k _ => hexp k)]
    rw [Finset.sum_comm]
    have hinner : ∀ j : Fin N,
        ∑ k : Fin N, ∑ l : Fin N,
            f j * starRingEnd ℂ (f l) *
              rootOfUnity N (((l.val : ℤ) - (j.val : ℤ)) * (k.val : ℤ)) =
          (N : ℂ) * (f j * starRingEnd ℂ (f j)) := by
      intro j
      rw [Finset.sum_comm]
      have hterm : ∀ l : Fin N,
          ∑ k : Fin N, f j * starRingEnd ℂ (f l) *
              rootOfUnity N (((l.val : ℤ) - (j.val : ℤ)) * (k.val : ℤ)) =
            f j * starRingEnd ℂ (f l) * (if l = j then (N : ℂ) else 0) := by
        intro l
        rw [← Finset.mul_sum, dft_orthogonality hN l j]
      rw [Finset.sum_congr rfl (fun l _ => hterm l)]
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro l _ hlj
        rw [if_neg hlj, mul_zero]
      · intro hnot; exact absurd (Finset.mem_univ j) hnot
    rw [Finset.sum_congr rfl (fun j _ => hinner j), ← Finset.mul_sum]
  have hre := congrArg Complex.re hC
  simpa only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    ← Complex.ofReal_pow, Complex.ofReal_re, zero_mul, sub_zero] using hre

/-! ## Section 2: Real-Analytic Gram Matrix Positive Semidefiniteness (`B4` / `R2`, `STD-18`) -/

/-- The Gram matrix `G_{ij} = ⟪v i, v j⟫_ℝ` of an indexed family of vectors in a real
    inner product space (in particular `EuclideanSpace ℝ (Fin d)`). -/
def gramMatrix {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (i j : ι) : ℝ :=
  inner ℝ (v i) (v j)

/-- Symmetry of the real Gram matrix: `G_{ij} = G_{ji}`. -/
theorem gramMatrix_symm {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (i j : ι) :
    gramMatrix v i j = gramMatrix v j i :=
  real_inner_comm (v j) (v i)

/-- Diagonal entries of the real Gram matrix are nonnegative: `0 ≤ G_{ii}`. -/
theorem gramMatrix_diag_nonneg {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (i : ι) :
    0 ≤ gramMatrix v i i :=
  real_inner_self_nonneg

/-- **`STD-18` (Gram Quadratic Form Identity):**
    `∑ i, ∑ j, c i * c j * G_{ij} = ‖∑ i, c i • v i‖^2`. -/
theorem gramMatrix_quadForm_eq_norm_sq {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (c : ι → ℝ) :
    ∑ i : ι, ∑ j : ι, c i * c j * gramMatrix v i j = ‖∑ i : ι, c i • v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_left, real_inner_smul_right]
  unfold gramMatrix
  ring

/-- **`STD-18` (Gram Matrix Positive Semidefiniteness):**
    `0 ≤ ∑ i, ∑ j, c i * c j * G_{ij}` for every coefficient vector `c`. -/
theorem gramMatrix_psd {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : ι → E) (c : ι → ℝ) :
    0 ≤ ∑ i : ι, ∑ j : ι, c i * c j * gramMatrix v i j := by
  rw [gramMatrix_quadForm_eq_norm_sq]
  exact sq_nonneg _

/-- **`STD-18` (2×2 Gram Determinant / Real Cauchy–Schwarz Nonnegativity):**
    `0 ≤ ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫^2`. -/
theorem gramMatrix_two_by_two_det_nonneg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u v : E) :
    0 ≤ inner ℝ u u * inner ℝ v v - inner ℝ u v ^ 2 := by
  have hcs : |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
  have hsq : inner ℝ u v ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [mul_pow, ← real_inner_self_eq_norm_sq u, ← real_inner_self_eq_norm_sq v] at hsq
  linarith

/-- Specialization of Gram matrix PSD to `EuclideanSpace ℝ (Fin d)`. -/
theorem euclidean_gramMatrix_psd {d n : ℕ}
    (v : Fin n → EuclideanSpace ℝ (Fin d)) (c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * gramMatrix v i j :=
  gramMatrix_psd v c

/-! ## Section 3: Euclidean Plane `S¹` Chord Geometry & 60°-Rotation Separation (`STD-12` / `STD-15` / `STD-21`) -/

/-- Unit-circle point `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitCirclePt (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

@[simp] lemma unitCirclePt_zero (θ : ℝ) : unitCirclePt θ 0 = Real.cos θ := rfl
@[simp] lemma unitCirclePt_one (θ : ℝ) : unitCirclePt θ 1 = Real.sin θ := rfl

/-- Every point `unitCirclePt θ` lies on the unit circle `‖unitCirclePt θ‖ = 1`. -/
theorem unitCirclePt_norm_eq_one (θ : ℝ) : ‖unitCirclePt θ‖ = 1 := by
  have hsq : ‖unitCirclePt θ‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [unitCirclePt_zero, unitCirclePt_one, Real.norm_eq_abs, sq_abs, one_pow]
    exact Real.cos_sq_add_sin_sq θ
  have hnn : 0 ≤ ‖unitCirclePt θ‖ := norm_nonneg _
  nlinarith only [hsq, hnn]

/-- Squared Euclidean chord length on `S¹`:
    `dist (unitCirclePt θ) (unitCirclePt φ)^2 = 4 * sin((θ - φ) / 2)^2`. -/
theorem unitCirclePt_dist_sq (θ φ : ℝ) :
    dist (unitCirclePt θ) (unitCirclePt φ) ^ 2 = 4 * Real.sin ((θ - φ) / 2) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp only [unitCirclePt_zero, unitCirclePt_one, Real.dist_eq, sq_abs]
  have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have h2 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hsub : Real.cos (θ - φ) = Real.cos θ * Real.cos φ + Real.sin θ * Real.sin φ :=
    Real.cos_sub θ φ
  have hhalf : Real.cos (θ - φ) = 1 - 2 * Real.sin ((θ - φ) / 2) ^ 2 := by
    have h := Real.cos_two_mul' ((θ - φ) / 2)
    have h2' : 2 * ((θ - φ) / 2) = θ - φ := by ring
    rw [h2'] at h
    have hsc := Real.sin_sq_add_cos_sq ((θ - φ) / 2)
    linarith
  nlinarith only [h1, h2, hsub, hhalf]

/-- **`STD-12` (Exact `S¹` Chord Formula):**
    `dist (unitCirclePt θ) (unitCirclePt φ) = 2 * |sin ((θ - φ) / 2)|`. -/
theorem unitCirclePt_dist_eq_two_sin_half (θ φ : ℝ) :
    dist (unitCirclePt θ) (unitCirclePt φ) = 2 * |Real.sin ((θ - φ) / 2)| := by
  have hsq : dist (unitCirclePt θ) (unitCirclePt φ) ^ 2 = (2 * |Real.sin ((θ - φ) / 2)|) ^ 2 := by
    rw [unitCirclePt_dist_sq, mul_pow, sq_abs]
    ring
  have hnn1 : 0 ≤ dist (unitCirclePt θ) (unitCirclePt φ) := dist_nonneg
  have hnn2 : 0 ≤ 2 * |Real.sin ((θ - φ) / 2)| := by positivity
  nlinarith only [hsq, hnn1, hnn2]

/-- **`STD-21` (Exact 60°-Rotation Unit-Distance Separation):**
    `dist (unitCirclePt θ) (unitCirclePt (θ + π / 3)) = 1`. -/
theorem unitCirclePt_dist_pi_div_three (θ : ℝ) :
    dist (unitCirclePt θ) (unitCirclePt (θ + Real.pi / 3)) = 1 := by
  rw [unitCirclePt_dist_eq_two_sin_half]
  have hang : (θ - (θ + Real.pi / 3)) / 2 = -(Real.pi / 6) := by ring
  rw [hang, Real.sin_neg, abs_neg, Real.sin_pi_div_six]
  norm_num

/-- **`STD-12` / `STD-15` (Chord-vs-Arc Upper Bound):**
    `dist (unitCirclePt θ) (unitCirclePt φ) ≤ |θ - φ|`. -/
theorem unitCirclePt_dist_le_arc (θ φ : ℝ) :
    dist (unitCirclePt θ) (unitCirclePt φ) ≤ |θ - φ| := by
  rw [unitCirclePt_dist_eq_two_sin_half]
  have hsin : |Real.sin ((θ - φ) / 2)| ≤ |(θ - φ) / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

/-- **`STD-12` / `STD-21` (Jordan Lower Bound / Chord Separation Margin):**
    For `|θ - φ| ≤ π`, `(2 / π) * |θ - φ| ≤ dist (unitCirclePt θ) (unitCirclePt φ)`. -/
theorem unitCirclePt_dist_ge_chord_margin {θ φ : ℝ} (h : |θ - φ| ≤ Real.pi) :
    (2 / Real.pi) * |θ - φ| ≤ dist (unitCirclePt θ) (unitCirclePt φ) := by
  rw [unitCirclePt_dist_eq_two_sin_half]
  have hx0 : 0 ≤ |θ - φ| / 2 := by positivity
  have hx1 : |θ - φ| / 2 ≤ Real.pi / 2 := by linarith
  have hjordan : 2 / Real.pi * (|θ - φ| / 2) ≤ Real.sin (|θ - φ| / 2) :=
    Real.mul_le_sin hx0 hx1
  have habs_eq : Real.sin (|θ - φ| / 2) = |Real.sin ((θ - φ) / 2)| := by
    by_cases hsign : 0 ≤ θ - φ
    · rw [abs_of_nonneg hsign]
      have hnn : 0 ≤ Real.sin ((θ - φ) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by
          have := abs_of_nonneg hsign; linarith [Real.pi_pos])
      exact (abs_of_nonneg hnn).symm
    · push Not at hsign
      have hneg : |θ - φ| = -(θ - φ) := abs_of_neg hsign
      rw [hneg, neg_div, Real.sin_neg]
      have hnn : 0 ≤ Real.sin (-(θ - φ) / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      have hnonpos : Real.sin ((θ - φ) / 2) ≤ 0 := by
        have h1 : Real.sin (-(θ - φ) / 2) = -Real.sin ((θ - φ) / 2) := by
          rw [neg_div, Real.sin_neg]
        linarith
      rw [abs_of_nonpos hnonpos]
  rw [habs_eq] at hjordan
  linarith

/-! ## Section 4: Finite-Sample `L²` Cauchy–Schwarz, Triangle & Variance Identity (`STD-15`) -/

/-- **`STD-15` (Finite-Sample `L²` Cauchy–Schwarz Inequality):**
    `(∑ i : Fin N, f i * g i)^2 ≤ (∑ i : Fin N, f i^2) * (∑ i : Fin N, g i^2)`. -/
theorem fin_l2_cauchy_schwarz {N : ℕ} (f g : Fin N → ℝ) :
    (∑ i : Fin N, f i * g i) ^ 2 ≤ (∑ i : Fin N, f i ^ 2) * (∑ i : Fin N, g i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g

/-- **`STD-15` (Finite-Sample `L²` Triangle / Minkowski Inequality):**
    `√(∑ i, (f i + g i)^2) ≤ √(∑ i, f i^2) + √(∑ i, g i^2)`. -/
theorem fin_l2_triangle {N : ℕ} (f g : Fin N → ℝ) :
    Real.sqrt (∑ i : Fin N, (f i + g i) ^ 2) ≤
      Real.sqrt (∑ i : Fin N, f i ^ 2) + Real.sqrt (∑ i : Fin N, g i ^ 2) := by
  have hf_nn : 0 ≤ ∑ i : Fin N, f i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (f i))
  have hg_nn : 0 ≤ ∑ i : Fin N, g i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (g i))
  have hfg_nn : 0 ≤ ∑ i : Fin N, (f i + g i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (f i + g i))
  have hcs : ∑ i : Fin N, f i * g i ≤
      Real.sqrt (∑ i : Fin N, f i ^ 2) * Real.sqrt (∑ i : Fin N, g i ^ 2) := by
    have hsq := fin_l2_cauchy_schwarz f g
    have hrhs_sq : (Real.sqrt (∑ i : Fin N, f i ^ 2) * Real.sqrt (∑ i : Fin N, g i ^ 2)) ^ 2 =
        (∑ i : Fin N, f i ^ 2) * (∑ i : Fin N, g i ^ 2) := by
      rw [mul_pow, Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]
    have hrhs_nn : 0 ≤ Real.sqrt (∑ i : Fin N, f i ^ 2) * Real.sqrt (∑ i : Fin N, g i ^ 2) :=
      by positivity
    nlinarith only [hsq, hrhs_sq, hrhs_nn]
  have hexpand : ∑ i : Fin N, (f i + g i) ^ 2 =
      (∑ i : Fin N, f i ^ 2) + 2 * (∑ i : Fin N, f i * g i) + (∑ i : Fin N, g i ^ 2) := by
    have h1 : ∀ i : Fin N, (f i + g i) ^ 2 = f i ^ 2 + 2 * (f i * g i) + g i ^ 2 := by
      intro i; ring
    simp only [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_le : (Real.sqrt (∑ i : Fin N, (f i + g i) ^ 2)) ^ 2 ≤
      (Real.sqrt (∑ i : Fin N, f i ^ 2) + Real.sqrt (∑ i : Fin N, g i ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hfg_nn, hexpand]
    have hrhs : (Real.sqrt (∑ i : Fin N, f i ^ 2) + Real.sqrt (∑ i : Fin N, g i ^ 2)) ^ 2 =
        (∑ i : Fin N, f i ^ 2) +
          2 * (Real.sqrt (∑ i : Fin N, f i ^ 2) * Real.sqrt (∑ i : Fin N, g i ^ 2)) +
          (∑ i : Fin N, g i ^ 2) := by
      calc (Real.sqrt (∑ i : Fin N, f i ^ 2) + Real.sqrt (∑ i : Fin N, g i ^ 2)) ^ 2
          = Real.sqrt (∑ i : Fin N, f i ^ 2) ^ 2 +
              2 * (Real.sqrt (∑ i : Fin N, f i ^ 2) * Real.sqrt (∑ i : Fin N, g i ^ 2)) +
              Real.sqrt (∑ i : Fin N, g i ^ 2) ^ 2 := by ring
        _ = (∑ i : Fin N, f i ^ 2) +
              2 * (Real.sqrt (∑ i : Fin N, f i ^ 2) * Real.sqrt (∑ i : Fin N, g i ^ 2)) +
              (∑ i : Fin N, g i ^ 2) := by rw [Real.sq_sqrt hf_nn, Real.sq_sqrt hg_nn]
    rw [hrhs]
    linarith
  have hnn1 : 0 ≤ Real.sqrt (∑ i : Fin N, (f i + g i) ^ 2) := Real.sqrt_nonneg _
  have hnn2 : 0 ≤ Real.sqrt (∑ i : Fin N, f i ^ 2) + Real.sqrt (∑ i : Fin N, g i ^ 2) :=
    by positivity
  nlinarith only [hsq_le, hnn1, hnn2]

/-- **`STD-15` (Finite-Sample `L²` Variance Identity):**
    For `0 < N` and empirical mean `μ = (1 / N) * ∑ i, f i`,
    `(1 / N) * ∑ i, (f i - μ)^2 = (1 / N) * ∑ i, f i^2 - μ^2`. -/
theorem fin_l2_variance_identity {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    let μ := (1 / (N : ℝ)) * ∑ i : Fin N, f i
    (1 / (N : ℝ)) * ∑ i : Fin N, (f i - μ) ^ 2 =
      (1 / (N : ℝ)) * ∑ i : Fin N, f i ^ 2 - μ ^ 2 := by
  intro μ
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hsum_f : ∑ i : Fin N, f i = (N : ℝ) * μ := by
    simp only [μ]
    field_simp [hNR]
  have hexpand : ∑ i : Fin N, (f i - μ) ^ 2 =
      (∑ i : Fin N, f i ^ 2) - 2 * μ * (∑ i : Fin N, f i) + (N : ℝ) * μ ^ 2 := by
    have h1 : ∀ i : Fin N, (f i - μ) ^ 2 = f i ^ 2 - 2 * μ * f i + μ ^ 2 := by
      intro i; ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hexpand, hsum_f]
  field_simp [hNR]
  ring

end ProtocolC.FourierAndPlaneGeometrySTD
