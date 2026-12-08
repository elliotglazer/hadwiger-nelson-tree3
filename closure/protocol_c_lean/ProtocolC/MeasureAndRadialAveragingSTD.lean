import ProtocolC.StandardMathlibStatement
import ProtocolC.E11GeometricFoundations
import ProtocolC.FourierAndPlaneGeometrySTD

/-!
# Protocol C — Measure, Correlation & Radial Averaging Standard Theorems (`STD-13/14/19/20/22/23`)

Kernel-verifies the Hadwiger–Nelson 5-color density/correlation foundations,
weighted Jensen/Cauchy–Schwarz inequalities, unit-shift zero-correlation &
60° equilateral triangle exclusion, universal rotated/translated Moser-spindle
embeddings on `ℝ²`, and quantitative Lipschitz discretization / periodic
Riemann-sum bounds in Lean 4 + Mathlib with ZERO `sorry`, ZERO `native_decide`,
and ONLY `[propext, Classical.choice, Quot.sound]`:

1. **Weighted Jensen, `L¹ ≤ L²`, & Exact `k`-Color Density Floor (`STD-20` / `STD-23`):**
   * `weighted_jensen_sq`: `(∑ w_i x_i)^2 ≤ (∑ w_i) * (∑ w_i x_i^2)`
   * `color_density_sum_sq_ge_inv`: `1 / k ≤ ∑ p_c^2`
   * `five_color_density_sum_sq_ge_one_fifth`: `1 / 5 ≤ ∑_{c : Fin 5} p_c^2`
   * `weighted_average_le_max`: probabilistic-method first-moment witness extraction
   * `five_color_max_density_ge_one_fifth`: `∃ c : Fin 5, 1 / 5 ≤ p c`
2. **Proper Coloring Unit-Shift Zero-Correlation & 60° Triangle Exclusion (`B2` / `C1` / `E8`):**
   * `proper_coloring_unit_shift_ne`: `c (x + unitCirclePt θ) ≠ c x`
   * `proper_coloring_unit_shift_indicator_zero`: pointwise monochromatic indicator product sum `= 0`
   * `proper_coloring_equilateral_three_distinct`: `x`, `x + e^{iθ}`, `x + e^{i(θ + π/3)}` receive
     3 pairwise distinct colors under any proper `k`-coloring
3. **Universal Rotated & Translated Moser-Spindle Family on `ℝ²` (`E11`):**
   * `rotated_translated_moser_embedding`: for every `x : EuclideanSpace ℝ (Fin 2)` and `θ : ℝ`,
     explicit injective `φ : Fin 7 → EuclideanSpace ℝ (Fin 2)` with `φ 0 = x`,
     `φ 1 = x + unitCirclePt θ`, preserving all 11 Moser-spindle unit-distance edges
   * `no_three_coloring_on_any_rotated_moser`: induced subgraph has `IsEmpty (G.Coloring (Fin 3))`,
     `Nonempty (G.Coloring (Fin 4))`, and `G.chromaticNumber = 4`
4. **Quantitative Lipschitz Discretization & Periodic Riemann-Sum Invariance (`STD-13/14/19/22`):**
   * `lipschitz_interval_approx`, `lipschitz_riemann_sum_diff_le`,
     `periodic_riemann_sum_shift_eq`, `periodic_left_eq_right_riemannSum`
-/

namespace ProtocolC.MeasureAndRadialAveragingSTD

open ProtocolC.StandardMathlibStatement
open ProtocolC.E11GeometricFoundations
open ProtocolC.FourierAndPlaneGeometrySTD

/-! ## Section 1: Weighted Jensen, `L¹ ≤ L²`, & Exact `k`-Color Density Floor (`STD-20` / `STD-23`) -/

/-- **`STD-20` (Weighted Discrete Jensen / Cauchy–Schwarz Inequality):**
    For nonnegative weights `w : Fin N → ℝ` and any `x : Fin N → ℝ`,
    `(∑ i, w i * x i)^2 ≤ (∑ i, w i) * (∑ i, w i * (x i)^2)`. -/
theorem weighted_jensen_sq {N : ℕ} (w x : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i : Fin N, w i * x i) ^ 2 ≤ (∑ i : Fin N, w i) * (∑ i : Fin N, w i * x i ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
    (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * x i)
  have hlhs : ∑ i : Fin N, Real.sqrt (w i) * (Real.sqrt (w i) * x i) =
      ∑ i : Fin N, w i * x i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have hrhs1 : ∑ i : Fin N, Real.sqrt (w i) ^ 2 = ∑ i : Fin N, w i := by
    apply Finset.sum_congr rfl
    intro i _
    exact Real.sq_sqrt (hw i)
  have hrhs2 : ∑ i : Fin N, (Real.sqrt (w i) * x i) ^ 2 = ∑ i : Fin N, w i * x i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hw i)]
  rwa [hlhs, hrhs1, hrhs2] at h

/-- **`STD-23` (General `k`-Color Density Sum-of-Squares Floor):**
    If `∑ c : Fin k, p c = 1` (`k ≥ 1`), then `1 / k ≤ ∑ c, (p c)^2`. -/
theorem color_density_sum_sq_ge_inv {k : ℕ} (hk : 0 < k) (p : Fin k → ℝ)
    (hsum : ∑ c : Fin k, p c = 1) :
    1 / (k : ℝ) ≤ ∑ c : Fin k, p c ^ 2 := by
  have hj := weighted_jensen_sq (fun _ : Fin k => (1 : ℝ)) p (fun _ => by norm_num)
  simp only [one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, hsum, one_pow] at hj
  rw [div_le_iff₀ (Nat.cast_pos.mpr hk)]
  linarith

/-- **`STD-23` (5-Color Density Sum-of-Squares Floor):**
    If `∑ c : Fin 5, p c = 1`, then `1 / 5 ≤ ∑ c, (p c)^2`. -/
theorem five_color_density_sum_sq_ge_one_fifth (p : Fin 5 → ℝ)
    (hsum : ∑ c : Fin 5, p c = 1) :
    (1 / 5 : ℝ) ≤ ∑ c : Fin 5, p c ^ 2 := by
  simpa using color_density_sum_sq_ge_inv (by omega : 0 < 5) p hsum

/-- **`STD-20` (Probabilistic-Method First-Moment Witness Extraction):**
    For nonnegative weights `w : Fin N → ℝ` with `∑ i, w i > 0` and any `f : Fin N → ℝ`,
    there exists `i : Fin N` achieving at least the weighted average `(∑ w j * f j) / (∑ w j)`. -/
theorem weighted_average_le_max {N : ℕ} (w f : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hpos : 0 < ∑ i : Fin N, w i) :
    ∃ i : Fin N, (∑ j : Fin N, w j * f j) / (∑ j : Fin N, w j) ≤ f i := by
  by_contra h
  push Not at h
  set μ : ℝ := (∑ j : Fin N, w j * f j) / (∑ j : Fin N, w j)
  have hex : ∃ i0 : Fin N, 0 < w i0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : Fin N, w i = 0 :=
      Finset.sum_eq_zero (fun i _ => le_antisymm (hall i) (hw i))
    linarith
  rcases hex with ⟨i0, hi0⟩
  have hlt : ∑ j : Fin N, w j * f j < ∑ j : Fin N, w j * μ := by
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (le_of_lt (h j)) (hw j)
    · exact ⟨i0, Finset.mem_univ i0, mul_lt_mul_of_pos_left (h i0) hi0⟩
  rw [← Finset.sum_mul] at hlt
  have hmul : (∑ j : Fin N, w j) * μ = ∑ j : Fin N, w j * f j := by
    simp only [μ]
    field_simp [ne_of_gt hpos]
  linarith

/-- **`STD-23` (5-Color Pigeonhole Density Floor):**
    If `∑ c : Fin 5, p c = 1`, then there exists a color `c : Fin 5` with `1 / 5 ≤ p c`. -/
theorem five_color_max_density_ge_one_fifth (p : Fin 5 → ℝ)
    (hsum : ∑ c : Fin 5, p c = 1) :
    ∃ c : Fin 5, (1 / 5 : ℝ) ≤ p c := by
  have hpos : (0 : ℝ) < ∑ _c : Fin 5, (1 : ℝ) := by norm_num
  obtain ⟨c, hc⟩ := weighted_average_le_max (fun _ : Fin 5 => (1 : ℝ)) p (fun _ => by norm_num) hpos
  simp only [one_mul, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hc
  exact ⟨c, by norm_num at hc ⊢; exact hc⟩

/-! ## Section 2: Proper Coloring Unit-Shift Zero-Correlation & 60° Triangle Exclusion (`B2` / `C1` / `E8`) -/

/-- Every unit-circle shift `x ↦ x + unitCirclePt θ` is adjacent to `x` in `euclideanUnitDistGraph`. -/
lemma adj_add_unitCirclePt (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    euclideanUnitDistGraph.Adj (x + unitCirclePt θ) x := by
  change dist (x + unitCirclePt θ) x = 1
  rw [dist_eq_norm, add_sub_cancel_left]
  exact unitCirclePt_norm_eq_one θ

/-- **`B2` / `C1` (Proper Coloring Unit-Shift Exclusion):**
    Under any proper `k`-coloring `c` of `euclideanUnitDistGraph`,
    `c (x + unitCirclePt θ) ≠ c x` for every `x ∈ ℝ²` and `θ ∈ ℝ`. -/
theorem proper_coloring_unit_shift_ne {k : ℕ}
    (c : euclideanUnitDistGraph.Coloring (Fin k))
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    c (x + unitCirclePt θ) ≠ c x :=
  c.valid (adj_add_unitCirclePt x θ)

/-- **`B2` / `C1` (Pointwise Unit-Shift Zero-Correlation):**
    For any proper `k`-coloring `c` of `euclideanUnitDistGraph`, the monochromatic
    indicator product sum at shift `unitCirclePt θ` vanishes identically. -/
theorem proper_coloring_unit_shift_indicator_zero {k : ℕ}
    (c : euclideanUnitDistGraph.Coloring (Fin k))
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ∑ a : Fin k,
      (if c x = a then (1 : ℝ) else 0) *
      (if c (x + unitCirclePt θ) = a then (1 : ℝ) else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro a _
  by_cases hx : c x = a
  · have hne : c (x + unitCirclePt θ) ≠ a := by
      rw [← hx]
      exact proper_coloring_unit_shift_ne c x θ
    simp [hx, hne]
  · simp [hx]

/-- **`E8` (60° Equilateral Triangle 3-Color Distinctness):**
    For every `x ∈ ℝ²` and `θ ∈ ℝ`, the three vertices `x`, `x + unitCirclePt θ`,
    and `x + unitCirclePt (θ + π / 3)` receive pairwise distinct colors under any
    proper `k`-coloring of `euclideanUnitDistGraph`. -/
theorem proper_coloring_equilateral_three_distinct {k : ℕ}
    (c : euclideanUnitDistGraph.Coloring (Fin k))
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    c x ≠ c (x + unitCirclePt θ) ∧
    c x ≠ c (x + unitCirclePt (θ + Real.pi / 3)) ∧
    c (x + unitCirclePt θ) ≠ c (x + unitCirclePt (θ + Real.pi / 3)) := by
  refine ⟨(proper_coloring_unit_shift_ne c x θ).symm,
    (proper_coloring_unit_shift_ne c x (θ + Real.pi / 3)).symm, ?_⟩
  apply c.valid
  change dist (x + unitCirclePt θ) (x + unitCirclePt (θ + Real.pi / 3)) = 1
  rw [dist_add_left]
  exact unitCirclePt_dist_pi_div_three θ

/-! ## Section 3: Universal Rotated & Translated Moser-Spindle Family on `ℝ²` (`E11`) -/

/-- Exact unit vector `(u, v) = moserCoord 1` used to align the Moser spindle to the x-axis. -/
private noncomputable def moserU : ℝ := (3 * Real.sqrt 11 - Real.sqrt 3) / 12
private noncomputable def moserV : ℝ := (3 + Real.sqrt 3 * Real.sqrt 11) / 12

private lemma moserUV_unit : moserU ^ 2 + moserV ^ 2 = 1 := by
  unfold moserU moserV
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  nlinarith

private noncomputable def alignMoser (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toEuclidean (moserU * z 0 + moserV * z 1, -moserV * z 0 + moserU * z 1)

private noncomputable def unalignMoser (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  toEuclidean (moserU * z 0 - moserV * z 1, moserV * z 0 + moserU * z 1)

private lemma dist_alignMoser (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    dist (alignMoser z₁) (alignMoser z₂) = dist z₁ z₂ := by
  have hsq : dist (alignMoser z₁) (alignMoser z₂) ^ 2 = dist z₁ z₂ ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [alignMoser, toEuclidean_zero, toEuclidean_one, Real.dist_eq, sq_abs]
    linear_combination ((z₁ 0 - z₂ 0) ^ 2 + (z₁ 1 - z₂ 1) ^ 2) * moserUV_unit
  have h1 : 0 ≤ dist (alignMoser z₁) (alignMoser z₂) := dist_nonneg
  have h2 : 0 ≤ dist z₁ z₂ := dist_nonneg
  nlinarith only [hsq, h1, h2]

private lemma euclid2_ext {z₁ z₂ : EuclideanSpace ℝ (Fin 2)}
    (h0 : z₁ 0 = z₂ 0) (h1 : z₁ 1 = z₂ 1) : z₁ = z₂ := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private noncomputable def alignMoserIso :
    euclideanUnitDistGraph ≃g euclideanUnitDistGraph where
  toFun := alignMoser
  invFun := unalignMoser
  left_inv z := by
    apply euclid2_ext
    · simp only [alignMoser, unalignMoser, toEuclidean_zero, toEuclidean_one]
      linear_combination z 0 * moserUV_unit
    · simp only [alignMoser, unalignMoser, toEuclidean_zero, toEuclidean_one]
      linear_combination z 1 * moserUV_unit
  right_inv z := by
    apply euclid2_ext
    · simp only [alignMoser, unalignMoser, toEuclidean_zero, toEuclidean_one]
      linear_combination z 0 * moserUV_unit
    · simp only [alignMoser, unalignMoser, toEuclidean_zero, toEuclidean_one]
      linear_combination z 1 * moserUV_unit
  map_rel_iff' := by
    intro z₁ z₂
    change dist (alignMoser z₁) (alignMoser z₂) = 1 ↔ dist z₁ z₂ = 1
    rw [dist_alignMoser]

/-- Rigid motion automorphism mapping `moserVert 0 = 0 ↦ x` and `moserVert 1 ↦ x + unitCirclePt θ`. -/
noncomputable def moserMotionIso (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    euclideanUnitDistGraph ≃g euclideanUnitDistGraph :=
  (alignMoserIso.trans (planeRotateIso θ)).trans (planeTranslateIso x)

/-- The 7-vertex Moser spindle anchored at `x` with first edge along `unitCirclePt θ`. -/
noncomputable def rotatedMoserVert (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) (i : Fin 7) :
    EuclideanSpace ℝ (Fin 2) :=
  moserMotionIso x θ (moserVert i)

/-- The 7-element Finset of the rotated & translated Moser spindle anchored at `(x, θ)`. -/
noncomputable def rotatedMoserFinset (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image (rotatedMoserVert x θ)

private lemma moser_unit_edge_of_sq {i j : Fin 7}
    (hsq : ((moserCoord i).1 - (moserCoord j).1) ^ 2 +
           ((moserCoord i).2 - (moserCoord j).2) ^ 2 = 1) :
    euclideanUnitDistGraph.Adj (moserVert i) (moserVert j) := by
  refine (euclideanUnitDistGraph_adj_iff (moserCoord i) (moserCoord j)).mpr ⟨?_, hsq⟩
  intro heq; rw [heq] at hsq; norm_num at hsq

/-- **`E11` (Universal Rotated & Translated Moser-Spindle Embedding on `ℝ²`):**
    For EVERY basepoint `x ∈ ℝ²` and EVERY angle `θ ∈ ℝ`, `φ := rotatedMoserVert x θ`
    is an injective 7-vertex embedding into `EuclideanSpace ℝ (Fin 2)` with `φ 0 = x`,
    `φ 1 = x + unitCirclePt θ`, and all 11 Moser-spindle edges at exact unit distance. -/
theorem rotated_translated_moser_embedding (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    let φ := rotatedMoserVert x θ
    Function.Injective φ ∧
    φ 0 = x ∧
    φ 1 = x + unitCirclePt θ ∧
    euclideanUnitDistGraph.Adj (φ 0) (φ 1) ∧
    euclideanUnitDistGraph.Adj (φ 0) (φ 2) ∧
    euclideanUnitDistGraph.Adj (φ 1) (φ 2) ∧
    euclideanUnitDistGraph.Adj (φ 1) (φ 3) ∧
    euclideanUnitDistGraph.Adj (φ 2) (φ 3) ∧
    euclideanUnitDistGraph.Adj (φ 0) (φ 4) ∧
    euclideanUnitDistGraph.Adj (φ 0) (φ 5) ∧
    euclideanUnitDistGraph.Adj (φ 4) (φ 5) ∧
    euclideanUnitDistGraph.Adj (φ 4) (φ 6) ∧
    euclideanUnitDistGraph.Adj (φ 5) (φ 6) ∧
    euclideanUnitDistGraph.Adj (φ 3) (φ 6) := by
  intro φ
  have hinj : Function.Injective φ := (moserMotionIso x θ).injective.comp moserVert_injective
  have h0 : φ 0 = x := by
    ext i
    fin_cases i
    · simp [φ, rotatedMoserVert, moserMotionIso, planeTranslateIso, planeTranslate,
        planeRotateIso, planeRotate, alignMoserIso, alignMoser, moserVert, moserCoord]
    · simp [φ, rotatedMoserVert, moserMotionIso, planeTranslateIso, planeTranslate,
        planeRotateIso, planeRotate, alignMoserIso, alignMoser, moserVert, moserCoord]
  have h1 : φ 1 = x + unitCirclePt θ := by
    have halign1 : alignMoser (moserVert 1) = toEuclidean (1, 0) := by
      ext i
      fin_cases i
      · simp only [alignMoser, moserVert, moserCoord, toEuclidean_zero, toEuclidean_one]
        change moserU * moserU + moserV * moserV = 1
        linear_combination moserUV_unit
      · simp only [alignMoser, moserVert, moserCoord, toEuclidean_zero, toEuclidean_one]
        change -moserV * moserU + moserU * moserV = 0
        ring
    have hrot1 : planeRotate θ (toEuclidean (1, 0)) = unitCirclePt θ := by
      ext i
      fin_cases i
      · simp [planeRotate, unitCirclePt]
      · simp [planeRotate, unitCirclePt]
    change planeTranslate x (planeRotate θ (alignMoser (moserVert 1))) = x + unitCirclePt θ
    rw [halign1, hrot1]
    simp [planeTranslate, add_comm]
  have hmap : ∀ {i j : Fin 7},
      euclideanUnitDistGraph.Adj (moserVert i) (moserVert j) →
      euclideanUnitDistGraph.Adj (φ i) (φ j) := fun h => (moserMotionIso x θ).map_rel_iff.mpr h
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  refine ⟨hinj, h0, h1,
    hmap (moser_unit_edge_of_sq (by simp only [moserCoord]; nlinarith)),
    hmap (moser_unit_edge_of_sq (by simp only [moserCoord]; nlinarith)),
    hmap (moser_unit_edge_of_sq (by simp only [moserCoord]; nlinarith)),
    hmap (moser_unit_edge_of_sq (by simp only [moserCoord]; nlinarith)),
    hmap (moser_unit_edge_of_sq (by simp only [moserCoord]; nlinarith)),
    hmap (moser_unit_edge_of_sq (by simp only [moserCoord]; nlinarith)),
    hmap (moser_unit_edge_of_sq (by simp only [moserCoord]; nlinarith)),
    hmap (moser_unit_edge_of_sq (by simp only [moserCoord]; nlinarith)),
    hmap (moser_unit_edge_of_sq (by simp only [moserCoord]; nlinarith)),
    hmap (moser_unit_edge_of_sq (by simp only [moserCoord]; nlinarith)),
    hmap (moser_unit_edge_of_sq (by simp only [moserCoord]; norm_num))⟩

/-- **`E11` (No 3-Coloring on Any Rotated & Translated Moser Spindle):**
    For every `(x, θ)`, the induced subgraph of `euclideanUnitDistGraph` on
    `rotatedMoserFinset x θ` has exact cardinality `7`, admits NO proper 3-coloring,
    admits a proper 4-coloring, and has exact Mathlib `chromaticNumber = 4`. -/
theorem no_three_coloring_on_any_rotated_moser (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    let E := rotatedMoserFinset x θ
    let G := euclideanUnitDistGraph.induce (E : Set (EuclideanSpace ℝ (Fin 2)))
    E.card = 7 ∧
    IsEmpty (G.Coloring (Fin 3)) ∧
    Nonempty (G.Coloring (Fin 4)) ∧
    G.chromaticNumber = 4 := by
  intro E G
  have hEq : E = moserFinset.image (moserMotionIso x θ) := by
    unfold E rotatedMoserFinset rotatedMoserVert moserFinset
    rw [Finset.image_image]
    rfl
  have hcard : E.card = 7 := by
    rw [hEq, Finset.card_image_of_injective _ (moserMotionIso x θ).injective, moserFinset_card]
  have hchi : G.chromaticNumber = 4 := by
    have h1 := chromaticNumber_induce_finset_image (moserMotionIso x θ) moserFinset
    rw [← hEq] at h1
    exact h1.trans moserGraph_chromaticNumber_eq_four
  have hpair := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := G) (n := 3)).mp
    (by simpa using hchi)
  exact ⟨hcard, not_nonempty_iff.mp hpair.2, hpair.1, hchi⟩

/-! ## Section 4: Quantitative Lipschitz Discretization & Periodic Riemann Sums (`STD-13/14/19/22`) -/

/-- **`STD-13` / `STD-19` (Uniform Grid Approximation of Lipschitz Functions):**
    For any `L`-Lipschitz `f : ℝ → ℝ` on `[a, b]` (`a ≤ b`, `N ≥ 1`), every `t ∈ [a, b]`
    is within `L * (b - a) / N` of a uniform left-grid sample `a + i * (b - a) / N`. -/
theorem lipschitz_interval_approx {f : ℝ → ℝ} {L a b : ℝ} {N : ℕ}
    (hN : 0 < N) (hab : a ≤ b) (hL : 0 ≤ L)
    (hlip : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|)
    {t : ℝ} (hta : a ≤ t) (htb : t ≤ b) :
    ∃ i : Fin N, |f t - f (a + (i.val : ℝ) * ((b - a) / (N : ℝ)))| ≤ L * (b - a) / (N : ℝ) := by
  by_cases heq : a = b
  · subst heq
    have hta' : t = a := le_antisymm htb hta
    subst hta'
    refine ⟨⟨0, hN⟩, ?_⟩
    simp
  · have hlt : a < b := lt_of_le_of_ne hab heq
    set h : ℝ := (b - a) / (N : ℝ)
    have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hNR
    set u : ℝ := (t - a) / h
    have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hta) (le_of_lt hh_pos)
    have huN : u ≤ (N : ℝ) := by
      simp only [u, h]
      rw [div_le_iff₀ hh_pos]
      have hNh : (N : ℝ) * ((b - a) / (N : ℝ)) = b - a := mul_div_cancel₀ _ (ne_of_gt hNR)
      linarith
    set k : ℕ := min (N - 1) (Nat.floor u)
    have hk_lt : k < N := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hN (by omega))
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    have hdist : |t - (a + (k : ℝ) * h)| ≤ h := by
      by_cases hfl : Nat.floor u ≤ N - 1
      · have hk_eq : k = Nat.floor u := min_eq_right hfl
        rw [hk_eq]
        have hlo : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu0
        have hhi : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
        have h1 : (Nat.floor u : ℝ) * h ≤ t - a := by
          have := (le_div_iff₀ hh_pos).mp hlo
          linarith
        have h2 : t - a < ((Nat.floor u : ℝ) + 1) * h := by
          have := (div_lt_iff₀ hh_pos).mp hhi
          linarith
        rw [abs_le]
        constructor <;> linarith
      · push Not at hfl
        have hk_eq : k = N - 1 := min_eq_left (le_of_lt hfl)
        rw [hk_eq]
        have hN_le_fl : N ≤ Nat.floor u := by omega
        have hN_le_u : (N : ℝ) ≤ u := le_trans (by exact_mod_cast hN_le_fl) (Nat.floor_le hu0)
        have hu_eq : u = (N : ℝ) := le_antisymm huN hN_le_u
        have htb_eq : t = b := by
          have h1 : t - a = (N : ℝ) * h := by
            have := (div_eq_iff (ne_of_gt hh_pos)).mp hu_eq
            exact this
          have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ (ne_of_gt hNR)
          linarith
        rw [htb_eq, Nat.cast_sub (Nat.succ_le_of_lt hN), Nat.cast_one]
        have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ (ne_of_gt hNR)
        have heq_h : b - (a + ((N : ℝ) - 1) * h) = h := by linarith
        rw [heq_h, abs_of_pos hh_pos]
    calc |f t - f (a + (k : ℝ) * h)|
        ≤ L * |t - (a + (k : ℝ) * h)| := hlip _ _
      _ ≤ L * h := mul_le_mul_of_nonneg_left hdist hL
      _ = L * (b - a) / (N : ℝ) := by simp only [h]; ring

/-- Uniform `N`-point left Riemann sum of `f` on `[a, b]`. -/
noncomputable def leftRiemannSum (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ((b - a) / (N : ℝ)) * ∑ i : Fin N, f (a + (i.val : ℝ) * ((b - a) / (N : ℝ)))

/-- Uniform `N`-point right Riemann sum of `f` on `[a, b]`. -/
noncomputable def rightRiemannSum (f : ℝ → ℝ) (a b : ℝ) (N : ℕ) : ℝ :=
  ((b - a) / (N : ℝ)) * ∑ i : Fin N, f (a + ((i.val + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ)))

/-- **`STD-14` / `STD-22` (Lipschitz Left-vs-Right Riemann Sum Bound):**
    For any `L`-Lipschitz `f : ℝ → ℝ`, `a ≤ b`, and `N ≥ 1`,
    `|rightRiemannSum f a b N - leftRiemannSum f a b N| ≤ L * (b - a)^2 / N`. -/
theorem lipschitz_riemann_sum_diff_le {f : ℝ → ℝ} {L a b : ℝ} {N : ℕ}
    (hN : 0 < N) (hab : a ≤ b) (_hL : 0 ≤ L)
    (hlip : ∀ x y : ℝ, |f x - f y| ≤ L * |x - y|) :
    |rightRiemannSum f a b N - leftRiemannSum f a b N| ≤ L * (b - a) ^ 2 / (N : ℝ) := by
  unfold rightRiemannSum leftRiemannSum
  set h : ℝ := (b - a) / (N : ℝ)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) (le_of_lt hNR)
  rw [← mul_sub, abs_mul, abs_of_nonneg hh_nn, ← Finset.sum_sub_distrib]
  have hsum_le : |∑ i : Fin N, (f (a + ((i.val + 1 : ℕ) : ℝ) * h) - f (a + (i.val : ℝ) * h))| ≤
      (N : ℝ) * (L * h) := by
    calc |∑ i : Fin N, (f (a + ((i.val + 1 : ℕ) : ℝ) * h) - f (a + (i.val : ℝ) * h))|
        ≤ ∑ i : Fin N, |f (a + ((i.val + 1 : ℕ) : ℝ) * h) - f (a + (i.val : ℝ) * h)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, (L * h) := by
          apply Finset.sum_le_sum
          intro i _
          have hdiff : (a + ((i.val + 1 : ℕ) : ℝ) * h) - (a + (i.val : ℝ) * h) = h := by
            push_cast; ring
          calc |f (a + ((i.val + 1 : ℕ) : ℝ) * h) - f (a + (i.val : ℝ) * h)|
              ≤ L * |(a + ((i.val + 1 : ℕ) : ℝ) * h) - (a + (i.val : ℝ) * h)| := hlip _ _
            _ = L * h := by rw [hdiff, abs_of_nonneg hh_nn]
      _ = (N : ℝ) * (L * h) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc h * |∑ i : Fin N, (f (a + ((i.val + 1 : ℕ) : ℝ) * h) - f (a + (i.val : ℝ) * h))|
      ≤ h * ((N : ℝ) * (L * h)) := mul_le_mul_of_nonneg_left hsum_le hh_nn
    _ = L * (b - a) ^ 2 / (N : ℝ) := by
        simp only [h]
        field_simp [ne_of_gt hNR]

private lemma periodic_add_nat_mul {f : ℝ → ℝ} {P : ℝ}
    (hper : ∀ t : ℝ, f (t + P) = f t) (q : ℕ) (t : ℝ) :
    f (t + (q : ℝ) * P) = f t := by
  induction q generalizing t with
  | zero => simp
  | succ q ih =>
      have heq : t + ((q + 1 : ℕ) : ℝ) * P = (t + (q : ℝ) * P) + P := by
        push_cast; ring
      rw [heq, hper, ih]

/-- **`STD-14` / `STD-22` (Exact Periodic Riemann-Sum Shift Invariance):**
    For any `P`-periodic function `f`, `N ≥ 1`, and integer shift `m : ℕ`, shifting the
    uniform `N`-point grid on `[a, a + P]` by `m` grid steps leaves the sum invariant. -/
theorem periodic_riemann_sum_shift_eq {f : ℝ → ℝ} {P : ℝ} {N : ℕ}
    (hN : 0 < N) (hper : ∀ t : ℝ, f (t + P) = f t) (a : ℝ) (m : ℕ) :
    ∑ i : Fin N, f (a + (((i.val + m : ℕ) : ℝ) * (P / (N : ℝ)))) =
      ∑ i : Fin N, f (a + (i.val : ℝ) * (P / (N : ℝ))) := by
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  have hm := Nat.mod_lt m hN
  let e : Fin N ≃ Fin N :=
    { toFun := fun i => ⟨(i.val + m) % N, Nat.mod_lt _ hN⟩
      invFun := fun j => ⟨(j.val + (N - m % N)) % N, Nat.mod_lt _ hN⟩
      left_inv := fun i => by
        apply Fin.ext
        dsimp only
        have hi := i.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hstep : (i.val + m + (N - m % N)) % N = (i.val + m % N + (N - m % N)) % N := by
          rw [Nat.add_mod (i.val + m), Nat.add_mod i.val m, Nat.add_mod (i.val + m % N),
            Nat.add_mod i.val (m % N), Nat.mod_mod]
        have heq : i.val + m % N + (N - m % N) = i.val + N := by omega
        rw [hstep, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      right_inv := fun j => by
        apply Fin.ext
        dsimp only
        have hj := j.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have hstep : (j.val + (N - m % N) + m) % N = (j.val + (N - m % N) + m % N) % N := by
          rw [Nat.add_mod (j.val + (N - m % N)) m, Nat.add_mod (j.val + (N - m % N)) (m % N),
            Nat.mod_mod]
        have heq : j.val + (N - m % N) + m % N = j.val + N := by omega
        rw [hstep, heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj] }
  rw [← Equiv.sum_comp e (fun j : Fin N => f (a + (j.val : ℝ) * (P / (N : ℝ))))]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [e, Equiv.coe_fn_mk]
  have hdiv : i.val + m = (i.val + m) % N + N * ((i.val + m) / N) := by
    have := Nat.div_add_mod (i.val + m) N
    omega
  have harg : a + ((i.val + m : ℕ) : ℝ) * (P / (N : ℝ)) =
      (a + (((i.val + m) % N : ℕ) : ℝ) * (P / (N : ℝ))) +
        (((i.val + m) / N : ℕ) : ℝ) * P := by
    conv_lhs => rw [hdiv]
    push_cast
    field_simp [hNR]
    ring
  rw [harg]
  exact periodic_add_nat_mul hper ((i.val + m) / N) _

/-- For any `P`-periodic function `f`, left and right uniform `N`-point Riemann sums on
    `[a, a + P]` coincide identically. -/
theorem periodic_left_eq_right_riemannSum {f : ℝ → ℝ} {P : ℝ} {N : ℕ}
    (hN : 0 < N) (hper : ∀ t : ℝ, f (t + P) = f t) (a : ℝ) :
    rightRiemannSum f a (a + P) N = leftRiemannSum f a (a + P) N := by
  unfold rightRiemannSum leftRiemannSum
  have hsub : a + P - a = P := by ring
  rw [hsub]
  congr 1
  exact periodic_riemann_sum_shift_eq hN hper a 1

end ProtocolC.MeasureAndRadialAveragingSTD
