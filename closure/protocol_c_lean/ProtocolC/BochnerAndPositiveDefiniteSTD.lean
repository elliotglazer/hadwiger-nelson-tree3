import ProtocolC.StandardMathlibStatement
import ProtocolC.SpectralBesselAndCircleAverageSTD
import ProtocolC.FourierAndPlaneGeometrySTD

/-!
# Protocol C — Bochner Positive-Definite Kernels & Delsarte / Lovász-Theta Chromatic Bounds

Kernel-verifies Bochner positive-definite kernels on `EuclideanSpace ℝ (Fin 2)`,
positive-definiteness of discrete circle averages `circleAvg N` and their radial mixtures,
Schur product closure of cosine kernels, and the Bochner / Delsarte independent-set and
chromatic-number lower-bound engine on `ℝ²` (`B4` / `C1–C9`) in Lean 4 + Mathlib with
ZERO `sorry`, ZERO `native_decide`, and ONLY `[propext, Classical.choice, Quot.sound]`:

1. **Positive-Definite Kernels on `EuclideanSpace ℝ (Fin 2)`:**
   * `IsPositiveDefinite`
   * `isPositiveDefinite_zero_nonneg`, `isPositiveDefinite_add`,
     `isPositiveDefinite_smul`, `isPositiveDefinite_finset_sum`,
     `isPositiveDefinite_scale`, `isPositiveDefinite_abs_le_zero`
2. **Bochner Elementary, Schur Product & Circle-Average Positive Definiteness:**
   * `cos_inner_quadForm_eq_sum_sq`, `cos_inner_isPositiveDefinite`
   * `circleAvg_isPositiveDefinite`, `radial_cos_mix_isPositiveDefinite`
   * `bochner_schur_product_cos`
3. **Bochner / Delsarte Independence & Chromatic Lower-Bound Engine on `ℝ²`:**
   * `isPositiveDefinite_finset_quadForm`
   * `bochner_indep_set_bound` (`|I| ≤ 1 + K 0 / m`)
   * `bochner_color_partition_sum_nonneg`
   * `bochner_proper_coloring_intra_class_nonadj`
   * `bochner_chromatic_lower_bound` (`n / (1 + K 0 / m) ≤ k`)
   * `bochner_not_k_colorable_of_bound`
-/

namespace ProtocolC.BochnerAndPositiveDefiniteSTD

open ProtocolC.StandardMathlibStatement
open ProtocolC.FourierAndPlaneGeometrySTD
open ProtocolC.SpectralBesselAndCircleAverageSTD
open scoped InnerProductSpace

/-! ## Section 1: Positive-Definite Kernels on `EuclideanSpace ℝ (Fin 2)` (`B4` / `C1–C9`) -/

/-- A kernel `K : ℝ² → ℝ` is positive definite (in Bochner's sense) if every finite
    quadratic form `∑_{i,j} c_i c_j K(x_i - x_j)` is nonnegative. -/
def IsPositiveDefinite (K : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin 2)) (c : Fin n → ℝ),
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i - x j)

/-- Every positive-definite kernel satisfies `0 ≤ K 0`. -/
theorem isPositiveDefinite_zero_nonneg {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK : IsPositiveDefinite K) : 0 ≤ K 0 := by
  have h1 := hK 1 (fun _ => 0) (fun _ => 1)
  simpa using h1

/-- Positive-definite kernels are closed under pointwise addition. -/
theorem isPositiveDefinite_add {K₁ K₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h1 : IsPositiveDefinite K₁) (h2 : IsPositiveDefinite K₂) :
    IsPositiveDefinite (fun v => K₁ v + K₂ v) := by
  intro n x c
  have heq :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * (K₁ (x i - x j) + K₂ (x i - x j))) =
        (∑ i : Fin n, ∑ j : Fin n, c i * c j * K₁ (x i - x j)) +
          (∑ i : Fin n, ∑ j : Fin n, c i * c j * K₂ (x i - x j)) := by
    simp only [mul_add, Finset.sum_add_distrib]
  rw [heq]
  exact add_nonneg (h1 n x c) (h2 n x c)

/-- Positive-definite kernels are closed under nonnegative scalar multiplication. -/
theorem isPositiveDefinite_smul {a : ℝ} (ha : 0 ≤ a) {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK : IsPositiveDefinite K) :
    IsPositiveDefinite (fun v => a * K v) := by
  intro n x c
  have heq :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * (a * K (x i - x j))) =
        a * (∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i - x j)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [heq]
  exact mul_nonneg ha (hK n x c)

/-- Positive-definite kernels are closed under finite sums. -/
theorem isPositiveDefinite_finset_sum {ι : Type*} (s : Finset ι)
    (K : ι → EuclideanSpace ℝ (Fin 2) → ℝ)
    (hK : ∀ m ∈ s, IsPositiveDefinite (K m)) :
    IsPositiveDefinite (fun v => ∑ m ∈ s, K m v) := by
  intro n x c
  have heq :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * (∑ m ∈ s, K m (x i - x j))) =
        ∑ m ∈ s, ∑ i : Fin n, ∑ j : Fin n, c i * c j * K m (x i - x j) := by
    have h1 : ∀ i : Fin n,
        (∑ j : Fin n, c i * c j * (∑ m ∈ s, K m (x i - x j))) =
          ∑ m ∈ s, ∑ j : Fin n, c i * c j * K m (x i - x j) := by
      intro i
      simp only [Finset.mul_sum]
      exact Finset.sum_comm
    rw [Finset.sum_congr rfl (fun i _ => h1 i)]
    exact Finset.sum_comm
  rw [heq]
  exact Finset.sum_nonneg (fun m hm => hK m hm n x c)

/-- Positive-definite kernels are closed under radial dilation `v ↦ K (r • v)`. -/
theorem isPositiveDefinite_scale (r : ℝ) {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK : IsPositiveDefinite K) :
    IsPositiveDefinite (fun v => K (r • v)) := by
  intro n x c
  have h := hK n (fun i => r • x i) c
  have heq :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * K (r • x i - r • x j)) =
        ∑ i : Fin n, ∑ j : Fin n, c i * c j * K (r • (x i - x j)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_sub]
  rwa [heq] at h

/-- **Bochner Maximum Principle at the Origin (`|K v| ≤ K 0`):**
    Any even positive-definite kernel `K` on `ℝ²` attains its global maximum magnitude
    at the origin: `∀ v, |K v| ≤ K 0`. -/
theorem isPositiveDefinite_abs_le_zero {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK : IsPositiveDefinite K) (heven : ∀ v, K (-v) = K v) (v : EuclideanSpace ℝ (Fin 2)) :
    |K v| ≤ K 0 := by
  have hplus := hK 2 ![0, v] ![1, 1]
  have hminus := hK 2 ![0, v] ![1, -1]
  rw [Fin.sum_univ_two] at hplus hminus
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    sub_self, zero_sub, sub_zero, heven] at hplus hminus
  rw [abs_le]
  constructor <;> linarith

/-! ## Section 2: Bochner Elementary, Schur Product & Circle-Average Positive Definiteness -/

/-- Exact sum-of-squares identity for the cosine inner-product quadratic form:
    `∑_{i,j} c_i c_j cos ⟪ξ, x_i - x_j⟫ = (∑_i c_i cos ⟪ξ, x_i⟫)^2 + (∑_i c_i sin ⟪ξ, x_i⟫)^2`. -/
theorem cos_inner_quadForm_eq_sum_sq (ξ : EuclideanSpace ℝ (Fin 2)) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (c : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, c i * c j * Real.cos ⟪ξ, x i - x j⟫_ℝ) =
      (∑ i : Fin n, c i * Real.cos ⟪ξ, x i⟫_ℝ) ^ 2 +
        (∑ i : Fin n, c i * Real.sin ⟪ξ, x i⟫_ℝ) ^ 2 := by
  rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sub_right, Real.cos_sub]
  ring

/-- **Bochner Elementary Cosine Kernel:**
    For every frequency `ξ ∈ ℝ²`, `v ↦ Real.cos ⟪ξ, v⟫_ℝ` is positive definite. -/
theorem cos_inner_isPositiveDefinite (ξ : EuclideanSpace ℝ (Fin 2)) :
    IsPositiveDefinite (fun v => Real.cos ⟪ξ, v⟫_ℝ) := by
  intro n x c
  rw [cos_inner_quadForm_eq_sum_sq]
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Positive-Definiteness of Discrete Circle Averages (`circleAvg N`):**
    For every `N ≥ 1`, `circleAvg N` is a positive-definite kernel on `ℝ²`. -/
theorem circleAvg_isPositiveDefinite {N : ℕ} (hN : 0 < N) :
    IsPositiveDefinite (circleAvg N) := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have heq : circleAvg N =
      fun v => (1 / (N : ℝ)) *
        ∑ k : Fin N, Real.cos ⟪unitCirclePt (2 * Real.pi * (k.val : ℝ) / (N : ℝ)), v⟫_ℝ := by
    funext v
    unfold circleAvg
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [real_inner_comm]
  rw [heq]
  apply isPositiveDefinite_smul (div_nonneg zero_le_one (le_of_lt hNR))
  apply isPositiveDefinite_finset_sum Finset.univ
  intro k _
  exact cos_inner_isPositiveDefinite _

/-- **Radial Nonnegative Circle-Average Mixtures:**
    Any nonnegative weighted combination `v ↦ ∑ m, w m * circleAvg N (r m • v)` (`N ≥ 1`, `w m ≥ 0`)
    is positive definite on `ℝ²`. -/
theorem radial_cos_mix_isPositiveDefinite {N M : ℕ} (hN : 0 < N)
    (w r : Fin M → ℝ) (hw : ∀ m : Fin M, 0 ≤ w m) :
    IsPositiveDefinite (fun v => ∑ m : Fin M, w m * circleAvg N (r m • v)) := by
  apply isPositiveDefinite_finset_sum Finset.univ
  intro m _
  exact isPositiveDefinite_smul (hw m) (isPositiveDefinite_scale (r m) (circleAvg_isPositiveDefinite hN))

/-- **Schur Product Closure for Cosine Kernels:**
    For any `ξ, η ∈ ℝ²`, the pointwise product `v ↦ cos ⟪ξ, v⟫ * cos ⟪η, v⟫` is positive definite. -/
theorem bochner_schur_product_cos (ξ η : EuclideanSpace ℝ (Fin 2)) :
    IsPositiveDefinite (fun v => Real.cos ⟪ξ, v⟫_ℝ * Real.cos ⟪η, v⟫_ℝ) := by
  have heq : (fun v => Real.cos ⟪ξ, v⟫_ℝ * Real.cos ⟪η, v⟫_ℝ) =
      fun v => (1 / 2 : ℝ) * (Real.cos ⟪ξ + η, v⟫_ℝ + Real.cos ⟪ξ - η, v⟫_ℝ) := by
    funext v
    rw [inner_add_left, inner_sub_left, Real.cos_add, Real.cos_sub]
    ring
  rw [heq]
  exact isPositiveDefinite_smul (by norm_num)
    (isPositiveDefinite_add (cos_inner_isPositiveDefinite (ξ + η))
      (cos_inner_isPositiveDefinite (ξ - η)))

/-! ## Section 3: Bochner / Delsarte Independence & Chromatic Lower-Bound Engine on `ℝ²` -/

/-- Restriction of a positive-definite quadratic form with all-ones weights to any subset `I`. -/
theorem isPositiveDefinite_finset_quadForm {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK : IsPositiveDefinite K) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (I : Finset (Fin n)) :
    0 ≤ ∑ i ∈ I, ∑ j ∈ I, K (x i - x j) := by
  let c : Fin n → ℝ := fun i => if i ∈ I then 1 else 0
  have h := hK n x c
  have heq :
      (∑ i : Fin n, ∑ j : Fin n, c i * c j * K (x i - x j)) =
        ∑ i ∈ I, ∑ j ∈ I, K (x i - x j) := by
    have hinner : ∀ i : Fin n,
        (∑ j : Fin n, c i * c j * K (x i - x j)) =
          if i ∈ I then ∑ j ∈ I, K (x i - x j) else 0 := by
      intro i
      by_cases hi : i ∈ I
      · rw [if_pos hi]
        have hstep :
            (∑ j : Fin n, c i * c j * K (x i - x j)) =
              ∑ j : Fin n, if j ∈ I then K (x i - x j) else 0 := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hj : j ∈ I <;> simp [c, hi, hj]
        rw [hstep, ← Finset.sum_filter]
        congr 1
        ext j
        simp
      · rw [if_neg hi]
        have hzero : ∀ j : Fin n, c i * c j * K (x i - x j) = 0 := by
          intro j
          simp [c, hi]
        simp [hzero]
    rw [Finset.sum_congr rfl (fun i _ => hinner i), ← Finset.sum_filter]
    congr 1
    ext i
    simp
  rwa [heq] at h

/-- **Bochner / Delsarte Independent-Set Upper Bound (`|I| ≤ 1 + K 0 / m`):**
    If `K` is positive definite on `ℝ²` and every pair of distinct points in `I` satisfies
    `K (x i - x j) ≤ -m` (`m > 0`), then `(I.card : ℝ) ≤ 1 + K 0 / m`. -/
theorem bochner_indep_set_bound {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK : IsPositiveDefinite K) {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (I : Finset (Fin n)) {m : ℝ} (hm : 0 < m)
    (hneg : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → K (x i - x j) ≤ -m) :
    (I.card : ℝ) ≤ 1 + K 0 / m := by
  by_cases hcard0 : I.card = 0
  · rw [hcard0, Nat.cast_zero]
    have hK0 : 0 ≤ K 0 := isPositiveDefinite_zero_nonneg hK
    have hdiv : 0 ≤ K 0 / m := div_nonneg hK0 (le_of_lt hm)
    linarith
  · have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard0)
    have hquad : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, K (x i - x j) :=
      isPositiveDefinite_finset_quadForm hK x I
    have hrow : ∀ i ∈ I,
        (∑ j ∈ I, K (x i - x j)) ≤ K 0 + ((I.card : ℝ) - 1) * (-m) := by
      intro i hi
      rw [← Finset.add_sum_erase I (fun j => K (x i - x j)) hi, sub_self]
      have hsum_le : (∑ j ∈ I.erase i, K (x i - x j)) ≤ ∑ _j ∈ I.erase i, (-m) :=
        Finset.sum_le_sum (fun j hj => by
          rcases Finset.mem_erase.mp hj with ⟨hji, hjI⟩
          exact hneg i hi j hjI hji.symm)
      have hconst : (∑ _j ∈ I.erase i, (-m)) = ((I.card : ℝ) - 1) * (-m) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem hi, nsmul_eq_mul]
        have h1le : 1 ≤ I.card := Finset.card_pos.mpr ⟨i, hi⟩
        rw [Nat.cast_sub h1le, Nat.cast_one]
      linarith
    have htotal : (∑ i ∈ I, ∑ j ∈ I, K (x i - x j)) ≤
        (I.card : ℝ) * (K 0 + ((I.card : ℝ) - 1) * (-m)) := by
      calc
        (∑ i ∈ I, ∑ j ∈ I, K (x i - x j))
            ≤ ∑ _i ∈ I, (K 0 + ((I.card : ℝ) - 1) * (-m)) := Finset.sum_le_sum hrow
        _ = (I.card : ℝ) * (K 0 + ((I.card : ℝ) - 1) * (-m)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hfactor : 0 ≤ K 0 + ((I.card : ℝ) - 1) * (-m) := by
      nlinarith
    have hmul : ((I.card : ℝ) - 1) * m ≤ K 0 := by linarith
    have hdiv : (I.card : ℝ) - 1 ≤ K 0 / m := (le_div_iff₀ hm).mpr hmul
    linarith

/-- **Bochner Color-Partition Sum Nonnegativity:**
    For any coloring `col : Fin n → Fin k` and any positive-definite kernel `K`,
    the sum of `K (x i - x j)` over all intra-color pairs `(i, j)` is nonnegative. -/
theorem bochner_color_partition_sum_nonneg {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK : IsPositiveDefinite K) {n k : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (col : Fin n → Fin k) :
    0 ≤ ∑ a : Fin k,
          ∑ i ∈ Finset.univ.filter (fun i => col i = a),
            ∑ j ∈ Finset.univ.filter (fun j => col j = a), K (x i - x j) :=
  Finset.sum_nonneg (fun _ _ => isPositiveDefinite_finset_quadForm hK x _)

/-- In any proper coloring of `x : Fin n → ℝ²`, intra-color pairs are never at unit distance. -/
theorem bochner_proper_coloring_intra_class_nonadj {n k : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (col : Fin n → Fin k)
    (hcol : ∀ i j : Fin n, dist (x i) (x j) = 1 → col i ≠ col j)
    (a : Fin k) {i j : Fin n}
    (hi : i ∈ Finset.univ.filter (fun i => col i = a))
    (hj : j ∈ Finset.univ.filter (fun j => col j = a)) :
    dist (x i) (x j) ≠ 1 := by
  intro hdist
  have hci : col i = a := (Finset.mem_filter.mp hi).2
  have hcj : col j = a := (Finset.mem_filter.mp hj).2
  exact hcol i j hdist (hci.trans hcj.symm)

/-- **Bochner / Delsarte Chromatic Lower Bound (`n / (1 + K 0 / m) ≤ k`):**
    If `K` is positive definite on `ℝ²` with `K (x i - x j) ≤ -m` (`m > 0`) on all distinct
    non-adjacent pairs (`i ≠ j`, `dist (x i) (x j) ≠ 1`), then any proper `k`-coloring of `x`
    requires at least `n / (1 + K 0 / m)` colors. -/
theorem bochner_chromatic_lower_bound {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK : IsPositiveDefinite K) {n k : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (col : Fin n → Fin k)
    (hcol : ∀ i j : Fin n, dist (x i) (x j) = 1 → col i ≠ col j)
    {m : ℝ} (hm : 0 < m)
    (hnonadj : ∀ i j : Fin n, i ≠ j → dist (x i) (x j) ≠ 1 → K (x i - x j) ≤ -m) :
    (n : ℝ) / (1 + K 0 / m) ≤ (k : ℝ) := by
  have hK0 : 0 ≤ K 0 := isPositiveDefinite_zero_nonneg hK
  have hden_pos : 0 < 1 + K 0 / m := by
    have hdiv : 0 ≤ K 0 / m := div_nonneg hK0 (le_of_lt hm)
    linarith
  have hclass_le : ∀ a : Fin k,
      ((Finset.univ.filter (fun i : Fin n => col i = a)).card : ℝ) ≤ 1 + K 0 / m := by
    intro a
    apply bochner_indep_set_bound hK x _ hm
    intro i hi j hj hij
    exact hnonadj i j hij (bochner_proper_coloring_intra_class_nonadj x col hcol a hi hj)
  have hcard_part :
      (n : ℕ) = ∑ a : Fin k, (Finset.univ.filter (fun i : Fin n => col i = a)).card := by
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin k)))
      (f := col) (fun i _ => Finset.mem_univ (col i))
    simpa [Finset.card_univ, Fintype.card_fin] using hfib
  have hcard_partR :
      (n : ℝ) = ∑ a : Fin k, ((Finset.univ.filter (fun i : Fin n => col i = a)).card : ℝ) := by
    exact_mod_cast hcard_part
  have hsum_le : (n : ℝ) ≤ (k : ℝ) * (1 + K 0 / m) := by
    rw [hcard_partR]
    calc
      (∑ a : Fin k, ((Finset.univ.filter (fun i : Fin n => col i = a)).card : ℝ))
          ≤ ∑ _a : Fin k, (1 + K 0 / m) := Finset.sum_le_sum (fun a _ => hclass_le a)
      _ = (k : ℝ) * (1 + K 0 / m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (div_le_iff₀ hden_pos).mpr hsum_le

/-- Contrapositive non-`k`-colorability witness from a positive-definite kernel `K`:
    if `(k : ℝ) * (1 + K 0 / m) < n`, then `x : Fin n → ℝ²` admits NO proper `k`-coloring. -/
theorem bochner_not_k_colorable_of_bound {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK : IsPositiveDefinite K) {n k : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    {m : ℝ} (hm : 0 < m)
    (hnonadj : ∀ i j : Fin n, i ≠ j → dist (x i) (x j) ≠ 1 → K (x i - x j) ≤ -m)
    (hstrict : (k : ℝ) * (1 + K 0 / m) < (n : ℝ)) :
    ¬ ∃ col : Fin n → Fin k, ∀ i j : Fin n, dist (x i) (x j) = 1 → col i ≠ col j := by
  rintro ⟨col, hcol⟩
  have hbound := bochner_chromatic_lower_bound hK x col hcol hm hnonadj
  have hK0 : 0 ≤ K 0 := isPositiveDefinite_zero_nonneg hK
  have hden_pos : 0 < 1 + K 0 / m := by
    have hdiv : 0 ≤ K 0 / m := div_nonneg hK0 (le_of_lt hm)
    linarith
  have hle : (n : ℝ) ≤ (k : ℝ) * (1 + K 0 / m) := (div_le_iff₀ hden_pos).mp hbound
  linarith

end ProtocolC.BochnerAndPositiveDefiniteSTD
