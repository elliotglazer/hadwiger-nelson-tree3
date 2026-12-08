import ProtocolC.StandardMathlibStatement
import ProtocolC.E11GeometricFoundations
import ProtocolC.GolombAndDeGreyCores

/-!
# Protocol C — Unconditional Classical Hadwiger–Nelson Bracket `4 ≤ χ(ℝ²) ≤ 7`, Real Algebraic Embeddings & Isometry Automorphisms

Kernel-verifies in Lean 4 + Mathlib with ZERO `sorry`, ZERO `native_decide`, and ONLY
the standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **Unconditional Isbell 7-Coloring of the Euclidean Plane (`χ(ℝ²) ≤ 7` & `4 ≤ χ(ℝ²) ≤ 7`):**
   * Hexagonal Eisenstein lattice `hexCenter (a, b) = s · (a + b/2, √3 b / 2)` with `s = 4 / 5`
   * Exact barycentric covering lemma `exists_hexCenter_near`: every `p ∈ ℝ²` lies within
     squared distance `≤ s² / 3 = 16 / 75 < 1 / 4` of some lattice center
   * Exact mod-7 Eisenstein norm lower bound `eisenstein_norm_ge_seven`:
     `(a, b) ≠ (0, 0) ∧ 7 ∣ (a - 2 b) → 7 ≤ a² + a b + b²`
   * `isbellSevenColoring : euclideanUnitDistGraph.Coloring (Fin 7)`
   * `isbell_seven_coloring : Nonempty (euclideanUnitDistGraph.Coloring (Fin 7))`
   * `euclideanUnitDistGraph_chromatic_le_seven : euclideanUnitDistGraph.chromaticNumber ≤ 7`
   * `hadwiger_nelson_classical_bracket : 4 ≤ euclideanUnitDistGraph.chromaticNumber ∧ euclideanUnitDistGraph.chromaticNumber ≤ 7`
2. **Exact `ℝ²` Embedding of Golomb's 10-Vertex Graph (`χ = 4`) & de Grey's `H_7` (`χ = 3`):**
   * Ring homomorphisms `quadInt3ToReal : QuadInt 3 → ℝ` and `biquad311ToReal : Biquad311 → ℝ`
   * `golomb_embeds_in_euclideanUnitDistGraph`: all 10 vertices distinct in `EuclideanSpace ℝ (Fin 2)`,
     all 18 edges at exact distance `1`, and `golombGraph.chromaticNumber = 4`
   * `hexWheel_H7_embeds_in_euclideanUnitDistGraph`: all 7 vertices distinct in `EuclideanSpace ℝ (Fin 2)`,
     all 12 edges at exact distance `1`, and `hexWheelGraph.chromaticNumber = 3`
3. **Full Euclidean Isometry Automorphism Theorem:**
   * `isometry_aut_unitDistGraph`: every `Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)`
     induces a graph automorphism `euclideanUnitDistGraph ≃g euclideanUnitDistGraph`
   * `chromaticNumber_isometry_image` & `coloring_pullback_isometry`
-/

namespace ProtocolC.HadwigerNelsonClassicalBounds

open ProtocolC.StandardMathlibStatement
open ProtocolC.E11GeometricFoundations
open ProtocolC.AlgebraicPlaneAndPolynomialArith
open ProtocolC.GolombAndDeGreyCores

/-! ## Section 1: Unconditional Isbell 7-Coloring (`4 ≤ χ(ℝ²) ≤ 7`) -/

/-- Hexagonal lattice spacing `s = 4 / 5` for Isbell's 7-coloring.
    Every Voronoi hexagon has circumradius `s / √3 < 1 / 2` (diameter `< 1`),
    while distinct same-color centers are separated by at least `√7 · s > 2`. -/
noncomputable def isbellScale : ℝ := 4 / 5

/-- Hexagonal Eisenstein lattice point `a · (s, 0) + b · (s/2, √3 s / 2)` in `ℝ²`. -/
noncomputable def hexCenter (a b : ℤ) : EuclideanSpace ℝ (Fin 2) :=
  toEuclidean
    ((a : ℝ) * isbellScale + (b : ℝ) * (isbellScale / 2),
     (b : ℝ) * (Real.sqrt 3 * isbellScale / 2))

private lemma dist_sq_coords (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Exact squared Euclidean distance between two hexagonal lattice centers:
    `dist (hexCenter a₁ b₁) (hexCenter a₂ b₂)^2 = s^2 * (da^2 + da * db + db^2)`. -/
theorem dist_sq_hexCenter (a₁ b₁ a₂ b₂ : ℤ) :
    dist (hexCenter a₁ b₁) (hexCenter a₂ b₂) ^ 2 =
      isbellScale ^ 2 *
        (((a₁ - a₂ : ℤ) : ℝ) ^ 2 +
          ((a₁ - a₂ : ℤ) : ℝ) * ((b₁ - b₂ : ℤ) : ℝ) +
          ((b₁ - b₂ : ℤ) : ℝ) ^ 2) := by
  rw [dist_sq_coords]
  simp only [hexCenter, toEuclidean_zero, toEuclidean_one]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination ((b₁ : ℝ) - (b₂ : ℝ)) ^ 2 * (isbellScale / 2) ^ 2 * hsq3

/-- Barycentric covering lemma for a unit equilateral triangle in Eisenstein coordinates:
    for `α ≥ 0, β ≥ 0, α + β ≤ 1`, one of `(0, 0)`, `(1, 0)`, `(0, 1)` lies within
    Eisenstein norm squared `≤ 1 / 3` of `(α, β)`. -/
private lemma eisenstein_triangle_cover {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hsum : α + β ≤ 1) :
    α ^ 2 + α * β + β ^ 2 ≤ 1 / 3 ∨
      (α - 1) ^ 2 + (α - 1) * β + β ^ 2 ≤ 1 / 3 ∨
      α ^ 2 + α * (β - 1) + (β - 1) ^ 2 ≤ 1 / 3 := by
  by_contra h
  push Not at h
  rcases h with ⟨h00, h10, h01⟩
  set γ : ℝ := 1 - α - β
  have hγ : 0 ≤ γ := by linarith
  have hcomb_gt :
      1 / 3 <
        γ * (α ^ 2 + α * β + β ^ 2) +
          α * ((α - 1) ^ 2 + (α - 1) * β + β ^ 2) +
          β * (α ^ 2 + α * (β - 1) + (β - 1) ^ 2) := by
    have h1 : γ * (1 / 3) ≤ γ * (α ^ 2 + α * β + β ^ 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt h00) hγ
    have h2 : α * (1 / 3) ≤ α * ((α - 1) ^ 2 + (α - 1) * β + β ^ 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt h10) hα
    have h3 : β * (1 / 3) ≤ β * (α ^ 2 + α * (β - 1) + (β - 1) ^ 2) :=
      mul_le_mul_of_nonneg_left (le_of_lt h01) hβ
    have hstrict :
        γ * (1 / 3) < γ * (α ^ 2 + α * β + β ^ 2) ∨
          α * (1 / 3) < α * ((α - 1) ^ 2 + (α - 1) * β + β ^ 2) ∨
          β * (1 / 3) < β * (α ^ 2 + α * (β - 1) + (β - 1) ^ 2) := by
      by_cases hγ0 : 0 < γ
      · exact Or.inl (mul_lt_mul_of_pos_left h00 hγ0)
      · by_cases hα0 : 0 < α
        · exact Or.inr (Or.inl (mul_lt_mul_of_pos_left h10 hα0))
        · have hβ0 : 0 < β := by linarith
          exact Or.inr (Or.inr (mul_lt_mul_of_pos_left h01 hβ0))
    rcases hstrict with hs | hs | hs <;> linarith
  have hcomb_le :
      γ * (α ^ 2 + α * β + β ^ 2) +
        α * ((α - 1) ^ 2 + (α - 1) * β + β ^ 2) +
        β * (α ^ 2 + α * (β - 1) + (β - 1) ^ 2) ≤ 1 / 3 := by
    have hid :
        1 / 3 -
            (γ * (α ^ 2 + α * β + β ^ 2) +
              α * ((α - 1) ^ 2 + (α - 1) * β + β ^ 2) +
              β * (α ^ 2 + α * (β - 1) + (β - 1) ^ 2)) =
          (3 / 4 : ℝ) * (α - 1 / 3) ^ 2 + (β + α / 2 - 1 / 2) ^ 2 := by
      dsimp only [γ]
      ring
    nlinarith [sq_nonneg (α - 1 / 3), sq_nonneg (β + α / 2 - 1 / 2)]
  linarith

/-- **Hexagonal Lattice Covering Theorem:**
    Every point `p ∈ ℝ²` lies within squared distance `≤ isbellScale^2 / 3` of some
    hexagonal lattice center `hexCenter a b`. -/
theorem exists_hexCenter_near (p : EuclideanSpace ℝ (Fin 2)) :
    ∃ c : ℤ × ℤ, dist p (hexCenter c.1 c.2) ^ 2 ≤ isbellScale ^ 2 / 3 := by
  have hs_pos : 0 < isbellScale := by norm_num [isbellScale]
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set v : ℝ := p 1 / (Real.sqrt 3 * isbellScale / 2)
  set u : ℝ := (p 0 - v * (isbellScale / 2)) / isbellScale
  have hp1 : p 1 = v * (Real.sqrt 3 * isbellScale / 2) := by
    have hden : Real.sqrt 3 * isbellScale / 2 ≠ 0 := by positivity
    dsimp only [v]
    field_simp [hden]
  have hp0 : p 0 = u * isbellScale + v * (isbellScale / 2) := by
    have hden : isbellScale ≠ 0 := ne_of_gt hs_pos
    dsimp only [u]
    field_simp [hden]
    ring
  set a₀ : ℤ := ⌊u⌋
  set b₀ : ℤ := ⌊v⌋
  set α : ℝ := u - (a₀ : ℝ)
  set β : ℝ := v - (b₀ : ℝ)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Int.floor_le u)
  have hα1 : α < 1 := by
    have hlt : u < (a₀ : ℝ) + 1 := Int.lt_floor_add_one u
    linarith
  have hβ0 : 0 ≤ β := sub_nonneg.mpr (Int.floor_le v)
  have hβ1 : β < 1 := by
    have hlt : v < (b₀ : ℝ) + 1 := Int.lt_floor_add_one v
    linarith
  have hdist_formula : ∀ (i j : ℤ),
      dist p (hexCenter (a₀ + i) (b₀ + j)) ^ 2 =
        isbellScale ^ 2 *
          ((α - (i : ℝ)) ^ 2 + (α - (i : ℝ)) * (β - (j : ℝ)) + (β - (j : ℝ)) ^ 2) := by
    intro i j
    rw [dist_sq_coords]
    simp only [hexCenter, toEuclidean_zero, toEuclidean_one, hp0, hp1]
    have hdx :
        u * isbellScale + v * (isbellScale / 2) -
            (((a₀ + i : ℤ) : ℝ) * isbellScale + ((b₀ + j : ℤ) : ℝ) * (isbellScale / 2)) =
          isbellScale * ((α - (i : ℝ)) + (β - (j : ℝ)) / 2) := by
      push_cast
      dsimp only [α, β]
      ring
    have hdy :
        v * (Real.sqrt 3 * isbellScale / 2) -
            ((b₀ + j : ℤ) : ℝ) * (Real.sqrt 3 * isbellScale / 2) =
          isbellScale * (Real.sqrt 3 / 2 * (β - (j : ℝ))) := by
      push_cast
      dsimp only [β]
      ring
    rw [hdx, hdy]
    linear_combination isbellScale ^ 2 * (β - (j : ℝ)) ^ 2 / 4 * hsq3
  have hs2_nn : 0 ≤ isbellScale ^ 2 := sq_nonneg isbellScale
  by_cases hsum : α + β ≤ 1
  · rcases eisenstein_triangle_cover hα0 hβ0 hsum with h00 | h10 | h01
    · refine ⟨(a₀ + 0, b₀ + 0), ?_⟩
      rw [hdist_formula 0 0]
      simp only [Int.cast_zero, sub_zero]
      have hmul := mul_le_mul_of_nonneg_left h00 hs2_nn
      linarith
    · refine ⟨(a₀ + 1, b₀ + 0), ?_⟩
      rw [hdist_formula 1 0]
      simp only [Int.cast_one, Int.cast_zero, sub_zero]
      have hmul := mul_le_mul_of_nonneg_left h10 hs2_nn
      linarith
    · refine ⟨(a₀ + 0, b₀ + 1), ?_⟩
      rw [hdist_formula 0 1]
      simp only [Int.cast_zero, Int.cast_one, sub_zero]
      have hmul := mul_le_mul_of_nonneg_left h01 hs2_nn
      linarith
  · push Not at hsum
    have hα' : 0 ≤ 1 - α := by linarith
    have hβ' : 0 ≤ 1 - β := by linarith
    have hsum' : (1 - α) + (1 - β) ≤ 1 := by linarith
    rcases eisenstein_triangle_cover hα' hβ' hsum' with h11 | h01 | h10
    · refine ⟨(a₀ + 1, b₀ + 1), ?_⟩
      rw [hdist_formula 1 1]
      simp only [Int.cast_one]
      have heq :
          (α - 1) ^ 2 + (α - 1) * (β - 1) + (β - 1) ^ 2 =
            (1 - α) ^ 2 + (1 - α) * (1 - β) + (1 - β) ^ 2 := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left h11 hs2_nn
      linarith
    · refine ⟨(a₀ + 0, b₀ + 1), ?_⟩
      rw [hdist_formula 0 1]
      simp only [Int.cast_zero, Int.cast_one, sub_zero]
      have heq :
          α ^ 2 + α * (β - 1) + (β - 1) ^ 2 =
            (1 - α - 1) ^ 2 + (1 - α - 1) * (1 - β) + (1 - β) ^ 2 := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left h01 hs2_nn
      linarith
    · refine ⟨(a₀ + 1, b₀ + 0), ?_⟩
      rw [hdist_formula 1 0]
      simp only [Int.cast_one, Int.cast_zero, sub_zero]
      have heq :
          (α - 1) ^ 2 + (α - 1) * β + β ^ 2 =
            (1 - α) ^ 2 + (1 - α) * (1 - β - 1) + (1 - β - 1) ^ 2 := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left h10 hs2_nn
      linarith

/-- **Eisenstein Mod-7 Norm Separation Lemma:**
    Every nonzero lattice displacement `(da, db) ≠ (0, 0)` with `7 ∣ (da - 2 * db)`
    satisfies `7 ≤ da^2 + da * db + db^2`. -/
theorem eisenstein_norm_ge_seven {da db : ℤ}
    (hne : da ≠ 0 ∨ db ≠ 0) (hdvd : (7 : ℤ) ∣ (da - 2 * db)) :
    (7 : ℤ) ≤ da ^ 2 + da * db + db ^ 2 := by
  rcases hdvd with ⟨k, hk⟩
  have hda : da = 2 * db + 7 * k := by omega
  have hfact : da ^ 2 + da * db + db ^ 2 = 7 * (db ^ 2 + 5 * db * k + 7 * k ^ 2) := by
    rw [hda]
    ring
  have hpos : 0 < da ^ 2 + da * db + db ^ 2 := by
    have h4 : 4 * (da ^ 2 + da * db + db ^ 2) = (2 * da + db) ^ 2 + 3 * db ^ 2 := by ring
    rcases hne with hda0 | hdb0
    · by_cases hdb : db = 0
      · subst hdb
        have hsq : 0 < da ^ 2 := sq_pos_iff.mpr hda0
        nlinarith
      · have hsq : 0 < db ^ 2 := sq_pos_iff.mpr hdb
        nlinarith [sq_nonneg (2 * da + db)]
    · have hsq : 0 < db ^ 2 := sq_pos_iff.mpr hdb0
      nlinarith [sq_nonneg (2 * da + db)]
  omega

/-- Canonical nearest-hexagonal-cell selector for `p ∈ ℝ²`. -/
noncomputable def isbellCell (p : EuclideanSpace ℝ (Fin 2)) : ℤ × ℤ :=
  Classical.choose (exists_hexCenter_near p)

lemma isbellCell_spec (p : EuclideanSpace ℝ (Fin 2)) :
    dist p (hexCenter (isbellCell p).1 (isbellCell p).2) ^ 2 ≤ isbellScale ^ 2 / 3 :=
  Classical.choose_spec (exists_hexCenter_near p)

/-- Isbell's explicit 7-color map `(a - 2 b) mod 7` on the hexagonal lattice cells. -/
noncomputable def isbellColorFn (p : EuclideanSpace ℝ (Fin 2)) : Fin 7 :=
  let c := isbellCell p
  ⟨((c.1 - 2 * c.2) % 7).toNat, by
    have h1 : 0 ≤ (c.1 - 2 * c.2) % 7 := Int.emod_nonneg _ (by norm_num)
    have h2 : (c.1 - 2 * c.2) % 7 < 7 := Int.emod_lt_of_pos _ (by norm_num)
    omega⟩

/-- **Unconditional Isbell 7-Coloring of the Euclidean Plane (`euclideanUnitDistGraph`):** -/
noncomputable def isbellSevenColoring : euclideanUnitDistGraph.Coloring (Fin 7) :=
  SimpleGraph.Coloring.mk isbellColorFn (by
    intro p q hadj hcol
    have hpq : dist p q = 1 := hadj
    set c₁ := isbellCell p
    set c₂ := isbellCell q
    have hp1 : dist p (hexCenter c₁.1 c₁.2) ^ 2 ≤ isbellScale ^ 2 / 3 := isbellCell_spec p
    have hq2 : dist q (hexCenter c₂.1 c₂.2) ^ 2 ≤ isbellScale ^ 2 / 3 := isbellCell_spec q
    have hbound_val : isbellScale ^ 2 / 3 = 16 / 75 := by norm_num [isbellScale]
    rw [hbound_val] at hp1 hq2
    by_cases hceq : c₁ = c₂
    · have htri : dist p q ≤ dist p (hexCenter c₁.1 c₁.2) + dist (hexCenter c₁.1 c₁.2) q :=
        dist_triangle p (hexCenter c₁.1 c₁.2) q
      rw [hpq, dist_comm (hexCenter c₁.1 c₁.2) q, hceq] at htri
      rw [hceq] at hp1
      nlinarith [sq_nonneg (dist p (hexCenter c₂.1 c₂.2) - dist q (hexCenter c₂.1 c₂.2)),
                 dist_nonneg (x := p) (y := hexCenter c₂.1 c₂.2),
                 dist_nonneg (x := q) (y := hexCenter c₂.1 c₂.2)]
    · have hval : ((c₁.1 - 2 * c₁.2) % 7).toNat = ((c₂.1 - 2 * c₂.2) % 7).toNat :=
        congrArg Fin.val hcol
      have hmod_eq : (c₁.1 - 2 * c₁.2) % 7 = (c₂.1 - 2 * c₂.2) % 7 := by
        have h1 : 0 ≤ (c₁.1 - 2 * c₁.2) % 7 := Int.emod_nonneg _ (by norm_num)
        have h2 : 0 ≤ (c₂.1 - 2 * c₂.2) % 7 := Int.emod_nonneg _ (by norm_num)
        omega
      have hdvd : (7 : ℤ) ∣ ((c₁.1 - c₂.1) - 2 * (c₁.2 - c₂.2)) :=
        ⟨(c₁.1 - 2 * c₁.2) / 7 - (c₂.1 - 2 * c₂.2) / 7, by omega⟩
      have hne_or : c₁.1 - c₂.1 ≠ 0 ∨ c₁.2 - c₂.2 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        apply hceq
        exact Prod.ext (by omega) (by omega)
      have hnorm7 : (7 : ℤ) ≤
          (c₁.1 - c₂.1) ^ 2 + (c₁.1 - c₂.1) * (c₁.2 - c₂.2) + (c₁.2 - c₂.2) ^ 2 :=
        eisenstein_norm_ge_seven hne_or hdvd
      have hnorm7R : (7 : ℝ) ≤
          ((c₁.1 - c₂.1 : ℤ) : ℝ) ^ 2 +
            ((c₁.1 - c₂.1 : ℤ) : ℝ) * ((c₁.2 - c₂.2 : ℤ) : ℝ) +
            ((c₁.2 - c₂.2 : ℤ) : ℝ) ^ 2 := by
        exact_mod_cast hnorm7
      have hcdist_ge : (112 / 25 : ℝ) ≤ dist (hexCenter c₁.1 c₁.2) (hexCenter c₂.1 c₂.2) ^ 2 := by
        rw [dist_sq_hexCenter]
        have hs2 : isbellScale ^ 2 = 16 / 25 := by norm_num [isbellScale]
        rw [hs2]
        linarith
      have hp_lt : dist p (hexCenter c₁.1 c₁.2) < 1 / 2 := by
        nlinarith [dist_nonneg (x := p) (y := hexCenter c₁.1 c₁.2)]
      have hq_lt : dist q (hexCenter c₂.1 c₂.2) < 1 / 2 := by
        nlinarith [dist_nonneg (x := q) (y := hexCenter c₂.1 c₂.2)]
      have htri1 : dist (hexCenter c₁.1 c₁.2) (hexCenter c₂.1 c₂.2) ≤
          dist (hexCenter c₁.1 c₁.2) p + dist p (hexCenter c₂.1 c₂.2) :=
        dist_triangle _ _ _
      have htri2 : dist p (hexCenter c₂.1 c₂.2) ≤
          dist p q + dist q (hexCenter c₂.1 c₂.2) :=
        dist_triangle _ _ _
      rw [dist_comm (hexCenter c₁.1 c₁.2) p] at htri1
      rw [hpq] at htri2
      have hcdist_lt : dist (hexCenter c₁.1 c₁.2) (hexCenter c₂.1 c₂.2) < 2 := by linarith
      nlinarith [dist_nonneg (x := hexCenter c₁.1 c₁.2) (y := hexCenter c₂.1 c₂.2)])

/-- **Isbell's 7-Coloring Existence Theorem:** `ℝ²` admits a proper 7-coloring. -/
theorem isbell_seven_coloring : Nonempty (euclideanUnitDistGraph.Coloring (Fin 7)) :=
  ⟨isbellSevenColoring⟩

/-- **Unconditional Upper Bound `χ(ℝ²) ≤ 7`:** -/
theorem euclideanUnitDistGraph_chromatic_le_seven :
    euclideanUnitDistGraph.chromaticNumber ≤ (7 : ENat) :=
  SimpleGraph.chromaticNumber_le_iff_colorable.mpr isbell_seven_coloring

/-- **Unconditional Classical Hadwiger–Nelson Bracket `4 ≤ χ(ℝ²) ≤ 7` (ZERO Custom Axioms!):**
    Combines the 7-vertex Moser spindle lower bound (`E11GeometricFoundations`) with
    Isbell's hexagonal-lattice 7-coloring upper bound directly in Mathlib's
    `SimpleGraph.chromaticNumber` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hadwiger_nelson_classical_bracket :
    (4 : ENat) ≤ euclideanUnitDistGraph.chromaticNumber ∧
      euclideanUnitDistGraph.chromaticNumber ≤ (7 : ENat) :=
  ⟨four_le_plane_chromaticNumber.2, euclideanUnitDistGraph_chromatic_le_seven⟩

/-! ## Section 2: Exact `ℝ²` Embeddings of Golomb's Graph (`χ = 4`) & `H_7` (`χ = 3`) -/

/-- Ring homomorphism `ℤ[√3] → ℝ`, `⟨a, b⟩ ↦ a + b √3`. -/
noncomputable def quadInt3ToReal (x : QuadInt 3) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 3

lemma quadInt3ToReal_add (x y : QuadInt 3) :
    quadInt3ToReal (QuadInt.add x y) = quadInt3ToReal x + quadInt3ToReal y := by
  simp only [quadInt3ToReal, QuadInt.add]
  push_cast
  ring

lemma quadInt3ToReal_sub (x y : QuadInt 3) :
    quadInt3ToReal (QuadInt.sub x y) = quadInt3ToReal x - quadInt3ToReal y := by
  simp only [quadInt3ToReal, QuadInt.sub]
  push_cast
  ring

lemma quadInt3ToReal_mul (x y : QuadInt 3) :
    quadInt3ToReal (QuadInt.mul x y) = quadInt3ToReal x * quadInt3ToReal y := by
  simp only [quadInt3ToReal, QuadInt.mul]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination -(x.b : ℝ) * (y.b : ℝ) * hsq3

/-- Ring homomorphism `ℤ[√3, √11] → ℝ`, `⟨a, b, c, e⟩ ↦ a + b √3 + c √11 + e √3 √11`. -/
noncomputable def biquad311ToReal (x : Biquad311) : ℝ :=
  (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 3 + (x.c : ℝ) * Real.sqrt 11 +
    (x.e : ℝ) * (Real.sqrt 3 * Real.sqrt 11)

lemma biquad311ToReal_add (x y : Biquad311) :
    biquad311ToReal (Biquad311.add x y) = biquad311ToReal x + biquad311ToReal y := by
  simp only [biquad311ToReal, Biquad311.add]
  push_cast
  ring

lemma biquad311ToReal_sub (x y : Biquad311) :
    biquad311ToReal (Biquad311.sub x y) = biquad311ToReal x - biquad311ToReal y := by
  simp only [biquad311ToReal, Biquad311.sub]
  push_cast
  ring

lemma biquad311ToReal_mul (x y : Biquad311) :
    biquad311ToReal (Biquad311.mul x y) = biquad311ToReal x * biquad311ToReal y := by
  simp only [biquad311ToReal, Biquad311.mul]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq11 : Real.sqrt 11 ^ 2 = 11 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination
    -((x.b : ℝ) * (y.b : ℝ) + (x.b : ℝ) * (y.e : ℝ) * Real.sqrt 11 +
      (x.e : ℝ) * (y.b : ℝ) * Real.sqrt 11 + (x.e : ℝ) * (y.e : ℝ) * 11) * hsq3
    -((x.c : ℝ) * (y.c : ℝ) + (x.c : ℝ) * (y.e : ℝ) * Real.sqrt 3 +
      (x.e : ℝ) * (y.c : ℝ) * Real.sqrt 3 + (x.e : ℝ) * (y.e : ℝ) * Real.sqrt 3 ^ 2) * hsq11

/-- Embedding `(1 / denom) ℤ[√3]² → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadInt3PointToEuclidean (denom : ℝ) (p : QuadInt 3 × QuadInt 3) :
    EuclideanSpace ℝ (Fin 2) :=
  toEuclidean (quadInt3ToReal p.1 / denom, quadInt3ToReal p.2 / denom)

/-- Embedding `(1 / denom) ℤ[√3, √11]² → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def biquad311PointToEuclidean (denom : ℝ) (p : Biquad311 × Biquad311) :
    EuclideanSpace ℝ (Fin 2) :=
  toEuclidean (biquad311ToReal p.1 / denom, biquad311ToReal p.2 / denom)

theorem dist_sq_quadInt3PointToEuclidean (denom : ℝ) (p q : QuadInt 3 × QuadInt 3) :
    dist (quadInt3PointToEuclidean denom p) (quadInt3PointToEuclidean denom q) ^ 2 =
      quadInt3ToReal (sqDistQ3 p q) / denom ^ 2 := by
  rw [dist_sq_coords]
  simp only [quadInt3PointToEuclidean, toEuclidean_zero, toEuclidean_one, sqDistQ3,
    quadInt3ToReal_add, quadInt3ToReal_mul, quadInt3ToReal_sub]
  ring

theorem dist_sq_biquad311PointToEuclidean (denom : ℝ) (p q : Biquad311 × Biquad311) :
    dist (biquad311PointToEuclidean denom p) (biquad311PointToEuclidean denom q) ^ 2 =
      biquad311ToReal (Biquad311.sqDist p q) / denom ^ 2 := by
  rw [dist_sq_coords]
  simp only [biquad311PointToEuclidean, toEuclidean_zero, toEuclidean_one, Biquad311.sqDist,
    biquad311ToReal_add, biquad311ToReal_mul, biquad311ToReal_sub]
  ring

private lemma sqrt3_bounds : (17 / 10 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 18 / 10 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt11_bounds : (33 / 10 : ℝ) < Real.sqrt 11 ∧ Real.sqrt 11 < 34 / 10 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

private lemma sqrt3_mul_sqrt11_bounds :
    (57 / 10 : ℝ) < Real.sqrt 3 * Real.sqrt 11 ∧ Real.sqrt 3 * Real.sqrt 11 < 58 / 10 := by
  have heq : Real.sqrt 3 * Real.sqrt 11 = Real.sqrt 33 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [heq]
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

/-! ### 2A: Real Embedding of Golomb's 10-Vertex 18-Edge Graph (`χ = 4`) -/

/-- The 10 vertices of Golomb's graph embedded in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def golombReal (i : Fin 10) : EuclideanSpace ℝ (Fin 2) :=
  biquad311PointToEuclidean 12 (golombVertex i)

private def golombOrder : Fin 10 → Fin 10
  | ⟨0, _⟩ => ⟨4, by decide⟩
  | ⟨1, _⟩ => ⟨5, by decide⟩
  | ⟨2, _⟩ => ⟨8, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨0, by decide⟩
  | ⟨5, _⟩ => ⟨7, by decide⟩
  | ⟨6, _⟩ => ⟨9, by decide⟩
  | ⟨7, _⟩ => ⟨6, by decide⟩
  | ⟨8, _⟩ => ⟨2, by decide⟩
  | ⟨9, _⟩ => ⟨1, by decide⟩

private def golombOrderInv : Fin 10 → Fin 10
  | ⟨0, _⟩ => ⟨4, by decide⟩
  | ⟨1, _⟩ => ⟨9, by decide⟩
  | ⟨2, _⟩ => ⟨8, by decide⟩
  | ⟨3, _⟩ => ⟨3, by decide⟩
  | ⟨4, _⟩ => ⟨0, by decide⟩
  | ⟨5, _⟩ => ⟨1, by decide⟩
  | ⟨6, _⟩ => ⟨7, by decide⟩
  | ⟨7, _⟩ => ⟨5, by decide⟩
  | ⟨8, _⟩ => ⟨2, by decide⟩
  | ⟨9, _⟩ => ⟨6, by decide⟩

private lemma golombOrder_leftInv : ∀ i : Fin 10, golombOrder (golombOrderInv i) = i := by
  decide

/-- All 10 vertices of Golomb's graph are pairwise distinct in `EuclideanSpace ℝ (Fin 2)`. -/
theorem golombReal_injective : Function.Injective golombReal := by
  have h3 := sqrt3_bounds
  have h11 := sqrt11_bounds
  have h33 := sqrt3_mul_sqrt11_bounds
  let proj : EuclideanSpace ℝ (Fin 2) → ℝ := fun v => 120 * v 0 + 12 * v 1
  have hstrict : StrictMono (fun k : Fin 10 => proj (golombReal (golombOrder k))) := by
    refine Fin.strictMono_iff_lt_succ.mpr ?_
    intro k
    fin_cases k <;>
      · dsimp [proj, golombReal, golombOrder, golombVertex, biquad311PointToEuclidean,
          biquad311ToReal, toEuclidean_zero, toEuclidean_one, Fin.castSucc, Fin.castAdd,
          Fin.castLE, Fin.succ]
        norm_num
        linarith
  intro i j hij
  have heq :
      proj (golombReal (golombOrder (golombOrderInv i))) =
        proj (golombReal (golombOrder (golombOrderInv j))) := by
    rw [golombOrder_leftInv i, golombOrder_leftInv j, hij]
  have hinv := hstrict.injective heq
  rw [← golombOrder_leftInv i, ← golombOrder_leftInv j, hinv]

/-- All 18 edges of Golomb's graph lie at exact Euclidean distance `1`. -/
theorem golombReal_edges_unit :
    ∀ e ∈ golombEdges, euclideanUnitDistGraph.Adj (golombReal e.1) (golombReal e.2) := by
  intro e he
  change dist (golombReal e.1) (golombReal e.2) = 1
  have hsq : dist (golombReal e.1) (golombReal e.2) ^ 2 = 1 := by
    rw [golombReal, golombReal, dist_sq_biquad311PointToEuclidean,
        golomb_all_18_edges_unit_distance e he]
    simp [biquad311ToReal]
    norm_num
  nlinarith [dist_nonneg (x := golombReal e.1) (y := golombReal e.2)]

/-- The 10-vertex Golomb Finset in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def golombFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image golombReal

theorem golombFinset_card : golombFinset.card = 10 := by
  rw [golombFinset, Finset.card_image_of_injective _ golombReal_injective,
      Finset.card_univ, Fintype.card_fin]

/-- Induced unit-distance subgraph of `euclideanUnitDistGraph` on Golomb's 10 vertices. -/
abbrev golombGraph := euclideanUnitDistGraph.induce (golombFinset : Set (EuclideanSpace ℝ (Fin 2)))

theorem golombGraph_not_colorable_three : IsEmpty (golombGraph.Coloring (Fin 3)) := by
  refine ⟨fun col => ?_⟩
  apply golomb_not_3_colorable
  refine ⟨fun i => col ⟨golombReal i, Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩, ?_⟩
  intro e he
  exact col.valid (golombReal_edges_unit e he)

theorem golombGraph_colorable_four : Nonempty (golombGraph.Coloring (Fin 4)) := by
  classical
  have h33 := sqrt3_mul_sqrt11_bounds
  have hmem : ∀ v : (golombFinset : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ i : Fin 10, golombReal i = v.1 := fun v => by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp v.2) with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  choose idx hidx using hmem
  refine ⟨SimpleGraph.Coloring.mk (fun v => golomb4Coloring (idx v)) ?_⟩
  intro v w hadj heq
  dsimp only at heq
  have hadj' : dist (golombReal (idx v)) (golombReal (idx w)) = 1 := by
    rw [hidx v, hidx w]
    exact hadj
  have hsq : biquad311ToReal (Biquad311.sqDist (golombVertex (idx v)) (golombVertex (idx w))) = 144 := by
    have h1 : dist (golombReal (idx v)) (golombReal (idx w)) ^ 2 = 1 := by
      rw [hadj']; norm_num
    rw [golombReal, golombReal, dist_sq_biquad311PointToEuclidean] at h1
    linarith
  have hne : idx v ≠ idx w := by
    intro h
    rw [h, dist_self] at hadj'
    norm_num at hadj'
  generalize hi : idx v = i at hsq heq hne
  generalize hj : idx w = j at hsq heq hne
  fin_cases i <;> fin_cases j <;> dsimp only at hsq heq hne
  all_goals try exact absurd rfl hne
  all_goals try exact absurd heq (by decide)
  all_goals
    dsimp only [golombVertex, Biquad311.sqDist, Biquad311.sub, Biquad311.add, Biquad311.mul,
      biquad311ToReal] at hsq
    norm_num at hsq
  all_goals linarith

theorem golombGraph_chromaticNumber_eq_four : golombGraph.chromaticNumber = 4 := by
  have h := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := golombGraph) (n := 3)).mpr
    ⟨golombGraph_colorable_four, not_nonempty_iff.mpr golombGraph_not_colorable_three⟩
  simpa using h

/-- **Master Real Embedding Theorem for Golomb's 10-Vertex 18-Edge Graph:** -/
theorem golomb_embeds_in_euclideanUnitDistGraph :
    Function.Injective golombReal ∧
      golombFinset.card = 10 ∧
      (∀ e ∈ golombEdges, euclideanUnitDistGraph.Adj (golombReal e.1) (golombReal e.2)) ∧
      golombGraph.chromaticNumber = 4 :=
  ⟨golombReal_injective, golombFinset_card, golombReal_edges_unit,
   golombGraph_chromaticNumber_eq_four⟩

/-! ### 2B: Real Embedding of de Grey's 7-Vertex 12-Edge Hexagonal Wheel `H_7` (`χ = 3`) -/

/-- The 7 vertices of de Grey's hexagonal wheel `H_7` embedded in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def hexWheelReal (i : Fin 7) : EuclideanSpace ℝ (Fin 2) :=
  quadInt3PointToEuclidean 2 (hexWheelVertex i)

/-- All 7 vertices of `H_7` are pairwise distinct in `EuclideanSpace ℝ (Fin 2)`. -/
theorem hexWheelReal_injective : Function.Injective hexWheelReal := by
  have h3 := sqrt3_bounds
  intro i j hij
  have h0 : hexWheelReal i 0 = hexWheelReal j 0 := congrArg (fun v => v 0) hij
  have h1 : hexWheelReal i 1 = hexWheelReal j 1 := congrArg (fun v => v 1) hij
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals
    simp only [hexWheelReal, hexWheelVertex, quadInt3PointToEuclidean, quadInt3ToReal,
      toEuclidean_zero, toEuclidean_one, Int.cast_zero, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat] at h0 h1
    linarith

/-- All 12 edges of `H_7` lie at exact Euclidean distance `1`. -/
theorem hexWheelReal_edges_unit :
    ∀ e ∈ hexWheelEdges, euclideanUnitDistGraph.Adj (hexWheelReal e.1) (hexWheelReal e.2) := by
  intro e he
  change dist (hexWheelReal e.1) (hexWheelReal e.2) = 1
  have hsq : dist (hexWheelReal e.1) (hexWheelReal e.2) ^ 2 = 1 := by
    rw [hexWheelReal, hexWheelReal, dist_sq_quadInt3PointToEuclidean,
        hexWheel_all_12_edges_unit_distance e he]
    simp [quadInt3ToReal]
    norm_num
  nlinarith [dist_nonneg (x := hexWheelReal e.1) (y := hexWheelReal e.2)]

/-- The 7-vertex hexagonal wheel Finset in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def hexWheelFinset : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image hexWheelReal

theorem hexWheelFinset_card : hexWheelFinset.card = 7 := by
  rw [hexWheelFinset, Finset.card_image_of_injective _ hexWheelReal_injective,
      Finset.card_univ, Fintype.card_fin]

/-- Induced unit-distance subgraph of `euclideanUnitDistGraph` on `H_7`. -/
abbrev hexWheelGraph :=
  euclideanUnitDistGraph.induce (hexWheelFinset : Set (EuclideanSpace ℝ (Fin 2)))

/-- Proper 3-coloring of `H_7`: center `0 ↦ 0`, `{1, 3, 5} ↦ 1`, `{2, 4, 6} ↦ 2`. -/
def hexWheel3Coloring : Fin 7 → Fin 3
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨1, by decide⟩
  | ⟨2, _⟩ => ⟨2, by decide⟩
  | ⟨3, _⟩ => ⟨1, by decide⟩
  | ⟨4, _⟩ => ⟨2, by decide⟩
  | ⟨5, _⟩ => ⟨1, by decide⟩
  | ⟨6, _⟩ => ⟨2, by decide⟩

theorem hexWheelGraph_not_colorable_two : IsEmpty (hexWheelGraph.Coloring (Fin 2)) := by
  refine ⟨fun col => ?_⟩
  let v : Fin 7 → (hexWheelFinset : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun i => ⟨hexWheelReal i, Finset.mem_coe.mpr
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)⟩
  have h01 : col (v ⟨0, by decide⟩) ≠ col (v ⟨1, by decide⟩) :=
    col.valid (hexWheelReal_edges_unit (⟨0, by decide⟩, ⟨1, by decide⟩) (by decide))
  have h02 : col (v ⟨0, by decide⟩) ≠ col (v ⟨2, by decide⟩) :=
    col.valid (hexWheelReal_edges_unit (⟨0, by decide⟩, ⟨2, by decide⟩) (by decide))
  have h12 : col (v ⟨1, by decide⟩) ≠ col (v ⟨2, by decide⟩) :=
    col.valid (hexWheelReal_edges_unit (⟨1, by decide⟩, ⟨2, by decide⟩) (by decide))
  have c0 := (col (v ⟨0, by decide⟩)).isLt
  have c1 := (col (v ⟨1, by decide⟩)).isLt
  have c2 := (col (v ⟨2, by decide⟩)).isLt
  have hv01 : (col (v ⟨0, by decide⟩)).val ≠ (col (v ⟨1, by decide⟩)).val :=
    fun h => h01 (Fin.ext h)
  have hv02 : (col (v ⟨0, by decide⟩)).val ≠ (col (v ⟨2, by decide⟩)).val :=
    fun h => h02 (Fin.ext h)
  have hv12 : (col (v ⟨1, by decide⟩)).val ≠ (col (v ⟨2, by decide⟩)).val :=
    fun h => h12 (Fin.ext h)
  omega

theorem hexWheelGraph_colorable_three : Nonempty (hexWheelGraph.Coloring (Fin 3)) := by
  classical
  have hmem : ∀ v : (hexWheelFinset : Set (EuclideanSpace ℝ (Fin 2))),
      ∃ i : Fin 7, hexWheelReal i = v.1 := fun v => by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp v.2) with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  choose idx hidx using hmem
  refine ⟨SimpleGraph.Coloring.mk (fun v => hexWheel3Coloring (idx v)) ?_⟩
  intro v w hadj heq
  dsimp only at heq
  have hadj' : dist (hexWheelReal (idx v)) (hexWheelReal (idx w)) = 1 := by
    rw [hidx v, hidx w]
    exact hadj
  have hsq : quadInt3ToReal (sqDistQ3 (hexWheelVertex (idx v)) (hexWheelVertex (idx w))) = 4 := by
    have h1 : dist (hexWheelReal (idx v)) (hexWheelReal (idx w)) ^ 2 = 1 := by
      rw [hadj']; norm_num
    rw [hexWheelReal, hexWheelReal, dist_sq_quadInt3PointToEuclidean] at h1
    linarith
  have hne : idx v ≠ idx w := by
    intro h
    rw [h, dist_self] at hadj'
    norm_num at hadj'
  generalize hi : idx v = i at hsq heq hne
  generalize hj : idx w = j at hsq heq hne
  fin_cases i <;> fin_cases j <;> dsimp only at hsq heq hne
  all_goals try exact absurd rfl hne
  all_goals try exact absurd heq (by decide)
  all_goals
    dsimp only [hexWheelVertex, sqDistQ3, QuadInt.sub, QuadInt.add, QuadInt.mul,
      quadInt3ToReal] at hsq
    norm_num at hsq

theorem hexWheelGraph_chromaticNumber_eq_three : hexWheelGraph.chromaticNumber = 3 := by
  have h := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable
    (G := hexWheelGraph) (n := 2)).mpr
    ⟨hexWheelGraph_colorable_three, not_nonempty_iff.mpr hexWheelGraph_not_colorable_two⟩
  simpa using h

/-- **Master Real Embedding Theorem for de Grey's `H_7` (7-Vertex 12-Edge Hexagonal Wheel):** -/
theorem hexWheel_H7_embeds_in_euclideanUnitDistGraph :
    Function.Injective hexWheelReal ∧
      hexWheelFinset.card = 7 ∧
      (∀ e ∈ hexWheelEdges, euclideanUnitDistGraph.Adj (hexWheelReal e.1) (hexWheelReal e.2)) ∧
      hexWheelGraph.chromaticNumber = 3 :=
  ⟨hexWheelReal_injective, hexWheelFinset_card, hexWheelReal_edges_unit,
   hexWheelGraph_chromaticNumber_eq_three⟩

/-! ## Section 3: Full Euclidean Isometry Automorphism Theorem -/

/-- **Full Euclidean Isometry Automorphism Theorem:**
    Every bijective isometry `Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)`
    induces a graph automorphism `euclideanUnitDistGraph ≃g euclideanUnitDistGraph`. -/
def isometry_aut_unitDistGraph
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) :
    euclideanUnitDistGraph ≃g euclideanUnitDistGraph where
  toEquiv := Φ.toEquiv
  map_rel_iff' := by
    intro x y
    change dist (Φ x) (Φ y) = 1 ↔ dist x y = 1
    rw [Φ.dist_eq x y]

/-- Any proper coloring of `euclideanUnitDistGraph` pulls back along any planar isometry `Φ`. -/
def coloring_pullback_isometry {α : Type*}
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (c : euclideanUnitDistGraph.Coloring α) :
    euclideanUnitDistGraph.Coloring α :=
  c.comp (isometry_aut_unitDistGraph Φ).toHom

/-- Exact chromatic-number invariance of any finite planar unit-distance graph under
    an arbitrary Euclidean plane isometry `Φ : ℝ² ≃ᵢ ℝ²`. -/
theorem chromaticNumber_isometry_image
    (Φ : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2))
    (E : Finset (EuclideanSpace ℝ (Fin 2))) :
    (euclideanUnitDistGraph.induce ((E.image Φ : Finset _) : Set _)).chromaticNumber =
      (euclideanUnitDistGraph.induce (E : Set _)).chromaticNumber :=
  chromaticNumber_induce_finset_image (isometry_aut_unitDistGraph Φ) E

end ProtocolC.HadwigerNelsonClassicalBounds
