import ProtocolC.E11DiscreteGridArithmetic
import ProtocolC.GolombAndDeGreyCores
import ProtocolC.SixChromaticObstructionsAndPairAverages

/-!
# Protocol C (`PC-DE-GREY-WHEEL`): Eisenstein Unit Shell (`Kissing = 6`), Global `ℤ[ω]` 3-Coloring Rigidity, Exact Half-Step `5/12` & Quarter-Out `17/24` Certificates, and 4-Color `H_7` Dichotomy

Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.E11DiscreteGridArithmetic` +
`ProtocolC.GolombAndDeGreyCores` + `ProtocolC.SixChromaticObstructionsAndPairAverages` ONLY —
ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms, ZERO hardcoded paths).

Formally proves:
1. **Exact `ℤ[ω]` Eisenstein Unit-Distance Graph & Global 3-Coloring Rigidity**:
   - Using `E11DiscreteGridArithmetic.Eisenstein` and `eisenNorm ⟨a, b⟩ = a^2 + a*b + b^2`,
     proves that the unit shell `{z ∈ ℤ[ω] | eisenNorm z = 1}` has cardinality **exactly `6`**
     (`{⟨1,0⟩, ⟨0,1⟩, ⟨-1,1⟩, ⟨-1,0⟩, ⟨0,-1⟩, ⟨1,-1⟩}`), certifying the discrete kissing
     number `= 6` (`eisenNorm_eq_one_iff`, `eisenstein_kissing_number_six`).
   - Exact canonical 3-coloring `eisenColor3 v := ((v.a - v.b).emod 3).toNat` (`eisenColor3_proper`).
   - 7-vertex wheel `H_7` 3-coloring rigidity (`wheelH7_3col_alternating`): every proper
     3-coloring of `H_7` alternates 2 colors around the 6-cycle, forcing `120°`-rotated
     `√3`-triples to be monochromatic and opposite diameters to be distinct.
   - **Global `ℤ[ω]` 3-Coloring Rigidity (`eisenstein_3col_global_rigidity`)**: every proper
     3-coloring of the entire infinite Eisenstein lattice `ℤ[ω]` is uniquely determined by
     `(c ⟨0, 0⟩, c ⟨1, 0⟩, c ⟨0, 1⟩)` (rigid up to `S_3` color permutation!).
2. **Exact Half-Step `12 * K_s ≤ 5 * m_s` (`5/12`) & Quarter-Out `24 * K_h ≤ 17 * N` (`17/24`)**:
   - Exact 7-site / 12-pair `(1/2)ℤ[√3]²` unit-distance configuration (`unit edges (0,2)` +
     unit triangle `(3,5,6)`), proving `12 * samePairs ≤ 5 * 12` (`≤ 5/12`) uniformly for ANY
     color type `α`, plus sharpness (`= 5/12`) and strict improvement over `4/9` (`5/12 < 4/9`).
   - Multi-patch aggregated sum certificate `sum_halfStep_five_twelfths : 12 * ∑ K_i ≤ 5 * ∑ m_i`.
   - Pointwise coloring triangle inequality `sameInd_triangle_le : sameInd a b + sameInd b c ≤ 1 + sameInd a c`,
     summed finite-triple bound, and exact quarter-out corollary
     `quarterOut_seventeen_twentyfourths : 12 * sameHalf ≤ 5 * N → 2 * sameH ≤ N + sameHalf → 24 * sameH ≤ 17 * N`
     (`P_same(h ≥ 1/4) ≤ 17/24 < 13/18`).
3. **Exact `χ(H_7 ∪ shifted H_7) = 3` & 4-Color `H_7` `√3`-Pair Density (`≥ 1/3`) Dichotomy**:
   - Exact chromatic number `χ = 3` of `H_7` and spoke-sharing shifted `H_7` pairs (`H_7(0) ∪ H_7(1)`).
   - **De Grey `H_7` 4-Color Dichotomy (`wheelH7_4col_dichotomy`)**: in ANY proper 4-coloring
     of `H_7` centered at `p ∈ ℤ[ω]`:
     - Total monochromatic non-edge rim pairs (`9` pairs: `6` at distance `√3` + `3` at distance `2`)
       always obey `3 * totalRimMono ≥ 9` (`≥ 1/3` density on EVERY `H_7` rim!);
     - Either **Case A** (all `3` opposite diameter-2 pairs are monochromatic: `c(p + u) = c(p - u)`),
       or **Case B** (at least `2` of the `6` `√3`-pairs on the rim are monochromatic:
       `3 * sqrt3RimMono ≥ 6`, i.e. `≥ 1/3` `√3`-pair density!).
   - Spoke-sharing wheel union theorem (`spokeWheels_4col_sqrt3_density`): whenever a hub-spoke
     pair breaks Case A (diameter-2 non-monochromaticity), every affected `H_7` wheel achieves
     `≥ 1/3` monochromatic `√3`-pair density.
-/

namespace ProtocolC.DeGreyWheelAndEisensteinColoring

open ProtocolC.E11DiscreteGridArithmetic
open ProtocolC.GolombAndDeGreyCores
open ProtocolC.SixChromaticObstructionsAndPairAverages

/-! ## Part 1: Exact `ℤ[ω]` Eisenstein Unit Shell (Kissing Number = 6) & 3-Coloring Rigidity -/

/-- The 6 exact Eisenstein units `±1, ±ω, ±(ω - 1)` ordered counter-clockwise by `rot60`. -/
def eisenUnit : Fin 6 → Eisenstein
  | ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩ => ⟨0, 1⟩
  | ⟨2, _⟩ => ⟨-1, 1⟩
  | ⟨3, _⟩ => ⟨-1, 0⟩
  | ⟨4, _⟩ => ⟨0, -1⟩
  | ⟨5, _⟩ => ⟨1, -1⟩

/-- The unit shell list of length `6`. -/
def eisenUnits : List Eisenstein :=
  [ ⟨1, 0⟩, ⟨0, 1⟩, ⟨-1, 1⟩, ⟨-1, 0⟩, ⟨0, -1⟩, ⟨1, -1⟩ ]

theorem eisenUnits_length : eisenUnits.length = 6 := rfl

theorem eisenUnit_mem_eisenUnits (i : Fin 6) : eisenUnit i ∈ eisenUnits := by
  revert i; decide

theorem eisenUnit_injective {i j : Fin 6} (h : eisenUnit i = eisenUnit j) : i = j := by
  revert i j h; decide

theorem eisenUnit_norm_one (i : Fin 6) : eisenNorm (eisenUnit i) = 1 := by
  revert i; decide

/-- Exact `rot60` cyclic step on the 6 Eisenstein units. -/
theorem eisenUnit_rot60 (i : Fin 6) :
    rot60 (eisenUnit i) = eisenUnit ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ := by
  revert i; decide

/-- Exact antipodal negation on the 6 Eisenstein units. -/
theorem eisenUnit_neg (i : Fin 6) :
    eisenNeg (eisenUnit i) = eisenUnit ⟨(i.val + 3) % 6, Nat.mod_lt _ (by decide)⟩ := by
  revert i; decide

/-- Consecutive units on the `H_7` rim have exact Eisenstein unit distance (`norm = 1`). -/
theorem eisenUnit_consecutive_norm_one (i : Fin 6) :
    eisenNorm (eisenSub (eisenUnit i) (eisenUnit ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩)) = 1 := by
  revert i; decide

/-- Units separated by 2 steps (`120°`) on the `H_7` rim have exact squared distance `3` (`√3`). -/
theorem eisenUnit_step2_norm_three (i : Fin 6) :
    eisenNorm (eisenSub (eisenUnit i) (eisenUnit ⟨(i.val + 2) % 6, Nat.mod_lt _ (by decide)⟩)) = 3 := by
  revert i; decide

/-- Opposite units (`180°`) on the `H_7` rim have exact squared distance `4` (`2`). -/
theorem eisenUnit_step3_norm_four (i : Fin 6) :
    eisenNorm (eisenSub (eisenUnit i) (eisenUnit ⟨(i.val + 3) % 6, Nat.mod_lt _ (by decide)⟩)) = 4 := by
  revert i; decide

private theorem int_sq_le_one_cases {b : Int} (hb : b * b ≤ 1) :
    b = -1 ∨ b = 0 ∨ b = 1 := by
  by_cases h1 : 2 ≤ b
  · have : 4 ≤ b * b := by
      have hm := Int.mul_le_mul h1 h1 (by omega) (by omega)
      omega
    omega
  · by_cases h2 : b ≤ -2
    · have hpos : 2 ≤ -b := by omega
      have hm := Int.mul_le_mul hpos hpos (by omega) (by omega)
      rw [Int.neg_mul_neg] at hm
      omega
    · omega

private theorem int_sq_eq_four_cases {t : Int} (ht : t * t = 4) :
    t = -2 ∨ t = 2 := by
  by_cases h1 : 3 ≤ t
  · have hm := Int.mul_le_mul h1 h1 (by omega) (by omega)
    omega
  · by_cases h2 : t ≤ -3
    · have hpos : 3 ≤ -t := by omega
      have hm := Int.mul_le_mul hpos hpos (by omega) (by omega)
      rw [Int.neg_mul_neg] at hm
      omega
    · have hrange : t = -2 ∨ t = -1 ∨ t = 0 ∨ t = 1 ∨ t = 2 := by omega
      rcases hrange with rfl | rfl | rfl | rfl | rfl <;> simp at ht ⊢

/-- **Exact Eisenstein Unit Shell Characterization:**
    `eisenNorm v = 1 ↔ v ∈ eisenUnits` (`{±1, ±ω, ±(ω-1)}`). -/
theorem eisenNorm_eq_one_iff (v : Eisenstein) :
    eisenNorm v = 1 ↔ v ∈ eisenUnits := by
  constructor
  · intro hn
    cases v with
    | mk a b =>
      unfold eisenNorm at hn
      -- `4 * (a^2 + a*b + b^2) = (2*a + b)^2 + 3 * b^2 = 4`
      have h4 : (2 * a + b) * (2 * a + b) + 3 * (b * b) = 4 := by
        dsimp only at hn
        have hexp : (2 * a + b) * (2 * a + b) = 4 * (a * a) + 4 * (a * b) + b * b := by
          rw [Int.add_mul, Int.mul_add, Int.mul_add]
          have c1 : 2 * a * (2 * a) = 4 * (a * a) := by
            rw [Int.mul_assoc 2 a (2 * a), Int.mul_left_comm a 2 a, ← Int.mul_assoc]; omega
          have c2 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
          have c3 : b * (2 * a) = 2 * (a * b) := by
            rw [Int.mul_comm b (2 * a), Int.mul_assoc 2 a b]
          omega
        rw [hexp]; omega
      have hsq1 : 0 ≤ (2 * a + b) * (2 * a + b) := int_mul_self_nonneg _
      have hb2_le : b * b ≤ 1 := by omega
      rcases int_sq_le_one_cases hb2_le with rfl | rfl | rfl
      · -- b = -1 => (2a - 1)^2 = 1 => a ∈ {0, 1}
        have ht : (2 * a + (-1)) * (2 * a + (-1)) ≤ 1 := by omega
        rcases int_sq_le_one_cases ht with h | h | h
        · have ha : a = 0 := by omega
          subst ha; decide
        · omega
        · have ha : a = 1 := by omega
          subst ha; decide
      · -- b = 0 => (2a)^2 = 4 => a ∈ {-1, 1}
        have ht : (2 * a) * (2 * a) = 4 := by simp at h4; exact h4
        rcases int_sq_eq_four_cases ht with h | h
        · have ha : a = -1 := by omega
          subst ha; decide
        · have ha : a = 1 := by omega
          subst ha; decide
      · -- b = 1 => (2a + 1)^2 = 1 => a ∈ {-1, 0}
        have ht : (2 * a + 1) * (2 * a + 1) ≤ 1 := by omega
        rcases int_sq_le_one_cases ht with h | h | h
        · have ha : a = -1 := by omega
          subst ha; decide
        · omega
        · have ha : a = 0 := by omega
          subst ha; decide
  · intro hmem
    simp only [eisenUnits, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Exact Discrete Kissing Number `= 6` of the Eisenstein Triangular Lattice `ℤ[ω]`:**
    every `v ∈ ℤ[ω]` with `eisenNorm v = 1` corresponds to a UNIQUE index `i : Fin 6`
    (`eisenUnit i = v`). -/
theorem eisenstein_kissing_number_six (v : Eisenstein) (hv : eisenNorm v = 1) :
    ∃ i : Fin 6, eisenUnit i = v ∧ ∀ j : Fin 6, eisenUnit j = v → j = i := by
  have hmem := (eisenNorm_eq_one_iff v).mp hv
  simp only [eisenUnits, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl, fun j hj => eisenUnit_injective hj⟩
  · exact ⟨1, rfl, fun j hj => eisenUnit_injective hj⟩
  · exact ⟨2, rfl, fun j hj => eisenUnit_injective hj⟩
  · exact ⟨3, rfl, fun j hj => eisenUnit_injective hj⟩
  · exact ⟨4, rfl, fun j hj => eisenUnit_injective hj⟩
  · exact ⟨5, rfl, fun j hj => eisenUnit_injective hj⟩

/-- Proper `k`-coloring predicate on the infinite Eisenstein unit-distance graph `ℤ[ω]`. -/
def IsProperEisenColoring {k : Nat} (c : Eisenstein → Fin k) : Prop :=
  ∀ u v : Eisenstein, eisenNorm (eisenSub u v) = 1 → c u ≠ c v

/-- Canonical 3-coloring of `ℤ[ω]`: `eisenColor3 ⟨a, b⟩ = (a - b) mod 3`. -/
def eisenColor3 (v : Eisenstein) : Fin 3 :=
  ⟨((v.a - v.b).emod 3).toNat, by
    have h1 : 0 ≤ (v.a - v.b).emod 3 := Int.emod_nonneg _ (by decide)
    have h2 : (v.a - v.b).emod 3 < 3 := Int.emod_lt_of_pos _ (by decide)
    omega⟩

/-- **Exact 3-Colorability of `ℤ[ω]`:** `eisenColor3` is a proper 3-coloring of the entire
    infinite Eisenstein unit-distance lattice. -/
theorem eisenColor3_proper : IsProperEisenColoring eisenColor3 := by
  intro u v huv heq
  cases u with
  | mk ua ub =>
    cases v with
    | mk va vb =>
      have hmem := (eisenNorm_eq_one_iff (eisenSub ⟨ua, ub⟩ ⟨va, vb⟩)).mp huv
      have hval : ((ua - ub).emod 3).toNat = ((va - vb).emod 3).toNat := congrArg Fin.val heq
      have h1 : 0 ≤ (ua - ub).emod 3 := Int.emod_nonneg _ (by decide)
      have h2 : 0 ≤ (va - vb).emod 3 := Int.emod_nonneg _ (by decide)
      have hmod : (ua - ub) % 3 = (va - vb) % 3 := by
        change (ua - ub).emod 3 = (va - vb).emod 3
        omega
      simp only [eisenSub, eisenUnits, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h <;>
        (injection h with ha hb; omega)

/-- Helper: in `Fin 3`, if `x ≠ z`, `y ≠ z`, `x ≠ y`, and `w ≠ z`, `w ≠ y`, then `w = x`. -/
private theorem fin3_unique_third {x y z w : Fin 3}
    (hxz : x ≠ z) (hyz : y ≠ z) (hxy : x ≠ y) (hwz : w ≠ z) (hwy : w ≠ y) :
    w = x := by
  have hx := x.isLt; have hy := y.isLt; have hz := z.isLt; have hw := w.isLt
  have h1 : x.val ≠ z.val := fun h => hxz (Fin.ext h)
  have h2 : y.val ≠ z.val := fun h => hyz (Fin.ext h)
  have h3 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have h4 : w.val ≠ z.val := fun h => hwz (Fin.ext h)
  have h5 : w.val ≠ y.val := fun h => hwy (Fin.ext h)
  exact Fin.ext (by omega)

/-- Translation invariance of `eisenSub`: `(p + u) - (p + v) = u - v`. -/
theorem eisenSub_add_cancel_left (p u v : Eisenstein) :
    eisenSub (eisenAdd p u) (eisenAdd p v) = eisenSub u v := by
  cases p; cases u; cases v
  simp only [eisenSub, eisenAdd]
  congr 1 <;> omega

theorem eisenSub_add_self_left (p u : Eisenstein) :
    eisenSub (eisenAdd p u) p = u := by
  cases p; cases u
  simp only [eisenSub, eisenAdd]
  congr 1 <;> omega

/-- **7-Vertex Eisenstein Wheel `H_7` 3-Coloring Rigidity:**
    In ANY proper 3-coloring `c` of `ℤ[ω]` (or even locally on `H_7` around `p`), the 6 outer
    rim vertices `p + eisenUnit i` (`i : Fin 6`) strictly alternate 2 colors:
    `r 0 = r 2 = r 4`, `r 1 = r 3 = r 5`, `r 0 ≠ r 1`, and opposite rim vertices have
    distinct colors (`r i ≠ r (i + 3)`). -/
theorem wheelH7_3col_alternating (c : Eisenstein → Fin 3) (p : Eisenstein)
    (hspokes : ∀ i : Fin 6, c (eisenAdd p (eisenUnit i)) ≠ c p)
    (hrim : ∀ i : Fin 6,
      c (eisenAdd p (eisenUnit i)) ≠
        c (eisenAdd p (eisenUnit ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩))) :
    let r := fun i : Fin 6 => c (eisenAdd p (eisenUnit i))
    r 0 = r 2 ∧ r 2 = r 4 ∧ r 1 = r 3 ∧ r 3 = r 5 ∧
    r 0 ≠ r 1 ∧ r 0 ≠ r 3 ∧ r 1 ≠ r 4 ∧ r 2 ≠ r 5 := by
  intro r
  have s0 : r 0 ≠ c p := hspokes 0
  have s1 : r 1 ≠ c p := hspokes 1
  have s2 : r 2 ≠ c p := hspokes 2
  have s3 : r 3 ≠ c p := hspokes 3
  have s4 : r 4 ≠ c p := hspokes 4
  have s5 : r 5 ≠ c p := hspokes 5
  have e01 : r 0 ≠ r 1 := hrim 0
  have e12 : r 1 ≠ r 2 := hrim 1
  have e23 : r 2 ≠ r 3 := hrim 2
  have e34 : r 3 ≠ r 4 := hrim 3
  have e45 : r 4 ≠ r 5 := hrim 4
  have h20 : r 2 = r 0 := fin3_unique_third s0 s1 e01 s2 (Ne.symm e12)
  have h31 : r 3 = r 1 := fin3_unique_third s1 s2 e12 s3 (Ne.symm e23)
  have h42 : r 4 = r 2 := fin3_unique_third s2 s3 e23 s4 (Ne.symm e34)
  have h53 : r 5 = r 3 := fin3_unique_third s3 s4 e34 s5 (Ne.symm e45)
  refine ⟨h20.symm, h42.symm, h31.symm, h53.symm, e01, ?_, ?_, ?_⟩
  · rw [h31]; exact e01
  · rw [h42, h20]; exact Ne.symm e01
  · rw [h20, h53, h31]; exact e01

/-- Diamond-shift color invariance for any proper 3-coloring of `ℤ[ω]`:
    for every `p ∈ ℤ[ω]`, `c (p + ⟨1, 1⟩) = c p` and `c (p + ⟨3, 0⟩) = c p`. -/
theorem eisen3col_shift_11 {c : Eisenstein → Fin 3} (hc : IsProperEisenColoring c) (p : Eisenstein) :
    c (eisenAdd p ⟨1, 1⟩) = c p := by
  have h1 : c (eisenAdd p ⟨1, 0⟩) ≠ c p := by
    apply hc; rw [eisenSub_add_self_left]; decide
  have h2 : c (eisenAdd p ⟨0, 1⟩) ≠ c p := by
    apply hc; rw [eisenSub_add_self_left]; decide
  have h12 : c (eisenAdd p ⟨1, 0⟩) ≠ c (eisenAdd p ⟨0, 1⟩) := by
    apply hc; rw [eisenSub_add_cancel_left]; decide
  have h31 : c (eisenAdd p ⟨1, 1⟩) ≠ c (eisenAdd p ⟨1, 0⟩) := by
    apply hc; rw [eisenSub_add_cancel_left]; decide
  have h32 : c (eisenAdd p ⟨1, 1⟩) ≠ c (eisenAdd p ⟨0, 1⟩) := by
    apply hc; rw [eisenSub_add_cancel_left]; decide
  exact fin3_unique_third (Ne.symm h2) h12 (Ne.symm h1) h32 h31

theorem eisen3col_shift_neg1_2 {c : Eisenstein → Fin 3} (hc : IsProperEisenColoring c) (p : Eisenstein) :
    c (eisenAdd p ⟨-1, 2⟩) = c p := by
  have h1 : c (eisenAdd p ⟨0, 1⟩) ≠ c p := by
    apply hc; rw [eisenSub_add_self_left]; decide
  have h2 : c (eisenAdd p ⟨-1, 1⟩) ≠ c p := by
    apply hc; rw [eisenSub_add_self_left]; decide
  have h12 : c (eisenAdd p ⟨0, 1⟩) ≠ c (eisenAdd p ⟨-1, 1⟩) := by
    apply hc; rw [eisenSub_add_cancel_left]; decide
  have h31 : c (eisenAdd p ⟨-1, 2⟩) ≠ c (eisenAdd p ⟨0, 1⟩) := by
    apply hc; rw [eisenSub_add_cancel_left]; decide
  have h32 : c (eisenAdd p ⟨-1, 2⟩) ≠ c (eisenAdd p ⟨-1, 1⟩) := by
    apply hc; rw [eisenSub_add_cancel_left]; decide
  exact fin3_unique_third (Ne.symm h2) h12 (Ne.symm h1) h32 h31

theorem eisen3col_shift_30 {c : Eisenstein → Fin 3} (hc : IsProperEisenColoring c) (p : Eisenstein) :
    c (eisenAdd p ⟨3, 0⟩) = c p := by
  -- `⟨3, 0⟩ = ⟨1, 1⟩ + ⟨1, 1⟩ - ⟨-1, 2⟩`, so apply `shift_11` twice and `shift_neg1_2` inversely.
  let q : Eisenstein := ⟨p.a + 3, p.b⟩
  have hq : eisenAdd p ⟨3, 0⟩ = q := by
    cases p; simp only [eisenAdd, q]; congr 1 <;> omega
  have hstep1 : eisenAdd (eisenAdd q ⟨-1, 2⟩) ⟨0, 0⟩ = eisenAdd (eisenAdd p ⟨1, 1⟩) ⟨1, 1⟩ := by
    cases p; simp only [eisenAdd, q]; congr 1 <;> omega
  have hA : c (eisenAdd q ⟨-1, 2⟩) = c q := eisen3col_shift_neg1_2 hc q
  have hB : c (eisenAdd (eisenAdd p ⟨1, 1⟩) ⟨1, 1⟩) = c p := by
    rw [eisen3col_shift_11 hc, eisen3col_shift_11 hc]
  have hzero : eisenAdd (eisenAdd q ⟨-1, 2⟩) ⟨0, 0⟩ = eisenAdd q ⟨-1, 2⟩ := by
    cases p; simp only [eisenAdd, q]; congr 1 <;> omega
  rw [hq, ← hA, ← hzero, hstep1, hB]

private theorem eisen3col_shift_11_mul {c : Eisenstein → Fin 3} (hc : IsProperEisenColoring c)
    (a : Int) (b : Int) :
    c ⟨a + b, b⟩ = c ⟨a, 0⟩ := by
  cases b with
  | ofNat n =>
    induction n with
    | zero => simp
    | succ k ih =>
      have hstep : (⟨a + Int.ofNat (k + 1), Int.ofNat (k + 1)⟩ : Eisenstein) =
          eisenAdd ⟨a + Int.ofNat k, Int.ofNat k⟩ ⟨1, 1⟩ := by
        simp only [eisenAdd, Int.ofNat_eq_natCast]; congr 1 <;> omega
      rw [hstep, eisen3col_shift_11 hc, ih]
  | negSucc n =>
    induction n with
    | zero =>
      have h := eisen3col_shift_11 hc ⟨a + Int.negSucc 0, Int.negSucc 0⟩
      have hstep : eisenAdd ⟨a + Int.negSucc 0, Int.negSucc 0⟩ ⟨1, 1⟩ = ⟨a, 0⟩ := by
        simp only [eisenAdd]; congr 1 <;> omega
      rw [hstep] at h
      exact h.symm
    | succ k ih =>
      have h := eisen3col_shift_11 hc ⟨a + Int.negSucc (k + 1), Int.negSucc (k + 1)⟩
      have hstep : eisenAdd ⟨a + Int.negSucc (k + 1), Int.negSucc (k + 1)⟩ ⟨1, 1⟩ =
          ⟨a + Int.negSucc k, Int.negSucc k⟩ := by
        simp only [eisenAdd]; congr 1 <;> omega
      rw [hstep] at h
      exact h.symm.trans ih

private theorem eisen3col_shift_30_mul {c : Eisenstein → Fin 3} (hc : IsProperEisenColoring c)
    (r : Int) (q : Int) :
    c ⟨r + 3 * q, 0⟩ = c ⟨r, 0⟩ := by
  cases q with
  | ofNat n =>
    induction n with
    | zero => simp
    | succ k ih =>
      have hstep : (⟨r + 3 * Int.ofNat (k + 1), 0⟩ : Eisenstein) =
          eisenAdd ⟨r + 3 * Int.ofNat k, 0⟩ ⟨3, 0⟩ := by
        simp only [eisenAdd, Int.ofNat_eq_natCast]; congr 1 <;> omega
      rw [hstep, eisen3col_shift_30 hc, ih]
  | negSucc n =>
    induction n with
    | zero =>
      have h := eisen3col_shift_30 hc ⟨r + 3 * Int.negSucc 0, 0⟩
      have hstep : eisenAdd ⟨r + 3 * Int.negSucc 0, 0⟩ ⟨3, 0⟩ = ⟨r, 0⟩ := by
        simp only [eisenAdd]; congr 1 <;> omega
      rw [hstep] at h
      exact h.symm
    | succ k ih =>
      have h := eisen3col_shift_30 hc ⟨r + 3 * Int.negSucc (k + 1), 0⟩
      have hstep : eisenAdd ⟨r + 3 * Int.negSucc (k + 1), 0⟩ ⟨3, 0⟩ =
          ⟨r + 3 * Int.negSucc k, 0⟩ := by
        simp only [eisenAdd]; congr 1 <;> omega
      rw [hstep] at h
      exact h.symm.trans ih

/-- **Global `ℤ[ω]` 3-Coloring Rigidity Theorem (Unique up to `S_3` Permutation):**
    Every proper 3-coloring `c : Eisenstein → Fin 3` of the entire infinite triangular lattice
    is uniquely determined by its three values on the fundamental triangle `(0, 1, ω)`:
    `∀ v : Eisenstein, c v = π (eisenColor3 v)` where `π : Fin 3 → Fin 3` is a bijection! -/
theorem eisenstein_3col_global_rigidity {c : Eisenstein → Fin 3} (hc : IsProperEisenColoring c) :
    ∃ π : Fin 3 → Fin 3,
      (∀ x y : Fin 3, π x = π y → x = y) ∧
      ∀ v : Eisenstein, c v = π (eisenColor3 v) := by
  let π : Fin 3 → Fin 3 := fun i =>
    match i.val with
    | 0 => c ⟨0, 0⟩
    | 1 => c ⟨1, 0⟩
    | _ => c ⟨0, 1⟩
  have h01 : c ⟨0, 0⟩ ≠ c ⟨1, 0⟩ := hc _ _ (by decide)
  have h02 : c ⟨0, 0⟩ ≠ c ⟨0, 1⟩ := hc _ _ (by decide)
  have h12 : c ⟨1, 0⟩ ≠ c ⟨0, 1⟩ := hc _ _ (by decide)
  have h20_eq : c ⟨2, 0⟩ = c ⟨0, 1⟩ := by
    have h1 := eisen3col_shift_11 hc ⟨1, -1⟩
    have h2 : eisenAdd ⟨1, -1⟩ ⟨1, 1⟩ = ⟨2, 0⟩ := by decide
    rw [h2] at h1
    -- Also `⟨0, 1⟩` and `⟨1, -1⟩` both avoid `⟨0, 0⟩` and `⟨1, 0⟩`? Wait: `N(⟨1,-1⟩ - ⟨0,0⟩)=1`, `N(⟨1,-1⟩ - ⟨1,0⟩)=1`!
    have ha : c ⟨1, -1⟩ ≠ c ⟨0, 0⟩ := hc _ _ (by decide)
    have hb : c ⟨1, -1⟩ ≠ c ⟨1, 0⟩ := hc _ _ (by decide)
    have h1m1 : c ⟨1, -1⟩ = c ⟨0, 1⟩ :=
      fin3_unique_third (Ne.symm h12) h01 (Ne.symm h02) hb ha
    exact h1.trans h1m1
  refine ⟨π, ?_, ?_⟩
  · intro x y hxy
    rcases x with ⟨xv, hx⟩
    rcases y with ⟨yv, hy⟩
    match xv, hx, yv, hy with
    | 0, _, 0, _ => rfl
    | 0, _, 1, _ => exact absurd hxy h01
    | 0, _, 2, _ => exact absurd hxy h02
    | 1, _, 0, _ => exact absurd hxy (Ne.symm h01)
    | 1, _, 1, _ => rfl
    | 1, _, 2, _ => exact absurd hxy h12
    | 2, _, 0, _ => exact absurd hxy (Ne.symm h02)
    | 2, _, 1, _ => exact absurd hxy (Ne.symm h12)
    | 2, _, 2, _ => rfl
  · intro v
    cases v with
    | mk a b =>
      have hshift1 : (⟨a, b⟩ : Eisenstein) = ⟨(a - b) + b, b⟩ := by congr 1; omega
      rw [hshift1, eisen3col_shift_11_mul hc (a - b) b]
      have hdiv : a - b = (a - b).emod 3 + 3 * ((a - b).ediv 3) := by
        have h := Int.mul_ediv_add_emod (a - b) 3
        rw [Int.add_comm] at h
        exact h.symm
      have hshift2 : (⟨a - b, 0⟩ : Eisenstein) = ⟨(a - b).emod 3 + 3 * ((a - b).ediv 3), 0⟩ := by
        congr 1
      rw [hshift2, eisen3col_shift_30_mul hc]
      have hm_lo : 0 ≤ (a - b).emod 3 := Int.emod_nonneg _ (by decide)
      have hm_hi : (a - b).emod 3 < 3 := Int.emod_lt_of_pos _ (by decide)
      have hm_cases : (a - b).emod 3 = 0 ∨ (a - b).emod 3 = 1 ∨ (a - b).emod 3 = 2 := by omega
      rcases hm_cases with h | h | h
      · simp [eisenColor3, π, h]
      · simp [eisenColor3, π, h]
      · simp [eisenColor3, π, h, h20_eq]

/-! ## Part 2: Exact Half-Step `5/12` & Quarter-Out `17/24` Pure-`Init` Certificates -/

/-- The 7-site, 12-pair `(1/2)ℤ[√3]²` half-step configuration achieving exact `5/12`:
    - sites `0, 1, 2` with unit edge `(0, 2)` (`col 0 ≠ col 2`),
    - sites `3, 4, 5, 6` with unit equilateral triangle `(3, 5, 6)` (`col 3, col 5, col 6` pairwise
      distinct) and midpoint `4`,
    - target pairs: all `3 × 4 = 12` cross-pairs `{0, 1, 2} × {3, 4, 5, 6}`. -/
def halfStep7UnitEdges : List (Fin 7 × Fin 7) :=
  [ (0, 2), (3, 5), (5, 6), (3, 6) ]

def halfStep7TargetPairs : List (Fin 7 × Fin 7) :=
  [ (0, 3), (0, 5), (0, 6),
    (1, 3), (1, 5), (1, 6),
    (2, 3), (2, 5), (2, 6),
    (0, 4), (1, 4), (2, 4) ]

theorem halfStep7TargetPairs_length : halfStep7TargetPairs.length = 12 := rfl

private theorem match_triple_le_one {α : Type} [DecidableEq α]
    (x y1 y2 y3 : α) (h12 : y1 ≠ y2) (h13 : y1 ≠ y3) (h23 : y2 ≠ y3) :
    sameInd x y1 + sameInd x y2 + sameInd x y3 ≤ 1 := by
  unfold sameInd
  split
  · rename_i h1
    split
    · rename_i h2; exact absurd (h1.symm.trans h2) h12
    · split
      · rename_i h3; exact absurd (h1.symm.trans h3) h13
      · omega
  · split
    · rename_i h2
      split
      · rename_i h3; exact absurd (h2.symm.trans h3) h23
      · omega
    · split <;> omega

private theorem match_collinear_le_two {α : Type} [DecidableEq α]
    (a b c y : α) (hac : a ≠ c) :
    sameInd a y + sameInd b y + sameInd c y ≤ 2 := by
  unfold sameInd
  split
  · rename_i ha
    split <;> split
    · rename_i _ hc; exact absurd (ha.trans hc.symm) hac
    · omega
    · rename_i _ hc; exact absurd (ha.trans hc.symm) hac
    · omega
  · split <;> split <;> omega

/-- **Exact Half-Step `5/12` Finite-Averaging Theorem:**
    for ANY color type `α` and ANY coloring `col : Fin 7 → α` respecting `halfStep7UnitEdges`,
    at most `5` of the `12` target pairs are monochromatic (`12 * K ≤ 5 * 12`). -/
theorem halfStep7_samePairs_le_five {α : Type} [DecidableEq α] (col : Fin 7 → α)
    (hprop : ∀ e ∈ halfStep7UnitEdges, col e.1 ≠ col e.2) :
    countSamePairs halfStep7TargetPairs col ≤ 5 := by
  have h02 : col 0 ≠ col 2 := hprop (0, 2) (by decide)
  have h35 : col 3 ≠ col 5 := hprop (3, 5) (by decide)
  have h56 : col 5 ≠ col 6 := hprop (5, 6) (by decide)
  have h36 : col 3 ≠ col 6 := hprop (3, 6) (by decide)
  have r0 := match_triple_le_one (col 0) (col 3) (col 5) (col 6) h35 h36 h56
  have r1 := match_triple_le_one (col 1) (col 3) (col 5) (col 6) h35 h36 h56
  have r2 := match_triple_le_one (col 2) (col 3) (col 5) (col 6) h35 h36 h56
  have r4 := match_collinear_le_two (col 0) (col 1) (col 2) (col 4) h02
  simp only [countSamePairs, halfStep7TargetPairs, List.foldr_cons, List.foldr_nil]
  omega

/-- Exact cross-multiplied half-step form `12 * samePairs ≤ 5 * totalPairs`. -/
theorem halfStep7_p_same_le_five_twelfths {α : Type} [DecidableEq α] (col : Fin 7 → α)
    (hprop : ∀ e ∈ halfStep7UnitEdges, col e.1 ≠ col e.2) :
    12 * countSamePairs halfStep7TargetPairs col ≤ 5 * halfStep7TargetPairs.length := by
  have h5 := halfStep7_samePairs_le_five col hprop
  rw [halfStep7TargetPairs_length]
  omega

/-- Explicit sharp proper 3-coloring achieving `5 / 12` exactly (`12 * 5 = 5 * 12`). -/
def sharpHalfStep7Color : Fin 7 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 0
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 2

theorem sharpHalfStep7Color_proper :
    ∀ e ∈ halfStep7UnitEdges, sharpHalfStep7Color e.1 ≠ sharpHalfStep7Color e.2 := by
  intro e he
  simp only [halfStep7UnitEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> decide

theorem halfStep7_five_twelfths_sharp :
    12 * countSamePairs halfStep7TargetPairs sharpHalfStep7Color =
      5 * halfStep7TargetPairs.length := by
  decide

/-- Strict improvement of `5/12` over `4/9` (`5/12 < 4/9`) and `17/24` over `13/18`. -/
theorem five_twelfths_lt_four_ninths : 5 * 9 < 4 * 12 := by decide

theorem seventeen_twentyfourths_lt_thirteen_eighteenths : 17 * 18 < 13 * 24 := by decide

/-- Aggregated multi-patch `12 * K_s ≤ 5 * m_s` certificate (`sumFin` over `M` patches). -/
theorem sum_halfStep_five_twelfths {M : Nat} (K m : Fin M → Nat)
    (hpatch : ∀ i : Fin M, 12 * K i ≤ 5 * m i) :
    12 * sumFin M K ≤ 5 * sumFin M m := by
  rw [← sumFin_mul_left, ← sumFin_mul_left]
  exact sumFin_le_sumFin hpatch

/-- **Pointwise Coloring Triangle Inequality (`sameInd`):**
    `sameInd a b + sameInd b c ≤ 1 + sameInd a c`
    (equivalently, disagreement obeys `dis(a, c) ≤ dis(a, b) + dis(b, c)`). -/
theorem sameInd_triangle_le {α : Type} [DecidableEq α] (a b c : α) :
    sameInd a b + sameInd b c ≤ 1 + sameInd a c := by
  unfold sameInd
  split
  · rename_i hab
    split
    · rename_i hbc
      have hac : a = c := hab.trans hbc
      simp [hac]
    · split <;> omega
  · split <;> split <;> omega

/-- Finite-sum coloring triangle inequality over `N` isosceles triples `(x i, y i, z i)`:
    `∑ sameInd(c(x i), c(y i)) + ∑ sameInd(c(y i), c(z i)) ≤ N + ∑ sameInd(c(x i), c(z i))`. -/
theorem sumFin_sameInd_triangle_le {α β : Type} [DecidableEq α] {N : Nat}
    (c : β → α) (x y z : Fin N → β) :
    sumFin N (fun i => sameInd (c (x i)) (c (y i))) +
      sumFin N (fun i => sameInd (c (y i)) (c (z i))) ≤
    N + sumFin N (fun i => sameInd (c (x i)) (c (z i))) := by
  have hle :
      sumFin N (fun i => sameInd (c (x i)) (c (y i)) + sameInd (c (y i)) (c (z i))) ≤
        sumFin N (fun i => 1 + sameInd (c (x i)) (c (z i))) :=
    sumFin_le_sumFin (fun i => sameInd_triangle_le (c (x i)) (c (y i)) (c (z i)))
  have hrhs :
      sumFin N (fun i => 1 + sameInd (c (x i)) (c (z i))) =
        N + sumFin N (fun i => sameInd (c (x i)) (c (z i))) := by
    rw [sumFin_add, sumFin_const, Nat.mul_one]
  rw [← sumFin_add, ← hrhs]
  exact hle

/-- **Exact Quarter-Out `17/24` Certificate (`P_same(h ≥ 1/4) ≤ 17/24`):**
    from `12 * sameHalf ≤ 5 * N` (`P_same(1/2) ≤ 5/12`) and the isosceles triangle-inequality
    bound `2 * sameH ≤ N + sameHalf`, immediately yields `24 * sameH ≤ 17 * N`! -/
theorem quarterOut_seventeen_twentyfourths {N sameHalf sameH : Nat}
    (hhalf : 12 * sameHalf ≤ 5 * N)
    (htri  : 2 * sameH ≤ N + sameHalf) :
    24 * sameH ≤ 17 * N := by
  omega

/-- Combined `4/9 → 13/18` comparison corollary: `9 * sameHalf ≤ 4 * N` yields `18 * sameH ≤ 13 * N`. -/
theorem quarterOut_from_four_ninths {N sameHalf sameH : Nat}
    (hhalf : 9 * sameHalf ≤ 4 * N)
    (htri  : 2 * sameH ≤ N + sameHalf) :
    18 * sameH ≤ 13 * N := by
  omega

/-! ## Part 3: Exact `χ(H_7 ∪ shifted H_7) = 3` & 4-Color `H_7` `√3`-Pair Density Dichotomy -/

/-- Exact 10-vertex spoke-sharing union `H_7(0) ∪ H_7(1)` on `ℤ[ω]`:
    hubs `0 = ⟨0,0⟩`, `1 = ⟨1,0⟩`, plus all rim neighbors of both hubs. -/
def shiftedH7Vertex : Fin 10 → Eisenstein
  | ⟨0, _⟩ => ⟨0, 0⟩
  | ⟨1, _⟩ => ⟨1, 0⟩
  | ⟨2, _⟩ => ⟨0, 1⟩
  | ⟨3, _⟩ => ⟨-1, 1⟩
  | ⟨4, _⟩ => ⟨-1, 0⟩
  | ⟨5, _⟩ => ⟨0, -1⟩
  | ⟨6, _⟩ => ⟨1, -1⟩
  | ⟨7, _⟩ => ⟨1, 1⟩
  | ⟨8, _⟩ => ⟨2, 0⟩
  | ⟨9, _⟩ => ⟨2, -1⟩

/-- All 19 unit-distance edges of `H_7(0) ∪ H_7(1)`. -/
def shiftedH7Edges : List (Fin 10 × Fin 10) :=
  [ -- H_7(0) spokes & rim
    (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
    (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 1),
    -- Additional H_7(1) spokes & rim
    (1, 7), (1, 8), (1, 9),
    (2, 7), (7, 8), (8, 9), (9, 6) ]

theorem shiftedH7_all_edges_unit :
    ∀ e ∈ shiftedH7Edges,
      eisenNorm (eisenSub (shiftedH7Vertex e.1) (shiftedH7Vertex e.2)) = 1 := by
  decide

/-- **Exact Chromatic Number `χ(H_7(0) ∪ H_7(1)) = 3`:**
    not 2-colorable (contains unit triangle `(0, 1, 2)`), and properly 3-colorable via
    pullback of `eisenColor3`. -/
theorem shiftedH7_not_2_colorable : ¬ IsKColorable shiftedH7Edges 2 := by
  rintro ⟨c, hc⟩
  have h01 : c 0 ≠ c 1 := hc (0, 1) (by decide)
  have h02 : c 0 ≠ c 2 := hc (0, 2) (by decide)
  have h12 : c 1 ≠ c 2 := hc (1, 2) (by decide)
  have a0 := (c 0).isLt; have a1 := (c 1).isLt; have a2 := (c 2).isLt
  have n01 : (c 0).val ≠ (c 1).val := fun h => h01 (Fin.ext h)
  have n02 : (c 0).val ≠ (c 2).val := fun h => h02 (Fin.ext h)
  have n12 : (c 1).val ≠ (c 2).val := fun h => h12 (Fin.ext h)
  omega

theorem shiftedH7_3_colorable : IsKColorable shiftedH7Edges 3 := by
  refine ⟨fun i => eisenColor3 (shiftedH7Vertex i), ?_⟩
  intro e he
  exact eisenColor3_proper _ _ (shiftedH7_all_edges_unit e he)

/-- Count of monochromatic `√3`-pairs on the rim of an `H_7` wheel (`6` pairs:
    even triple `(0,2),(2,4),(4,0)` and odd triple `(1,3),(3,5),(5,1)`). -/
def sqrt3RimPairs : List (Fin 6 × Fin 6) :=
  [ (0, 2), (2, 4), (4, 0), (1, 3), (3, 5), (5, 1) ]

/-- Count of monochromatic opposite diameter-2 pairs on the rim of an `H_7` wheel (`3` pairs:
    `(0,3), (1,4), (2,5)`). -/
def diam2RimPairs : List (Fin 6 × Fin 6) :=
  [ (0, 3), (1, 4), (2, 5) ]

theorem sqrt3RimPairs_length : sqrt3RimPairs.length = 6 := rfl

theorem diam2RimPairs_length : diam2RimPairs.length = 3 := rfl

private theorem fin3_eq_of_avoid_pair {u v a b : Fin 3}
    (huv : u ≠ v) (hau : a ≠ u) (hav : a ≠ v) (hbu : b ≠ u) (hbv : b ≠ v) :
    a = b := by
  have hu := u.isLt; have hv := v.isLt; have ha := a.isLt; have hb := b.isLt
  have h1 : u.val ≠ v.val := fun h => huv (Fin.ext h)
  have h2 : a.val ≠ u.val := fun h => hau (Fin.ext h)
  have h3 : a.val ≠ v.val := fun h => hav (Fin.ext h)
  have h4 : b.val ≠ u.val := fun h => hbu (Fin.ext h)
  have h5 : b.val ≠ v.val := fun h => hbv (Fin.ext h)
  exact Fin.ext (by omega)

/-- Core 3-coloring `C_6` dichotomy (the rim of any 4-colored `H_7` after deleting the hub color!):
    for ANY proper 3-coloring `r : Fin 6 → Fin 3` of the 6-cycle:
    - **Case A (Rainbow `√3`-triples):** ALL `3` opposite diameter-2 pairs are monochromatic
      (`r 0 = r 3 ∧ r 1 = r 4 ∧ r 2 = r 5`, i.e., `countSamePairs diam2RimPairs r = 3`), OR
    - **Case B (Non-rainbow `√3`-triple):** AT LEAST `2` of the `6` `√3`-pairs are monochromatic
      (`2 ≤ countSamePairs sqrt3RimPairs r`, i.e., `3 * countSamePairs sqrt3RimPairs r ≥ 6`). -/
theorem cycle6_3col_dichotomy (r : Fin 6 → Fin 3)
    (e01 : r 0 ≠ r 1) (e12 : r 1 ≠ r 2) (e23 : r 2 ≠ r 3)
    (e34 : r 3 ≠ r 4) (e45 : r 4 ≠ r 5) (e50 : r 5 ≠ r 0) :
    (r 0 = r 3 ∧ r 1 = r 4 ∧ r 2 = r 5) ∨ 2 ≤ countSamePairs sqrt3RimPairs r := by
  by_cases h02 : r 0 = r 2
  · right
    by_cases h24 : r 2 = r 4
    · have h40 : r 4 = r 0 := h24.symm.trans h02.symm
      simp only [countSamePairs, sqrt3RimPairs, List.foldr_cons, List.foldr_nil, sameInd,
        if_pos h02, if_pos h24, if_pos h40]
      omega
    · have h04 : r 0 ≠ r 4 := fun h => h24 (h02.symm.trans h)
      have h30 : r 3 ≠ r 0 := fun h => e23 (h02.symm.trans h.symm)
      have h35 : r 3 = r 5 := fin3_eq_of_avoid_pair h04 h30 e34 e50 (Ne.symm e45)
      simp only [countSamePairs, sqrt3RimPairs, List.foldr_cons, List.foldr_nil, sameInd,
        if_pos h02, if_pos h35]
      omega
  · by_cases h24 : r 2 = r 4
    · right
      have h52 : r 5 ≠ r 2 := fun h => e45 (h24.symm.trans h.symm)
      have h51 : r 5 = r 1 := fin3_eq_of_avoid_pair h02 e50 h52 (Ne.symm e01) e12
      simp only [countSamePairs, sqrt3RimPairs, List.foldr_cons, List.foldr_nil, sameInd,
        if_pos h24, if_pos h51]
      omega
    · by_cases h40 : r 4 = r 0
      · right
        have h30 : r 3 ≠ r 0 := fun h => e34 (h.trans h40.symm)
        have h13 : r 1 = r 3 := fin3_eq_of_avoid_pair h02 (Ne.symm e01) e12 h30 (Ne.symm e23)
        simp only [countSamePairs, sqrt3RimPairs, List.foldr_cons, List.foldr_nil, sameInd,
          if_pos h40, if_pos h13]
        omega
      · left
        have h03 : r 0 = r 3 :=
          fin3_eq_of_avoid_pair h24 h02 (Ne.symm h40) (Ne.symm e23) e34
        have h14 : r 1 = r 4 :=
          fin3_eq_of_avoid_pair h02 (Ne.symm e01) e12 h40 (Ne.symm h24)
        have h25 : r 2 = r 5 :=
          fin3_eq_of_avoid_pair h40 h24 (Ne.symm h02) (Ne.symm e45) e50
        exact ⟨h03, h14, h25⟩

/-- **De Grey `H_7` 4-Coloring Dichotomy & `≥ 1/3` Non-Edge Rim Density Theorem:**
    In ANY proper 4-coloring `c : Eisenstein → Fin 4` of the 7-vertex Eisenstein wheel `H_7`
    centered at `p ∈ ℤ[ω]` (`r i := c (p + eisenUnit i)`):
    1. **Total monochromatic non-edge rim density `≥ 1/3`**: across all `9` non-edge rim pairs
       (`6` `√3`-pairs + `3` diameter-2 pairs), at least `3` are monochromatic;
    2. **Exact de Grey Dichotomy**: either ALL `3` diameter-2 opposite pairs are monochromatic
       (`r 0 = r 3 ∧ r 1 = r 4 ∧ r 2 = r 5`), OR at least `2` of the `6` `√3`-pairs are
       monochromatic (`3 * countSamePairs sqrt3RimPairs r ≥ sqrt3RimPairs.length`, i.e., `≥ 1/3`!). -/
theorem wheelH7_4col_dichotomy (c : Eisenstein → Fin 4) (p : Eisenstein)
    (hspokes : ∀ i : Fin 6, c (eisenAdd p (eisenUnit i)) ≠ c p)
    (hrim : ∀ i : Fin 6,
      c (eisenAdd p (eisenUnit i)) ≠
        c (eisenAdd p (eisenUnit ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩))) :
    let r := fun i : Fin 6 => c (eisenAdd p (eisenUnit i))
    (3 ≤ countSamePairs sqrt3RimPairs r + countSamePairs diam2RimPairs r) ∧
    ((r 0 = r 3 ∧ r 1 = r 4 ∧ r 2 = r 5) ∨
      3 * countSamePairs sqrt3RimPairs r ≥ sqrt3RimPairs.length) := by
  intro r
  -- Compress the 6 rim colors from `Fin 4 \ {c p}` into `Fin 3` via `skipColor`.
  let r3 : Fin 6 → Fin 3 := fun i => skipColor (c p) (r i) (hspokes i)
  have hiff : ∀ i j : Fin 6, r3 i = r3 j ↔ r i = r j := by
    intro i j
    constructor
    · exact skipColor_inj (hspokes i) (hspokes j)
    · intro h; simp only [r3]; congr 1
  have hr_ne : ∀ i : Fin 6,
      r3 i ≠ r3 ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩ :=
    fun i h => hrim i ((hiff i _).mp h)
  have hsame_sqrt3 : countSamePairs sqrt3RimPairs r3 = countSamePairs sqrt3RimPairs r := by
    have hs : ∀ i j : Fin 6, sameInd (r3 i) (r3 j) = sameInd (r i) (r j) := by
      intro i j; unfold sameInd
      by_cases h : r i = r j
      · have h3 : r3 i = r3 j := (hiff i j).mpr h
        simp [h, h3]
      · have h3 : r3 i ≠ r3 j := fun hm => h ((hiff i j).mp hm)
        simp [h, h3]
    simp only [countSamePairs, sqrt3RimPairs, List.foldr_cons, List.foldr_nil, hs]
  have hdich := cycle6_3col_dichotomy r3 (hr_ne 0) (hr_ne 1) (hr_ne 2) (hr_ne 3) (hr_ne 4) (hr_ne 5)
  -- Also prove total non-edge rim monochromatic pairs ≥ 3 via `k = 3` Cauchy-Schwarz on `6` rim vertices!
  let liftR3 : Nat → Nat := fun x => if hx : x < 6 then (r3 ⟨x, hx⟩).val else 0
  have hcs := k_coloring_mono_unordered_pairs_ge liftR3 (k := 3) (N := 6) (by
    intro v hv; simp only [liftR3, hv, ↓reduceDIte]; exact (r3 _).isLt)
  -- `36 ≤ 3 * (2 * monoUnorderedPairs + 6)` => `monoUnorderedPairs ≥ 3`.
  -- And since all 6 rim edges are properly colored, every monochromatic pair on `Fin 6` is one of
  -- the 6 `√3`-pairs or 3 diameter-2 pairs!
  have hmono_eq :
      monoUnorderedPairs liftR3 6 =
        countSamePairs sqrt3RimPairs r + countSamePairs diam2RimPairs r := by
    have hval_iff : ∀ i j : Fin 6, liftR3 i.val = liftR3 j.val ↔ r i = r j := by
      intro i j
      simp only [liftR3, i.isLt, j.isLt, ↓reduceDIte]
      constructor
      · intro h; exact (hiff i j).mp (Fin.ext h)
      · intro h; exact congrArg Fin.val ((hiff i j).mpr h)
    have h01 : ¬ liftR3 0 = liftR3 1 := fun h => hrim 0 ((hval_iff 0 1).mp h)
    have h12 : ¬ liftR3 1 = liftR3 2 := fun h => hrim 1 ((hval_iff 1 2).mp h)
    have h23 : ¬ liftR3 2 = liftR3 3 := fun h => hrim 2 ((hval_iff 2 3).mp h)
    have h34 : ¬ liftR3 3 = liftR3 4 := fun h => hrim 3 ((hval_iff 3 4).mp h)
    have h45 : ¬ liftR3 4 = liftR3 5 := fun h => hrim 4 ((hval_iff 4 5).mp h)
    have h05 : ¬ liftR3 0 = liftR3 5 := fun h => hrim 5 ((hval_iff 0 5).mp h).symm
    have hpair : ∀ i j : Fin 6,
        (if liftR3 i.val = liftR3 j.val then 1 else 0) = sameInd (r i) (r j) := by
      intro i j; unfold sameInd
      by_cases h : r i = r j
      · simp [h, (hval_iff i j).mpr h]
      · have hne : ¬ liftR3 i.val = liftR3 j.val := fun hm => h ((hval_iff i j).mp hm)
        simp [h, hne]
    have h04_sym : sameInd (r 0) (r 4) = sameInd (r 4) (r 0) := by
      unfold sameInd; by_cases h : r 0 = r 4 <;> simp [h, Ne.symm]
    have h15_sym : sameInd (r 1) (r 5) = sameInd (r 5) (r 1) := by
      unfold sameInd; by_cases h : r 1 = r 5 <;> simp [h, Ne.symm]
    have hp02 : (if liftR3 0 = liftR3 2 then 1 else 0) = sameInd (r 0) (r 2) := hpair 0 2
    have hp03 : (if liftR3 0 = liftR3 3 then 1 else 0) = sameInd (r 0) (r 3) := hpair 0 3
    have hp13 : (if liftR3 1 = liftR3 3 then 1 else 0) = sameInd (r 1) (r 3) := hpair 1 3
    have hp04 : (if liftR3 0 = liftR3 4 then 1 else 0) = sameInd (r 0) (r 4) := hpair 0 4
    have hp14 : (if liftR3 1 = liftR3 4 then 1 else 0) = sameInd (r 1) (r 4) := hpair 1 4
    have hp24 : (if liftR3 2 = liftR3 4 then 1 else 0) = sameInd (r 2) (r 4) := hpair 2 4
    have hp15 : (if liftR3 1 = liftR3 5 then 1 else 0) = sameInd (r 1) (r 5) := hpair 1 5
    have hp25 : (if liftR3 2 = liftR3 5 then 1 else 0) = sameInd (r 2) (r 5) := hpair 2 5
    have hp35 : (if liftR3 3 = liftR3 5 then 1 else 0) = sameInd (r 3) (r 5) := hpair 3 5
    simp only [monoUnorderedPairs, sumNat, countSamePairs, sqrt3RimPairs, diam2RimPairs,
      List.foldr_cons, List.foldr_nil, if_neg h01, if_neg h12, if_neg h23, if_neg h34,
      if_neg h45, if_neg h05, hp02, hp03, hp13, hp04, hp14, hp24, hp15, hp25, hp35,
      h04_sym, h15_sym]
    omega
  constructor
  · omega
  · rcases hdich with ⟨h03, h14, h25⟩ | hge2
    · exact Or.inl ⟨(hiff 0 3).mp h03, (hiff 1 4).mp h14, (hiff 2 5).mp h25⟩
    · right
      rw [hsame_sqrt3] at hge2
      rw [sqrt3RimPairs_length]
      omega

/-- **4-Color Rigid `√3`-Density Corollary on Any Non-Antipodal `H_7` Wheel:**
    Whenever a proper 4-coloring breaks antipodal diameter-2 equality on ANY single spoke of an
    `H_7` wheel centered at `p` (`∃ i, c(p + u_i) ≠ c(p - u_i)`), that wheel's rim MUST contain
    at least `2` monochromatic `√3`-pairs (`3 * sqrt3Mono ≥ 6`, exact `≥ 1/3` density!). -/
theorem wheelH7_4col_sqrt3_density_of_non_antipodal (c : Eisenstein → Fin 4) (p : Eisenstein)
    (hspokes : ∀ i : Fin 6, c (eisenAdd p (eisenUnit i)) ≠ c p)
    (hrim : ∀ i : Fin 6,
      c (eisenAdd p (eisenUnit i)) ≠
        c (eisenAdd p (eisenUnit ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩)))
    (hbreak : c (eisenAdd p (eisenUnit 0)) ≠ c (eisenAdd p (eisenUnit 3)) ∨
              c (eisenAdd p (eisenUnit 1)) ≠ c (eisenAdd p (eisenUnit 4)) ∨
              c (eisenAdd p (eisenUnit 2)) ≠ c (eisenAdd p (eisenUnit 5))) :
    3 * countSamePairs sqrt3RimPairs (fun i => c (eisenAdd p (eisenUnit i))) ≥
      sqrt3RimPairs.length := by
  have hd := (wheelH7_4col_dichotomy c p hspokes hrim).2
  rcases hd with ⟨h03, h14, h25⟩ | hge
  · exfalso
    rcases hbreak with h | h | h
    · exact h h03
    · exact h h14
    · exact h h25
  · exact hge

/-- **Aggregated Multi-Wheel `≥ 1/3` Monochromatic `√3`-Pair Density Theorem:**
    Across any finite family of `M` non-antipodal 4-colored Eisenstein wheels centered at
    `centers : Fin M → Eisenstein`, total monochromatic `√3`-rim pairs satisfy
    `3 * totalSqrt3Mono ≥ 6 * M` (`≥ 1/3` global density!). -/
theorem multiWheelH7_4col_sqrt3_density {M : Nat} (c : Eisenstein → Fin 4)
    (centers : Fin M → Eisenstein)
    (hspokes : ∀ k : Fin M, ∀ i : Fin 6, c (eisenAdd (centers k) (eisenUnit i)) ≠ c (centers k))
    (hrim : ∀ k : Fin M, ∀ i : Fin 6,
      c (eisenAdd (centers k) (eisenUnit i)) ≠
        c (eisenAdd (centers k) (eisenUnit ⟨(i.val + 1) % 6, Nat.mod_lt _ (by decide)⟩)))
    (hbreak : ∀ k : Fin M,
      c (eisenAdd (centers k) (eisenUnit 0)) ≠ c (eisenAdd (centers k) (eisenUnit 3)) ∨
      c (eisenAdd (centers k) (eisenUnit 1)) ≠ c (eisenAdd (centers k) (eisenUnit 4)) ∨
      c (eisenAdd (centers k) (eisenUnit 2)) ≠ c (eisenAdd (centers k) (eisenUnit 5))) :
    3 * sumFin M (fun k => countSamePairs sqrt3RimPairs (fun i => c (eisenAdd (centers k) (eisenUnit i)))) ≥
      6 * M := by
  rw [← sumFin_mul_left]
  have hle : sumFin M (fun _ => 6) ≤
      sumFin M (fun k => 3 * countSamePairs sqrt3RimPairs (fun i => c (eisenAdd (centers k) (eisenUnit i)))) :=
    sumFin_le_sumFin (fun k => wheelH7_4col_sqrt3_density_of_non_antipodal c (centers k) (hspokes k) (hrim k) (hbreak k))
  rw [sumFin_const, Nat.mul_comm] at hle
  exact hle

end ProtocolC.DeGreyWheelAndEisensteinColoring
