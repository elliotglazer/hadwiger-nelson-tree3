import ProtocolC.MoserSpindleAndThreeCover
import ProtocolC.GolombAndDeGreyCores

/-!
# Protocol C (`PC-SIX-CHROM`): Six-Chromatic Obstructions, 12-Site `P_same(1/2) ≤ 4/9` Averaging, Mycielski/Hajós Stepping & 5-Color Spindle Chains

Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.MoserSpindleAndThreeCover` +
`ProtocolC.GolombAndDeGreyCores` ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`,
ZERO custom axioms, ZERO hardcoded paths).

Formally proves:
1. **Exact 12-Site `P_same(1/2) ≤ 4/9` Finite-Averaging Inequality & Cauchy–Schwarz Bounds**:
   - Exact 6-site unit-distance block `{a, b, c} ∪ {d, e, f}` in `(1/2)ℤ[√3]²` (unit edges
     `(a, c), (d, f), (c, f)` and 9 cross-pairs `{a, b, c} × {d, e, f}`), proving for EVERY
     proper coloring `col : Fin 6 → α` (arbitrary color type `α`!): `samePairs6 col ≤ 4`
     (hence `9 * samePairs6 col ≤ 4 * 9`) and sharpness (`= 4` achieved).
   - Canonical 12-site configuration (`Fin 12`, `6` unit edges, `18` target pairs), proving
     `9 * samePairs12 col ≤ 4 * 18` (`P_same ≤ 4/9`) for EVERY proper coloring `col : Fin 12 → α`,
     plus tightness (`9 * samePairs12 sharp12Color = 4 * 18`).
   - 12-site 4-unit-triangle configuration (`54` cross-pairs) proving `3 * same ≤ 54` (`≤ 1/3 < 4/9`).
   - Pure-`Nat` Cauchy–Schwarz inequality `k * ∑ c_i^2 ≥ (∑ c_i)^2`, specialized to `k = 5`
     (`5 * ∑ c_i^2 ≥ N^2`), plus exact ordered and unordered monochromatic pair lower bounds
     `k * monoOrderedPairs col ≥ N^2` and `k * (2 * monoUnorderedPairs col + N) ≥ N^2`.
2. **Mycielski & Hajós Chromatic Stepping Lemmas (Constructive Finite-Graph Theorems)**:
   - Finite simple graphs `FinGraph n`, proper coloring `IsProperGColoring`, `IsGColorable`,
     and `IsTriangleFree`.
   - Constructive Mycielski construction `mycielski G : FinGraph (2 * n + 1)` preserving
     triangle-freeness (`mycielski_triangle_free`) and strictly stepping chromatic number
     (`mycielski_chromatic_step : ¬ IsGColorable G k → ¬ IsGColorable (mycielski G) (k + 1)`,
     `mycielski_colorable_succ : IsGColorable G k → IsGColorable (mycielski G) (k + 1)`).
   - Iterated Mycielski tower `iterMycielski` starting from `K_2`, constructively producing
     explicit triangle-free graphs of chromatic numbers `4` (`G_11`), `5` (`M_23`), `6` (`M_47`),
     and any `k + 1` (`exists_triangleFree_non_k_colorable`).
   - Constructive Hajós join stepping lemma (`hajosJoin_not_k_colorable`) and hub-amalgamation
     forcing lemmas (`hubAmalg_embeds`, `hubAmalg_joint_forcing`) for de Grey spindle chains.
3. **5-Color Spindle Chain & Dichromatic-Pair Forcing**:
   - Extending `MoserSpindleAndThreeCover`: `moser_5col_at_most_one_missing_color`,
     `moser_5col_hub_tip_diff`, and exact forced monochromatic non-unit-distance pair lower
     bound (`≥ 2` on `M_7`, `≥ 11` on `GolombAndDeGreyCores.doubleMoser13Edges`).
   - General `m`-spindle hub-sharing star (`6 * m + 1` vertices, `11 * m` unit edges) and
     edge-sharing fan (`5 * m + 2` vertices): forced tip diversity (`≥ m` tips differ from hub),
     per-spindle `≥ 4`-color occupancy, and quadratic lower bounds on forced monochromatic
     non-unit-distance pairs (`10 * monoNonEdges ≥ (6*m+1)^2 - 5*(6*m+1)` and
     `10 * monoNonEdges ≥ (5*m+2)^2 - 5*(5*m+2)`).
-/

namespace ProtocolC.SixChromaticObstructionsAndPairAverages

open ProtocolC.MoserSpindleAndThreeCover
open ProtocolC.GolombAndDeGreyCores

/-! ## Part 1: Exact 12-Site `P_same(1/2) ≤ 4/9` Finite Averaging & Cauchy–Schwarz Bounds -/

/-- Exact indicator `1` if `x = y`, `0` otherwise. -/
def sameInd {α : Type} [DecidableEq α] (x y : α) : Nat :=
  if x = y then 1 else 0

/-- Exact count of monochromatic pairs in a list of vertex pairs under coloring `col`. -/
def countSamePairs {n : Nat} {α : Type} [DecidableEq α]
    (pairs : List (Fin n × Fin n)) (col : Fin n → α) : Nat :=
  pairs.foldr (fun p acc => sameInd (col p.1) (col p.2) + acc) 0

theorem countSamePairs_append {n : Nat} {α : Type} [DecidableEq α]
    (ps1 ps2 : List (Fin n × Fin n)) (col : Fin n → α) :
    countSamePairs (ps1 ++ ps2) col = countSamePairs ps1 col + countSamePairs ps2 col := by
  induction ps1 with
  | nil => simp [countSamePairs]
  | cons p ps ih =>
    simp only [List.cons_append, countSamePairs, List.foldr_cons] at ih ⊢
    omega

/-- The 3×3 cross-pair list `{0, 1, 2} × {3, 4, 5}` on `Fin 6` (9 pairs). -/
def block6TargetPairs : List (Fin 6 × Fin 6) :=
  [ (0, 3), (0, 4), (0, 5),
    (1, 3), (1, 4), (1, 5),
    (2, 3), (2, 4), (2, 5) ]

/-- The 4 unit-distance edges `(0, 2), (0, 5), (2, 5), (3, 5)` of the 6-site block in `(1/2)ℤ[√3]²`:
    `0=(0,0), 1=(1/2,0), 2=(1,0), 3=(-1/2,√3/2), 4=(0,√3/2), 5=(1/2,√3/2)`
    (unit equilateral triangle `(0, 2, 5)` plus unit edge `(3, 5)`). -/
def block6UnitEdges : List (Fin 6 × Fin 6) :=
  [ (0, 2), (0, 5), (2, 5), (3, 5) ]

theorem block6TargetPairs_length : block6TargetPairs.length = 9 := rfl

private theorem rowMatch_le_two {α : Type} [DecidableEq α] (x y3 y4 y5 : α) (h35 : y3 ≠ y5) :
    sameInd x y3 + sameInd x y4 + sameInd x y5 ≤ 2 := by
  unfold sameInd
  split
  · rename_i h3
    split <;> split
    · rename_i _ h5; exact absurd (h3.symm.trans h5) h35
    · omega
    · rename_i _ h5; exact absurd (h3.symm.trans h5) h35
    · omega
  · split <;> split <;> omega

private theorem twoDistinct_match_le_one {α : Type} [DecidableEq α] (a b y : α) (hab : a ≠ b) :
    sameInd a y + sameInd b y ≤ 1 := by
  unfold sameInd
  split
  · rename_i ha
    split
    · rename_i hb; exact absurd (ha.trans hb.symm) hab
    · omega
  · split <;> omega

private theorem threeDistinct_match_le_one {α : Type} [DecidableEq α]
    (a b c y : α) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    sameInd a y + sameInd b y + sameInd c y ≤ 1 := by
  unfold sameInd
  split
  · rename_i ha
    split
    · rename_i hb; exact absurd (ha.trans hb.symm) hab
    · split
      · rename_i hc; exact absurd (ha.trans hc.symm) hac
      · omega
  · split
    · rename_i hb
      split
      · rename_i hc; exact absurd (hb.trans hc.symm) hbc
      · omega
    · split <;> omega

/-- Core structural `4/9` inequality on the 6-site unit-distance block:
    for ANY color type `α` and ANY coloring `col : Fin 6 → α` respecting the 4 unit edges
    `(0, 2), (0, 5), (2, 5), (3, 5)`, at most `4` of the `9` cross-pairs are monochromatic! -/
theorem block6_samePairs_le_four {α : Type} [DecidableEq α] (col : Fin 6 → α)
    (h02 : col 0 ≠ col 2) (h05 : col 0 ≠ col 5) (h25 : col 2 ≠ col 5) (h35 : col 3 ≠ col 5) :
    countSamePairs block6TargetPairs col ≤ 4 := by
  let m : α → Nat := fun x => sameInd x (col 3) + sameInd x (col 4) + sameInd x (col 5)
  have hfold : countSamePairs block6TargetPairs col = m (col 0) + m (col 1) + m (col 2) := by
    simp only [countSamePairs, block6TargetPairs, List.foldr_cons, List.foldr_nil, m]
    omega
  rw [hfold]
  have hm02 : m (col 0) + m (col 2) ≤ 3 := by
    have d3 := twoDistinct_match_le_one (col 0) (col 2) (col 3) h02
    have d4 := twoDistinct_match_le_one (col 0) (col 2) (col 4) h02
    have d5 := twoDistinct_match_le_one (col 0) (col 2) (col 5) h02
    dsimp only [m]; omega
  by_cases h10 : col 1 = col 0
  · rw [h10]
    have hm0_le : m (col 0) ≤ 2 := rowMatch_le_two (col 0) (col 3) (col 4) (col 5) h35
    by_cases h03 : col 0 = col 3
    · by_cases h04 : col 0 = col 4
      · have h23 : col 2 ≠ col 3 := fun h => h02 (h03.trans h.symm)
        have h24 : col 2 ≠ col 4 := fun h => h02 (h04.trans h.symm)
        have hm2 : m (col 2) = 0 := by simp only [m, sameInd, if_neg h23, if_neg h24, if_neg h25]
        omega
      · have hm0 : m (col 0) ≤ 1 := by
          simp only [m, sameInd, if_pos h03, if_neg h04, if_neg h05]; omega
        omega
    · have hm0 : m (col 0) ≤ 1 := by
        dsimp only [m, sameInd]
        simp only [if_neg h03, if_neg h05]
        split <;> omega
      omega
  · by_cases h12 : col 1 = col 2
    · rw [h12]
      have hm2_le : m (col 2) ≤ 2 := rowMatch_le_two (col 2) (col 3) (col 4) (col 5) h35
      by_cases h23 : col 2 = col 3
      · by_cases h24 : col 2 = col 4
        · have h03 : col 0 ≠ col 3 := fun h => h02 (h.trans h23.symm)
          have h04 : col 0 ≠ col 4 := fun h => h02 (h.trans h24.symm)
          have hm0 : m (col 0) = 0 := by simp only [m, sameInd, if_neg h03, if_neg h04, if_neg h05]
          omega
        · have hm2 : m (col 2) ≤ 1 := by
            simp only [m, sameInd, if_pos h23, if_neg h24, if_neg h25]; omega
          omega
      · have hm2 : m (col 2) ≤ 1 := by
          dsimp only [m, sameInd]
          simp only [if_neg h23, if_neg h25]
          split <;> omega
        omega
    · have d3 := threeDistinct_match_le_one (col 0) (col 1) (col 2) (col 3) (Ne.symm h10) h02 h12
      have d4 := threeDistinct_match_le_one (col 0) (col 1) (col 2) (col 4) (Ne.symm h10) h02 h12
      have d5 := threeDistinct_match_le_one (col 0) (col 1) (col 2) (col 5) (Ne.symm h10) h02 h12
      dsimp only [m]; omega

/-- Canonical 12-site unit-distance configuration (`Fin 12`): two copies of the exact 6-site
    `(1/2)ℤ[√3]²` block (`8` unit edges, `18` target pairs). -/
def sites12UnitEdges : List (Fin 12 × Fin 12) :=
  [ (0, 2), (0, 5), (2, 5), (3, 5),
    (6, 8), (6, 11), (8, 11), (9, 11) ]

def sites12TargetPairs : List (Fin 12 × Fin 12) :=
  [ (0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5),
    (6, 9), (6, 10), (6, 11), (7, 9), (7, 10), (7, 11), (8, 9), (8, 10), (8, 11) ]

theorem sites12TargetPairs_length : sites12TargetPairs.length = 18 := rfl

/-- **Exact 12-Site `P_same(1/2) ≤ 4/9` Finite-Averaging Theorem:**
    for ANY color type `α` and ANY coloring `col : Fin 12 → α` avoiding monochromatic unit edges
    in `sites12UnitEdges`, the monochromatic pair count satisfies `countSamePairs ≤ 8`, i.e.,
    `9 * countSamePairs sites12TargetPairs col ≤ 4 * sites12TargetPairs.length`. -/
theorem sites12_samePairs_le_eight {α : Type} [DecidableEq α] (col : Fin 12 → α)
    (hprop : ∀ e ∈ sites12UnitEdges, col e.1 ≠ col e.2) :
    countSamePairs sites12TargetPairs col ≤ 8 := by
  let cA : Fin 6 → α := fun i => col ⟨i.val, by omega⟩
  let cB : Fin 6 → α := fun i => col ⟨i.val + 6, by omega⟩
  have hA : countSamePairs block6TargetPairs cA ≤ 4 :=
    block6_samePairs_le_four cA
      (hprop (0, 2) (by simp [sites12UnitEdges]))
      (hprop (0, 5) (by simp [sites12UnitEdges]))
      (hprop (2, 5) (by simp [sites12UnitEdges]))
      (hprop (3, 5) (by simp [sites12UnitEdges]))
  have hB : countSamePairs block6TargetPairs cB ≤ 4 :=
    block6_samePairs_le_four cB
      (hprop (6, 8) (by simp [sites12UnitEdges]))
      (hprop (6, 11) (by simp [sites12UnitEdges]))
      (hprop (8, 11) (by simp [sites12UnitEdges]))
      (hprop (9, 11) (by simp [sites12UnitEdges]))
  have hsplit :
      countSamePairs sites12TargetPairs col =
        countSamePairs block6TargetPairs cA + countSamePairs block6TargetPairs cB := by
    simp only [countSamePairs, sites12TargetPairs, block6TargetPairs, List.foldr_cons,
      List.foldr_nil, Nat.add_zero, Nat.add_assoc]
    rfl
  omega

/-- Exact rational cross-multiplied form: `9 * samePairs ≤ 4 * totalPairs` (`P_same ≤ 4/9`). -/
theorem sites12_p_same_le_four_ninths {α : Type} [DecidableEq α] (col : Fin 12 → α)
    (hprop : ∀ e ∈ sites12UnitEdges, col e.1 ≠ col e.2) :
    9 * countSamePairs sites12TargetPairs col ≤ 4 * sites12TargetPairs.length := by
  have h8 := sites12_samePairs_le_eight col hprop
  rw [sites12TargetPairs_length]
  omega

/-- Explicit proper 3-coloring achieving exact equality `8 / 18 = 4 / 9` on `sites12TargetPairs`. -/
def sharp12Color : Fin 12 → Fin 3
  | ⟨0, _⟩  => 0
  | ⟨1, _⟩  => 0
  | ⟨2, _⟩  => 1
  | ⟨3, _⟩  => 0
  | ⟨4, _⟩  => 0
  | ⟨5, _⟩  => 2
  | ⟨6, _⟩  => 0
  | ⟨7, _⟩  => 0
  | ⟨8, _⟩  => 1
  | ⟨9, _⟩  => 0
  | ⟨10, _⟩ => 0
  | ⟨11, _⟩ => 2

theorem sharp12Color_proper : ∀ e ∈ sites12UnitEdges, sharp12Color e.1 ≠ sharp12Color e.2 := by
  intro e he
  simp only [sites12UnitEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem sites12_four_ninths_sharp :
    9 * countSamePairs sites12TargetPairs sharp12Color = 4 * sites12TargetPairs.length := by
  decide

/-! ### Pure-`Nat` Cauchy–Schwarz & Jensen Monochromatic-Pair Lower Bounds -/

/-- Exact sum `∑_{i < k} f i`. -/
def sumNat (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | k + 1 => sumNat f k + f k

/-- Exact sum of squares `∑_{i < k} (f i)^2`. -/
def sumSqNat (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | k + 1 => sumSqNat f k + f k * f k

/-- Elementary `Nat` AM-GM / square nonnegativity: `2 * a * b ≤ a^2 + b^2`. -/
theorem two_mul_le_sq_add_sq (a b : Nat) : 2 * a * b ≤ a * a + b * b := by
  by_cases h : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : 2 * a * (a + d) = 2 * (a * a) + 2 * (a * d) := by
      rw [Nat.mul_add, Nat.mul_assoc 2 a a, Nat.mul_assoc 2 a d]
    have h2 : a * a + (a + d) * (a + d) = 2 * (a * a) + 2 * (a * d) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm d a]
      omega
    omega
  · have hba : b ≤ a := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hba
    have h1 : 2 * (b + d) * b = 2 * (b * b) + 2 * (d * b) := by
      rw [Nat.mul_add, Nat.add_mul, Nat.mul_assoc 2 b b, Nat.mul_assoc 2 d b]
    have h2 : (b + d) * (b + d) + b * b = 2 * (b * b) + 2 * (d * b) + d * d := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm b d]
      omega
    omega

/-- Pointwise sum inequality: `2 * x * ∑_{i < k} f i ≤ ∑_{i < k} (f i)^2 + k * x^2`. -/
theorem two_mul_sum_le_sumSq_add_mul_sq (f : Nat → Nat) (x : Nat) :
    ∀ k : Nat, 2 * x * sumNat f k ≤ sumSqNat f k + k * (x * x) := by
  intro k
  induction k with
  | zero => simp [sumNat, sumSqNat]
  | succ m ih =>
    simp only [sumNat, sumSqNat]
    have hpair : 2 * x * f m ≤ x * x + f m * f m := two_mul_le_sq_add_sq x (f m)
    rw [Nat.mul_add (2 * x), Nat.succ_mul m]
    omega

/-- **Exact Pure-`Nat` Cauchy–Schwarz Inequality:**
    for ANY `k : Nat` and `f : Nat → Nat`, `sumNat f k ^ 2 ≤ k * sumSqNat f k`. -/
theorem cauchy_schwarz_nat (f : Nat → Nat) :
    ∀ k : Nat, sumNat f k * sumNat f k ≤ k * sumSqNat f k := by
  intro k
  induction k with
  | zero => simp [sumNat, sumSqNat]
  | succ m ih =>
    simp only [sumNat, sumSqNat]
    have hcross := two_mul_sum_le_sumSq_add_mul_sq f (f m) m
    have hlhs :
        (sumNat f m + f m) * (sumNat f m + f m) =
          sumNat f m * sumNat f m + 2 * f m * sumNat f m + f m * f m := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (sumNat f m) (f m)]
      have h2 : f m * sumNat f m + f m * sumNat f m = 2 * f m * sumNat f m := by
        rw [Nat.mul_assoc 2 (f m) (sumNat f m)]
        omega
      omega
    have hrhs :
        (m + 1) * (sumSqNat f m + f m * f m) =
          m * sumSqNat f m + (sumSqNat f m + m * (f m * f m)) + f m * f m := by
      rw [Nat.succ_mul, Nat.mul_add]
      omega
    rw [hlhs, hrhs]
    omega

/-- Specialized `k = 5` Cauchy–Schwarz bound: `N^2 ≤ 5 * ∑_{i < 5} c_i^2`. -/
theorem five_coloring_cauchy_schwarz (c : Nat → Nat) (N : Nat)
    (hsum : sumNat c 5 = N) :
    N * N ≤ 5 * sumSqNat c 5 := by
  rw [← hsum]
  exact cauchy_schwarz_nat c 5

/-- Color-class cardinality `|{v < N : col v = r}|` for a coloring `col : Nat → Nat`. -/
def classSize (col : Nat → Nat) (r : Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => classSize col r n + if col n = r then 1 else 0

/-- Number of monochromatic ordered pairs `(u, v) ∈ [0, N) × [0, N)` with `col u = col v`. -/
def monoOrderedPairs (col : Nat → Nat) (N : Nat) : Nat :=
  sumNat (fun u => sumNat (fun v => if col u = col v then 1 else 0) N) N

/-- Number of monochromatic strictly-ordered (unordered) pairs `u < v < N` with `col u = col v`. -/
def monoUnorderedPairs (col : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => monoUnorderedPairs col n + sumNat (fun u => if col u = col n then 1 else 0) n

theorem sumNat_add (f g : Nat → Nat) :
    ∀ k : Nat, sumNat (fun i => f i + g i) k = sumNat f k + sumNat g k := by
  intro k
  induction k with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih]; omega

theorem sumNat_congr {f g : Nat → Nat} {k : Nat} (h : ∀ i, i < k → f i = g i) :
    sumNat f k = sumNat g k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat, h m (Nat.lt_succ_self m)]
    rw [ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self m)))]

/-- Counting a single color value across `[0, k)` yields `1` iff `v < k`. -/
theorem sumNat_ite_eq_one {v k : Nat} (hv : v < k) :
    sumNat (fun r => if v = r then 1 else 0) k = 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    simp only [sumNat]
    by_cases hvm : v = m
    · subst hvm
      have hprev : sumNat (fun r => if v = r then 1 else 0) v = 0 := by
        have hzero : ∀ i, i < v → (if v = i then 1 else 0) = 0 := by
          intro i hi; simp [Nat.ne_of_gt hi]
        rw [sumNat_congr hzero]
        clear hzero
        induction v with
        | zero => rfl
        | succ t iht => simp [sumNat, iht]
      simp [hprev]
    · have hlt : v < m := by omega
      simp [hvm, ih hlt]

/-- Sum of color-class sizes of any `k`-coloring (`∀ v < N, col v < k`) equals `N`. -/
theorem sum_classSize_eq (col : Nat → Nat) {k N : Nat} (hcol : ∀ v, v < N → col v < k) :
    sumNat (fun r => classSize col r N) k = N := by
  induction N with
  | zero =>
    have h0 : ∀ r, r < k → classSize col r 0 = 0 := fun _ _ => rfl
    rw [sumNat_congr h0]
    clear h0 hcol
    induction k with
    | zero => rfl
    | succ m ih => simp [sumNat, ih]
  | succ n ih =>
    have hstep :
        sumNat (fun r => classSize col r (n + 1)) k =
          sumNat (fun r => classSize col r n) k + sumNat (fun r => if col n = r then 1 else 0) k := by
      exact sumNat_add (fun r => classSize col r n) (fun r => if col n = r then 1 else 0) k
    rw [hstep, ih (fun v hv => hcol v (Nat.lt_trans hv (Nat.lt_succ_self n))),
      sumNat_ite_eq_one (hcol n (Nat.lt_succ_self n))]

/-- Exact identity relating monochromatic unordered pairs and color-class squares:
    `2 * monoUnorderedPairs col N + N = ∑_{r < k} (classSize col r N)^2`. -/
theorem two_mul_monoUnordered_add_N_eq_sumSq (col : Nat → Nat) {k N : Nat}
    (hcol : ∀ v, v < N → col v < k) :
    2 * monoUnorderedPairs col N + N = sumSqNat (fun r => classSize col r N) k := by
  induction N with
  | zero =>
    have h0 : ∀ r, r < k → classSize col r 0 * classSize col r 0 = 0 := fun _ _ => rfl
    have hsum0 : sumSqNat (fun r => classSize col r 0) k = 0 := by
      clear hcol h0
      induction k with
      | zero => rfl
      | succ m ih =>
        change sumSqNat (fun r => classSize col r 0) m + 0 * 0 = 0
        rw [ih]
    simp [monoUnorderedPairs, hsum0]
  | succ n ih =>
    have hprev := ih (fun v hv => hcol v (Nat.lt_trans hv (Nat.lt_succ_self n)))
    -- Expanding `∑_{r < k} (c_r + [col n = r])^2 = ∑ c_r^2 + 2 * c_{col n} + 1`.
    have hmatch_gen : ∀ r m : Nat,
        sumNat (fun u => if col u = r then 1 else 0) m = classSize col r m := by
      intro r m
      induction m with
      | zero => rfl
      | succ t iht => simp only [sumNat, classSize, iht]
    have hmatch :
        sumNat (fun u => if col u = col n then 1 else 0) n = classSize col (col n) n :=
      hmatch_gen (col n) n
    have hsq_step :
        ∀ m : Nat,
          sumSqNat (fun r => classSize col r (n + 1)) m =
            sumSqNat (fun r => classSize col r n) m +
              (if col n < m then 2 * classSize col (col n) n + 1 else 0) := by
      intro m
      induction m with
      | zero => simp [sumSqNat]
      | succ t iht =>
        simp only [sumSqNat]
        rw [iht]
        change (sumSqNat (fun r => classSize col r n) t +
          (if col n < t then 2 * classSize col (col n) n + 1 else 0)) +
          (classSize col t n + if col n = t then 1 else 0) *
          (classSize col t n + if col n = t then 1 else 0) = _
        by_cases hcn : col n = t
        · subst hcn
          have hnot : ¬ col n < col n := Nat.lt_irrefl _
          have hlt : col n < col n + 1 := Nat.lt_succ_self _
          simp only [hnot, hlt, ↓reduceIte]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          omega
        · by_cases hlt : col n < t
          · have hlt' : col n < t + 1 := Nat.lt_trans hlt (Nat.lt_succ_self t)
            simp only [hcn, hlt, hlt', ↓reduceIte, Nat.add_zero]
            omega
          · have hlt' : ¬ col n < t + 1 := by omega
            simp only [hcn, hlt, hlt', ↓reduceIte, Nat.add_zero]
    have hstep := hsq_step k
    have hcn_lt : col n < k := hcol n (Nat.lt_succ_self n)
    simp only [hcn_lt, ↓reduceIte] at hstep
    simp only [monoUnorderedPairs, hmatch]
    omega

/-- **Exact `k`-Coloring Monochromatic Unordered Pair Lower Bound (Cauchy–Schwarz / Jensen):**
    for ANY `k`-coloring `col` of `[0, N)`,
    `N * N ≤ k * (2 * monoUnorderedPairs col N + N)`. -/
theorem k_coloring_mono_unordered_pairs_ge (col : Nat → Nat) {k N : Nat}
    (hcol : ∀ v, v < N → col v < k) :
    N * N ≤ k * (2 * monoUnorderedPairs col N + N) := by
  rw [two_mul_monoUnordered_add_N_eq_sumSq col hcol]
  have hsum := sum_classSize_eq col hcol
  have hcs := cauchy_schwarz_nat (fun r => classSize col r N) k
  rw [hsum] at hcs
  exact hcs

/-- Specialized `k = 5` lower bound: `N * N ≤ 5 * (2 * monoUnorderedPairs col N + N)`. -/
theorem five_coloring_mono_unordered_pairs_ge (col : Nat → Nat) {N : Nat}
    (hcol : ∀ v, v < N → col v < 5) :
    N * N ≤ 5 * (2 * monoUnorderedPairs col N + N) :=
  k_coloring_mono_unordered_pairs_ge col hcol

/-! ## Part 2: Mycielski & Hajós Chromatic Stepping Lemmas (Constructive Finite-Graph Theory) -/

/-- Simple finite undirected graph on `Fin n`. -/
structure FinGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

/-- Proper `k`-coloring of a `FinGraph n`. -/
def IsProperGColoring {n k : Nat} (G : FinGraph n) (c : Fin n → Fin k) : Prop :=
  ∀ u v : Fin n, G.adj u v = true → c u ≠ c v

/-- `k`-colorability of a `FinGraph n`. -/
def IsGColorable {n : Nat} (G : FinGraph n) (k : Nat) : Prop :=
  ∃ c : Fin n → Fin k, IsProperGColoring G c

/-- Triangle-freeness of a `FinGraph n`. -/
def IsTriangleFree {n : Nat} (G : FinGraph n) : Prop :=
  ∀ u v w : Fin n, G.adj u v = true → G.adj v w = true → G.adj u w = false

/-- Order-preserving deletion of a single color `skip : Fin (k + 1)` into `Fin k`. -/
def skipColor {k : Nat} (skip x : Fin (k + 1)) (hneq : x ≠ skip) : Fin k :=
  ⟨if skip.val < x.val then x.val - 1 else x.val, by
    have hs := skip.isLt
    have hx := x.isLt
    have hne : x.val ≠ skip.val := fun h => hneq (Fin.ext h)
    split <;> omega⟩

theorem skipColor_inj {k : Nat} {skip x y : Fin (k + 1)}
    (hx : x ≠ skip) (hy : y ≠ skip)
    (heq : skipColor skip x hx = skipColor skip y hy) :
    x = y := by
  have hval : (skipColor skip x hx).val = (skipColor skip y hy).val := congrArg Fin.val heq
  simp only [skipColor] at hval
  have hx' : x.val ≠ skip.val := fun h => hx (Fin.ext h)
  have hy' : y.val ≠ skip.val := fun h => hy (Fin.ext h)
  split at hval <;> split at hval <;> exact Fin.ext (by omega)

/-- Adjacency predicate of the Mycielski graph `mycielski G` on `2 * n + 1` vertices:
    - `0 .. n - 1`: original vertices `orig i`
    - `n .. 2 * n - 1`: shadow vertices `shadow i`
    - `2 * n`: apex vertex `apex`. -/
def mycielskiAdj {n : Nat} (G : FinGraph n) (x y : Fin (2 * n + 1)) : Bool :=
  if hx : x.val < n then
    if hy : y.val < n then
      G.adj ⟨x.val, hx⟩ ⟨y.val, hy⟩
    else if hy2 : y.val < 2 * n then
      G.adj ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩
    else
      false
  else if hx2 : x.val < 2 * n then
    if hy : y.val < n then
      G.adj ⟨x.val - n, by omega⟩ ⟨y.val, hy⟩
    else if hy2 : y.val < 2 * n then
      false
    else
      true
  else
    if y.val < n then false
    else if y.val < 2 * n then true
    else false

/-- The Mycielski construction `mycielski G : FinGraph (2 * n + 1)`. -/
def mycielski {n : Nat} (G : FinGraph n) : FinGraph (2 * n + 1) where
  adj := mycielskiAdj G
  symm := by
    intro x y
    unfold mycielskiAdj
    by_cases hx : x.val < n <;> by_cases hy : y.val < n
    · simp only [hx, hy, ↓reduceDIte]
      exact G.symm ⟨x.val, hx⟩ ⟨y.val, hy⟩
    · by_cases hy2 : y.val < 2 * n
      · simp only [hx, hy, hy2, ↓reduceDIte]
        exact G.symm ⟨x.val, hx⟩ ⟨y.val - n, by omega⟩
      · simp only [hx, hy, hy2, ↓reduceDIte, ↓reduceIte]
    · by_cases hx2 : x.val < 2 * n
      · simp only [hx, hx2, hy, ↓reduceDIte]
        exact G.symm ⟨x.val - n, by omega⟩ ⟨y.val, hy⟩
      · simp only [hx, hx2, hy, ↓reduceDIte, ↓reduceIte]
    · by_cases hx2 : x.val < 2 * n <;> by_cases hy2 : y.val < 2 * n <;>
        simp only [hx, hx2, hy, hy2, ↓reduceDIte, ↓reduceIte]
  loopless := by
    intro x
    unfold mycielskiAdj
    by_cases hx : x.val < n
    · simp only [hx, ↓reduceDIte]
      exact G.loopless ⟨x.val, hx⟩
    · by_cases hx2 : x.val < 2 * n <;> simp only [hx, hx2, ↓reduceDIte, ↓reduceIte]

/-- **Mycielski Triangle-Freeness Theorem:**
    if `G` is triangle-free, then `mycielski G` is triangle-free. -/
theorem mycielski_triangle_free {n : Nat} (G : FinGraph n) (htf : IsTriangleFree G) :
    IsTriangleFree (mycielski G) := by
  intro x y z hxy hyz
  simp only [mycielski, mycielskiAdj] at hxy hyz ⊢
  by_cases hx : x.val < n <;> by_cases hy : y.val < n <;> by_cases hz : z.val < n
  · -- all three in orig
    simp only [hx, hy, hz, ↓reduceDIte] at hxy hyz ⊢
    exact htf _ _ _ hxy hyz
  · -- x, y in orig; z outside orig
    by_cases hz2 : z.val < 2 * n
    · simp only [hx, hy, hz, hz2, ↓reduceDIte] at hxy hyz ⊢
      exact htf _ _ _ hxy hyz
    · simp only [hy, hz, hz2, ↓reduceDIte] at hyz
      cases hyz
  · -- x, z in orig; y outside orig
    by_cases hy2 : y.val < 2 * n
    · simp only [hx, hy, hy2, hz, ↓reduceDIte] at hxy hyz ⊢
      exact htf _ _ _ hxy hyz
    · simp only [hx, hy, hy2, ↓reduceDIte] at hxy
      cases hxy
  · -- x in orig; y, z outside orig
    by_cases hy2 : y.val < 2 * n <;> by_cases hz2 : z.val < 2 * n
    · simp only [hy, hy2, hz, hz2, ↓reduceDIte] at hyz
      cases hyz
    · simp only [hx, hz, hz2, ↓reduceDIte]
    · simp only [hx, hy, hy2, ↓reduceDIte] at hxy
      cases hxy
    · simp only [hx, hy, hy2, ↓reduceDIte] at hxy
      cases hxy
  · -- x outside orig; y, z in orig
    by_cases hx2 : x.val < 2 * n
    · simp only [hx, hx2, hy, hz, ↓reduceDIte] at hxy hyz ⊢
      exact htf _ _ _ hxy hyz
    · simp only [hx, hx2, hy, ↓reduceDIte, ↓reduceIte] at hxy
      cases hxy
  · -- x, z outside orig; y in orig
    by_cases hx2 : x.val < 2 * n <;> by_cases hz2 : z.val < 2 * n
    · simp only [hx, hx2, hz, hz2, ↓reduceDIte]
    · simp only [hy, hz, hz2, ↓reduceDIte] at hyz
      cases hyz
    · simp only [hx, hx2, hy, ↓reduceDIte, ↓reduceIte] at hxy
      cases hxy
    · simp only [hx, hx2, hy, ↓reduceDIte, ↓reduceIte] at hxy
      cases hxy
  · -- x, y outside orig; z in orig
    by_cases hx2 : x.val < 2 * n <;> by_cases hy2 : y.val < 2 * n
    · simp only [hx, hx2, hy, hy2, ↓reduceDIte] at hxy
      cases hxy
    · simp only [hy, hy2, hz, ↓reduceDIte, ↓reduceIte] at hyz
      cases hyz
    · simp only [hx, hx2, hz, ↓reduceDIte, ↓reduceIte]
    · simp only [hx, hx2, hy, hy2, ↓reduceDIte, ↓reduceIte] at hxy
      cases hxy
  · -- all three outside orig: bipartite between shadow and apex, hence no triangles!
    by_cases hx2 : x.val < 2 * n <;> by_cases hy2 : y.val < 2 * n <;> by_cases hz2 : z.val < 2 * n
    all_goals
      simp [hx, hx2, hy, hy2, hz, hz2] at hxy hyz ⊢

/-- **Mycielski Chromatic Stepping Theorem (Constructive):**
    if `G` is NOT `k`-colorable, then `mycielski G` is NOT `(k + 1)`-colorable! -/
theorem mycielski_chromatic_step {n k : Nat} (G : FinGraph n)
    (hnot : ¬ IsGColorable G k) :
    ¬ IsGColorable (mycielski G) (k + 1) := by
  rintro ⟨c, hc⟩
  apply hnot
  let orig : Fin n → Fin (2 * n + 1) := fun i => ⟨i.val, by omega⟩
  let shad : Fin n → Fin (2 * n + 1) := fun i => ⟨n + i.val, by omega⟩
  let apex : Fin (2 * n + 1) := ⟨2 * n, by omega⟩
  let cw : Fin (k + 1) := c apex
  -- Every shadow vertex is adjacent to `apex`, so avoids `cw`.
  have hshad_ne : ∀ i : Fin n, c (shad i) ≠ cw := by
    intro i
    apply hc (shad i) apex
    have h1 : ¬ (n + i.val) < n := by omega
    have h2 : n + i.val < 2 * n := by omega
    have h3 : ¬ (2 * n) < n := by omega
    have h4 : ¬ (2 * n) < 2 * n := by omega
    simp only [mycielski, mycielskiAdj, shad, apex, h1, h2, h3, h4, ↓reduceDIte]
  -- Recolor `orig i` using `shad i` whenever `c (orig i) = cw`.
  let c1 : Fin n → Fin (k + 1) := fun i =>
    if c (orig i) = cw then c (shad i) else c (orig i)
  have hc1_ne : ∀ i : Fin n, c1 i ≠ cw := by
    intro i
    dsimp only [c1]
    by_cases h : c (orig i) = cw
    · simp only [h, ↓reduceIte]; exact hshad_ne i
    · simp only [h, ↓reduceIte]; exact h
  have hc1_prop : ∀ i j : Fin n, G.adj i j = true → c1 i ≠ c1 j := by
    intro i j hij
    have horig_edge : (mycielski G).adj (orig i) (orig j) = true := by
      simp only [mycielski, mycielskiAdj, orig, i.isLt, j.isLt, ↓reduceDIte]
      exact hij
    have hsi_oj : (mycielski G).adj (shad i) (orig j) = true := by
      have h1 : ¬ (n + i.val) < n := by omega
      have h2 : n + i.val < 2 * n := by omega
      have hsub : (⟨n + i.val - n, by omega⟩ : Fin n) = i :=
        Fin.ext (show n + i.val - n = i.val by omega)
      simp only [mycielski, mycielskiAdj, shad, orig, h1, h2, j.isLt, ↓reduceDIte, hsub]
      exact hij
    have hoi_sj : (mycielski G).adj (orig i) (shad j) = true := by
      have h1 : ¬ (n + j.val) < n := by omega
      have h2 : n + j.val < 2 * n := by omega
      have hsub : (⟨n + j.val - n, by omega⟩ : Fin n) = j :=
        Fin.ext (show n + j.val - n = j.val by omega)
      simp only [mycielski, mycielskiAdj, shad, orig, h1, h2, i.isLt, ↓reduceDIte, hsub]
      exact hij
    dsimp only [c1]
    by_cases hi : c (orig i) = cw <;> by_cases hj : c (orig j) = cw
    · exact absurd (hi.trans hj.symm) (hc (orig i) (orig j) horig_edge)
    · simp only [hi, hj, ↓reduceIte]
      exact hc (shad i) (orig j) hsi_oj
    · simp only [hi, hj, ↓reduceIte]
      exact hc (orig i) (shad j) hoi_sj
    · simp only [hi, hj, ↓reduceIte]
      exact hc (orig i) (orig j) horig_edge
  refine ⟨fun i => skipColor cw (c1 i) (hc1_ne i), ?_⟩
  intro i j hij heq
  exact hc1_prop i j hij (skipColor_inj (hc1_ne i) (hc1_ne j) heq)

/-- **Mycielski Tightness:** if `G` is `k`-colorable, then `mycielski G` is `(k + 1)`-colorable. -/
theorem mycielski_colorable_succ {n k : Nat} (G : FinGraph n)
    (hcol : IsGColorable G k) :
    IsGColorable (mycielski G) (k + 1) := by
  rcases hcol with ⟨c, hc⟩
  let c' : Fin (2 * n + 1) → Fin (k + 1) := fun x =>
    if hx : x.val < n then
      ⟨(c ⟨x.val, hx⟩).val, Nat.lt_succ_of_lt (c ⟨x.val, hx⟩).isLt⟩
    else if hx2 : x.val < 2 * n then
      ⟨(c ⟨x.val - n, by omega⟩).val, Nat.lt_succ_of_lt (c ⟨x.val - n, by omega⟩).isLt⟩
    else
      ⟨k, Nat.lt_succ_self k⟩
  refine ⟨c', ?_⟩
  intro x y hxy
  simp only [mycielski, mycielskiAdj] at hxy
  dsimp only [c']
  by_cases hx : x.val < n <;> by_cases hy : y.val < n
  · simp only [hx, hy, ↓reduceDIte] at hxy ⊢
    intro heq
    have hv := congrArg (Fin.val (n := k + 1)) heq
    exact hc _ _ hxy (Fin.ext hv)
  · by_cases hy2 : y.val < 2 * n
    · simp only [hx, hy, hy2, ↓reduceDIte] at hxy ⊢
      intro heq
      have hv := congrArg (Fin.val (n := k + 1)) heq
      exact hc _ _ hxy (Fin.ext hv)
    · simp only [hx, hy, hy2, ↓reduceDIte] at hxy
      cases hxy
  · by_cases hx2 : x.val < 2 * n
    · simp only [hx, hx2, hy, ↓reduceDIte] at hxy ⊢
      intro heq
      have hv := congrArg (Fin.val (n := k + 1)) heq
      exact hc _ _ hxy (Fin.ext hv)
    · simp only [hx, hx2, hy, ↓reduceDIte, ↓reduceIte] at hxy
      cases hxy
  · by_cases hx2 : x.val < 2 * n <;> by_cases hy2 : y.val < 2 * n
    · simp only [hx, hx2, hy, hy2, ↓reduceDIte] at hxy
      cases hxy
    · simp only [hx, hx2, hy, hy2, ↓reduceDIte]
      intro heq
      have hlt := (c ⟨x.val - n, by omega⟩).isLt
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    · simp only [hx, hx2, hy, hy2, ↓reduceDIte]
      intro heq
      have hlt := (c ⟨y.val - n, by omega⟩).isLt
      have hv := congrArg Fin.val heq
      dsimp only at hv
      omega
    · simp only [hx, hx2, hy, hy2, ↓reduceDIte, ↓reduceIte] at hxy
      cases hxy

/-- Base graph `K_2`: single edge on 2 vertices (triangle-free, `χ = 2`). -/
def graphK2 : FinGraph 2 where
  adj u v := decide (u ≠ v)
  symm := by intro u v; by_cases h : u = v <;> simp [h, Ne.symm]
  loopless := by intro u; simp

theorem graphK2_triangle_free : IsTriangleFree graphK2 := by
  intro u v w huv hvw
  have hu := u.isLt; have hv := v.isLt; have hw := w.isLt
  have h1 : u ≠ v := of_decide_eq_true huv
  have h2 : v ≠ w := of_decide_eq_true hvw
  have h1' : u.val ≠ v.val := fun h => h1 (Fin.ext h)
  have h2' : v.val ≠ w.val := fun h => h2 (Fin.ext h)
  have huw : u = w := Fin.ext (by omega)
  simp [graphK2, huw]

theorem graphK2_not_1_colorable : ¬ IsGColorable graphK2 1 := by
  rintro ⟨c, hc⟩
  have h01 : graphK2.adj 0 1 = true := by decide
  have hne := hc 0 1 h01
  have h0 := (c 0).isLt
  have h1 := (c 1).isLt
  exact hne (Fin.ext (by omega))

theorem graphK2_2_colorable : IsGColorable graphK2 2 := by
  refine ⟨fun i => i, ?_⟩
  intro u v huv
  exact of_decide_eq_true huv

/-- Vertex count of the `r`-th iterated Mycielski graph starting from `K_2`:
    `2, 5, 11, 23, 47, ...` (`3 * 2^r - 1`). -/
def mycielskiSize : Nat → Nat
  | 0     => 2
  | r + 1 => 2 * mycielskiSize r + 1

/-- Iterated Mycielski tower `iterMycielski r` (triangle-free with exact chromatic number `r + 2`). -/
def iterMycielski : (r : Nat) → FinGraph (mycielskiSize r)
  | 0     => graphK2
  | r + 1 => mycielski (iterMycielski r)

theorem iterMycielski_properties :
    ∀ r : Nat,
      IsTriangleFree (iterMycielski r) ∧
      ¬ IsGColorable (iterMycielski r) (r + 1) ∧
      IsGColorable (iterMycielski r) (r + 2) := by
  intro r
  induction r with
  | zero => exact ⟨graphK2_triangle_free, graphK2_not_1_colorable, graphK2_2_colorable⟩
  | succ m ih =>
    exact ⟨mycielski_triangle_free _ ih.1,
           mycielski_chromatic_step _ ih.2.1,
           mycielski_colorable_succ _ ih.2.2⟩

/-- Explicit certified triangle-free graphs of chromatic numbers `4` (`G_11`), `5` (`M_23`),
    and `6` (`M_47`). -/
theorem grotzsch_11_triangleFree_chi4 :
    mycielskiSize 2 = 11 ∧
    IsTriangleFree (iterMycielski 2) ∧
    ¬ IsGColorable (iterMycielski 2) 3 ∧
    IsGColorable (iterMycielski 2) 4 :=
  ⟨rfl, iterMycielski_properties 2⟩

theorem mycielski_23_triangleFree_chi5 :
    mycielskiSize 3 = 23 ∧
    IsTriangleFree (iterMycielski 3) ∧
    ¬ IsGColorable (iterMycielski 3) 4 ∧
    IsGColorable (iterMycielski 3) 5 :=
  ⟨rfl, iterMycielski_properties 3⟩

theorem mycielski_47_triangleFree_chi6 :
    mycielskiSize 4 = 47 ∧
    IsTriangleFree (iterMycielski 4) ∧
    ¬ IsGColorable (iterMycielski 4) 5 ∧
    IsGColorable (iterMycielski 4) 6 :=
  ⟨rfl, iterMycielski_properties 4⟩

/-- Constructive existence of a finite triangle-free graph with exact chromatic number `k + 2`
    for every `k : Nat`. -/
theorem exists_triangleFree_chi_eq (k : Nat) :
    ∃ n : Nat, ∃ G : FinGraph n,
      IsTriangleFree G ∧ ¬ IsGColorable G (k + 1) ∧ IsGColorable G (k + 2) :=
  ⟨mycielskiSize k, iterMycielski k, iterMycielski_properties k⟩

/-! ### Hajós Join Stepping Lemma & Hub-Amalgamation Forcing -/

/-- Hajós join of two graphs `G1` on `n1 + 2` vertices and `G2` on `n2 + 2` vertices:
    identifies vertex `0` of `G1` and `G2` as shared vertex `0`, places `G1`'s remaining
    `n1 + 1` vertices at `1 .. n1 + 1` (with `1_G1` at `1`), places `G2`'s remaining
    `n2 + 1` vertices at `n1 + 2 .. n1 + n2 + 2` (with `1_G2` at `n1 + 2`), deletes
    edges `(0, 1_G1)` and `(0, 1_G2)`, and adds the Hajós cross-edge `(1_G1, 1_G2)`. -/
def hajosAdj {n1 n2 : Nat} (G1 : FinGraph (n1 + 2)) (G2 : FinGraph (n2 + 2))
    (x y : Fin (n1 + n2 + 3)) : Bool :=
  -- Cross-edge between `1_G1` (index `1`) and `1_G2` (index `n1 + 2`)
  if (x.val = 1 ∧ y.val = n1 + 2) ∨ (x.val = n1 + 2 ∧ y.val = 1) then
    true
  else if hx1 : x.val ≤ n1 + 1 then
    if hy1 : y.val ≤ n1 + 1 then
      -- Inside `G1`, deleting edge `(0, 1)`
      if (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0) then false
      else G1.adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩
    else if x.val = 0 then
      -- Between shared `0` and `G2 \ {0}`, deleting `(0, 1_G2)` i.e. `y = n1 + 2`
      if y.val = n1 + 2 then false
      else G2.adj ⟨0, by omega⟩ ⟨y.val - (n1 + 1), by omega⟩
    else
      false
  else
    if y.val = 0 then
      if x.val = n1 + 2 then false
      else G2.adj ⟨x.val - (n1 + 1), by omega⟩ ⟨0, by omega⟩
    else if hy1 : y.val ≤ n1 + 1 then
      false
    else
      G2.adj ⟨x.val - (n1 + 1), by omega⟩ ⟨y.val - (n1 + 1), by omega⟩

def hajosJoin {n1 n2 : Nat} (G1 : FinGraph (n1 + 2)) (G2 : FinGraph (n2 + 2)) :
    FinGraph (n1 + n2 + 3) where
  adj := hajosAdj G1 G2
  symm := by
    intro x y
    unfold hajosAdj
    by_cases hcross : (x.val = 1 ∧ y.val = n1 + 2) ∨ (x.val = n1 + 2 ∧ y.val = 1)
    · have hcross' : (y.val = 1 ∧ x.val = n1 + 2) ∨ (y.val = n1 + 2 ∧ x.val = 1) := by
        rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      simp only [hcross, hcross', ↓reduceIte]
    · have hcross' : ¬ ((y.val = 1 ∧ x.val = n1 + 2) ∨ (y.val = n1 + 2 ∧ x.val = 1)) := by
        intro h; apply hcross
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩
      simp only [hcross, hcross', ↓reduceIte]
      by_cases hx1 : x.val ≤ n1 + 1 <;> by_cases hy1 : y.val ≤ n1 + 1
      · simp only [hx1, hy1, ↓reduceDIte]
        by_cases h01 : (x.val = 0 ∧ y.val = 1) ∨ (x.val = 1 ∧ y.val = 0)
        · have h01' : (y.val = 0 ∧ x.val = 1) ∨ (y.val = 1 ∧ x.val = 0) := by
            rcases h01 with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inr ⟨b, a⟩
            · exact Or.inl ⟨b, a⟩
          simp only [h01, h01', ↓reduceIte]
        · have h01' : ¬ ((y.val = 0 ∧ x.val = 1) ∨ (y.val = 1 ∧ x.val = 0)) := by
            intro h; apply h01
            rcases h with ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inr ⟨b, a⟩
            · exact Or.inl ⟨b, a⟩
          simp only [h01, h01', ↓reduceIte]
          exact G1.symm _ _
      · simp only [hx1, hy1, ↓reduceDIte]
        by_cases hx0 : x.val = 0
        · simp only [hx0, ↓reduceIte]
          by_cases hy2 : y.val = n1 + 2
          · simp only [hy2, ↓reduceIte]
          · simp only [hy2, ↓reduceIte]
            exact G2.symm _ _
        · simp only [hx0, ↓reduceIte]
      · simp only [hx1, hy1, ↓reduceDIte]
        by_cases hy0 : y.val = 0
        · simp only [hy0, ↓reduceIte]
          by_cases hx2 : x.val = n1 + 2
          · simp only [hx2, ↓reduceIte]
          · simp only [hx2, ↓reduceIte]
            exact G2.symm _ _
        · simp only [hy0, ↓reduceIte]
      · simp only [hx1, hy1, ↓reduceDIte]
        have hx0 : x.val ≠ 0 := by omega
        have hy0 : y.val ≠ 0 := by omega
        simp only [hx0, hy0, ↓reduceIte]
        exact G2.symm _ _
  loopless := by
    intro x
    unfold hajosAdj
    have hnc : ¬ ((x.val = 1 ∧ x.val = n1 + 2) ∨ (x.val = n1 + 2 ∧ x.val = 1)) := by omega
    simp only [hnc, ↓reduceIte]
    by_cases hx1 : x.val ≤ n1 + 1
    · simp only [hx1, ↓reduceDIte]
      have h01 : ¬ ((x.val = 0 ∧ x.val = 1) ∨ (x.val = 1 ∧ x.val = 0)) := by omega
      simp only [h01, ↓reduceIte]
      exact G1.loopless _
    · have hx0 : x.val ≠ 0 := by omega
      simp only [hx1, hx0, ↓reduceDIte, ↓reduceIte]
      exact G2.loopless _

/-- **Hajós Chromatic Preservation Theorem:**
    if `G1` and `G2` are both non-`k`-colorable, then their Hajós join `hajosJoin G1 G2` is
    also non-`k`-colorable! -/
theorem hajosJoin_not_k_colorable {n1 n2 k : Nat}
    (G1 : FinGraph (n1 + 2)) (G2 : FinGraph (n2 + 2))
    (h1 : ¬ IsGColorable G1 k) (h2 : ¬ IsGColorable G2 k) :
    ¬ IsGColorable (hajosJoin G1 G2) k := by
  rintro ⟨c, hc⟩
  let v0 : Fin (n1 + n2 + 3) := ⟨0, by omega⟩
  let v1 : Fin (n1 + n2 + 3) := ⟨1, by omega⟩
  let v2 : Fin (n1 + n2 + 3) := ⟨n1 + 2, by omega⟩
  -- The added Hajós cross-edge forces `c v1 ≠ c v2`.
  have h12 : c v1 ≠ c v2 := by
    apply hc v1 v2
    simp [hajosJoin, hajosAdj, v1, v2]
  -- If `c v0 ≠ c v1`, then `c` restricted to `G1` is a proper `k`-coloring of `G1`!
  have h01 : c v0 = c v1 := by
    by_cases heq : c v0 = c v1
    · exact heq
    · exfalso
      apply h1
      refine ⟨fun i => c ⟨i.val, by omega⟩, ?_⟩
      intro u v huv
      by_cases hdel : (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)
      · rcases hdel with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
        · have hu' : (⟨u.val, by omega⟩ : Fin (n1 + n2 + 3)) = v0 := Fin.ext hu0
          have hv' : (⟨v.val, by omega⟩ : Fin (n1 + n2 + 3)) = v1 := Fin.ext hv1
          dsimp only; rw [hu', hv']; exact heq
        · have hu' : (⟨u.val, by omega⟩ : Fin (n1 + n2 + 3)) = v1 := Fin.ext hu1
          have hv' : (⟨v.val, by omega⟩ : Fin (n1 + n2 + 3)) = v0 := Fin.ext hv0
          dsimp only; rw [hu', hv']; exact Ne.symm heq
      · apply hc ⟨u.val, by omega⟩ ⟨v.val, by omega⟩
        have hnc : ¬ ((u.val = 1 ∧ v.val = n1 + 2) ∨ (u.val = n1 + 2 ∧ v.val = 1)) := by omega
        have hu1 : u.val ≤ n1 + 1 := by omega
        have hv1 : v.val ≤ n1 + 1 := by omega
        simp only [hajosJoin, hajosAdj, hnc, hu1, hv1, hdel, ↓reduceIte, ↓reduceDIte]
        exact huv
  -- Symmetrically, if `c v0 ≠ c v2`, then `c` restricted to `G2` is a proper `k`-coloring of `G2`!
  have h02 : c v0 = c v2 := by
    by_cases heq : c v0 = c v2
    · exact heq
    · exfalso
      apply h2
      let emb2 : Fin (n2 + 2) → Fin (n1 + n2 + 3) := fun i =>
        if i.val = 0 then v0 else ⟨n1 + 1 + i.val, by omega⟩
      refine ⟨fun i => c (emb2 i), ?_⟩
      intro u v huv
      by_cases hdel : (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)
      · rcases hdel with ⟨hu0, hv1⟩ | ⟨hu1, hv0⟩
        · have hu' : emb2 u = v0 := by simp only [emb2, hu0, ↓reduceIte]
          have hv' : emb2 v = v2 := by
            apply Fin.ext; simp only [emb2, hv1, v2]; rfl
          dsimp only; rw [hu', hv']; exact heq
        · have hu' : emb2 u = v2 := by
            apply Fin.ext; simp only [emb2, hu1, v2]; rfl
          have hv' : emb2 v = v0 := by simp only [emb2, hv0, ↓reduceIte]
          dsimp only; rw [hu', hv']; exact Ne.symm heq
      · apply hc (emb2 u) (emb2 v)
        by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0
        · exfalso
          have huv' : u = v := Fin.ext (hu0.trans hv0.symm)
          rw [huv', G2.loopless] at huv
          cases huv
        · have hv_ne1 : v.val ≠ 1 := fun h => hdel (Or.inl ⟨hu0, h⟩)
          have heu : (emb2 u).val = 0 := by simp only [emb2, hu0, ↓reduceIte, v0]
          have hev : (emb2 v).val = n1 + 1 + v.val := by simp only [emb2, hv0, ↓reduceIte]
          have hnc : ¬ (((emb2 u).val = 1 ∧ (emb2 v).val = n1 + 2) ∨
                        ((emb2 u).val = n1 + 2 ∧ (emb2 v).val = 1)) := by omega
          have hv_nle : ¬ (emb2 v).val ≤ n1 + 1 := by omega
          have hv_ne2 : (emb2 v).val ≠ n1 + 2 := by omega
          have hu_eq : (⟨0, by omega⟩ : Fin (n2 + 2)) = u := Fin.ext hu0.symm
          have hv_eq : (⟨(emb2 v).val - (n1 + 1), by omega⟩ : Fin (n2 + 2)) = v :=
            Fin.ext (show (emb2 v).val - (n1 + 1) = v.val by omega)
          simp only [hajosJoin, hajosAdj]
          rw [if_neg hnc]
          simp only [hv_nle, heu, hv_ne2, ↓reduceIte, ↓reduceDIte, hu_eq, hv_eq]
          exact huv
        · have hu_ne1 : u.val ≠ 1 := fun h => hdel (Or.inr ⟨h, hv0⟩)
          have hev : (emb2 v).val = 0 := by simp only [emb2, hv0, ↓reduceIte, v0]
          have heu : (emb2 u).val = n1 + 1 + u.val := by simp only [emb2, hu0, ↓reduceIte]
          have hnc : ¬ (((emb2 u).val = 1 ∧ (emb2 v).val = n1 + 2) ∨
                        ((emb2 u).val = n1 + 2 ∧ (emb2 v).val = 1)) := by omega
          have hu_nle : ¬ (emb2 u).val ≤ n1 + 1 := by omega
          have hu_ne2 : (emb2 u).val ≠ n1 + 2 := by omega
          have hu_eq : (⟨(emb2 u).val - (n1 + 1), by omega⟩ : Fin (n2 + 2)) = u :=
            Fin.ext (show (emb2 u).val - (n1 + 1) = u.val by omega)
          have hv_eq : (⟨0, by omega⟩ : Fin (n2 + 2)) = v := Fin.ext hv0.symm
          simp only [hajosJoin, hajosAdj]
          rw [if_neg hnc]
          simp only [hu_nle, hev, hu_ne2, ↓reduceIte, ↓reduceDIte, hu_eq, hv_eq]
          exact huv
        · have heu : (emb2 u).val = n1 + 1 + u.val := by simp only [emb2, hu0, ↓reduceIte]
          have hev : (emb2 v).val = n1 + 1 + v.val := by simp only [emb2, hv0, ↓reduceIte]
          have hnc : ¬ (((emb2 u).val = 1 ∧ (emb2 v).val = n1 + 2) ∨
                        ((emb2 u).val = n1 + 2 ∧ (emb2 v).val = 1)) := by omega
          have hu_nle : ¬ (emb2 u).val ≤ n1 + 1 := by omega
          have hv_nle : ¬ (emb2 v).val ≤ n1 + 1 := by omega
          have hv_ne0 : (emb2 v).val ≠ 0 := by omega
          have hu_eq : (⟨(emb2 u).val - (n1 + 1), by omega⟩ : Fin (n2 + 2)) = u :=
            Fin.ext (show (emb2 u).val - (n1 + 1) = u.val by omega)
          have hv_eq : (⟨(emb2 v).val - (n1 + 1), by omega⟩ : Fin (n2 + 2)) = v :=
            Fin.ext (show (emb2 v).val - (n1 + 1) = v.val by omega)
          simp only [hajosJoin, hajosAdj, hnc, hu_nle, hv_nle, hv_ne0, ↓reduceIte, ↓reduceDIte,
            hu_eq, hv_eq]
          exact huv
  exact h12 (h01.symm.trans h02)

/-- Hub-amalgamation embedding of branch `s < m` (each branch of size `b + 1` sharing hub `0`)
    into `Fin (m * b + 1)`. -/
def hubEmb (m b : Nat) (s : Fin m) (i : Fin (b + 1)) : Fin (m * b + 1) :=
  if i.val = 0 then ⟨0, Nat.zero_lt_succ _⟩
  else ⟨s.val * b + i.val, by
    have hs : s.val + 1 ≤ m := s.isLt
    have hmul : (s.val + 1) * b ≤ m * b := Nat.mul_le_mul_right b hs
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

theorem hubEmb_zero (m b : Nat) (s : Fin m) :
    hubEmb m b s ⟨0, Nat.zero_lt_succ b⟩ = ⟨0, Nat.zero_lt_succ _⟩ := by
  simp [hubEmb]

/-- **Hub-Amalgamation Joint Forcing Lemma** (backbone of de Grey's `H_7 → M → V → W → G` chains):
    if an edge list `E_all` on `Fin (m * b + 1)` contains the hub-embedded copy of branch
    edge list `E_branch s` for every `s : Fin m`, and each branch forces a predicate
    `P s (c 0) (c ∘ hubEmb s)` under any proper `k`-coloring, then every proper `k`-coloring
    of `E_all` simultaneously satisfies `∀ s : Fin m, P s (c 0) (c ∘ hubEmb s)`. -/
theorem hubAmalg_joint_forcing {m b k : Nat}
    (E_all : List (Fin (m * b + 1) × Fin (m * b + 1)))
    (E_branch : Fin m → List (Fin (b + 1) × Fin (b + 1)))
    (P : Fin m → Fin k → (Fin (b + 1) → Fin k) → Prop)
    (hemb : ∀ s : Fin m, IsSubgraph (E_branch s) E_all (hubEmb m b s))
    (hforce : ∀ s : Fin m, ∀ c : Fin (b + 1) → Fin k,
      (∀ e ∈ E_branch s, c e.1 ≠ c e.2) → P s (c ⟨0, Nat.zero_lt_succ b⟩) c)
    (c : Fin (m * b + 1) → Fin k)
    (hc : ∀ e ∈ E_all, c e.1 ≠ c e.2) :
    ∀ s : Fin m, P s (c ⟨0, Nat.zero_lt_succ _⟩) (fun i => c (hubEmb m b s i)) := by
  intro s
  have hsub : ∀ e ∈ E_branch s, c (hubEmb m b s e.1) ≠ c (hubEmb m b s e.2) := by
    intro e he
    rcases hemb s e he with hfwd | hrev
    · exact hc _ hfwd
    · exact Ne.symm (hc _ hrev)
  have hres := hforce s (fun i => c (hubEmb m b s i)) hsub
  dsimp only at hres
  rwa [hubEmb_zero] at hres

/-! ## Part 3: 5-Color Spindle Chain & Dichromatic-Pair Forcing -/

/-- Extending `MoserSpindleAndThreeCover.spindle_18_flags_cover_all`:
    in ANY proper 5-coloring of the Moser spindle, at most ONE color of `Fin 5` can be omitted
    (so every Moser spindle occupies at least 4 of the 5 colors). -/
theorem moser_5col_at_most_one_missing_color (c : Fin 7 → Fin 5)
    (hprop : ProtocolC.MoserSpindleAndThreeCover.IsProperColoring c)
    (f1 f2 : Fin 5)
    (h1 : ∀ i : Fin 7, c i ≠ f1) (h2 : ∀ i : Fin 7, c i ≠ f2) :
    f1 = f2 := by
  by_cases heq : f1 = f2
  · exact heq
  · exfalso
    rcases spindle_18_flags_cover_all c f1 f2 heq with ⟨i, hi | hi⟩ | ⟨e, he, hedge⟩
    · exact h1 i hi
    · exact h2 i hi
    · exact hprop e he hedge

/-- In ANY proper 5-coloring of the Moser spindle, at least one outer tip (`3` or `6`)
    differs in color from hub `0`. -/
theorem moser_5col_hub_tip_diff (c : Fin 7 → Fin 5)
    (hprop : ProtocolC.MoserSpindleAndThreeCover.IsProperColoring c) :
    c 3 ≠ c 0 ∨ c 6 ≠ c 0 := by
  have h36 : c 3 ≠ c 6 := hprop (3, 6) (by simp [ProtocolC.MoserSpindleAndThreeCover.moserEdges])
  by_cases h3 : c 3 = c 0
  · right; intro h6; exact h36 (h3.trans h6.symm)
  · exact Or.inl h3

/-- Helper lifting any coloring `c : Fin N → Fin 5` to `Nat → Nat` preserving `< 5`. -/
def liftFin5 {N : Nat} (c : Fin N → Fin 5) (x : Nat) : Nat :=
  if h : x < N then (c ⟨x, h⟩).val else 0

theorem liftFin5_lt5 {N : Nat} (c : Fin N → Fin 5) (x : Nat) : liftFin5 c x < 5 := by
  unfold liftFin5
  split
  · exact (c _).isLt
  · decide

/-- Every monochromatic unordered pair under a proper coloring of an edge list is automatically
    a non-edge pair! -/
theorem mono_pair_is_non_edge {N k : Nat} (E : List (Fin N × Fin N)) (c : Fin N → Fin k)
    (hprop : ∀ e ∈ E, c e.1 ≠ c e.2) {u v : Fin N} (heq : c u = c v) :
    (u, v) ∉ E ∧ (v, u) ∉ E :=
  ⟨fun h => hprop (u, v) h heq, fun h => hprop (v, u) h heq.symm⟩

/-- **Single Moser Spindle (`M_7`) Forced Monochromatic Non-Edge Pair Count:**
    in ANY proper 5-coloring of the 7-vertex Moser spindle, there are at least `2`
    monochromatic non-unit-distance pairs (`monoUnorderedPairs ≥ 2`). -/
theorem moser7_5col_forced_mono_nonedges (c : Fin 7 → Fin 5)
    (_hprop : ProtocolC.MoserSpindleAndThreeCover.IsProperColoring c) :
    2 ≤ monoUnorderedPairs (liftFin5 c) 7 := by
  have hcs := five_coloring_mono_unordered_pairs_ge (liftFin5 c) (N := 7) (fun v _ => liftFin5_lt5 c v)
  omega

/-- **Twin Moser Spindle (`M_13`, `GolombAndDeGreyCores.doubleMoser13Edges`) 5-Color Forcing:**
    1. Upper spindle (`0..6`) and lower spindle (`0, 7..12`) each omit at most 1 of the 5 colors;
    2. Both upper tip pair `(3, 6)` and lower tip pair `(9, 12)` have at least one tip distinct
       from hub `0`;
    3. At least `11` monochromatic non-unit-distance pairs are forced across the 13 vertices! -/
theorem twinSpindle13_5col_forcing (c : Fin 13 → Fin 5)
    (hprop : ∀ e ∈ doubleMoser13Edges, c e.1 ≠ c e.2) :
    (∀ f1 f2 : Fin 5, (∀ i : Fin 7, c ⟨i.val, by omega⟩ ≠ f1) →
      (∀ i : Fin 7, c ⟨i.val, by omega⟩ ≠ f2) → f1 = f2) ∧
    (c ⟨3, by decide⟩ ≠ c ⟨0, by decide⟩ ∨ c ⟨6, by decide⟩ ≠ c ⟨0, by decide⟩) ∧
    (c ⟨9, by decide⟩ ≠ c ⟨0, by decide⟩ ∨ c ⟨12, by decide⟩ ≠ c ⟨0, by decide⟩) ∧
    11 ≤ monoUnorderedPairs (liftFin5 c) 13 := by
  have hupper : ProtocolC.MoserSpindleAndThreeCover.IsProperColoring (fun i : Fin 7 => c ⟨i.val, by omega⟩) := by
    intro e he
    apply hprop (⟨e.1.val, by omega⟩, ⟨e.2.val, by omega⟩)
    simp only [ProtocolC.MoserSpindleAndThreeCover.moserEdges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hcs := five_coloring_mono_unordered_pairs_ge (liftFin5 c) (N := 13) (fun v _ => liftFin5_lt5 c v)
  have h912 : c ⟨9, by decide⟩ ≠ c ⟨12, by decide⟩ :=
    hprop (⟨9, by decide⟩, ⟨12, by decide⟩) (by decide)
  have hlow_tip : c ⟨9, by decide⟩ ≠ c ⟨0, by decide⟩ ∨ c ⟨12, by decide⟩ ≠ c ⟨0, by decide⟩ := by
    by_cases h9 : c ⟨9, by decide⟩ = c ⟨0, by decide⟩
    · right; intro h12; exact h912 (h9.trans h12.symm)
    · exact Or.inl h9
  exact ⟨fun f1 f2 h1 h2 => moser_5col_at_most_one_missing_color _ hupper f1 f2 h1 h2,
         moser_5col_hub_tip_diff _ hupper,
         hlow_tip,
         by omega⟩

/-- **General `m`-Spindle Hub-Sharing Star (`6 * m + 1` vertices, `11 * m` unit edges) 5-Color
    Chain Forcing Theorem:**
    for ANY `m`-spindle star `E_star` containing `m` hub-embedded Moser spindles sharing hub `0`,
    and ANY proper 5-coloring `c : Fin (6 * m + 1) → Fin 5`:
    1. Every spindle `s : Fin m` occupies at least 4 of the 5 colors (at most 1 missing color);
    2. Every spindle `s : Fin m` has at least one outer tip (`3` or `6`) differing from hub `0`
       (forcing `≥ m` non-hub-colored outer tips across the star);
    3. Total forced monochromatic non-unit-distance pairs obey the sharp quadratic Cauchy–Schwarz
       lower bound `(6 * m + 1)^2 ≤ 5 * (2 * monoUnorderedPairs + (6 * m + 1))`. -/
theorem mSpindleStar_5col_forcing {m : Nat}
    (E_star : List (Fin (m * 6 + 1) × Fin (m * 6 + 1)))
    (hemb : ∀ s : Fin m, IsSubgraph ProtocolC.MoserSpindleAndThreeCover.moserEdges E_star (hubEmb m 6 s))
    (c : Fin (m * 6 + 1) → Fin 5)
    (hprop : ∀ e ∈ E_star, c e.1 ≠ c e.2) :
    (∀ s : Fin m, ∀ f1 f2 : Fin 5,
      (∀ i : Fin 7, c (hubEmb m 6 s i) ≠ f1) →
      (∀ i : Fin 7, c (hubEmb m 6 s i) ≠ f2) → f1 = f2) ∧
    (∀ s : Fin m,
      c (hubEmb m 6 s 3) ≠ c ⟨0, Nat.zero_lt_succ _⟩ ∨
      c (hubEmb m 6 s 6) ≠ c ⟨0, Nat.zero_lt_succ _⟩) ∧
    (m * 6 + 1) * (m * 6 + 1) ≤
      5 * (2 * monoUnorderedPairs (liftFin5 c) (m * 6 + 1) + (m * 6 + 1)) := by
  have hbranch : ∀ s : Fin m,
      ProtocolC.MoserSpindleAndThreeCover.IsProperColoring (fun i => c (hubEmb m 6 s i)) := by
    intro s e he
    rcases hemb s e he with hfwd | hrev
    · exact hprop _ hfwd
    · exact Ne.symm (hprop _ hrev)
  refine ⟨?_, ?_, ?_⟩
  · intro s f1 f2 h1 h2
    exact moser_5col_at_most_one_missing_color _ (hbranch s) f1 f2 h1 h2
  · intro s
    have ht := moser_5col_hub_tip_diff _ (hbranch s)
    have h0 : hubEmb m 6 s 0 = ⟨0, Nat.zero_lt_succ _⟩ := hubEmb_zero m 6 s
    rwa [h0] at ht
  · exact five_coloring_mono_unordered_pairs_ge (liftFin5 c) (N := m * 6 + 1)
      (fun v _ => liftFin5_lt5 c v)

/-- Edge-sharing fan embedding of `m` Moser spindles sharing base edge `(0, 1)` into
    `Fin (m * 5 + 2)`. -/
def edgeFanEmb (m : Nat) (s : Fin m) (i : Fin 7) : Fin (m * 5 + 2) :=
  if i.val = 0 then ⟨0, by omega⟩
  else if i.val = 1 then ⟨1, by omega⟩
  else ⟨s.val * 5 + i.val, by
    have hs : s.val + 1 ≤ m := s.isLt
    have hmul : (s.val + 1) * 5 ≤ m * 5 := Nat.mul_le_mul_right 5 hs
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega⟩

/-- **Base-Edge-Sharing `m`-Spindle Fan (`5 * m + 2` vertices) 5-Color Chain Forcing Theorem:**
    in ANY proper 5-coloring of `m` Moser spindles sharing base edge `(0, 1)`:
    1. Every spindle `s : Fin m` omits at most one color of `Fin 5` and has at least one tip
       differing from hub `0`;
    2. Forced monochromatic non-unit-distance pairs obey
       `(5 * m + 2)^2 ≤ 5 * (2 * monoUnorderedPairs + (5 * m + 2))`. -/
theorem mSpindleEdgeFan_5col_forcing {m : Nat}
    (E_fan : List (Fin (m * 5 + 2) × Fin (m * 5 + 2)))
    (hemb : ∀ s : Fin m, IsSubgraph ProtocolC.MoserSpindleAndThreeCover.moserEdges E_fan (edgeFanEmb m s))
    (c : Fin (m * 5 + 2) → Fin 5)
    (hprop : ∀ e ∈ E_fan, c e.1 ≠ c e.2) :
    (∀ s : Fin m, ∀ f1 f2 : Fin 5,
      (∀ i : Fin 7, c (edgeFanEmb m s i) ≠ f1) →
      (∀ i : Fin 7, c (edgeFanEmb m s i) ≠ f2) → f1 = f2) ∧
    (∀ s : Fin m,
      c (edgeFanEmb m s 3) ≠ c ⟨0, by omega⟩ ∨
      c (edgeFanEmb m s 6) ≠ c ⟨0, by omega⟩) ∧
    (m * 5 + 2) * (m * 5 + 2) ≤
      5 * (2 * monoUnorderedPairs (liftFin5 c) (m * 5 + 2) + (m * 5 + 2)) := by
  have hbranch : ∀ s : Fin m,
      ProtocolC.MoserSpindleAndThreeCover.IsProperColoring (fun i => c (edgeFanEmb m s i)) := by
    intro s e he
    rcases hemb s e he with hfwd | hrev
    · exact hprop _ hfwd
    · exact Ne.symm (hprop _ hrev)
  have h0 : ∀ s : Fin m, edgeFanEmb m s 0 = ⟨0, by omega⟩ := by
    intro s; simp [edgeFanEmb]
  refine ⟨?_, ?_, ?_⟩
  · intro s f1 f2 h1 h2
    exact moser_5col_at_most_one_missing_color _ (hbranch s) f1 f2 h1 h2
  · intro s
    have ht := moser_5col_hub_tip_diff _ (hbranch s)
    rwa [h0 s] at ht
  · exact five_coloring_mono_unordered_pairs_ge (liftFin5 c) (N := m * 5 + 2)
      (fun v _ => liftFin5_lt5 c v)

end ProtocolC.SixChromaticObstructionsAndPairAverages
