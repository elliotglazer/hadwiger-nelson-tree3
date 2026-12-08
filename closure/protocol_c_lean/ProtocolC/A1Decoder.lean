import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Protocol C — Agent 1 (PC-1): A1 Direct-Witness Decoder Soundness

Formalizes Definition 1.1 (`I_sat u`) and proves Theorem 1.2 Part (1)
(A1 Decoder Soundness) in Lean 4 + Mathlib with zero `sorry`, zero
`native_decide`, and only the standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main Results
* `ProtocolC.A1Decoder.I_sat`: Literal arithmetic witness predicate matching
  Definition 1.1 (`∃ u, I(u)` with Gödel β-coding, power tables
  `T = (4H)^{10 m^4}` and `5^n`, homogeneous Horner evaluations, and the
  universal base-5 coloring obstruction quantifier).
* `ProtocolC.A1Decoder.UnitDistanceGraph`: The unit-distance graph on `ℝ × ℝ`.
* `ProtocolC.A1Decoder.a1_decoder_sound_explicit`: Full explicit parameter
  form of Theorem 1.2 Part (1), including `|V(G')| ≤ n < u`,
  `deg(z_i) ≤ m < H < u`, and `ht(p_{min,i}) ≤ H(H+2)^m < T < q < u`.
* `ProtocolC.A1Decoder.a1_decoder_sound`: Top-level export with
  `V.card < u`, `¬ HasProperColoring V 5`, `HasProperColoring V 6`, and
  `IsAlgebraicCoordBound` for every coordinate of every vertex in `V`.
-/

namespace ProtocolC.A1Decoder

open Polynomial

/-! ## Section 1: Literal Arithmetic Witness Predicate `I_sat` (Definition 1.1) -/

/-- Gödel remainder coding predicate `β(index, val; num, stride)`. -/
def beta (index val num stride : ℕ) : Prop :=
  let modulus := 1 + (index + 1) * stride
  ∃ t < num + 1, val < modulus ∧ num = t * modulus + val

/-- Power table predicate asserting `β(k, base^k; num, stride)` for `0 ≤ k ≤ last`. -/
def powerTable (u last base num stride : ℕ) : Prop :=
  beta 0 1 num stride ∧
  ∀ k < last, ∃ b < u, beta k b num stride ∧ beta (k + 1) (base * b) num stride

/-- Flat cell address `((index * (m + 2)) + column) * 9 + slot` in the β-table. -/
def addr (m index column slot : ℕ) : ℕ :=
  ((index * (m + 2)) + column) * 9 + slot

/-- Homogeneous Horner initialization at depth `m + 1` for coordinate `i`, endpoint `side`. -/
def hornerInit (m table step i side : ℕ) : Prop :=
  let off := 3 + side * 3
  beta (addr m i (m + 1) off) 0 table step ∧
  beta (addr m i (m + 1) (off + 1)) 0 table step ∧
  beta (addr m i (m + 1) (off + 2)) 1 table step

/-- Homogeneous Horner downward recurrence for coordinate `i`, anchor `a`, endpoint `side`. -/
def hornerRec (u m h q table step i a side : ℕ) : Prop :=
  let off := 3 + side * 3
  let endpoint := a + 2 * side
  ∀ j < m + 1,
    ∃ p < u, ∃ b < u, ∃ pos < u, ∃ neg < u, ∃ fac < u,
    ∃ npos < u, ∃ nneg < u, ∃ nfac < u,
      beta (addr m i j 1) p table step ∧
      beta (addr m i j 2) b table step ∧
      beta (addr m i j off) pos table step ∧
      beta (addr m i j (off + 1)) neg table step ∧
      beta (addr m i j (off + 2)) fac table step ∧
      beta (addr m i (j + 1) off) npos table step ∧
      beta (addr m i (j + 1) (off + 1)) nneg table step ∧
      beta (addr m i (j + 1) (off + 2)) nfac table step ∧
      p < h ∧ b < h ∧ fac = q * nfac ∧
      pos + (endpoint * nneg + b * nfac) = neg + (endpoint * npos + p * nfac)

/-- Strict sign-change condition `F_0(a_i) < 0 < F_0(a_i + 2)` at depth `0`. -/
def hornerSign (u m table step i side : ℕ) : Prop :=
  let off := 3 + side * 3
  ∃ pos < u, ∃ neg < u,
    beta (addr m i 0 off) pos table step ∧
    beta (addr m i 0 (off + 1)) neg table step ∧
    ((side = 0 ∧ pos < neg) ∨ (side = 1 ∧ neg < pos))

/-- Coordinate records for all `2n` coordinates `i < n + n`. -/
def coordSpec (u n m h q table step : ℕ) : Prop :=
  ∀ i < n + n,
    ∃ a < u,
      beta (addr m i 0 0) a table step ∧
      ∀ side < 2,
        hornerInit m table step i side ∧
        hornerRec u m h q table step i a side ∧
        hornerSign u m table step i side

/-- Base-`colors` digit extraction for vertex `index` in coloring code `word`. -/
def digitSpec (u colors cp cs word col index : ℕ) : Prop :=
  ∃ p < u, ∃ d < u, ∃ r < u,
    beta index p cp cs ∧ r < p ∧ word = (colors * d + col) * p + r

/-- Approximate unit-distance inequality `|(x - X)^2 + (y - Y)^2 - q^2| < 32 H q`. -/
def nearbySpec (h q x X y Y : ℕ) : Prop :=
  let l := (x * x + X * X) + (y * y + Y * Y)
  let r := q * q + 2 * (x * X + y * Y)
  let slack := 32 * (h * q)
  l < r + slack ∧ r < l + slack

/-- Monochromatic near-unit-distance pair clause for a coloring code `word`. -/
def monoSpec (u n m h q table step cp cs colors word : ℕ) : Prop :=
  ∃ v < n, ∃ w < n, ∃ col < colors,
    v < w ∧
    digitSpec u colors cp cs word col v ∧
    digitSpec u colors cp cs word col w ∧
    ∃ x < u, ∃ X < u, ∃ y < u, ∃ Y < u,
      beta (addr m v 0 0) x table step ∧
      beta (addr m w 0 0) X table step ∧
      beta (addr m (n + v) 0 0) y table step ∧
      beta (addr m (n + w) 0 0) Y table step ∧
      nearbySpec h q x X y Y

/-- Literal Definition 1.1 arithmetic witness predicate `I(u)`. -/
def I_sat (u : ℕ) : Prop :=
  ∃ n < u, ∃ m < u, ∃ h < u, ∃ q < u,
  ∃ table < u, ∃ step < u, ∃ cp < u, ∃ cs < u, ∃ tp < u, ∃ ts < u,
    0 < n ∧ 0 < m ∧ m < h ∧
    powerTable u (10 * ((m * m) * (m * m))) (4 * h) tp ts ∧
    (∃ T < u, beta (10 * ((m * m) * (m * m))) T tp ts ∧ 128 * (h * T) < q) ∧
    powerTable u n 5 cp cs ∧
    coordSpec u n m h q table step ∧
    (∃ last < u, beta n last cp cs ∧
      ∀ word < last, monoSpec u n m h q table step cp cs 5 word)

/-! ## Section 2: Unit-Distance Graph and Coordinate Height Specification -/

/-- The Euclidean unit-distance graph on `ℝ × ℝ`. -/
def UnitDistanceGraph : SimpleGraph (ℝ × ℝ) where
  Adj p q := p ≠ q ∧ (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 = 1
  symm _ _ h := ⟨h.1.symm, by linarith [h.2]⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Existence of a proper `k`-coloring of the induced unit-distance graph on `V`. -/
def HasProperColoring (V : Finset (ℝ × ℝ)) (k : ℕ) : Prop :=
  ∃ f : ℝ × ℝ → Fin k, ∀ p ∈ V, ∀ q ∈ V, UnitDistanceGraph.Adj p q → f p ≠ f q

/-- Naive height (maximum coefficient magnitude) of an integer polynomial. -/
def polyHeight (p : Polynomial ℤ) : ℕ :=
  (Finset.range (p.natDegree + 1)).sup (fun k => (p.coeff k).natAbs)

/-- Real algebraic coordinate bound with primitive integer minimal polynomial
of degree `< u` and naive height `< u`. -/
def IsAlgebraicCoordBound (z : ℝ) (u : ℕ) : Prop :=
  IsAlgebraic ℚ z ∧
  ∃ p : Polynomial ℤ,
    p.IsPrimitive ∧
    0 < p.leadingCoeff ∧
    Polynomial.aeval z p = 0 ∧
    Polynomial.map (Int.castRingHom ℚ) p = Polynomial.C (p.leadingCoeff : ℚ) * minpoly ℚ z ∧
    p.natDegree = (minpoly ℚ z).natDegree ∧
    p.natDegree < u ∧
    polyHeight p < u

/-! ## Section 3: Gödel β-Coding Functionality and Power Table Decoding -/

/-- Functional value extracted from a β-table at address `ix`. -/
def readCell (num stride ix : ℕ) : ℕ :=
  num % (1 + (ix + 1) * stride)

lemma beta_eq_readCell {index val num stride : ℕ}
    (h : beta index val num stride) : val = readCell num stride index := by
  rcases h with ⟨t, _, hlt, heq⟩
  unfold readCell
  rw [heq, mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

lemma beta_unique {index v1 v2 num stride : ℕ}
    (h1 : beta index v1 num stride) (h2 : beta index v2 num stride) : v1 = v2 := by
  rw [beta_eq_readCell h1, beta_eq_readCell h2]

lemma powerTable_beta {u last base num stride : ℕ}
    (hp : powerTable u last base num stride) :
    ∀ k ≤ last, beta k (base ^ k) num stride := by
  intro k
  induction k with
  | zero =>
      intro _
      simpa using hp.1
  | succ k ih =>
      intro hk
      have hk_lt : k < last := Nat.lt_of_succ_le hk
      have hprev : beta k (base ^ k) num stride := ih (Nat.le_of_lt hk_lt)
      rcases hp.2 k hk_lt with ⟨b, _, hb, hnext⟩
      have hbeq : b = base ^ k := beta_unique hb hprev
      rw [hbeq, ← pow_succ'] at hnext
      exact hnext

lemma powerTable_val {u last base num stride k val : ℕ}
    (hp : powerTable u last base num stride) (hk : k ≤ last)
    (hb : beta k val num stride) : val = base ^ k :=
  beta_unique hb (powerTable_beta hp k hk)

/-! ## Section 4: Decoded Coordinate Polynomials & Homogeneous Horner Identity -/

/-- Signed `j`-th coefficient of the `i`-th decoded polynomial. -/
def coeffZ (m table step i j : ℕ) : ℤ :=
  (readCell table step (addr m i j 1) : ℤ) - (readCell table step (addr m i j 2) : ℤ)

/-- The `i`-th decoded integer polynomial `p_i ∈ ℤ[X]` of degree `≤ m`. -/
noncomputable def polyZ (m table step i : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (m + 1), Polynomial.C (coeffZ m table step i j) * Polynomial.X ^ j

lemma polyZ_coeff (m table step i j : ℕ) :
    (polyZ m table step i).coeff j = if j ≤ m then coeffZ m table step i j else 0 := by
  unfold polyZ
  rw [finset_sum_coeff]
  by_cases hj : j ≤ m
  · rw [if_pos hj]
    have hj' : j ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj
      simp [Polynomial.coeff_X_pow, hbj.symm]
    · intro hnot; exact absurd hj' hnot
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro b hb
    have hbj : j ≠ b := by
      have := Finset.mem_range.mp hb
      omega
    simp [Polynomial.coeff_X_pow, hbj]

lemma polyZ_natDegree_le (m table step i : ℕ) :
    (polyZ m table step i).natDegree ≤ m := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr ?_
  intro j hj
  rw [polyZ_coeff, if_neg (by omega)]

/-- Signed Horner accumulator `F_j = pos_j - neg_j` at depth `j`. -/
def hornerF (m table step i side j : ℕ) : ℤ :=
  (readCell table step (addr m i j (3 + side * 3)) : ℤ) -
    (readCell table step (addr m i j (3 + side * 3 + 1)) : ℤ)

/-- Horner denominator power `G_j` at depth `j`. -/
def hornerG (m table step i side j : ℕ) : ℕ :=
  readCell table step (addr m i j (3 + side * 3 + 2))

lemma horner_G_eq {u m h q table step i a side : ℕ}
    (hinit : hornerInit m table step i side)
    (hrec : hornerRec u m h q table step i a side) :
    ∀ k ≤ m + 1, hornerG m table step i side (m + 1 - k) = q ^ k := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Nat.sub_zero, pow_zero]
      unfold hornerG
      exact (beta_eq_readCell hinit.2.2).symm
  | succ k ih =>
      intro hk
      have hk_le : k ≤ m + 1 := Nat.le_of_succ_le hk
      have hj_lt : m + 1 - (k + 1) < m + 1 := by omega
      have hj_succ : (m + 1 - (k + 1)) + 1 = m + 1 - k := by omega
      rcases hrec (m + 1 - (k + 1)) hj_lt with
        ⟨p, _, b, _, pos, _, neg, _, fac, _, npos, _, nneg, _, nfac, _,
         _, _, _, _, hfac, _, _, hnfac, _, _, hfeq, _⟩
      have hGcur : fac = hornerG m table step i side (m + 1 - (k + 1)) :=
        beta_eq_readCell hfac
      have hGnxt : nfac = hornerG m table step i side ((m + 1 - (k + 1)) + 1) :=
        beta_eq_readCell hnfac
      rw [← hGcur, hfeq, hGnxt, hj_succ, ih hk_le, pow_succ']

lemma horner_G_zero {u m h q table step i a side : ℕ}
    (hinit : hornerInit m table step i side)
    (hrec : hornerRec u m h q table step i a side) :
    hornerG m table step i side 0 = q ^ (m + 1) := by
  have := horner_G_eq hinit hrec (m + 1) (le_refl _)
  simpa using this

lemma horner_F_eq {u m h q table step i a side : ℕ}
    (hinit : hornerInit m table step i side)
    (hrec : hornerRec u m h q table step i a side) :
    ∀ k ≤ m + 1,
      (hornerF m table step i side (m + 1 - k) : ℝ) =
        ∑ r ∈ Finset.Ico (m + 1 - k) (m + 1),
          (coeffZ m table step i r : ℝ) *
            ((a + 2 * side : ℕ) : ℝ) ^ (r - (m + 1 - k)) *
            (q : ℝ) ^ (m - r) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty]
      unfold hornerF
      have h0 := beta_eq_readCell hinit.1
      have h1 := beta_eq_readCell hinit.2.1
      simp [← h0, ← h1]
  | succ k ih =>
      intro hk
      have hk_le : k ≤ m + 1 := Nat.le_of_succ_le hk
      set j := m + 1 - (k + 1) with hj_def
      have hj_lt : j < m + 1 := by omega
      have hj_succ : j + 1 = m + 1 - k := by omega
      rcases hrec j hj_lt with
        ⟨p, _, b, _, pos, _, neg, _, fac, _, npos, _, nneg, _, nfac, _,
         hp, hb, hpos, hneg, _, hnpos, hnneg, hnfac, _, _, _, hstep⟩
      have hFcur : hornerF m table step i side j = (pos : ℤ) - (neg : ℤ) := by
        unfold hornerF
        rw [← beta_eq_readCell hpos, ← beta_eq_readCell hneg]
      have hFnxt : hornerF m table step i side (j + 1) = (npos : ℤ) - (nneg : ℤ) := by
        unfold hornerF
        rw [← beta_eq_readCell hnpos, ← beta_eq_readCell hnneg]
      have hcj : coeffZ m table step i j = (p : ℤ) - (b : ℤ) := by
        unfold coeffZ
        rw [← beta_eq_readCell hp, ← beta_eq_readCell hb]
      have hGnxt : nfac = q ^ k := by
        have h1 : nfac = hornerG m table step i side (j + 1) := beta_eq_readCell hnfac
        rw [h1, hj_succ, horner_G_eq hinit hrec k hk_le]
      have hF_step_Z :
          hornerF m table step i side j =
            ((a + 2 * side : ℕ) : ℤ) * hornerF m table step i side (j + 1) +
              coeffZ m table step i j * (q ^ k : ℤ) := by
        rw [hFcur, hFnxt, hcj]
        have hstepZ : ((pos + ((a + 2 * side) * nneg + b * nfac) : ℕ) : ℤ) =
            ((neg + ((a + 2 * side) * npos + p * nfac) : ℕ) : ℤ) := by
          exact_mod_cast hstep
        push_cast at hstepZ
        rw [hGnxt] at hstepZ
        push_cast at hstepZ ⊢
        linarith
      have hF_step_R :
          (hornerF m table step i side j : ℝ) =
            ((a + 2 * side : ℕ) : ℝ) * (hornerF m table step i side (j + 1) : ℝ) +
              (coeffZ m table step i j : ℝ) * (q : ℝ) ^ k := by
        exact_mod_cast hF_step_Z
      rw [hF_step_R, hj_succ, ih hk_le, ← hj_succ, Finset.mul_sum]
      have hk_eq : k = m - j := by omega
      rw [hk_eq]
      rw [Finset.sum_eq_sum_Ico_succ_bot hj_lt]
      rw [add_comm]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro r hr
        have hr_ge : j + 1 ≤ r := (Finset.mem_Ico.mp hr).1
        have hpow : r - j = (r - (j + 1)) + 1 := by omega
        rw [hpow, pow_succ']
        ring

lemma horner_F_zero_eq_aeval {u m h q table step i a side : ℕ}
    (hq : 0 < q)
    (hinit : hornerInit m table step i side)
    (hrec : hornerRec u m h q table step i a side) :
    (hornerF m table step i side 0 : ℝ) =
      (q : ℝ) ^ m * Polynomial.aeval (((a + 2 * side : ℕ) : ℝ) / (q : ℝ)) (polyZ m table step i) := by
  have h0 := horner_F_eq hinit hrec (m + 1) (le_refl _)
  simp only [Nat.sub_self, Nat.sub_zero, Nat.Ico_zero_eq_range] at h0
  rw [h0]
  unfold polyZ
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
  simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  simp only [eq_intCast]
  rw [div_pow]
  have hqm : (q : ℝ) ^ m = (q : ℝ) ^ r * (q : ℝ) ^ (m - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr_le]
  rw [hqm]
  field_simp [hqR]

lemma polyZ_coeff_abs_lt {u m h q table step i a : ℕ}
    (hh : 0 < h)
    (hrec : hornerRec u m h q table step i a 0) :
    ∀ j, |(polyZ m table step i).coeff j| < (h : ℤ) := by
  intro j
  rw [polyZ_coeff]
  split_ifs with hj
  · rcases hrec j (Nat.lt_succ_of_le hj) with
      ⟨p, _, b, _, _, _, _, _, _, _, _, _, _, _, _, _,
       hp, hb, _, _, _, _, _, _, hph, hbh, _, _⟩
    unfold coeffZ
    rw [← beta_eq_readCell hp, ← beta_eq_readCell hb]
    rw [abs_lt]
    constructor <;> omega
  · simp [hh]

lemma polyZ_sign_change {u m h q table step i a : ℕ}
    (hq : 0 < q)
    (hinit0 : hornerInit m table step i 0)
    (hrec0 : hornerRec u m h q table step i a 0)
    (hsign0 : hornerSign u m table step i 0)
    (hinit1 : hornerInit m table step i 1)
    (hrec1 : hornerRec u m h q table step i a 1)
    (hsign1 : hornerSign u m table step i 1) :
    Polynomial.aeval ((a : ℝ) / (q : ℝ)) (polyZ m table step i) < 0 ∧
    0 < Polynomial.aeval (((a + 2 : ℕ) : ℝ) / (q : ℝ)) (polyZ m table step i) := by
  have hqpos : (0 : ℝ) < (q : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hq) m
  constructor
  · have hF0 := horner_F_zero_eq_aeval hq hinit0 hrec0
    simp only [mul_zero, add_zero] at hF0
    rcases hsign0 with ⟨pos, _, neg, _, hpos, hneg, hlt | hlt⟩
    · have hFlt : (hornerF m table step i 0 0 : ℝ) < 0 := by
        unfold hornerF
        rw [← beta_eq_readCell hpos, ← beta_eq_readCell hneg]
        have : (pos : ℤ) - (neg : ℤ) < 0 := by omega
        exact_mod_cast this
      rw [hF0] at hFlt
      nlinarith
    · omega
  · have hF1 := horner_F_zero_eq_aeval hq hinit1 hrec1
    simp only [mul_one] at hF1
    rcases hsign1 with ⟨pos, _, neg, _, hpos, hneg, hlt | hlt⟩
    · omega
    · have hFgt : (0 : ℝ) < (hornerF m table step i 1 0 : ℝ) := by
        unfold hornerF
        rw [← beta_eq_readCell hpos, ← beta_eq_readCell hneg]
        have : (0 : ℤ) < (pos : ℤ) - (neg : ℤ) := by omega
        exact_mod_cast this
      rw [hF1] at hFgt
      nlinarith

/-! ## Section 5: IVT Root Existence and Non-Constancy -/

lemma exists_root_Ioo_of_sign_change {p : Polynomial ℤ} {x1 x2 : ℝ}
    (hx : x1 < x2)
    (h1 : Polynomial.aeval x1 p < 0)
    (h2 : 0 < Polynomial.aeval x2 p) :
    ∃ z : ℝ, x1 < z ∧ z < x2 ∧ Polynomial.aeval z p = 0 := by
  have hcont : Continuous (fun x : ℝ => Polynomial.aeval x p) := p.continuous_aeval
  have hmem : (0 : ℝ) ∈ Set.Icc (Polynomial.aeval x1 p) (Polynomial.aeval x2 p) :=
    ⟨le_of_lt h1, le_of_lt h2⟩
  obtain ⟨z, hzIcc, hz0⟩ :=
    intermediate_value_Icc (le_of_lt hx) hcont.continuousOn hmem
  refine ⟨z, ?_, ?_, hz0⟩
  · refine lt_of_le_of_ne hzIcc.1 ?_
    intro hEq
    rw [hEq] at h1
    rw [show Polynomial.aeval z p = 0 from hz0] at h1
    exact lt_irrefl 0 h1
  · refine lt_of_le_of_ne hzIcc.2 ?_
    intro hEq
    rw [← hEq] at h2
    rw [show Polynomial.aeval z p = 0 from hz0] at h2
    exact lt_irrefl 0 h2

lemma natDegree_pos_of_sign_change {p : Polynomial ℤ} {x1 x2 : ℝ}
    (h1 : Polynomial.aeval x1 p < 0)
    (h2 : 0 < Polynomial.aeval x2 p) :
    0 < p.natDegree := by
  by_contra h0
  push Not at h0
  have hd : p.natDegree = 0 := Nat.eq_zero_of_le_zero h0
  rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at h1 h2
  simp only [Polynomial.aeval_C] at h1 h2
  simp only [eq_intCast] at h1 h2
  linarith

lemma isAlgebraic_of_int_root {p : Polynomial ℤ} {z : ℝ}
    (hp : p ≠ 0) (hz : Polynomial.aeval z p = 0) :
    IsAlgebraic ℚ z := by
  refine ⟨p.map (Int.castRingHom ℚ), ?_, ?_⟩
  · intro hzero
    apply hp
    exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hzero)
  · change Polynomial.aeval z (p.map (algebraMap ℤ ℚ)) = 0
    rw [Polynomial.aeval_map_algebraMap]
    exact hz

/-! ## Section 6: Cauchy Root Bound over `ℂ` -/

lemma cauchy_root_bound_complex {p : Polynomial ℤ} {H : ℕ} {w : ℂ}
    (hp : p ≠ 0)
    (hcoeff : ∀ j, |(p.coeff j : ℤ)| ≤ (H : ℤ))
    (hw : Polynomial.aeval w p = 0) :
    ‖w‖ ≤ 1 + (H : ℝ) / |(p.leadingCoeff : ℝ)| := by
  have hlead_ne : (p.leadingCoeff : ℤ) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlead_pos : (0 : ℝ) < |(p.leadingCoeff : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr hlead_ne)
  by_cases hw1 : ‖w‖ ≤ 1
  · have hnonneg : (0 : ℝ) ≤ (H : ℝ) / |(p.leadingCoeff : ℝ)| := by positivity
    linarith
  · push Not at hw1
    set d := p.natDegree
    have hsplit : Polynomial.aeval w p =
        (p.leadingCoeff : ℂ) * w ^ d +
          ∑ j ∈ Finset.range d, (p.coeff j : ℂ) * w ^ j := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
      simp only [d, Polynomial.coeff_natDegree, zsmul_eq_mul]
    rw [hw] at hsplit
    have hlead_eq : (p.leadingCoeff : ℂ) * w ^ d =
        - ∑ j ∈ Finset.range d, (p.coeff j : ℂ) * w ^ j := by
      linear_combination -hsplit
    have hnorm_eq : |(p.leadingCoeff : ℝ)| * ‖w‖ ^ d =
        ‖∑ j ∈ Finset.range d, (p.coeff j : ℂ) * w ^ j‖ := by
      have h1 := congrArg norm hlead_eq
      rw [norm_neg, norm_mul, norm_pow, Complex.norm_intCast] at h1
      exact h1
    have hsum_le : ‖∑ j ∈ Finset.range d, (p.coeff j : ℂ) * w ^ j‖ ≤
        (H : ℝ) * ∑ j ∈ Finset.range d, ‖w‖ ^ j := by
      calc ‖∑ j ∈ Finset.range d, (p.coeff j : ℂ) * w ^ j‖
          ≤ ∑ j ∈ Finset.range d, ‖(p.coeff j : ℂ) * w ^ j‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range d, |(p.coeff j : ℝ)| * ‖w‖ ^ j := by
            apply Finset.sum_congr rfl
            intro j _
            rw [norm_mul, norm_pow, Complex.norm_intCast]
        _ ≤ ∑ j ∈ Finset.range d, (H : ℝ) * ‖w‖ ^ j := by
            apply Finset.sum_le_sum
            intro j _
            have hcj : |(p.coeff j : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hcoeff j
            gcongr
        _ = (H : ℝ) * ∑ j ∈ Finset.range d, ‖w‖ ^ j := by
            rw [Finset.mul_sum]
    have hgeom : (∑ j ∈ Finset.range d, ‖w‖ ^ j) * (‖w‖ - 1) = ‖w‖ ^ d - 1 :=
      geom_sum_mul ‖w‖ d
    have hw_sub_pos : (0 : ℝ) < ‖w‖ - 1 := by linarith
    have hw_pow_pos : (0 : ℝ) < ‖w‖ ^ d := pow_pos (by linarith) d
    have hmul : |(p.leadingCoeff : ℝ)| * ‖w‖ ^ d * (‖w‖ - 1) ≤ (H : ℝ) * ‖w‖ ^ d := by
      calc |(p.leadingCoeff : ℝ)| * ‖w‖ ^ d * (‖w‖ - 1)
          = ‖∑ j ∈ Finset.range d, (p.coeff j : ℂ) * w ^ j‖ * (‖w‖ - 1) := by rw [hnorm_eq]
        _ ≤ ((H : ℝ) * ∑ j ∈ Finset.range d, ‖w‖ ^ j) * (‖w‖ - 1) := by gcongr
        _ = (H : ℝ) * ((∑ j ∈ Finset.range d, ‖w‖ ^ j) * (‖w‖ - 1)) := by ring
        _ = (H : ℝ) * (‖w‖ ^ d - 1) := by rw [hgeom]
        _ ≤ (H : ℝ) * ‖w‖ ^ d := by nlinarith
    have hstep : |(p.leadingCoeff : ℝ)| * (‖w‖ - 1) ≤ (H : ℝ) := by
      nlinarith
    have hdiv : ‖w‖ - 1 ≤ (H : ℝ) / |(p.leadingCoeff : ℝ)| := by
      rw [le_div_iff₀ hlead_pos]
      linarith
    linarith

lemma cauchy_root_bound_H_plus_one {p : Polynomial ℤ} {H : ℕ} {w : ℂ}
    (hp : p ≠ 0)
    (hcoeff : ∀ j, |(p.coeff j : ℤ)| ≤ (H : ℤ))
    (hw : Polynomial.aeval w p = 0) :
    ‖w‖ ≤ (H : ℝ) + 1 := by
  have h1 := cauchy_root_bound_complex hp hcoeff hw
  have hlead_ne : (p.leadingCoeff : ℤ) ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hlead_ge : (1 : ℝ) ≤ |(p.leadingCoeff : ℝ)| := by
    have : (1 : ℤ) ≤ |p.leadingCoeff| := Int.one_le_abs hlead_ne
    exact_mod_cast this
  have hdiv : (H : ℝ) / |(p.leadingCoeff : ℝ)| ≤ (H : ℝ) :=
    div_le_self (Nat.cast_nonneg H) hlead_ge
  linarith

lemma cauchy_root_bound_real {p : Polynomial ℤ} {H : ℕ} {z : ℝ}
    (hp : p ≠ 0)
    (hcoeff : ∀ j, |(p.coeff j : ℤ)| ≤ (H : ℤ))
    (hz : Polynomial.aeval z p = 0) :
    |z| ≤ (H : ℝ) + 1 := by
  have hw : Polynomial.aeval (z : ℂ) p = 0 := by
    have h := Polynomial.aeval_algHom_apply ((Algebra.ofId ℝ ℂ).restrictScalars ℤ) z p
    rw [hz, map_zero] at h
    exact h
  have h := cauchy_root_bound_H_plus_one hp hcoeff hw
  simpa [Complex.norm_real] using h

/-! ## Section 7: Approximate Unit-Distance Error Bound -/

lemma approx_unit_distance_error {H q a1 a2 a3 a4 : ℕ} {z1 z2 z3 z4 : ℝ}
    (hH : 2 ≤ H) (hq : 0 < q)
    (hnear : nearbySpec H q a1 a2 a3 a4)
    (hz1 : (a1 : ℝ) / q < z1 ∧ z1 < ((a1 : ℝ) + 2) / q)
    (hz2 : (a2 : ℝ) / q < z2 ∧ z2 < ((a2 : ℝ) + 2) / q)
    (hz3 : (a3 : ℝ) / q < z3 ∧ z3 < ((a3 : ℝ) + 2) / q)
    (hz4 : (a4 : ℝ) / q < z4 ∧ z4 < ((a4 : ℝ) + 2) / q)
    (hb1 : |z1| ≤ (H : ℝ) + 1)
    (hb2 : |z2| ≤ (H : ℝ) + 1)
    (hb3 : |z3| ≤ (H : ℝ) + 1)
    (hb4 : |z4| ≤ (H : ℝ) + 1) :
    |(z1 - z2) ^ 2 + (z3 - z4) ^ 2 - 1| < 64 * (H : ℝ) / (q : ℝ) := by
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hHR : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  -- Translate `nearbySpec` to `ℝ`
  have hnear_R :
      |((a1 : ℝ) - (a2 : ℝ)) ^ 2 + ((a3 : ℝ) - (a4 : ℝ)) ^ 2 - (q : ℝ) ^ 2| <
        32 * (H : ℝ) * (q : ℝ) := by
    rcases hnear with ⟨h1, h2⟩
    have h1R : (((a1 * a1 + a2 * a2) + (a3 * a3 + a4 * a4) : ℕ) : ℝ) <
        ((q * q + 2 * (a1 * a2 + a3 * a4) + 32 * (H * q) : ℕ) : ℝ) := by
      exact_mod_cast h1
    have h2R : ((q * q + 2 * (a1 * a2 + a3 * a4) : ℕ) : ℝ) <
        (((a1 * a1 + a2 * a2) + (a3 * a3 + a4 * a4) + 32 * (H * q) : ℕ) : ℝ) := by
      exact_mod_cast h2
    push_cast at h1R h2R
    rw [abs_lt]
    constructor <;> nlinarith
  set A : ℝ := ((a1 : ℝ) - (a2 : ℝ)) / (q : ℝ)
  set B : ℝ := ((a3 : ℝ) - (a4 : ℝ)) / (q : ℝ)
  set d1 : ℝ := (z1 - z2) - A
  set d2 : ℝ := (z3 - z4) - B
  have hAB : |A ^ 2 + B ^ 2 - 1| < 32 * (H : ℝ) / (q : ℝ) := by
    have heq : A ^ 2 + B ^ 2 - 1 =
        (((a1 : ℝ) - (a2 : ℝ)) ^ 2 + ((a3 : ℝ) - (a4 : ℝ)) ^ 2 - (q : ℝ) ^ 2) / (q : ℝ) ^ 2 := by
      simp only [A, B]
      field_simp [ne_of_gt hqR]
    rw [heq, abs_div, abs_of_pos (pow_pos hqR 2)]
    rw [div_lt_div_iff₀ (pow_pos hqR 2) hqR]
    nlinarith
  have hd1 : |d1| < 2 / (q : ℝ) := by
    have hsub : d1 = (z1 - (a1 : ℝ) / (q : ℝ)) - (z2 - (a2 : ℝ) / (q : ℝ)) := by
      simp only [d1, A]; ring
    rw [hsub, abs_lt]
    have hu1 : 0 < z1 - (a1 : ℝ) / q ∧ z1 - (a1 : ℝ) / q < 2 / q := by
      constructor <;> linarith [hz1.1, hz1.2, add_div (a1 : ℝ) 2 (q : ℝ)]
    have hu2 : 0 < z2 - (a2 : ℝ) / q ∧ z2 - (a2 : ℝ) / q < 2 / q := by
      constructor <;> linarith [hz2.1, hz2.2, add_div (a2 : ℝ) 2 (q : ℝ)]
    constructor <;> linarith
  have hd2 : |d2| < 2 / (q : ℝ) := by
    have hsub : d2 = (z3 - (a3 : ℝ) / (q : ℝ)) - (z4 - (a4 : ℝ) / (q : ℝ)) := by
      simp only [d2, B]; ring
    rw [hsub, abs_lt]
    have hu3 : 0 < z3 - (a3 : ℝ) / q ∧ z3 - (a3 : ℝ) / q < 2 / q := by
      constructor <;> linarith [hz3.1, hz3.2, add_div (a3 : ℝ) 2 (q : ℝ)]
    have hu4 : 0 < z4 - (a4 : ℝ) / q ∧ z4 - (a4 : ℝ) / q < 2 / q := by
      constructor <;> linarith [hz4.1, hz4.2, add_div (a4 : ℝ) 2 (q : ℝ)]
    constructor <;> linarith
  have hz12 : |z1 - z2| ≤ 3 * (H : ℝ) := by
    calc |z1 - z2| ≤ |z1| + |z2| := abs_sub z1 z2
      _ ≤ ((H : ℝ) + 1) + ((H : ℝ) + 1) := add_le_add hb1 hb2
      _ ≤ 3 * (H : ℝ) := by linarith
  have hz34 : |z3 - z4| ≤ 3 * (H : ℝ) := by
    calc |z3 - z4| ≤ |z3| + |z4| := abs_sub z3 z4
      _ ≤ ((H : ℝ) + 1) + ((H : ℝ) + 1) := add_le_add hb3 hb4
      _ ≤ 3 * (H : ℝ) := by linarith
  have hident : (z1 - z2) ^ 2 + (z3 - z4) ^ 2 - 1 =
      (A ^ 2 + B ^ 2 - 1) + 2 * (z1 - z2) * d1 - d1 ^ 2 + 2 * (z3 - z4) * d2 - d2 ^ 2 := by
    simp only [d1, d2]; ring
  have htri : |(z1 - z2) ^ 2 + (z3 - z4) ^ 2 - 1| ≤
      |A ^ 2 + B ^ 2 - 1| + 2 * |z1 - z2| * |d1| + |d1| ^ 2 +
        2 * |z3 - z4| * |d2| + |d2| ^ 2 := by
    rw [hident]
    calc |(A ^ 2 + B ^ 2 - 1) + 2 * (z1 - z2) * d1 - d1 ^ 2 + 2 * (z3 - z4) * d2 - d2 ^ 2|
        ≤ |(A ^ 2 + B ^ 2 - 1) + 2 * (z1 - z2) * d1 - d1 ^ 2 + 2 * (z3 - z4) * d2| + |d2 ^ 2| :=
          abs_sub _ _
      _ ≤ |(A ^ 2 + B ^ 2 - 1) + 2 * (z1 - z2) * d1 - d1 ^ 2| + |2 * (z3 - z4) * d2| + |d2 ^ 2| := by
          linarith [abs_add_le ((A ^ 2 + B ^ 2 - 1) + 2 * (z1 - z2) * d1 - d1 ^ 2) (2 * (z3 - z4) * d2)]
      _ ≤ |(A ^ 2 + B ^ 2 - 1) + 2 * (z1 - z2) * d1| + |d1 ^ 2| + |2 * (z3 - z4) * d2| + |d2 ^ 2| := by
          linarith [abs_sub ((A ^ 2 + B ^ 2 - 1) + 2 * (z1 - z2) * d1) (d1 ^ 2)]
      _ ≤ |A ^ 2 + B ^ 2 - 1| + |2 * (z1 - z2) * d1| + |d1 ^ 2| + |2 * (z3 - z4) * d2| + |d2 ^ 2| := by
          linarith [abs_add_le (A ^ 2 + B ^ 2 - 1) (2 * (z1 - z2) * d1)]
      _ = |A ^ 2 + B ^ 2 - 1| + 2 * |z1 - z2| * |d1| + |d1| ^ 2 +
            2 * |z3 - z4| * |d2| + |d2| ^ 2 := by
          simp [abs_mul, abs_pow]
  have ht1 : 2 * |z1 - z2| * |d1| ≤ 12 * (H : ℝ) / (q : ℝ) := by
    calc 2 * |z1 - z2| * |d1|
        ≤ 2 * (3 * (H : ℝ)) * (2 / (q : ℝ)) := by gcongr
      _ = 12 * (H : ℝ) / (q : ℝ) := by ring
  have ht2 : 2 * |z3 - z4| * |d2| ≤ 12 * (H : ℝ) / (q : ℝ) := by
    calc 2 * |z3 - z4| * |d2|
        ≤ 2 * (3 * (H : ℝ)) * (2 / (q : ℝ)) := by gcongr
      _ = 12 * (H : ℝ) / (q : ℝ) := by ring
  have hs1 : |d1| ^ 2 ≤ (2 / (q : ℝ)) ^ 2 := by gcongr
  have hs2 : |d2| ^ 2 ≤ (2 / (q : ℝ)) ^ 2 := by gcongr
  have h8 : 2 * (2 / (q : ℝ)) ^ 2 < 8 * (H : ℝ) / (q : ℝ) := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [div_pow, mul_div_assoc', div_lt_div_iff₀ (pow_pos hqR 2) hqR]
    have hmul : 2 * (2 : ℝ) ^ 2 * (q : ℝ) = 8 * (q : ℝ) := by ring
    nlinarith only [hmul, hHR, hq1, hqR]
  have hsum64 :
      32 * (H : ℝ) / (q : ℝ) + 12 * (H : ℝ) / (q : ℝ) +
        12 * (H : ℝ) / (q : ℝ) + 8 * (H : ℝ) / (q : ℝ) =
      64 * (H : ℝ) / (q : ℝ) := by ring
  linarith only [htri, hAB, ht1, ht2, hs1, hs2, h8, hsum64]

/-! ## Section 8: Exact Zero via Algebraic-Integer Norm Separation -/

lemma isIntegral_leadingCoeff_mul_root {R : Type*} [CommRing R] [Algebra ℤ R]
    {p : Polynomial ℤ} {x : R}
    (hd : 0 < p.natDegree) (hx : Polynomial.aeval x p = 0) :
    IsIntegral ℤ ((p.leadingCoeff : R) * x) := by
  set d := p.natDegree
  set ℓ := p.leadingCoeff
  let q : Polynomial ℤ :=
    Polynomial.X ^ d +
      ∑ j ∈ Finset.range d, Polynomial.C (p.coeff j * ℓ ^ (d - 1 - j)) * Polynomial.X ^ j
  refine ⟨q, ?_, ?_⟩
  · -- `q` is monic of degree `d`
    have hdeg_sum :
        (∑ j ∈ Finset.range d, Polynomial.C (p.coeff j * ℓ ^ (d - 1 - j)) * Polynomial.X ^ j).degree <
          (Polynomial.X ^ d : Polynomial ℤ).degree := by
      rw [Polynomial.degree_X_pow, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk
      rw [finset_sum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      have hjk : k ≠ j := by
        have := Finset.mem_range.mp hj
        omega
      rw [Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial, if_neg hjk.symm]
    exact (Polynomial.monic_X_pow d).add_of_left hdeg_sum
  · -- `aeval (ℓ * x) q = 0`
    rw [← Polynomial.aeval_def]
    simp only [q, map_add, map_pow, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
    simp only [eq_intCast]
    have hsum :
        ((ℓ : R) * x) ^ d +
          ∑ j ∈ Finset.range d, (p.coeff j : R) * (ℓ : R) ^ (d - 1 - j) * ((ℓ : R) * x) ^ j =
        (ℓ : R) ^ (d - 1) *
          ((ℓ : R) * x ^ d + ∑ j ∈ Finset.range d, (p.coeff j : R) * x ^ j) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]
      · apply Finset.sum_congr rfl
        intro j hj
        have hj_le : j ≤ d - 1 := Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)
        rw [mul_pow]
        have hexp : (ℓ : R) ^ (d - 1 - j) * (ℓ : R) ^ j = (ℓ : R) ^ (d - 1) := by
          rw [← pow_add, Nat.sub_add_cancel hj_le]
        calc (p.coeff j : R) * (ℓ : R) ^ (d - 1 - j) * ((ℓ : R) ^ j * x ^ j)
            = (p.coeff j : R) * ((ℓ : R) ^ (d - 1 - j) * (ℓ : R) ^ j) * x ^ j := by ring
          _ = (p.coeff j : R) * (ℓ : R) ^ (d - 1) * x ^ j := by rw [hexp]
          _ = (ℓ : R) ^ (d - 1) * ((p.coeff j : R) * x ^ j) := by ring
    rw [hsum]
    have hsplit : (ℓ : R) * x ^ d + ∑ j ∈ Finset.range d, (p.coeff j : R) * x ^ j =
        Polynomial.aeval x p := by
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, add_comm]
      simp only [ℓ, d, Polynomial.coeff_natDegree, Algebra.smul_def, eq_intCast]
    rw [hsplit, hx, mul_zero]

lemma exact_unit_distance_of_small_error
    {m H : ℕ} {p1 p2 p3 p4 : Polynomial ℤ} {z1 z2 z3 z4 : ℝ}
    (_hm : 0 < m) (hH : 2 ≤ H)
    (hd1 : 0 < p1.natDegree ∧ p1.natDegree ≤ m)
    (hd2 : 0 < p2.natDegree ∧ p2.natDegree ≤ m)
    (hd3 : 0 < p3.natDegree ∧ p3.natDegree ≤ m)
    (hd4 : 0 < p4.natDegree ∧ p4.natDegree ≤ m)
    (hc1 : ∀ j, |(p1.coeff j : ℤ)| < (H : ℤ))
    (hc2 : ∀ j, |(p2.coeff j : ℤ)| < (H : ℤ))
    (hc3 : ∀ j, |(p3.coeff j : ℤ)| < (H : ℤ))
    (hc4 : ∀ j, |(p4.coeff j : ℤ)| < (H : ℤ))
    (hr1 : Polynomial.aeval z1 p1 = 0)
    (hr2 : Polynomial.aeval z2 p2 = 0)
    (hr3 : Polynomial.aeval z3 p3 = 0)
    (hr4 : Polynomial.aeval z4 p4 = 0)
    (herr : |(z1 - z2) ^ 2 + (z3 - z4) ^ 2 - 1| < 1 / ((4 * (H : ℝ)) ^ (10 * m ^ 4))) :
    (z1 - z2) ^ 2 + (z3 - z4) ^ 2 = 1 := by
  have hp1 : p1 ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hd1; omega
  have hp2 : p2 ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hd2; omega
  have hp3 : p3 ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hd3; omega
  have hp4 : p4 ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hd4; omega
  have halg1 : IsAlgebraic ℚ z1 := isAlgebraic_of_int_root hp1 hr1
  have halg2 : IsAlgebraic ℚ z2 := isAlgebraic_of_int_root hp2 hr2
  have halg3 : IsAlgebraic ℚ z3 := isAlgebraic_of_int_root hp3 hr3
  have halg4 : IsAlgebraic ℚ z4 := isAlgebraic_of_int_root hp4 hr4
  have hint1 : IsIntegral ℚ z1 := halg1.isIntegral
  have hint2 : IsIntegral ℚ z2 := halg2.isIntegral
  have hint3 : IsIntegral ℚ z3 := halg3.isIntegral
  have hint4 : IsIntegral ℚ z4 := halg4.isIntegral
  -- Define K = ℚ(z1, z2, z3, z4) as a supremum of simple intermediate fields
  let K1 : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {z1}
  let K2 : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {z2}
  let K3 : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {z3}
  let K4 : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {z4}
  let K : IntermediateField ℚ ℝ := (K1 ⊔ K2) ⊔ (K3 ⊔ K4)
  haveI : FiniteDimensional ℚ K1 := IntermediateField.adjoin.finiteDimensional hint1
  haveI : FiniteDimensional ℚ K2 := IntermediateField.adjoin.finiteDimensional hint2
  haveI : FiniteDimensional ℚ K3 := IntermediateField.adjoin.finiteDimensional hint3
  haveI : FiniteDimensional ℚ K4 := IntermediateField.adjoin.finiteDimensional hint4
  haveI : FiniteDimensional ℚ ↥(K1 ⊔ K2) :=
    IntermediateField.finiteDimensional_sup K1 K2
  haveI : FiniteDimensional ℚ ↥(K3 ⊔ K4) :=
    IntermediateField.finiteDimensional_sup K3 K4
  haveI : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_sup (K1 ⊔ K2) (K3 ⊔ K4)
  -- Degree bound [K : ℚ] ≤ m^4
  have hdeg_le : ∀ {p : Polynomial ℤ} {z : ℝ}, p ≠ 0 → p.natDegree ≤ m →
      Polynomial.aeval z p = 0 → (minpoly ℚ z).natDegree ≤ m := by
    intro p z hp hpm hrz
    have hdvd : minpoly ℚ z ∣ p.map (Int.castRingHom ℚ) := by
      apply minpoly.dvd
      change Polynomial.aeval z (p.map (algebraMap ℤ ℚ)) = 0
      rw [Polynomial.aeval_map_algebraMap]
      exact hrz
    have hmap_ne : p.map (Int.castRingHom ℚ) ≠ 0 := by
      intro hz
      exact hp (Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simpa using hz))
    calc (minpoly ℚ z).natDegree
        ≤ (p.map (Int.castRingHom ℚ)).natDegree := Polynomial.natDegree_le_of_dvd hdvd hmap_ne
      _ ≤ p.natDegree := Polynomial.natDegree_map_le
      _ ≤ m := hpm
  have hfin1 : Module.finrank ℚ K1 ≤ m := by
    rw [IntermediateField.adjoin.finrank hint1]
    exact hdeg_le hp1 hd1.2 hr1
  have hfin2 : Module.finrank ℚ K2 ≤ m := by
    rw [IntermediateField.adjoin.finrank hint2]
    exact hdeg_le hp2 hd2.2 hr2
  have hfin3 : Module.finrank ℚ K3 ≤ m := by
    rw [IntermediateField.adjoin.finrank hint3]
    exact hdeg_le hp3 hd3.2 hr3
  have hfin4 : Module.finrank ℚ K4 ≤ m := by
    rw [IntermediateField.adjoin.finrank hint4]
    exact hdeg_le hp4 hd4.2 hr4
  have hfinK : Module.finrank ℚ K ≤ m ^ 4 := by
    have h12 : Module.finrank ℚ ↥(K1 ⊔ K2) ≤ m * m :=
      le_trans (IntermediateField.finrank_sup_le K1 K2) (Nat.mul_le_mul hfin1 hfin2)
    have h34 : Module.finrank ℚ ↥(K3 ⊔ K4) ≤ m * m :=
      le_trans (IntermediateField.finrank_sup_le K3 K4) (Nat.mul_le_mul hfin3 hfin4)
    have h1234 : Module.finrank ℚ K ≤ (m * m) * (m * m) :=
      le_trans (IntermediateField.finrank_sup_le (K1 ⊔ K2) (K3 ⊔ K4)) (Nat.mul_le_mul h12 h34)
    calc Module.finrank ℚ K ≤ (m * m) * (m * m) := h1234
      _ = m ^ 4 := by ring
  -- Lift z1, z2, z3, z4 into K
  have hz1K : z1 ∈ K :=
    le_sup_left (a := K1 ⊔ K2) (b := K3 ⊔ K4)
      (le_sup_left (a := K1) (b := K2) (IntermediateField.mem_adjoin_simple_self ℚ z1))
  have hz2K : z2 ∈ K :=
    le_sup_left (a := K1 ⊔ K2) (b := K3 ⊔ K4)
      (le_sup_right (a := K1) (b := K2) (IntermediateField.mem_adjoin_simple_self ℚ z2))
  have hz3K : z3 ∈ K :=
    le_sup_right (a := K1 ⊔ K2) (b := K3 ⊔ K4)
      (le_sup_left (a := K3) (b := K4) (IntermediateField.mem_adjoin_simple_self ℚ z3))
  have hz4K : z4 ∈ K :=
    le_sup_right (a := K1 ⊔ K2) (b := K3 ⊔ K4)
      (le_sup_right (a := K3) (b := K4) (IntermediateField.mem_adjoin_simple_self ℚ z4))
  let w1 : K := ⟨z1, hz1K⟩
  let w2 : K := ⟨z2, hz2K⟩
  let w3 : K := ⟨z3, hz3K⟩
  let w4 : K := ⟨z4, hz4K⟩
  have hval_aeval : ∀ (w : K) (p : Polynomial ℤ),
      Polynomial.aeval (w : ℝ) p = 0 → Polynomial.aeval w p = 0 := by
    intro w p h
    apply Subtype.ext
    have hmap : ((Polynomial.aeval w p : K) : ℝ) = Polynomial.aeval (w : ℝ) p := by
      simpa using (Polynomial.aeval_algHom_apply (K.val.restrictScalars ℤ) w p).symm
    rw [hmap, h]
    rfl
  have hr1K : Polynomial.aeval w1 p1 = 0 := hval_aeval w1 p1 hr1
  have hr2K : Polynomial.aeval w2 p2 = 0 := hval_aeval w2 p2 hr2
  have hr3K : Polynomial.aeval w3 p3 = 0 := hval_aeval w3 p3 hr3
  have hr4K : Polynomial.aeval w4 p4 = 0 := hval_aeval w4 p4 hr4
  -- Define M = (ℓ1 * ℓ2 * ℓ3 * ℓ4)^2 and α = M * e in K
  set ℓ1 := p1.leadingCoeff
  set ℓ2 := p2.leadingCoeff
  set ℓ3 := p3.leadingCoeff
  set ℓ4 := p4.leadingCoeff
  set M : ℤ := (ℓ1 * ℓ2 * ℓ3 * ℓ4) ^ 2
  let eK : K := (w1 - w2) ^ 2 + (w3 - w4) ^ 2 - 1
  let α : K := (M : K) * eK
  have heK_val : (eK : ℝ) = (z1 - z2) ^ 2 + (z3 - z4) ^ 2 - 1 := rfl
  have hα_val : (α : ℝ) = (M : ℝ) * ((z1 - z2) ^ 2 + (z3 - z4) ^ 2 - 1) := by
    simp [α, eK, heK_val]
  -- Prove α is integral over ℤ
  have hint_α : IsIntegral ℤ α := by
    have hi1 : IsIntegral ℤ ((ℓ1 : K) * w1) := isIntegral_leadingCoeff_mul_root hd1.1 hr1K
    have hi2 : IsIntegral ℤ ((ℓ2 : K) * w2) := isIntegral_leadingCoeff_mul_root hd2.1 hr2K
    have hi3 : IsIntegral ℤ ((ℓ3 : K) * w3) := isIntegral_leadingCoeff_mul_root hd3.1 hr3K
    have hi4 : IsIntegral ℤ ((ℓ4 : K) * w4) := isIntegral_leadingCoeff_mul_root hd4.1 hr4K
    have hL1 : IsIntegral ℤ (ℓ1 : K) := isIntegral_algebraMap
    have hL2 : IsIntegral ℤ (ℓ2 : K) := isIntegral_algebraMap
    have hL3 : IsIntegral ℤ (ℓ3 : K) := isIntegral_algebraMap
    have hL4 : IsIntegral ℤ (ℓ4 : K) := isIntegral_algebraMap
    have hA : IsIntegral ℤ (((ℓ2 : K) * (ℓ3 : K) * (ℓ4 : K)) * ((ℓ1 : K) * w1) -
        ((ℓ1 : K) * (ℓ3 : K) * (ℓ4 : K)) * ((ℓ2 : K) * w2)) :=
      (((hL2.mul hL3).mul hL4).mul hi1).sub (((hL1.mul hL3).mul hL4).mul hi2)
    have hB : IsIntegral ℤ (((ℓ1 : K) * (ℓ2 : K) * (ℓ4 : K)) * ((ℓ3 : K) * w3) -
        ((ℓ1 : K) * (ℓ2 : K) * (ℓ3 : K)) * ((ℓ4 : K) * w4)) :=
      (((hL1.mul hL2).mul hL4).mul hi3).sub (((hL1.mul hL2).mul hL3).mul hi4)
    have hM : IsIntegral ℤ (M : K) := isIntegral_algebraMap
    have hα_eq : α =
        (((ℓ2 : K) * (ℓ3 : K) * (ℓ4 : K)) * ((ℓ1 : K) * w1) -
          ((ℓ1 : K) * (ℓ3 : K) * (ℓ4 : K)) * ((ℓ2 : K) * w2)) ^ 2 +
        (((ℓ1 : K) * (ℓ2 : K) * (ℓ4 : K)) * ((ℓ3 : K) * w3) -
          ((ℓ1 : K) * (ℓ2 : K) * (ℓ3 : K)) * ((ℓ4 : K) * w4)) ^ 2 - (M : K) := by
      simp only [α, eK, M]
      push_cast
      ring
    rw [hα_eq]
    exact ((hA.pow 2).add (hB.pow 2)).sub hM
  -- Suppose for contradiction that e ≠ 0
  by_contra hne
  have he_ne : (z1 - z2) ^ 2 + (z3 - z4) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr hne
  have heK_ne : eK ≠ 0 := by
    intro h0
    apply he_ne
    rw [← heK_val, h0]
    rfl
  have hM_ne : M ≠ 0 := by
    have h1 : ℓ1 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp1
    have h2 : ℓ2 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp2
    have h3 : ℓ3 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp3
    have h4 : ℓ4 ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp4
    positivity
  have hα_ne : α ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hM_ne) heK_ne
  -- Norm of α is a nonzero integer, so |Nm(α)| ≥ 1
  have hnorm_int : IsIntegral ℤ (Algebra.norm ℚ α) :=
    Algebra.isIntegral_norm ℚ hint_α
  obtain ⟨N, hN⟩ := IsIntegrallyClosed.isIntegral_iff.mp hnorm_int
  have hnorm_ne : Algebra.norm ℚ α ≠ 0 :=
    (Algebra.norm_eq_zero_iff (R := ℚ) (S := K)).not.mpr hα_ne
  have hN_ne : N ≠ 0 := by
    intro h0
    apply hnorm_ne
    rw [← hN, h0, map_zero]
  have hnorm_ge_one : (1 : ℝ) ≤ ‖algebraMap ℚ ℂ (Algebra.norm ℚ α)‖ := by
    rw [← hN]
    have hcast : algebraMap ℚ ℂ (algebraMap ℤ ℚ N) = (N : ℂ) := by simp
    rw [hcast, Complex.norm_intCast]
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast this
  -- Express norm as product over complex embeddings σ : K →ₐ[ℚ] ℂ
  have hprod_eq : algebraMap ℚ ℂ (Algebra.norm ℚ α) = ∏ σ : (K →ₐ[ℚ] ℂ), σ α :=
    Algebra.norm_eq_prod_embeddings ℚ ℂ α
  have hnorm_prod : ‖algebraMap ℚ ℂ (Algebra.norm ℚ α)‖ = ∏ σ : (K →ₐ[ℚ] ℂ), ‖σ α‖ := by
    rw [hprod_eq, norm_prod]
  -- Canonical embedding σ0 : K ↪ ℝ ↪ ℂ
  let σ0 : K →ₐ[ℚ] ℂ := ((Algebra.ofId ℝ ℂ).restrictScalars ℚ).comp K.val
  have hσ0_α : ‖σ0 α‖ = |(M : ℝ)| * |(z1 - z2) ^ 2 + (z3 - z4) ^ 2 - 1| := by
    have hval : σ0 α = ((α : ℝ) : ℂ) := rfl
    rw [hval, Complex.norm_real, hα_val, Real.norm_eq_abs, abs_mul]
  -- Bound |M| ≤ H^8
  have hM_bound : |(M : ℝ)| ≤ (H : ℝ) ^ 8 := by
    have hℓ1 : |(ℓ1 : ℝ)| ≤ (H : ℝ) := by
      have := le_of_lt (hc1 p1.natDegree)
      exact_mod_cast this
    have hℓ2 : |(ℓ2 : ℝ)| ≤ (H : ℝ) := by
      have := le_of_lt (hc2 p2.natDegree)
      exact_mod_cast this
    have hℓ3 : |(ℓ3 : ℝ)| ≤ (H : ℝ) := by
      have := le_of_lt (hc3 p3.natDegree)
      exact_mod_cast this
    have hℓ4 : |(ℓ4 : ℝ)| ≤ (H : ℝ) := by
      have := le_of_lt (hc4 p4.natDegree)
      exact_mod_cast this
    have hMcast : |(M : ℝ)| = (|(ℓ1 : ℝ)| * |(ℓ2 : ℝ)| * |(ℓ3 : ℝ)| * |(ℓ4 : ℝ)|) ^ 2 := by
      simp [M, abs_pow, abs_mul]
    rw [hMcast]
    have hprod4 : |(ℓ1 : ℝ)| * |(ℓ2 : ℝ)| * |(ℓ3 : ℝ)| * |(ℓ4 : ℝ)| ≤ (H : ℝ) ^ 4 := by
      have h12 : |(ℓ1 : ℝ)| * |(ℓ2 : ℝ)| ≤ (H : ℝ) * (H : ℝ) :=
        mul_le_mul hℓ1 hℓ2 (abs_nonneg _) (Nat.cast_nonneg H)
      have h34 : |(ℓ3 : ℝ)| * |(ℓ4 : ℝ)| ≤ (H : ℝ) * (H : ℝ) :=
        mul_le_mul hℓ3 hℓ4 (abs_nonneg _) (Nat.cast_nonneg H)
      calc |(ℓ1 : ℝ)| * |(ℓ2 : ℝ)| * |(ℓ3 : ℝ)| * |(ℓ4 : ℝ)|
          = (|(ℓ1 : ℝ)| * |(ℓ2 : ℝ)|) * (|(ℓ3 : ℝ)| * |(ℓ4 : ℝ)|) := by ring
        _ ≤ ((H : ℝ) * (H : ℝ)) * ((H : ℝ) * (H : ℝ)) :=
            mul_le_mul h12 h34 (by positivity) (by positivity)
        _ = (H : ℝ) ^ 4 := by ring
    calc (|(ℓ1 : ℝ)| * |(ℓ2 : ℝ)| * |(ℓ3 : ℝ)| * |(ℓ4 : ℝ)|) ^ 2
        ≤ ((H : ℝ) ^ 4) ^ 2 := by gcongr
      _ = (H : ℝ) ^ 8 := by ring
  have hHR : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
  have h4H_pos : (0 : ℝ) < 4 * (H : ℝ) := by linarith
  have h4H_ge1 : (1 : ℝ) ≤ 4 * (H : ℝ) := by linarith
  -- Bound ‖σ α‖ ≤ (4H)^10 for EVERY embedding σ : K →ₐ[ℚ] ℂ
  have hσ_bound : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ (4 * (H : ℝ)) ^ 10 := by
    intro σ
    have hroot : ∀ (w : K) (p : Polynomial ℤ),
        Polynomial.aeval w p = 0 → Polynomial.aeval (σ w) p = 0 := by
      intro w p h
      have := Polynomial.aeval_algHom_apply (σ.restrictScalars ℤ) w p
      rw [h, map_zero] at this
      exact this
    have hb1 : ‖σ w1‖ ≤ (H : ℝ) + 1 :=
      cauchy_root_bound_H_plus_one hp1 (fun j => le_of_lt (hc1 j)) (hroot w1 p1 hr1K)
    have hb2 : ‖σ w2‖ ≤ (H : ℝ) + 1 :=
      cauchy_root_bound_H_plus_one hp2 (fun j => le_of_lt (hc2 j)) (hroot w2 p2 hr2K)
    have hb3 : ‖σ w3‖ ≤ (H : ℝ) + 1 :=
      cauchy_root_bound_H_plus_one hp3 (fun j => le_of_lt (hc3 j)) (hroot w3 p3 hr3K)
    have hb4 : ‖σ w4‖ ≤ (H : ℝ) + 1 :=
      cauchy_root_bound_H_plus_one hp4 (fun j => le_of_lt (hc4 j)) (hroot w4 p4 hr4K)
    have hdiff1 : ‖σ w1 - σ w2‖ ≤ 3 * (H : ℝ) := by
      calc ‖σ w1 - σ w2‖ ≤ ‖σ w1‖ + ‖σ w2‖ := norm_sub_le _ _
        _ ≤ ((H : ℝ) + 1) + ((H : ℝ) + 1) := add_le_add hb1 hb2
        _ ≤ 3 * (H : ℝ) := by linarith
    have hdiff2 : ‖σ w3 - σ w4‖ ≤ 3 * (H : ℝ) := by
      calc ‖σ w3 - σ w4‖ ≤ ‖σ w3‖ + ‖σ w4‖ := norm_sub_le _ _
        _ ≤ ((H : ℝ) + 1) + ((H : ℝ) + 1) := add_le_add hb3 hb4
        _ ≤ 3 * (H : ℝ) := by linarith
    have heσ : ‖σ eK‖ ≤ 18 * (H : ℝ) ^ 2 + 1 := by
      have hmap : σ eK = (σ w1 - σ w2) ^ 2 + (σ w3 - σ w4) ^ 2 - 1 := by
        simp [eK]
      rw [hmap]
      calc ‖(σ w1 - σ w2) ^ 2 + (σ w3 - σ w4) ^ 2 - 1‖
          ≤ ‖(σ w1 - σ w2) ^ 2 + (σ w3 - σ w4) ^ 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ ‖(σ w1 - σ w2) ^ 2‖ + ‖(σ w3 - σ w4) ^ 2‖ + 1 := by
            simp only [norm_one]
            linarith [norm_add_le ((σ w1 - σ w2) ^ 2) ((σ w3 - σ w4) ^ 2)]
        _ = ‖σ w1 - σ w2‖ ^ 2 + ‖σ w3 - σ w4‖ ^ 2 + 1 := by simp [norm_pow]
        _ ≤ (3 * (H : ℝ)) ^ 2 + (3 * (H : ℝ)) ^ 2 + 1 := by gcongr
        _ = 18 * (H : ℝ) ^ 2 + 1 := by ring
    have hα_map : σ α = (M : ℂ) * σ eK := by simp [α]
    rw [hα_map, norm_mul, Complex.norm_intCast]
    calc |(M : ℝ)| * ‖σ eK‖
        ≤ (H : ℝ) ^ 8 * (18 * (H : ℝ) ^ 2 + 1) :=
          mul_le_mul hM_bound heσ (norm_nonneg _) (by positivity)
      _ ≤ (H : ℝ) ^ 8 * (19 * (H : ℝ) ^ 2) := by
          have hH8 : (0 : ℝ) ≤ (H : ℝ) ^ 8 := by positivity
          have h19 : 18 * (H : ℝ) ^ 2 + 1 ≤ 19 * (H : ℝ) ^ 2 := by nlinarith only [hHR]
          exact mul_le_mul_of_nonneg_left h19 hH8
      _ = 19 * (H : ℝ) ^ 10 := by ring
      _ ≤ 4 ^ 10 * (H : ℝ) ^ 10 :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (4 * (H : ℝ)) ^ 10 := by ring
  -- Split product over σ0 and the remaining embeddings
  classical
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) = Module.finrank ℚ K :=
    AlgHom.card ℚ K ℂ
  have hsplit_prod :
      ∏ σ : (K →ₐ[ℚ] ℂ), ‖σ α‖ =
        ‖σ0 α‖ * ∏ σ ∈ Finset.univ.erase σ0, ‖σ α‖ :=
    (Finset.mul_prod_erase Finset.univ (fun σ : K →ₐ[ℚ] ℂ => ‖σ α‖) (Finset.mem_univ σ0)).symm
  have hrest_le :
      ∏ σ ∈ Finset.univ.erase σ0, ‖σ α‖ ≤
        ((4 * (H : ℝ)) ^ 10) ^ (Fintype.card (K →ₐ[ℚ] ℂ) - 1) := by
    calc ∏ σ ∈ Finset.univ.erase σ0, ‖σ α‖
        ≤ ∏ _σ ∈ Finset.univ.erase σ0, (4 * (H : ℝ)) ^ 10 :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => hσ_bound σ)
      _ = ((4 * (H : ℝ)) ^ 10) ^ (Finset.univ.erase σ0).card := Finset.prod_const _
      _ = ((4 * (H : ℝ)) ^ 10) ^ (Fintype.card (K →ₐ[ℚ] ℂ) - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ σ0), Finset.card_univ]
  have hσ0_lt : ‖σ0 α‖ < (4 * (H : ℝ)) ^ 10 / (4 * (H : ℝ)) ^ (10 * m ^ 4) := by
    rw [hσ0_α]
    have hM_le10 : |(M : ℝ)| ≤ (4 * (H : ℝ)) ^ 10 := by
      have hH2 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith only [hHR]
      calc |(M : ℝ)| ≤ (H : ℝ) ^ 8 := hM_bound
        _ ≤ (H : ℝ) ^ 8 * (H : ℝ) ^ 2 := le_mul_of_one_le_right (by positivity) hH2
        _ = (H : ℝ) ^ 10 := by ring
        _ ≤ (4 * (H : ℝ)) ^ 10 := by gcongr; linarith only [hHR]
    have hM_pos : (0 : ℝ) < |(M : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hM_ne)
    calc |(M : ℝ)| * |(z1 - z2) ^ 2 + (z3 - z4) ^ 2 - 1|
        < |(M : ℝ)| * (1 / (4 * (H : ℝ)) ^ (10 * m ^ 4)) :=
          mul_lt_mul_of_pos_left herr hM_pos
      _ = |(M : ℝ)| / (4 * (H : ℝ)) ^ (10 * m ^ 4) := by ring
      _ ≤ (4 * (H : ℝ)) ^ 10 / (4 * (H : ℝ)) ^ (10 * m ^ 4) := by gcongr
  have hcard_pos : 0 < Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [hcard]
    exact Module.finrank_pos
  have hprod_lt_one : ∏ σ : (K →ₐ[ℚ] ℂ), ‖σ α‖ < 1 := by
    rw [hsplit_prod]
    have hrest_pos : (0 : ℝ) < ((4 * (H : ℝ)) ^ 10) ^ (Fintype.card (K →ₐ[ℚ] ℂ) - 1) := by
      positivity
    calc ‖σ0 α‖ * ∏ σ ∈ Finset.univ.erase σ0, ‖σ α‖
        ≤ ‖σ0 α‖ * ((4 * (H : ℝ)) ^ 10) ^ (Fintype.card (K →ₐ[ℚ] ℂ) - 1) :=
          mul_le_mul_of_nonneg_left hrest_le (norm_nonneg _)
      _ < ((4 * (H : ℝ)) ^ 10 / (4 * (H : ℝ)) ^ (10 * m ^ 4)) *
            ((4 * (H : ℝ)) ^ 10) ^ (Fintype.card (K →ₐ[ℚ] ℂ) - 1) :=
          mul_lt_mul_of_pos_right hσ0_lt hrest_pos
      _ = (4 * (H : ℝ)) ^ (10 * Fintype.card (K →ₐ[ℚ] ℂ)) / (4 * (H : ℝ)) ^ (10 * m ^ 4) := by
          rw [div_mul_eq_mul_div, ← pow_mul, ← pow_add]
          congr 2
          omega
      _ ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact pow_le_pow_right₀ h4H_ge1 (Nat.mul_le_mul_left 10 (hcard ▸ hfinK))
  linarith only [hnorm_ge_one, hnorm_prod, hprod_lt_one]

/-! ## Section 9: Primitive Integer Minimal Polynomial & Height Bound -/

lemma poly_prod_linear_coeff_bound {R : ℝ} (hR : 0 ≤ R) :
    ∀ s : Multiset ℂ, (∀ α ∈ s, ‖α‖ ≤ R) →
      ∀ k, ‖((s.map (fun α => Polynomial.X - Polynomial.C α)).prod).coeff k‖ ≤
        (1 + R) ^ s.card := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
      intro _ k
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
      by_cases hk : k = 0
      · subst hk; simp
      · simp [Polynomial.coeff_one, hk]
  | cons α t ih =>
      intro hmem k
      have hα : ‖α‖ ≤ R := hmem α (Multiset.mem_cons_self α t)
      have ht : ∀ β ∈ t, ‖β‖ ≤ R := fun β hβ => hmem β (Multiset.mem_cons_of_mem hβ)
      have hih := ih ht
      set Q := (t.map (fun β => Polynomial.X - Polynomial.C β)).prod
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      cases k with
      | zero =>
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub,
            Polynomial.coeff_C_mul, norm_neg, norm_mul]
          calc ‖α‖ * ‖Q.coeff 0‖
              ≤ R * (1 + R) ^ t.card := mul_le_mul hα (hih 0) (norm_nonneg _) hR
            _ ≤ (1 + R) * (1 + R) ^ t.card := by nlinarith [pow_nonneg (show 0 ≤ 1 + R by linarith) t.card]
      | succ k =>
          rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
          calc ‖Q.coeff k - α * Q.coeff (k + 1)‖
              ≤ ‖Q.coeff k‖ + ‖α * Q.coeff (k + 1)‖ := norm_sub_le _ _
            _ = ‖Q.coeff k‖ + ‖α‖ * ‖Q.coeff (k + 1)‖ := by rw [norm_mul]
            _ ≤ (1 + R) ^ t.card + R * (1 + R) ^ t.card := by
                have h1 := hih k
                have h2 := mul_le_mul hα (hih (k + 1)) (norm_nonneg _) hR
                linarith
            _ = (1 + R) * (1 + R) ^ t.card := by ring

lemma exists_prim_minpoly_bounds {p : Polynomial ℤ} {m H : ℕ} {z : ℝ}
    (hH : 2 ≤ H)
    (hdeg : 0 < p.natDegree ∧ p.natDegree ≤ m)
    (hcoeff : ∀ j, |(p.coeff j : ℤ)| < (H : ℤ))
    (hz : Polynomial.aeval z p = 0) :
    IsAlgebraic ℚ z ∧
    ∃ q : Polynomial ℤ,
      q.IsPrimitive ∧
      0 < q.leadingCoeff ∧
      Polynomial.aeval z q = 0 ∧
      Polynomial.map (Int.castRingHom ℚ) q = Polynomial.C (q.leadingCoeff : ℚ) * minpoly ℚ z ∧
      q.natDegree = (minpoly ℚ z).natDegree ∧
      q.natDegree ≤ m ∧
      polyHeight q ≤ H * (H + 2) ^ m := by
  have hp : p ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; omega
  have halg : IsAlgebraic ℚ z := isAlgebraic_of_int_root hp hz
  have hint : IsIntegral ℚ z := halg.isIntegral
  refine ⟨halg, ?_⟩
  -- Construct primitive integer polynomial associate to `minpoly ℚ z`
  let fQ : Polynomial ℚ := minpoly ℚ z
  have hfQ_monic : fQ.Monic := minpoly.monic hint
  have hfQ_ne : fQ ≠ 0 := hfQ_monic.ne_zero
  let g0 : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) fQ
  have hg0_spec : ∃ c ∈ nonZeroDivisors ℤ,
      Polynomial.map (Int.castRingHom ℚ) g0 = Polynomial.C (c : ℚ) * fQ := by
    obtain ⟨c, hc_nzd, hc⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) fQ
    refine ⟨c, hc_nzd, ?_⟩
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, hc]
    ext k
    simp [zsmul_eq_mul]
  rcases hg0_spec with ⟨c, hc_nzd, hg0_map⟩
  have hc_ne : c ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hc_nzd
  have hg0_ne : g0 ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hg0_map
    have hCne : Polynomial.C (c : ℚ) ≠ 0 := by
      simp [Int.cast_ne_zero.mpr hc_ne]
    exact mul_ne_zero hCne hfQ_ne hg0_map.symm
  let q0 : Polynomial ℤ := g0.primPart
  have hq0_prim : q0.IsPrimitive := Polynomial.isPrimitive_primPart g0
  have hq0_ne : q0 ≠ 0 := Polynomial.primPart_ne_zero g0
  -- Orient leading coefficient to be positive
  let q : Polynomial ℤ := if 0 < q0.leadingCoeff then q0 else -q0
  have hq_prim : q.IsPrimitive := by
    dsimp [q]
    split_ifs
    · exact hq0_prim
    · intro r hr
      exact hq0_prim r (dvd_neg.mp hr)
  have hq_ne : q ≠ 0 := by
    dsimp [q]
    split_ifs
    · exact hq0_ne
    · exact neg_ne_zero.mpr hq0_ne
  have hq_lead_pos : 0 < q.leadingCoeff := by
    have hne : q0.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0_ne
    dsimp [q]
    split_ifs with h
    · exact h
    · rw [Polynomial.leadingCoeff_neg]
      omega
  -- Show `q.map (Int.castRingHom ℚ) = C (q.leadingCoeff : ℚ) * fQ`
  have hq_map_mul : ∃ r : ℚ, r ≠ 0 ∧ Polynomial.map (Int.castRingHom ℚ) q = Polynomial.C r * fQ := by
    have hcnt : Polynomial.C g0.content * q0 = g0 := (Polynomial.eq_C_content_mul_primPart g0).symm
    have hcnt_ne : g0.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hg0_ne
    have hcntQ_ne : (g0.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hcnt_ne
    have hq0_map : Polynomial.map (Int.castRingHom ℚ) q0 =
        Polynomial.C ((c : ℚ) / (g0.content : ℚ)) * fQ := by
      have h1 : Polynomial.map (Int.castRingHom ℚ) (Polynomial.C g0.content * q0) =
          Polynomial.C (c : ℚ) * fQ := by
        rw [hcnt, hg0_map]
      rw [Polynomial.map_mul, Polynomial.map_C] at h1
      have h2 := congrArg (fun P => Polynomial.C ((g0.content : ℚ)⁻¹) * P) h1
      simp only [← mul_assoc, ← Polynomial.C_mul, eq_intCast] at h2
      rw [inv_mul_cancel₀ hcntQ_ne, map_one, one_mul] at h2
      rw [h2, div_eq_inv_mul]
    dsimp [q]
    split_ifs
    · exact ⟨(c : ℚ) / (g0.content : ℚ), div_ne_zero (Int.cast_ne_zero.mpr hc_ne) hcntQ_ne, hq0_map⟩
    · refine ⟨-((c : ℚ) / (g0.content : ℚ)),
        neg_ne_zero.mpr (div_ne_zero (Int.cast_ne_zero.mpr hc_ne) hcntQ_ne), ?_⟩
      rw [Polynomial.map_neg, hq0_map, Polynomial.C_neg, neg_mul]
  rcases hq_map_mul with ⟨r, hr_ne, hq_map_r⟩
  have hq_natDeg : q.natDegree = fQ.natDegree := by
    have h1 : (Polynomial.map (Int.castRingHom ℚ) q).natDegree = q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective q
    rw [← h1, hq_map_r, Polynomial.natDegree_C_mul hr_ne]
  have hr_eq_lead : r = (q.leadingCoeff : ℚ) := by
    have hlc := congrArg Polynomial.leadingCoeff hq_map_r
    rw [Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℚ) Int.cast_injective q,
      Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hfQ_monic.leadingCoeff, mul_one] at hlc
    exact hlc.symm
  have hq_map : Polynomial.map (Int.castRingHom ℚ) q = Polynomial.C (q.leadingCoeff : ℚ) * fQ := by
    rw [← hr_eq_lead]; exact hq_map_r
  have hq_root : Polynomial.aeval z q = 0 := by
    rw [← Polynomial.aeval_map_algebraMap (R := ℤ) (A := ℚ),
      show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, hq_map, map_mul]
    simp [fQ, minpoly.aeval]
  -- Gauss's Lemma: q ∣ p in ℤ[X]
  have hq_dvd_p : q ∣ p := by
    have hfQ_dvd_p : fQ ∣ Polynomial.map (Int.castRingHom ℚ) p := by
      apply minpoly.dvd
      change Polynomial.aeval z (p.map (algebraMap ℤ ℚ)) = 0
      rw [Polynomial.aeval_map_algebraMap]
      exact hz
    have hq_dvd_pQ : Polynomial.map (Int.castRingHom ℚ) q ∣ Polynomial.map (Int.castRingHom ℚ) p := by
      rw [hq_map]
      obtain ⟨s, hs⟩ := hfQ_dvd_p
      refine ⟨Polynomial.C ((q.leadingCoeff : ℚ)⁻¹) * s, ?_⟩
      have hlcQ : (q.leadingCoeff : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hq_lead_pos)
      calc Polynomial.map (Int.castRingHom ℚ) p
          = fQ * s := hs
        _ = (Polynomial.C (q.leadingCoeff : ℚ) * fQ) * (Polynomial.C ((q.leadingCoeff : ℚ)⁻¹) * s) := by
            rw [mul_comm (Polynomial.C (q.leadingCoeff : ℚ)) fQ, mul_assoc, ← mul_assoc (Polynomial.C (q.leadingCoeff : ℚ)),
              ← Polynomial.C_mul, mul_inv_cancel₀ hlcQ, map_one, one_mul]
    have hp_cnt : Polynomial.C p.content * p.primPart = p := (Polynomial.eq_C_content_mul_primPart p).symm
    have hp_cnt_ne : p.content ≠ 0 := Polynomial.content_eq_zero_iff.not.mpr hp
    have hq_dvd_primQ :
        Polynomial.map (Int.castRingHom ℚ) q ∣ Polynomial.map (Int.castRingHom ℚ) p.primPart := by
      obtain ⟨s, hs⟩ := hq_dvd_pQ
      rw [← hp_cnt, Polynomial.map_mul, Polynomial.map_C] at hs
      refine ⟨Polynomial.C ((p.content : ℚ)⁻¹) * s, ?_⟩
      have hpcQ : (p.content : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hp_cnt_ne
      have h1 := congrArg (fun P => Polynomial.C ((p.content : ℚ)⁻¹) * P) hs
      simp only [← mul_assoc, ← Polynomial.C_mul, eq_intCast] at h1
      rw [inv_mul_cancel₀ hpcQ, map_one, one_mul] at h1
      rw [h1]
      ring
    have hq_dvd_prim : q ∣ p.primPart :=
      (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast q p.primPart hq_prim
        (Polynomial.isPrimitive_primPart p)).mpr hq_dvd_primQ
    exact dvd_trans hq_dvd_prim ⟨Polynomial.C p.content, by rw [mul_comm, hp_cnt]⟩
  -- Degree bound and leading coefficient bound
  have hq_deg_le : q.natDegree ≤ m :=
    le_trans (Polynomial.natDegree_le_of_dvd hq_dvd_p hp) hdeg.2
  have hq_lead_le : (q.leadingCoeff : ℝ) ≤ (H : ℝ) := by
    obtain ⟨s, hs⟩ := hq_dvd_p
    have hlc : p.leadingCoeff = q.leadingCoeff * s.leadingCoeff := by
      rw [hs, Polynomial.leadingCoeff_mul]
    have hs_ne : s ≠ 0 := by intro h0; rw [h0, mul_zero] at hs; exact hp hs
    have hslc_ne : s.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hs_ne
    have hle_abs : |q.leadingCoeff| ≤ |p.leadingCoeff| := by
      rw [hlc, abs_mul]
      exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs hslc_ne)
    have hp_lt : |p.leadingCoeff| < (H : ℤ) := hcoeff p.natDegree
    have hq_leZ : q.leadingCoeff ≤ (H : ℤ) := by
      have : q.leadingCoeff ≤ |q.leadingCoeff| := le_abs_self _
      omega
    exact_mod_cast hq_leZ
  -- Height bound via complex root factorization
  have hq_height : polyHeight q ≤ H * (H + 2) ^ m := by
    unfold polyHeight
    rw [Finset.sup_le_iff]
    intro k _
    let qC : Polynomial ℂ := q.map (Int.castRingHom ℂ)
    have hsplits : qC.Splits := IsAlgClosed.splits qC
    have hqC_eq : qC = Polynomial.C qC.leadingCoeff *
        (qC.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod :=
      hsplits.eq_prod_roots
    have hqC_lc : qC.leadingCoeff = (q.leadingCoeff : ℂ) :=
      Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective q
    have hqC_deg : qC.natDegree = q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Int.cast_injective q
    have hqC_card : qC.roots.card = q.natDegree := by
      rw [← hqC_deg]
      exact Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm
    have hroots_bound : ∀ α ∈ qC.roots, ‖α‖ ≤ (H : ℝ) + 1 := by
      intro α hα
      have hq_ne_C : qC ≠ 0 := by
        intro h0
        exact hq_ne (Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (by simpa [qC] using h0))
      have hα_root_q : Polynomial.aeval α q = 0 := by
        have h1 : qC.IsRoot α := (Polynomial.mem_roots hq_ne_C).mp hα
        rw [Polynomial.aeval_def, ← Polynomial.eval_map]
        exact h1
      have hα_root_p : Polynomial.aeval α p = 0 := by
        obtain ⟨s, hs⟩ := hq_dvd_p
        rw [hs, map_mul, hα_root_q, zero_mul]
      exact cauchy_root_bound_H_plus_one hp (fun j => le_of_lt (hcoeff j)) hα_root_p
    have hcoeff_prod :=
      poly_prod_linear_coeff_bound (by positivity : (0 : ℝ) ≤ (H : ℝ) + 1) qC.roots hroots_bound k
    have hk_eq : (q.coeff k : ℂ) = qC.coeff k := by simp [qC]
    have hnorm_k : ((q.coeff k).natAbs : ℝ) ≤ (H : ℝ) * ((H : ℝ) + 2) ^ m := by
      have h1 : ((q.coeff k).natAbs : ℝ) = ‖qC.coeff k‖ := by
        rw [← hk_eq, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
        simp
      rw [h1, hqC_eq, Polynomial.coeff_C_mul, norm_mul, hqC_lc, Complex.norm_intCast,
        abs_of_pos (show (0 : ℝ) < (q.leadingCoeff : ℝ) by exact_mod_cast hq_lead_pos)]
      calc (q.leadingCoeff : ℝ) *
              ‖((qC.roots.map (fun α => Polynomial.X - Polynomial.C α)).prod).coeff k‖
          ≤ (H : ℝ) * (1 + ((H : ℝ) + 1)) ^ qC.roots.card :=
            mul_le_mul hq_lead_le hcoeff_prod (norm_nonneg _) (Nat.cast_nonneg H)
        _ = (H : ℝ) * ((H : ℝ) + 2) ^ q.natDegree := by
            rw [hqC_card]; ring_nf
        _ ≤ (H : ℝ) * ((H : ℝ) + 2) ^ m := by
            gcongr
            linarith
    exact_mod_cast hnorm_k
  exact ⟨q, hq_prim, hq_lead_pos, hq_root, hq_map, hq_natDeg, hq_deg_le, hq_height⟩

lemma height_bound_lt_T {m H : ℕ} (hm : 0 < m) (hH : 2 ≤ H) :
    H * (H + 2) ^ m < (4 * H) ^ (10 * m ^ 4) := by
  have h4H_ge : 2 ≤ 4 * H := by omega
  have h1 : H < 4 * H := by omega
  have h2 : (H + 2) ^ m ≤ (4 * H) ^ m := Nat.pow_le_pow_left (by omega) m
  have h3 : H * (H + 2) ^ m < (4 * H) ^ (m + 1) := by
    rw [pow_succ']
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega)))
      (Nat.mul_le_mul_left (4 * H) h2)
  have hexp : m + 1 ≤ 10 * m ^ 4 := by
    have hm1 : 1 ≤ m := hm
    have hm_le : m ≤ m ^ 4 := Nat.le_self_pow (by omega) m
    omega
  exact lt_of_lt_of_le h3 (Nat.pow_le_pow_right (by omega) hexp)

/-! ## Section 10: Base-5 Word Encoding and Vertex-Minimal 6-Chromatic Reduction -/

lemma base5_sum_lt {n : ℕ} (c : Fin n → Fin 5) :
    ∑ k : Fin n, (c k).val * 5 ^ k.val < 5 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      have hprev := ih (fun k => c k.castSucc)
      have hlast : (c (Fin.last n)).val ≤ 4 := Nat.lt_succ_iff.mp (c (Fin.last n)).isLt
      simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
      have hmul : (c (Fin.last n)).val * 5 ^ n ≤ 4 * 5 ^ n := Nat.mul_le_mul_right _ hlast
      omega

lemma base5_digit_recover {n : ℕ} (c : Fin n → Fin 5) (v : Fin n) :
    ((∑ k : Fin n, (c k).val * 5 ^ k.val) / 5 ^ v.val) % 5 = (c v).val := by
  -- Split into k < v, k = v, and k > v
  set f : ℕ → ℕ := fun k => if hk : k < n then (c ⟨k, hk⟩).val * 5 ^ k else 0
  have hsum_eq : ∑ k : Fin n, (c k).val * 5 ^ k.val = ∑ k ∈ Finset.range n, f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    simp [f, k.isLt]
  rw [hsum_eq]
  have hv_lt : v.val < n := v.isLt
  have hsplit1 : ∑ k ∈ Finset.range n, f k =
      (∑ k ∈ Finset.range v.val, f k) + ∑ k ∈ Finset.Ico v.val n, f k := by
    rw [← Finset.sum_range_add_sum_Ico _ (le_of_lt hv_lt)]
  have hsplit2 : ∑ k ∈ Finset.Ico v.val n, f k =
      f v.val + ∑ k ∈ Finset.Ico (v.val + 1) n, f k :=
    Finset.sum_eq_sum_Ico_succ_bot hv_lt f
  have hlow_lt : ∑ k ∈ Finset.range v.val, f k < 5 ^ v.val := by
    let c' : Fin v.val → Fin 5 := fun k => c ⟨k.val, lt_trans k.isLt hv_lt⟩
    have h1 := base5_sum_lt c'
    have h2 : ∑ k ∈ Finset.range v.val, f k = ∑ k : Fin v.val, (c' k).val * 5 ^ k.val := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro k _
      simp [f, c', lt_trans k.isLt hv_lt]
    rw [h2]; exact h1
  have hhigh_dvd : 5 ^ (v.val + 1) ∣ ∑ k ∈ Finset.Ico (v.val + 1) n, f k := by
    apply Finset.dvd_sum
    intro k hk
    have hge : v.val + 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hlt : k < n := (Finset.mem_Ico.mp hk).2
    simp only [f, dif_pos hlt]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 5 hge) _
  obtain ⟨Q, hQ⟩ := hhigh_dvd
  have hfv : f v.val = (c v).val * 5 ^ v.val := by
    simp [f, hv_lt]
  set L := ∑ k ∈ Finset.range v.val, f k
  have htotal : ∑ k ∈ Finset.range n, f k =
      ((c v).val + 5 * Q) * 5 ^ v.val + L := by
    rw [hsplit1, hsplit2, hfv, hQ, pow_succ]
    ring
  rw [htotal]
  have hpow_pos : 0 < 5 ^ v.val := Nat.pow_pos (by omega)
  rw [mul_comm ((c v).val + 5 * Q), Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hlow_lt, add_zero]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (c v).isLt]

lemma digitSpec_eq_color {u cp cs word col v n : ℕ} {c : Fin n → Fin 5}
    (hp : powerTable u n 5 cp cs) (hv : v < n)
    (hword : word = ∑ k : Fin n, (c k).val * 5 ^ k.val)
    (hcol : col < 5)
    (hdig : digitSpec u 5 cp cs word col v) :
    col = (c ⟨v, hv⟩).val := by
  rcases hdig with ⟨p, _, d, _, r, _, hbp, hrp, heq⟩
  have hp_eq : p = 5 ^ v := powerTable_val hp (le_of_lt hv) hbp
  subst hp_eq
  have hpow_pos : 0 < 5 ^ v := Nat.pow_pos (by omega)
  have hdiv : (word / 5 ^ v) % 5 = col := by
    rw [heq, mul_comm (5 * d + col), Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hrp, add_zero]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hcol]
  rw [← hdiv, hword]
  exact base5_digit_recover c ⟨v, hv⟩

lemma vertex_minimal_six_chromatic :
    ∀ V0 : Finset (ℝ × ℝ), ¬ HasProperColoring V0 5 →
      ∃ V ⊆ V0, ¬ HasProperColoring V 5 ∧ HasProperColoring V 6 := by
  intro V0
  induction V0 using Finset.strongInduction with
  | H V0 ih =>
      intro hnot5
      by_cases hex : ∃ x ∈ V0, ¬ HasProperColoring (V0.erase x) 5
      · rcases hex with ⟨x, hx, hnot5'⟩
        obtain ⟨V, hVsub, hV5, hV6⟩ := ih (V0.erase x) (Finset.erase_ssubset hx) hnot5'
        exact ⟨V, Finset.Subset.trans hVsub (Finset.erase_subset x V0), hV5, hV6⟩
      · push Not at hex
        have hne : V0.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          subst hempty
          apply hnot5
          exact ⟨fun _ => ⟨0, by omega⟩, fun _ hp => absurd hp (Finset.notMem_empty _)⟩
        rcases hne with ⟨x, hx⟩
        obtain ⟨f, hf⟩ := hex x hx
        refine ⟨V0, Finset.Subset.refl V0, hnot5, ?_⟩
        refine ⟨fun p => if p = x then ⟨5, by omega⟩ else ⟨(f p).val, by omega⟩, ?_⟩
        intro p hp q hq hadj
        by_cases hpx : p = x
        · have hqx : q ≠ x := fun h => hadj.1 (hpx.trans h.symm)
          simp only [hpx, ↓reduceIte, hqx]
          intro hEq
          have hval := congrArg Fin.val hEq
          simp only at hval
          have := (f q).isLt
          omega
        · by_cases hqx : q = x
          · simp only [hpx, ↓reduceIte, hqx]
            intro hEq
            have hval := congrArg Fin.val hEq
            simp only at hval
            have := (f p).isLt
            omega
          · simp only [hpx, ↓reduceIte, hqx]
            intro hEq
            have hval := congrArg Fin.val hEq
            exact hf p (Finset.mem_erase.mpr ⟨hpx, hp⟩) q (Finset.mem_erase.mpr ⟨hqx, hq⟩)
              hadj (Fin.ext hval)

/-! ## Section 11: Top-Level Theorem 1.2 Part (1) (A1 Decoder Soundness) -/

/-- Explicit-parameter form of Theorem 1.2 Part (1) (A1 Decoder Soundness). -/
theorem a1_decoder_sound_explicit (u : ℕ) (hu : I_sat u) :
    ∃ (n m H q T : ℕ) (V : Finset (ℝ × ℝ)),
      V.card ≤ n ∧ n < u ∧
      0 < m ∧ m < H ∧ H < u ∧
      T = (4 * H) ^ (10 * m ^ 4) ∧
      128 * (H * T) < q ∧ q < u ∧
      ¬ HasProperColoring V 5 ∧
      HasProperColoring V 6 ∧
      ∀ p ∈ V,
        (IsAlgebraic ℚ p.1 ∧
          ∃ px : Polynomial ℤ,
            px.IsPrimitive ∧ 0 < px.leadingCoeff ∧ Polynomial.aeval p.1 px = 0 ∧
            Polynomial.map (Int.castRingHom ℚ) px =
              Polynomial.C (px.leadingCoeff : ℚ) * minpoly ℚ p.1 ∧
            px.natDegree = (minpoly ℚ p.1).natDegree ∧
            px.natDegree ≤ m ∧ polyHeight px ≤ H * (H + 2) ^ m ∧
            H * (H + 2) ^ m < T) ∧
        (IsAlgebraic ℚ p.2 ∧
          ∃ py : Polynomial ℤ,
            py.IsPrimitive ∧ 0 < py.leadingCoeff ∧ Polynomial.aeval p.2 py = 0 ∧
            Polynomial.map (Int.castRingHom ℚ) py =
              Polynomial.C (py.leadingCoeff : ℚ) * minpoly ℚ p.2 ∧
            py.natDegree = (minpoly ℚ p.2).natDegree ∧
            py.natDegree ≤ m ∧ polyHeight py ≤ H * (H + 2) ^ m ∧
            H * (H + 2) ^ m < T) := by
  rcases hu with
    ⟨n, hnu, m, hmu, H, hHu, q, hqu, table, _, step, _, cp, _, cs, _, tp, _, ts, _,
     hn0, hm0, hmH, hTpow, ⟨T, hTu, hTbeta, hTq⟩, h5pow, hcoords, ⟨last, _, hlastBeta, hmono⟩⟩
  have hH2 : 2 ≤ H := by omega
  have hexp_eq : 10 * ((m * m) * (m * m)) = 10 * m ^ 4 := by ring
  have hT_eq : T = (4 * H) ^ (10 * m ^ 4) := by
    have := powerTable_val hTpow (le_refl _) hTbeta
    rwa [hexp_eq] at this
  have hT_pos : 0 < T := by
    rw [hT_eq]
    exact Nat.pow_pos (by omega)
  have hq_pos : 0 < q := by
    have : 0 < 128 * (H * T) := by positivity
    omega
  have hlast_eq : last = 5 ^ n := powerTable_val h5pow (le_refl _) hlastBeta
  -- Decode each coordinate i < 2n via IVT
  have hdecode : ∀ i : Fin (n + n),
      ∃ z : ℝ,
        let a := readCell table step (addr m i.val 0 0)
        (a : ℝ) / q < z ∧ z < ((a : ℝ) + 2) / q ∧
        Polynomial.aeval z (polyZ m table step i.val) = 0 ∧
        0 < (polyZ m table step i.val).natDegree ∧
        (polyZ m table step i.val).natDegree ≤ m ∧
        (∀ j, |((polyZ m table step i.val).coeff j : ℤ)| < (H : ℤ)) := by
    intro i
    rcases hcoords i.val i.isLt with ⟨a, _, haBeta, hside⟩
    have ha_eq : a = readCell table step (addr m i.val 0 0) := beta_eq_readCell haBeta
    rcases hside 0 (by omega) with ⟨hinit0, hrec0, hsign0⟩
    rcases hside 1 (by omega) with ⟨hinit1, hrec1, hsign1⟩
    have hsc := polyZ_sign_change hq_pos hinit0 hrec0 hsign0 hinit1 hrec1 hsign1
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hlt_end : (a : ℝ) / (q : ℝ) < ((a : ℝ) + 2) / (q : ℝ) := by
      rw [div_lt_div_iff_of_pos_right hqR]
      linarith
    have hsc2 : 0 < Polynomial.aeval (((a : ℝ) + 2) / (q : ℝ)) (polyZ m table step i.val) := by
      have : (((a + 2 : ℕ) : ℝ) / (q : ℝ)) = ((a : ℝ) + 2) / (q : ℝ) := by push_cast; rfl
      rw [← this]; exact hsc.2
    obtain ⟨z, hz1, hz2, hzroot⟩ := exists_root_Ioo_of_sign_change hlt_end hsc.1 hsc2
    refine ⟨z, ?_, ?_, hzroot,
      natDegree_pos_of_sign_change hsc.1 hsc2,
      polyZ_natDegree_le m table step i.val,
      polyZ_coeff_abs_lt (by omega) hrec0⟩
    · rw [← ha_eq]; exact hz1
    · rw [← ha_eq]; exact hz2
  choose z hz_spec using hdecode
  -- Define the n decoded points in ℝ × ℝ
  let P : Fin n → ℝ × ℝ := fun v =>
    (z ⟨v.val, by omega⟩, z ⟨n + v.val, by omega⟩)
  let V0 : Finset (ℝ × ℝ) := Finset.univ.image P
  -- Prove V0 is not properly 5-colorable
  have hV0_not5 : ¬ HasProperColoring V0 5 := by
    rintro ⟨f, hf⟩
    let c : Fin n → Fin 5 := fun v => f (P v)
    let word : ℕ := ∑ k : Fin n, (c k).val * 5 ^ k.val
    have hword_lt : word < last := by
      rw [hlast_eq]
      exact base5_sum_lt c
    rcases hmono word hword_lt with
      ⟨v, hvn, w, hwn, col, hcol5, hvw, hdigv, hdigw,
       x, _, X, _, y, _, Y, _, hbx, hbX, hby, hbY, hnear⟩
    have hcv : col = (c ⟨v, hvn⟩).val := digitSpec_eq_color h5pow hvn rfl hcol5 hdigv
    have hcw : col = (c ⟨w, hwn⟩).val := digitSpec_eq_color h5pow hwn rfl hcol5 hdigw
    have hfeq : f (P ⟨v, hvn⟩) = f (P ⟨w, hwn⟩) := Fin.ext (hcv.symm.trans hcw)
    -- Extract coordinate specs for v, w, n+v, n+w
    set iv : Fin (n + n) := ⟨v, by omega⟩
    set iw : Fin (n + n) := ⟨w, by omega⟩
    set jv : Fin (n + n) := ⟨n + v, by omega⟩
    set jw : Fin (n + n) := ⟨n + w, by omega⟩
    have hx_eq : x = readCell table step (addr m iv.val 0 0) := beta_eq_readCell hbx
    have hX_eq : X = readCell table step (addr m iw.val 0 0) := beta_eq_readCell hbX
    have hy_eq : y = readCell table step (addr m jv.val 0 0) := beta_eq_readCell hby
    have hY_eq : Y = readCell table step (addr m jw.val 0 0) := beta_eq_readCell hbY
    rcases hz_spec iv with ⟨hzv1, hzv2, hzvR, hzvD1, hzvD2, hzvC⟩
    rcases hz_spec iw with ⟨hzw1, hzw2, hzwR, hzwD1, hzwD2, hzwC⟩
    rcases hz_spec jv with ⟨hjv1, hjv2, hjvR, hjvD1, hjvD2, hjvC⟩
    rcases hz_spec jw with ⟨hjw1, hjw2, hjwR, hjwD1, hjwD2, hjwC⟩
    rw [← hx_eq] at hzv1 hzv2
    rw [← hX_eq] at hzw1 hzw2
    rw [← hy_eq] at hjv1 hjv2
    rw [← hY_eq] at hjw1 hjw2
    have hpne : ∀ i : Fin (n + n), polyZ m table step i.val ≠ 0 := by
      intro i h0
      have := (hz_spec i).2.2.2.1
      rw [h0, Polynomial.natDegree_zero] at this
      omega
    have hbzv : |z iv| ≤ (H : ℝ) + 1 :=
      cauchy_root_bound_real (hpne iv) (fun j => le_of_lt (hzvC j)) hzvR
    have hbzw : |z iw| ≤ (H : ℝ) + 1 :=
      cauchy_root_bound_real (hpne iw) (fun j => le_of_lt (hzwC j)) hzwR
    have hbjv : |z jv| ≤ (H : ℝ) + 1 :=
      cauchy_root_bound_real (hpne jv) (fun j => le_of_lt (hjvC j)) hjvR
    have hbjw : |z jw| ≤ (H : ℝ) + 1 :=
      cauchy_root_bound_real (hpne jw) (fun j => le_of_lt (hjwC j)) hjwR
    have herr64 : |(z iv - z iw) ^ 2 + (z jv - z jw) ^ 2 - 1| < 64 * (H : ℝ) / (q : ℝ) :=
      approx_unit_distance_error hH2 hq_pos hnear ⟨hzv1, hzv2⟩ ⟨hzw1, hzw2⟩ ⟨hjv1, hjv2⟩
        ⟨hjw1, hjw2⟩ hbzv hbzw hbjv hbjw
    have herrT : |(z iv - z iw) ^ 2 + (z jv - z jw) ^ 2 - 1| <
        1 / ((4 * (H : ℝ)) ^ (10 * m ^ 4)) := by
      have hTR : (T : ℝ) = (4 * (H : ℝ)) ^ (10 * m ^ 4) := by
        rw [hT_eq]; push_cast; rfl
      rw [← hTR]
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hTR_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
      have hTqR : 128 * ((H : ℝ) * (T : ℝ)) < (q : ℝ) := by exact_mod_cast hTq
      have h64 : 64 * (H : ℝ) / (q : ℝ) < 1 / (T : ℝ) := by
        rw [div_lt_div_iff₀ hqR hTR_pos]
        nlinarith
      exact lt_trans herr64 h64
    have hunit : (z iv - z iw) ^ 2 + (z jv - z jw) ^ 2 = 1 :=
      exact_unit_distance_of_small_error hm0 hH2 ⟨hzvD1, hzvD2⟩ ⟨hzwD1, hzwD2⟩
        ⟨hjvD1, hjvD2⟩ ⟨hjwD1, hjwD2⟩ hzvC hzwC hjvC hjwC hzvR hzwR hjvR hjwR herrT
    have hPne : P ⟨v, hvn⟩ ≠ P ⟨w, hwn⟩ := by
      intro heq
      have h1 : z iv = z iw := congrArg Prod.fst heq
      have h2 : z jv = z jw := congrArg Prod.snd heq
      rw [h1, h2] at hunit
      norm_num at hunit
    have hadj : UnitDistanceGraph.Adj (P ⟨v, hvn⟩) (P ⟨w, hwn⟩) := ⟨hPne, hunit⟩
    exact hf (P ⟨v, hvn⟩) (Finset.mem_image_of_mem P (Finset.mem_univ _))
      (P ⟨w, hwn⟩) (Finset.mem_image_of_mem P (Finset.mem_univ _)) hadj hfeq
  -- Vertex-minimal reduction to exact chromatic number 6
  obtain ⟨V, hVsub, hV5, hV6⟩ := vertex_minimal_six_chromatic V0 hV0_not5
  have hVcard : V.card ≤ n := by
    calc V.card ≤ V0.card := Finset.card_le_card hVsub
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := Finset.card_fin n
  have hht_lt_T : H * (H + 2) ^ m < T := by
    rw [hT_eq]
    exact height_bound_lt_T hm0 hH2
  refine ⟨n, m, H, q, T, V, hVcard, hnu, hm0, hmH, hHu, hT_eq, hTq, hqu, hV5, hV6, ?_⟩
  intro p hp
  have hp0 : p ∈ V0 := hVsub hp
  rcases Finset.mem_image.mp hp0 with ⟨v, _, rfl⟩
  constructor
  · rcases hz_spec ⟨v.val, by omega⟩ with ⟨_, _, hr, hd1, hd2, hc⟩
    obtain ⟨halg, px, hprim, hlc, hroot, hmap, hdeg_eq, hdeg_le, hht⟩ :=
      exists_prim_minpoly_bounds hH2 ⟨hd1, hd2⟩ hc hr
    exact ⟨halg, px, hprim, hlc, hroot, hmap, hdeg_eq, hdeg_le, hht, hht_lt_T⟩
  · rcases hz_spec ⟨n + v.val, by omega⟩ with ⟨_, _, hr, hd1, hd2, hc⟩
    obtain ⟨halg, py, hprim, hlc, hroot, hmap, hdeg_eq, hdeg_le, hht⟩ :=
      exists_prim_minpoly_bounds hH2 ⟨hd1, hd2⟩ hc hr
    exact ⟨halg, py, hprim, hlc, hroot, hmap, hdeg_eq, hdeg_le, hht, hht_lt_T⟩

/-- Top-level export of Theorem 1.2 Part (1): A1 Direct-Witness Decoder Soundness. -/
theorem a1_decoder_sound (u : ℕ) (hu : I_sat u) :
    ∃ (V : Finset (ℝ × ℝ)),
      V.card < u ∧
      (¬ HasProperColoring V 5) ∧
      HasProperColoring V 6 ∧
      (∀ p ∈ V, IsAlgebraicCoordBound p.1 u ∧ IsAlgebraicCoordBound p.2 u) := by
  obtain ⟨n, m, H, q, T, V, hVn, hnu, hm0, hmH, hHu, _, hTq, hqu, hV5, hV6, hcoords⟩ :=
    a1_decoder_sound_explicit u hu
  have hT_lt_u : T < u := by
    have hH1 : 1 ≤ H := by omega
    have : T ≤ 128 * (H * T) := by nlinarith
    omega
  refine ⟨V, lt_of_le_of_lt hVn hnu, hV5, hV6, ?_⟩
  intro p hp
  rcases hcoords p hp with
    ⟨⟨hxalg, px, hxprim, hxlc, hxroot, hxmap, hxdeq, hxdle, hxht, hxltT⟩,
     ⟨hyalg, py, hyprim, hylc, hyroot, hymap, hydeq, hydle, hyht, hyltT⟩⟩
  refine ⟨⟨hxalg, px, hxprim, hxlc, hxroot, hxmap, hxdeq, ?_, ?_⟩,
          ⟨hyalg, py, hyprim, hylc, hyroot, hymap, hydeq, ?_, ?_⟩⟩
  · omega
  · exact lt_of_le_of_lt hxht (lt_trans hxltT hT_lt_u)
  · omega
  · exact lt_of_le_of_lt hyht (lt_trans hyltT hT_lt_u)

end ProtocolC.A1Decoder
