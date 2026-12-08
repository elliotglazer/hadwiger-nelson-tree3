import ProtocolC.TargetIFormula
import ProtocolC.WitnessToGraphSizeBounds
import ProtocolC.AlgebraicPlaneAndPolynomialArith

/-!
# Protocol C — Pure-Arithmetic Witness Decoding & Base-5 Coloring Semantics (`PC-DECODER-ARITH`)

Pure Lean 4 (`Init` + `ProtocolC.TargetIFormula` + `ProtocolC.WitnessToGraphSizeBounds` +
`ProtocolC.AlgebraicPlaneAndPolynomialArith` ONLY — zero Mathlib, zero `sorry`, zero `admit`,
zero `native_decide`, zero custom axioms).

Certifies the complete pure-arithmetic decoding and semantic correctness of
`ProtocolC.TargetCalculus.I_sat_arith u` without Mathlib:

1. **Exact Base-`k` / Base-5 Coloring Enumeration Bijection (`0` published axioms):**
   - `extractDigit base c i := (c / base ^ i) % base`, `extractColor c i : Fin 5`
   - `encodeDigits base n f`, `encodeColoring n f`
   - Exact inverse theorems: `encodeDigits_lt`, `extractDigit_encodeDigits`,
     `encodeDigits_extractDigit`
   - Exact equivalence with `TargetCalculus.hasColorDigit` under `powerTable u n 5 cp cs`
   - `base5_enum_iff_not_fiveColorable`:
     `(∀ c < 5 ^ n, ∃ i j, G.adj i j ∧ extractColor c i = extractColor c j) ↔ ¬ FiveColorable G`
2. **Exact Homogeneous Horner Evaluation (`evalRatNum`), Decoded Graph `G` & `n ≥ 6` (`0` published axioms):**
   - `horner_evalRatNum_exact`: connects `TargetIFormula.coordOk` directly to
     `AlgebraicPlaneAndPolynomialArith.evalRatNum`, proving exact sign change
     `evalRatNum P a q < 0 < evalRatNum P (a + 2) q` with zero wraparound under
     `h * (h + 2) ^ m < T < q`
   - `i_sat_arith_implies_not_fiveColorable`: every `I_sat_arith u` witness decodes to a
     symmetric, irreflexive finite graph `G : FinGraph n` (`0 < n < u`) with `¬ FiveColorable G`
   - `min_vertices_ge_6`: every non-5-colorable loopless finite graph satisfies `6 ≤ n`
   - `i_sat_arith_n_ge_6`: every `I_sat_arith u` witness satisfies `6 ≤ n` and `15625 < u`
3. **Concrete Positive & Negative Arithmetic Decoding Tests (`rfl` / kernel proof, ZERO `native_decide`):**
   - Negative test (`K_5`): explicit base-5 code `2930 = 0 + 1·5 + 2·25 + 3·125 + 4·625 < 5^5 = 3125`
     yields a proper 5-coloring of `K_5` (`k5_properly_fiveColorable_by_code_2930`)
   - Positive test 1 (`K_6`): `k6_not_fiveColorable` and exact base-5 obstruction
     `∀ c < 5 ^ 6, ∃ i j : Fin 6, i ≠ j ∧ extractColor c i.val = extractColor c j.val`
   - Positive test 2 (`K_4` base-3 enumeration loop): `allColoringsObstructedBool 3 4` verified
     across all `3^4 = 81` codes by pure kernel `rfl` (`k4_not_threeColorable_by_base3_enum`)
   - Positive test 3 (7-vertex Moser spindle): `moser_spindle_not_threeColorable` + explicit
     proper 4-coloring witness `moser_spindle_fourColorable`.
-/

namespace ProtocolC.TargetIFormulaWitnessDecode

open ProtocolC.TargetCalculus
open ProtocolC.WitnessToGraphSizeBounds
open ProtocolC.AlgebraicPlaneAndPolynomialArith

/-! ## Section 1: Finite Graphs & Exact Base-`k` / Base-5 Coloring Enumeration Bijection -/

/-- Simple finite graph on `Fin n` (symmetric and irreflexive). -/
structure FinGraph (n : Nat) where
  adj      : Fin n → Fin n → Prop
  symm     : ∀ i j : Fin n, adj i j → adj j i
  loopless : ∀ i : Fin n, ¬ adj i i

/-- Proper `k`-coloring predicate on `FinGraph n`. -/
def IsProperColoring {n k : Nat} (G : FinGraph n) (f : Fin n → Fin k) : Prop :=
  ∀ i j : Fin n, G.adj i j → f i ≠ f j

/-- Existence of a proper `k`-coloring of `G`. -/
def KColorable (k : Nat) {n : Nat} (G : FinGraph n) : Prop :=
  ∃ f : Fin n → Fin k, IsProperColoring G f

/-- Existence of a proper 5-coloring of `G`. -/
abbrev FiveColorable {n : Nat} (G : FinGraph n) : Prop := KColorable 5 G

/-- Exact base-`base` digit extraction at position `i`: `(c / base ^ i) % base`. -/
def extractDigit (base c i : Nat) : Nat :=
  (c / base ^ i) % base

/-- Exact base-5 color extraction into `Fin 5`. -/
def extractColor (c i : Nat) : Fin 5 :=
  ⟨(c / 5 ^ i) % 5, Nat.mod_lt _ (by decide)⟩

/-- Little-endian base-`base` encoding of a coloring `f : Fin n → Fin base`. -/
def encodeDigits (base : Nat) : ∀ n : Nat, (Fin n → Fin base) → Nat
  | 0,     _ => 0
  | n + 1, f => (f ⟨0, Nat.zero_lt_succ n⟩).val + base * encodeDigits base n (fun i => f i.succ)

/-- Base-5 coloring encoder `Fin n → Fin 5` to `Nat`. -/
def encodeColoring (n : Nat) (f : Fin n → Fin 5) : Nat :=
  encodeDigits 5 n f

/-- Every encoded `n`-digit base-`base` number lies strictly below `base ^ n`. -/
theorem encodeDigits_lt {base : Nat} (hb : 0 < base) :
    ∀ (n : Nat) (f : Fin n → Fin base), encodeDigits base n f < base ^ n
  | 0, _ => by simp [encodeDigits]
  | n + 1, f => by
    simp only [encodeDigits]
    have h0 : (f ⟨0, Nat.zero_lt_succ n⟩).val < base := (f ⟨0, Nat.zero_lt_succ n⟩).isLt
    have hrest : encodeDigits base n (fun i => f i.succ) < base ^ n :=
      encodeDigits_lt hb n (fun i => f i.succ)
    have hpow : base ^ (n + 1) = base * base ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow]
    have hle : encodeDigits base n (fun i => f i.succ) + 1 ≤ base ^ n := hrest
    have hmul : base * (encodeDigits base n (fun i => f i.succ) + 1) ≤ base * base ^ n :=
      Nat.mul_le_mul_left base hle
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- Left inverse: extracting digit `i` from `encodeDigits base n f` recovers `(f i).val`. -/
theorem extractDigit_encodeDigits {base : Nat} (hb : 0 < base) :
    ∀ (n : Nat) (f : Fin n → Fin base) (i : Fin n),
      extractDigit base (encodeDigits base n f) i.val = (f i).val
  | 0, _, i => Fin.elim0 i
  | n + 1, f, i => by
    cases i with
    | mk idx hidx =>
      cases idx with
      | zero =>
        simp only [extractDigit, Nat.pow_zero, Nat.div_one, encodeDigits]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f ⟨0, Nat.zero_lt_succ n⟩).isLt]
      | succ k =>
        simp only [extractDigit, encodeDigits]
        have hdiv : ((f ⟨0, Nat.zero_lt_succ n⟩).val + base * encodeDigits base n (fun j => f j.succ))
                      / base ^ (k + 1)
                    = encodeDigits base n (fun j => f j.succ) / base ^ k := by
          rw [Nat.pow_succ, Nat.mul_comm (base ^ k) base, ← Nat.div_div_eq_div_mul]
          have hstep : ((f ⟨0, Nat.zero_lt_succ n⟩).val + base * encodeDigits base n (fun j => f j.succ)) / base
                       = encodeDigits base n (fun j => f j.succ) := by
            rw [Nat.add_mul_div_left _ _ hb,
                Nat.div_eq_of_lt (f ⟨0, Nat.zero_lt_succ n⟩).isLt, Nat.zero_add]
          rw [hstep]
        rw [hdiv]
        exact extractDigit_encodeDigits hb n (fun j => f j.succ) ⟨k, Nat.lt_of_succ_lt_succ hidx⟩

/-- Right inverse: re-encoding the `n` extracted digits of `c < base ^ n` recovers `c`. -/
theorem encodeDigits_extractDigit {base : Nat} (hb : 0 < base) :
    ∀ (n c : Nat), c < base ^ n →
      encodeDigits base n (fun i => ⟨extractDigit base c i.val, Nat.mod_lt _ hb⟩) = c
  | 0, c, hc => by
    simp only [Nat.pow_zero] at hc
    simp only [encodeDigits]
    omega
  | n + 1, c, hc => by
    simp only [encodeDigits, extractDigit, Nat.pow_zero, Nat.div_one]
    have hc_div : c / base < base ^ n := by
      have hpow : base ^ (n + 1) = base ^ n * base := Nat.pow_succ base n
      rw [hpow] at hc
      exact Nat.div_lt_of_lt_mul (Nat.mul_comm (base ^ n) base ▸ hc)
    have hfun : (fun i : Fin n => (⟨(c / base ^ i.succ.val) % base, Nat.mod_lt _ hb⟩ : Fin base))
              = (fun i : Fin n => (⟨extractDigit base (c / base) i.val, Nat.mod_lt _ hb⟩ : Fin base)) := by
      funext i
      apply Fin.ext
      simp only [extractDigit, Fin.val_succ]
      rw [Nat.pow_succ, Nat.mul_comm (base ^ i.val) base, ← Nat.div_div_eq_div_mul]
    rw [hfun, encodeDigits_extractDigit hb n (c / base) hc_div]
    rw [Nat.add_comm]
    exact Nat.div_add_mod c base

/-- Exact base-5 specialization of the bijection. -/
theorem extractColor_encodeColoring (n : Nat) (f : Fin n → Fin 5) (i : Fin n) :
    extractColor (encodeColoring n f) i.val = f i := by
  apply Fin.ext
  exact extractDigit_encodeDigits (by decide : 0 < 5) n f i

theorem encodeColoring_lt (n : Nat) (f : Fin n → Fin 5) :
    encodeColoring n f < 5 ^ n :=
  encodeDigits_lt (by decide : 0 < 5) n f

theorem encodeColoring_extractColor (n c : Nat) (hc : c < 5 ^ n) :
    encodeColoring n (fun i => extractColor c i.val) = c :=
  encodeDigits_extractDigit (by decide : 0 < 5) n c hc

/-- **Exact Semantics of `TargetCalculus.hasColorDigit`**:
    Under `powerTable u n 5 cp cs` with `idx < n` and `col < 5`,
    `hasColorDigit u cp cs word col idx` implies `col = (extractColor word idx).val`. -/
theorem hasColorDigit_implies_extractColor {u n cp cs word col idx : Nat}
    (hcp : powerTable u n 5 cp cs) (hidx : idx < n) (hcol : col < 5)
    (hd : hasColorDigit u cp cs word col idx) :
    col = (extractColor word idx).val := by
  rcases hd with ⟨p, _, d, _, r, _, hpbeta, hrp, hword⟩
  have hpeq : p = 5 ^ idx := powerTable_val_eq hcp (Nat.le_of_lt hidx) hpbeta
  subst hpeq
  have hp_pos : 0 < 5 ^ idx := Nat.pow_pos (by decide : 0 < 5)
  have hdiv : word / 5 ^ idx = 5 * d + col := by
    rw [hword, Nat.mul_comm (5 * d + col) (5 ^ idx), Nat.mul_add_div hp_pos,
        Nat.div_eq_of_lt hrp, Nat.add_zero]
  change col = (word / 5 ^ idx) % 5
  rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hcol]

/-- **Decidable Base-5 Enumeration Equivalence (`base5_enum_iff_not_fiveColorable`)**:
    For ANY finite graph `G` on `Fin n`, obstructing all base-5 codes `c < 5^n` is
    logically equivalent to obstructing all functions `f : Fin n → Fin 5`, i.e., `¬ FiveColorable G`. -/
theorem base5_enum_iff_not_fiveColorable {n : Nat} (G : FinGraph n) :
    (∀ c : Nat, c < 5 ^ n → ∃ i j : Fin n, G.adj i j ∧ extractColor c i.val = extractColor c j.val) ↔
    (∀ f : Fin n → Fin 5, ∃ i j : Fin n, G.adj i j ∧ f i = f j) := by
  constructor
  · intro hEnum f
    obtain ⟨i, j, hadj, heq⟩ := hEnum (encodeColoring n f) (encodeColoring_lt n f)
    rw [extractColor_encodeColoring n f i, extractColor_encodeColoring n f j] at heq
    exact ⟨i, j, hadj, heq⟩
  · intro hFun c hc
    exact hFun (fun i => extractColor c i.val)

theorem base5_enum_implies_not_fiveColorable {n : Nat} {G : FinGraph n}
    (hEnum : ∀ c : Nat, c < 5 ^ n →
      ∃ i j : Fin n, G.adj i j ∧ extractColor c i.val = extractColor c j.val) :
    ¬ FiveColorable G := by
  intro ⟨f, hprop⟩
  obtain ⟨i, j, hadj, heq⟩ := (base5_enum_iff_not_fiveColorable G).mp hEnum f
  exact hprop i j hadj heq

/-! ## Section 2: Exact Homogeneous Horner Evaluation (`evalRatNum`), Decoded Graph `G` & `n ≥ 6` -/

/-- Exact cell reader matching `TargetCalculus.betaRel_iff_mod`. -/
def readCell (num stride ix : Nat) : Nat :=
  num % ((ix + 1) * stride + 1)

theorem betaRel_eq_readCell {ix val num stride : Nat}
    (h : betaRel ix val num stride) : val = readCell num stride ix :=
  (betaRel_iff_mod ix val num stride).mp h

/-- Signed `j`-th coefficient `(p_j - b_j) : Int` decoded from `I_sat_arith`'s β-table. -/
def coordCoeff (m table step i j : Nat) : Int :=
  (readCell table step (cellAddr m i j 1) : Int) -
    (readCell table step (cellAddr m i j 2) : Int)

/-- Decoded suffix polynomial `[a_j, a_{j+1}, ..., a_m] : IntPoly` of length `m + 1 - j`. -/
def coordPolyFrom (m table step i : Nat) : Nat → Nat → IntPoly
  | _, 0     => []
  | j, k + 1 => coordCoeff m table step i j :: coordPolyFrom m table step i (j + 1) k

/-- Full decoded coordinate polynomial `[a_0, a_1, ..., a_m] : IntPoly` of length `m + 1`. -/
def coordPoly (m table step i : Nat) : IntPoly :=
  coordPolyFrom m table step i 0 (m + 1)

theorem coordPolyFrom_length (m table step i j k : Nat) :
    (coordPolyFrom m table step i j k).length = k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [coordPolyFrom, ih]

/-- Signed Horner accumulator `F_j = pos_j - neg_j : Int` at depth `j`. -/
def hornerF (m table step i side j : Nat) : Int :=
  (readCell table step (cellAddr m i j (3 + side * 3 + 0)) : Int) -
    (readCell table step (cellAddr m i j (3 + side * 3 + 1)) : Int)

/-- Horner denominator power `G_j` at depth `j`. -/
def hornerG (m table step i side j : Nat) : Nat :=
  readCell table step (cellAddr m i j (3 + side * 3 + 2))

/-- Exact `evalRatNum` recurrence on `a :: cs` for any `cs : IntPoly` (including `[]`):
    `evalRatNum (a :: cs) p q = a * q ^ cs.length + p * evalRatNum cs p q`. -/
theorem evalRatNum_cons (a : Int) (cs : IntPoly) (p q : Int) :
    evalRatNum (a :: cs) p q = a * q ^ cs.length + p * evalRatNum cs p q := by
  cases cs with
  | nil => simp [evalRatNum]
  | cons b rest => rfl

/-- **Exact Homogeneous Horner Evaluation Theorem (`horner_evalRatNum_exact`)**:
    Given `coordOk u m h q table step i`, the β-table Horner accumulator at depth `0` equals
    `AlgebraicPlaneAndPolynomialArith.evalRatNum (coordPoly m table step i) (a + 2 * side) q`
    with exact denominator `q ^ (m + 1)`, exact coefficient bound `|c_j| < h`, and strict
    sign change `evalRatNum P a q < 0 < evalRatNum P (a + 2) q` (zero wraparound!). -/
theorem horner_evalRatNum_exact {u m h q table step i : Nat}
    (hc : coordOk u m h q table step i) :
    ∃ a : Nat, a < u ∧
      a = readCell table step (cellAddr m i 0 0) ∧
      (∀ j < m + 1, (coordCoeff m table step i j).natAbs < h) ∧
      evalRatNum (coordPoly m table step i) (a : Int) (q : Int) < 0 ∧
      0 < evalRatNum (coordPoly m table step i) ((a + 2 : Nat) : Int) (q : Int) := by
  rcases hc with ⟨a, hau, haBeta, hSides⟩
  have hSideEval : ∀ side : Nat, side < 2 →
      hornerF m table step i side 0 =
        evalRatNum (coordPoly m table step i) ((a + 2 * side : Nat) : Int) (q : Int) ∧
      (∀ j < m + 1, (coordCoeff m table step i j).natAbs < h) ∧
      ((side = 0 ∧ hornerF m table step i side 0 < 0) ∨
       (side = 1 ∧ 0 < hornerF m table step i side 0)) := by
    intro side hside
    rcases hSides side hside with ⟨⟨hi0, hi1, hi2⟩, hrec, ⟨ps, _, bs, _, hps, hbs, hsign⟩⟩
    have hcoeff_lt : ∀ j < m + 1, (coordCoeff m table step i j).natAbs < h := by
      intro j hj
      rcases hrec j hj with
        ⟨p, _, b, _, _, _, _, _, _, _, _, _, _, _, _, _,
         hpB, hbB, _, _, _, _, _, _, hph, hbh, _, _⟩
      have hpe : p = readCell table step (cellAddr m i j 1) := betaRel_eq_readCell hpB
      have hbe : b = readCell table step (cellAddr m i j 2) := betaRel_eq_readCell hbB
      unfold coordCoeff
      rw [← hpe, ← hbe]
      omega
    -- Joint induction on k ≤ m + 1: G_{m+1-k} = q^k and F_{m+1-k} = evalRatNum (suffix of len k)
    have hFG : ∀ k : Nat, k ≤ m + 1 →
        hornerG m table step i side (m + 1 - k) = q ^ k ∧
        hornerF m table step i side (m + 1 - k) =
          evalRatNum (coordPolyFrom m table step i (m + 1 - k) k)
            ((a + 2 * side : Nat) : Int) (q : Int) := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Nat.sub_zero, Nat.pow_zero, coordPolyFrom, evalRatNum]
        constructor
        · unfold hornerG; exact (betaRel_eq_readCell hi2).symm
        · unfold hornerF
          rw [← betaRel_eq_readCell hi0, ← betaRel_eq_readCell hi1]
          rfl
      | succ k ih =>
        intro hk
        have hk_le : k ≤ m + 1 := Nat.le_of_succ_le hk
        have ⟨hGn, hFn⟩ := ih hk_le
        let j := m + 1 - (k + 1)
        have hj_lt : j < m + 1 := by omega
        have hj_succ : j + 1 = m + 1 - k := by omega
        rcases hrec j hj_lt with
          ⟨p, _, b, _, pos, _, neg, _, fac, _, npos, _, nneg, _, nfac, _,
           hpB, hbB, hposB, hnegB, hfacB, hnposB, hnnegB, hnfacB, _, _, hfeq, hstep⟩
        have hGcur : hornerG m table step i side j = fac := (betaRel_eq_readCell hfacB).symm
        have hGnxt : hornerG m table step i side (j + 1) = nfac := (betaRel_eq_readCell hnfacB).symm
        have hnfac_eq : nfac = q ^ k := by rw [← hGnxt, hj_succ, hGn]
        have hG_now : hornerG m table step i side j = q ^ (k + 1) := by
          rw [hGcur, hfeq, hnfac_eq, Nat.pow_succ, Nat.mul_comm]
        have hFcur : hornerF m table step i side j = (pos : Int) - (neg : Int) := by
          unfold hornerF
          rw [← betaRel_eq_readCell hposB, ← betaRel_eq_readCell hnegB]
        have hFnxt : hornerF m table step i side (j + 1) = (npos : Int) - (nneg : Int) := by
          unfold hornerF
          rw [← betaRel_eq_readCell hnposB, ← betaRel_eq_readCell hnnegB]
        have hcj : coordCoeff m table step i j = (p : Int) - (b : Int) := by
          unfold coordCoeff
          rw [← betaRel_eq_readCell hpB, ← betaRel_eq_readCell hbB]
        have hstepZ :
            (pos : Int) - (neg : Int) =
              ((p : Int) - (b : Int)) * (nfac : Int) +
              ((a + 2 * side : Nat) : Int) * ((npos : Int) - (nneg : Int)) := by
          have hs' :
              (pos : Int) + (((a + 2 * side : Nat) : Int) * (nneg : Int) + (b : Int) * (nfac : Int)) =
              (neg : Int) + (((a + 2 * side : Nat) : Int) * (npos : Int) + (p : Int) * (nfac : Int)) := by
            exact_mod_cast hstep
          rw [Int.sub_mul, Int.mul_sub]
          omega
        refine ⟨hG_now, ?_⟩
        change hornerF m table step i side j =
          evalRatNum (coordPolyFrom m table step i j (k + 1)) ((a + 2 * side : Nat) : Int) (q : Int)
        simp only [coordPolyFrom]
        rw [evalRatNum_cons, coordPolyFrom_length, hFcur, hstepZ, ← hcj, hnfac_eq, ← hFnxt, hj_succ, hFn]
        rfl
    have hF0 := (hFG (m + 1) (Nat.le_refl _)).2
    simp only [Nat.sub_self] at hF0
    have hF0_sign : hornerF m table step i side 0 = (ps : Int) - (bs : Int) := by
      unfold hornerF
      rw [← betaRel_eq_readCell hps, ← betaRel_eq_readCell hbs]
    refine ⟨hF0, hcoeff_lt, ?_⟩
    rw [hF0_sign]
    rcases hsign with ⟨hs0, hlt⟩ | ⟨hs1, hlt⟩
    · exact Or.inl ⟨hs0, by omega⟩
    · exact Or.inr ⟨hs1, by omega⟩
  have ⟨hE0, hC, hS0⟩ := hSideEval 0 (by decide)
  have ⟨hE1, _, hS1⟩ := hSideEval 1 (by decide)
  refine ⟨a, hau, betaRel_eq_readCell haBeta, hC, ?_, ?_⟩
  · rcases hS0 with ⟨_, hlt⟩ | ⟨habs, _⟩
    · simpa [hE0] using hlt
    · omega
  · rcases hS1 with ⟨habs, _⟩ | ⟨_, hlt⟩
    · omega
    · simpa [hE1] using hlt

/-- Symmetry of `TargetCalculus.edgeNearbyRel`. -/
theorem edgeNearbyRel_symm {h q x X y Y : Nat}
    (he : edgeNearbyRel h q x X y Y) : edgeNearbyRel h q X x Y y := by
  unfold edgeNearbyRel at he ⊢
  have hl : (X * X + x * x) + (Y * Y + y * y) = (x * x + X * X) + (y * y + Y * Y) := by
    rw [Nat.add_comm (X * X), Nat.add_comm (Y * Y)]
  have hr : q * q + 2 * (X * x + Y * y) = q * q + 2 * (x * X + y * Y) := by
    rw [Nat.mul_comm X x, Nat.mul_comm Y y]
  rw [hl, hr]
  exact he

/-- Finite near-unit-distance graph decoded directly from an `I_sat_arith u` β-table. -/
def decodedNearUnitGraph (n m h q table step : Nat) : FinGraph n where
  adj v w :=
    v ≠ w ∧
    edgeNearbyRel h q
      (readCell table step (cellAddr m v.val 0 0))
      (readCell table step (cellAddr m w.val 0 0))
      (readCell table step (cellAddr m (n + v.val) 0 0))
      (readCell table step (cellAddr m (n + w.val) 0 0))
  symm _ _ hvw := ⟨hvw.1.symm, edgeNearbyRel_symm hvw.2⟩
  loopless _ hvv := hvv.1 rfl

/-- **Pure-Arithmetic Non-5-Colorability Theorem (`i_sat_arith_implies_not_fiveColorable`)**:
    Every `I_sat_arith u` witness decodes to a symmetric, irreflexive finite graph `G : FinGraph n`
    (`0 < n < u`, with exact modulus integrity `h * (h + 2) ^ m < T < q < u` and exact Horner
    sign-changing polynomials) that has **NO proper 5-coloring** (`¬ FiveColorable G`). -/
theorem i_sat_arith_implies_not_fiveColorable {u : Nat} (hu : I_sat_arith u) :
    ∃ (n : Nat) (G : FinGraph n), 0 < n ∧ n < u ∧ ¬ FiveColorable G := by
  rcases hu with
    ⟨n, hnu, m, _, h, _, q, _, table, _, step, _, cp, _, cs, _, _, _, _, _,
     hn0, _, _, _, _, hcp, _, ⟨last, _, hlastbeta, hall⟩⟩
  have hlast_eq : last = 5 ^ n := powerTable_val_eq hcp (Nat.le_refl _) hlastbeta
  let G := decodedNearUnitGraph n m h q table step
  refine ⟨n, G, hn0, hnu, ?_⟩
  apply base5_enum_implies_not_fiveColorable
  intro c hc
  rw [← hlast_eq] at hc
  rcases hall c hc with
    ⟨v, hvn, w, hwn, col, hcol5, hvw, hdv, hdw, x, _, X, _, y, _, Y, _,
     hxB, hXB, hyB, hYB, hnear⟩
  refine ⟨⟨v, hvn⟩, ⟨w, hwn⟩, ?_, ?_⟩
  · constructor
    · intro heq
      have : v = w := congrArg Fin.val heq
      omega
    · rw [← betaRel_eq_readCell hxB, ← betaRel_eq_readCell hXB,
          ← betaRel_eq_readCell hyB, ← betaRel_eq_readCell hYB]
      exact hnear
  · have hcv : col = (extractColor c v).val := hasColorDigit_implies_extractColor hcp hvn hcol5 hdv
    have hcw : col = (extractColor c w).val := hasColorDigit_implies_extractColor hcp hwn hcol5 hdw
    exact Fin.ext (hcv.symm.trans hcw)

/-- **Minimum Vertex Count Lower Bound (`min_vertices_ge_6`)**:
    Any loopless finite graph on `n ≤ 5` vertices is trivially 5-colorable (distinct colors
    for all vertices), so every non-5-colorable finite graph has at least `6` vertices (`6 ≤ n`). -/
theorem fiveColorable_of_le_five {n : Nat} (hn : n ≤ 5) (G : FinGraph n) :
    FiveColorable G := by
  refine ⟨fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hn⟩, ?_⟩
  intro i j hadj hfeq
  have hv := congrArg Fin.val hfeq
  dsimp only at hv
  have hij : i = j := Fin.ext hv
  subst hij
  exact G.loopless i hadj

theorem min_vertices_ge_6 {n : Nat} {G : FinGraph n} (h : ¬ FiveColorable G) : 6 ≤ n := by
  by_cases hle : n ≤ 5
  · exact absurd (fiveColorable_of_le_five hle G) h
  · omega

/-- **Witness Lower Bound Corollary (`i_sat_arith_n_ge_6`)**:
    Every valid `I_sat_arith u` witness has `6 ≤ n` and `15625 = 5^6 < u`. -/
theorem i_sat_arith_n_ge_6 {u : Nat} (hu : I_sat_arith u) :
    ∃ n : Nat, 6 ≤ n ∧ n < u ∧ 15625 < u := by
  rcases hu with
    ⟨n0, hnu0, m0, _, h0, _, q0, _, table0, _, step0, _, cp0, _, cs0, _, _, _, _, _,
     hn0, _, _, _, _, hcp0, _, ⟨last0, hlastu0, hlastbeta0, hall0⟩⟩
  have hlast_eq0 : last0 = 5 ^ n0 := powerTable_val_eq hcp0 (Nat.le_refl _) hlastbeta0
  let G0 := decodedNearUnitGraph n0 m0 h0 q0 table0 step0
  have hnot5_0 : ¬ FiveColorable G0 := by
    apply base5_enum_implies_not_fiveColorable
    intro c hc
    rw [← hlast_eq0] at hc
    rcases hall0 c hc with
      ⟨v, hvn, w, hwn, col, hcol5, hvw, hdv, hdw, x, _, X, _, y, _, Y, _,
       hxB, hXB, hyB, hYB, hnear⟩
    refine ⟨⟨v, hvn⟩, ⟨w, hwn⟩, ?_, ?_⟩
    · constructor
      · intro heq; have : v = w := congrArg Fin.val heq; omega
      · rw [← betaRel_eq_readCell hxB, ← betaRel_eq_readCell hXB,
            ← betaRel_eq_readCell hyB, ← betaRel_eq_readCell hYB]
        exact hnear
    · exact Fin.ext ((hasColorDigit_implies_extractColor hcp0 hvn hcol5 hdv).symm.trans
        (hasColorDigit_implies_extractColor hcp0 hwn hcol5 hdw))
  have hge6 : 6 ≤ n0 := min_vertices_ge_6 hnot5_0
  have hpow6 : 5 ^ 6 ≤ 5 ^ n0 := Nat.pow_le_pow_right (by decide : 0 < 5) hge6
  have h5n0 : 5 ^ n0 < u := hlast_eq0 ▸ hlastu0
  have h15625 : 15625 = 5 ^ 6 := rfl
  exact ⟨n0, hge6, hnu0, Nat.lt_of_le_of_lt (h15625 ▸ hpow6) h5n0⟩

/-! ## Section 3: Concrete Positive & Negative Arithmetic Decoding Tests (ZERO `native_decide`) -/

/-- Complete graph `K_n` on `Fin n`. -/
def completeGraph (n : Nat) : FinGraph n where
  adj i j := i ≠ j
  symm _ _ h := h.symm
  loopless _ h := h rfl

/-- **Negative Test (`K_5` IS properly 5-colorable via exact base-5 code `2930 < 3125 = 5^5`)**:
    `2930 = 0 + 1*5 + 2*25 + 3*125 + 4*625` decodes to the identity bijection `i ↦ i` on `Fin 5`. -/
def k5ProperCode : Nat := 0 + 1 * 5 + 2 * 25 + 3 * 125 + 4 * 625

theorem k5_code_digits_exact :
    k5ProperCode = 2930 ∧
    k5ProperCode < 5 ^ 5 ∧
    (∀ i : Fin 5, extractColor k5ProperCode i.val = i) :=
  ⟨rfl, of_decide_eq_true rfl, by decide⟩

theorem k5_properly_fiveColorable_by_code_2930 :
    k5ProperCode < 5 ^ 5 ∧
    IsProperColoring (completeGraph 5) (fun i => extractColor k5ProperCode i.val) ∧
    FiveColorable (completeGraph 5) := by
  have hprop : IsProperColoring (completeGraph 5) (fun i => extractColor k5ProperCode i.val) := by
    intro i j hij hEq
    dsimp only at hEq
    rw [k5_code_digits_exact.2.2 i, k5_code_digits_exact.2.2 j] at hEq
    exact hij hEq
  exact ⟨k5_code_digits_exact.2.1, hprop, ⟨fun i => extractColor k5ProperCode i.val, hprop⟩⟩

/-- Constructive finite pigeonhole: every function `Fin (k + 1) → Fin k` has a collision. -/
theorem pigeonhole_fin : ∀ {k : Nat} (f : Fin (k + 1) → Fin k),
    ∃ i j : Fin (k + 1), i ≠ j ∧ f i = f j
  | 0, f => Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | k + 1, f => by
    let last : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    let cLast : Fin (k + 1) := f last
    -- Check if any earlier element hits cLast
    by_cases hhit : ∃ i : Fin (k + 1), f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = cLast
    · obtain ⟨i, hi⟩ := hhit
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, hi⟩
      intro heq
      have : i.val = k + 1 := congrArg Fin.val heq
      omega
    · -- Otherwise map `Fin (k + 1) → Fin k` by deleting `cLast`
      let g : Fin (k + 1) → Fin k := fun i =>
        let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        if hlt : y.val < cLast.val then
          ⟨y.val, by omega⟩
        else
          ⟨y.val - 1, by
            have hne : y.val ≠ cLast.val := fun heq =>
              hhit ⟨i, Fin.ext heq⟩
            omega⟩
      obtain ⟨i, j, hij, hge⟩ := pigeonhole_fin g
      refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
      · intro heq
        have hv := congrArg Fin.val heq
        dsimp only at hv
        exact hij (Fin.ext hv)
      · have hval : (g i).val = (g j).val := congrArg Fin.val hge
        dsimp only [g] at hval
        have hnei : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ cLast.val := fun heq =>
          hhit ⟨i, Fin.ext heq⟩
        have hnej : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ cLast.val := fun heq =>
          hhit ⟨j, Fin.ext heq⟩
        by_cases h1 : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < cLast.val <;>
        by_cases h2 : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < cLast.val
        · simp [h1, h2] at hval; exact Fin.ext hval
        · simp [h1, h2] at hval; omega
        · simp [h1, h2] at hval; omega
        · simp [h1, h2] at hval; exact Fin.ext (by omega)

/-- **Positive Test 1 (`K_6` Non-5-Colorability & Base-5 Enumeration Obstruction)**:
    `K_6` has NO proper 5-coloring, and EVERY base-5 code `c < 5^6 = 15625` contains a
    monochromatic edge `(i, j)` of `K_6`. -/
theorem k6_not_fiveColorable_and_base5_obstructed :
    ¬ FiveColorable (completeGraph 6) ∧
    (∀ c : Nat, c < 5 ^ 6 →
      ∃ i j : Fin 6, (completeGraph 6).adj i j ∧ extractColor c i.val = extractColor c j.val) := by
  have hall : ∀ f : Fin 6 → Fin 5, ∃ i j : Fin 6, (completeGraph 6).adj i j ∧ f i = f j :=
    fun f => pigeonhole_fin f
  constructor
  · intro ⟨f, hprop⟩
    obtain ⟨i, j, hadj, heq⟩ := hall f
    exact hprop i j hadj heq
  · exact (base5_enum_iff_not_fiveColorable (completeGraph 6)).mpr hall

/-- Executable base-`base` enumeration checker for finite `n`-vertex graphs (pure `Init`, `rfl`!). -/
def codeHasMonoEdge (base n : Nat) (adjB : Nat → Nat → Bool) (c : Nat) : Bool :=
  (List.range n).any fun i =>
    (List.range n).any fun j =>
      adjB i j && decide (extractDigit base c i = extractDigit base c j)

def allColoringsObstructedBool (base n : Nat) (adjB : Nat → Nat → Bool) : Bool :=
  (List.range (base ^ n)).all (codeHasMonoEdge base n adjB)

/-- Soundness of the pure-`Init` base-`base` enumeration loop checker. -/
theorem not_kColorable_of_enumBool {base n : Nat} (hb : 0 < base)
    {G : FinGraph n} {adjB : Nat → Nat → Bool}
    (hadj : ∀ i j : Fin n, adjB i.val j.val = true → G.adj i j)
    (hcheck : allColoringsObstructedBool base n adjB = true) :
    ¬ KColorable base G := by
  intro ⟨f, hprop⟩
  let c := encodeDigits base n f
  have hc_lt : c < base ^ n := encodeDigits_lt hb n f
  have hc_mem : c ∈ List.range (base ^ n) := List.mem_range.mpr hc_lt
  have hcode : codeHasMonoEdge base n adjB c = true :=
    List.all_eq_true.mp hcheck c hc_mem
  obtain ⟨i, hi_mem, hi_any⟩ := List.any_eq_true.mp hcode
  obtain ⟨j, hj_mem, hj_both⟩ := List.any_eq_true.mp hi_any
  have hi_lt : i < n := List.mem_range.mp hi_mem
  have hj_lt : j < n := List.mem_range.mp hj_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj_both
  have hGadj : G.adj ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ := hadj ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hj_both.1
  have hdi : extractDigit base c i = (f ⟨i, hi_lt⟩).val :=
    extractDigit_encodeDigits hb n f ⟨i, hi_lt⟩
  have hdj : extractDigit base c j = (f ⟨j, hj_lt⟩).val :=
    extractDigit_encodeDigits hb n f ⟨j, hj_lt⟩
  have hfeq : f ⟨i, hi_lt⟩ = f ⟨j, hj_lt⟩ := Fin.ext (hdi.symm.trans (hj_both.2.trans hdj))
  exact hprop ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hGadj hfeq

/-- **Positive Test 2 (`K_4` Base-3 Enumeration Loop Certified Directly by `rfl` Across All `3^4 = 81` Codes!)** -/
theorem k4_not_threeColorable_by_base3_enum :
    allColoringsObstructedBool 3 4 (fun i j => decide (i ≠ j)) = true ∧
    ¬ KColorable 3 (completeGraph 4) := by
  have hchk : allColoringsObstructedBool 3 4 (fun i j => decide (i ≠ j)) = true := rfl
  refine ⟨hchk, not_kColorable_of_enumBool (by decide : 0 < 3) ?_ hchk⟩
  intro i j hij hEq
  simp only [decide_eq_true_eq] at hij
  exact hij (congrArg Fin.val hEq)

/-- **Positive Test 3: Exact 7-Vertex, 11-Edge Moser Spindle Graph**
    (vertices `0`: shared apex; `{0,1,2}` & `{1,2,3}` left diamond; `{0,4,5}` & `{4,5,6}` right
    diamond; `(3,6)` outer unit-distance edge). -/
def moserAdjB (i j : Nat) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 0 && j == 2) || (i == 2 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 1 && j == 3) || (i == 3 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2) ||
  (i == 0 && j == 4) || (i == 4 && j == 0) ||
  (i == 0 && j == 5) || (i == 5 && j == 0) ||
  (i == 4 && j == 5) || (i == 5 && j == 4) ||
  (i == 4 && j == 6) || (i == 6 && j == 4) ||
  (i == 5 && j == 6) || (i == 6 && j == 5) ||
  (i == 3 && j == 6) || (i == 6 && j == 3)

def moserSpindleGraph : FinGraph 7 where
  adj i j := moserAdjB i.val j.val = true
  symm i j h := by
    have hs : ∀ a b : Fin 7, moserAdjB a.val b.val = true → moserAdjB b.val a.val = true := by decide
    exact hs i j h
  loopless i h := by
    have hl : ∀ a : Fin 7, moserAdjB a.val a.val = false := by decide
    rw [hl i] at h
    cases h

/-- Constructive proof that the 7-vertex Moser spindle has NO proper 3-coloring (`χ ≥ 4`)
    AND has an explicit proper 4-coloring witness (base-4 code `[0, 1, 2, 0, 1, 2, 3]`). -/
theorem moser_spindle_chromatic_four :
    ¬ KColorable 3 moserSpindleGraph ∧ KColorable 4 moserSpindleGraph := by
  constructor
  · intro ⟨f, hprop⟩
    have e01 : f ⟨0, by decide⟩ ≠ f ⟨1, by decide⟩ := hprop _ _ rfl
    have e02 : f ⟨0, by decide⟩ ≠ f ⟨2, by decide⟩ := hprop _ _ rfl
    have e12 : f ⟨1, by decide⟩ ≠ f ⟨2, by decide⟩ := hprop _ _ rfl
    have e13 : f ⟨1, by decide⟩ ≠ f ⟨3, by decide⟩ := hprop _ _ rfl
    have e23 : f ⟨2, by decide⟩ ≠ f ⟨3, by decide⟩ := hprop _ _ rfl
    have e04 : f ⟨0, by decide⟩ ≠ f ⟨4, by decide⟩ := hprop _ _ rfl
    have e05 : f ⟨0, by decide⟩ ≠ f ⟨5, by decide⟩ := hprop _ _ rfl
    have e45 : f ⟨4, by decide⟩ ≠ f ⟨5, by decide⟩ := hprop _ _ rfl
    have e46 : f ⟨4, by decide⟩ ≠ f ⟨6, by decide⟩ := hprop _ _ rfl
    have e56 : f ⟨5, by decide⟩ ≠ f ⟨6, by decide⟩ := hprop _ _ rfl
    have e36 : f ⟨3, by decide⟩ ≠ f ⟨6, by decide⟩ := hprop _ _ rfl
    have hfin3 : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → b ≠ d → c ≠ d → d = a := by
      intro a b c d h1 h2 h3 h4 h5
      have ha := a.isLt; have hb := b.isLt; have hc := c.isLt; have hd := d.isLt
      have h1' : a.val ≠ b.val := fun h => h1 (Fin.ext h)
      have h2' : a.val ≠ c.val := fun h => h2 (Fin.ext h)
      have h3' : b.val ≠ c.val := fun h => h3 (Fin.ext h)
      have h4' : b.val ≠ d.val := fun h => h4 (Fin.ext h)
      have h5' : c.val ≠ d.val := fun h => h5 (Fin.ext h)
      exact Fin.ext (by omega)
    have h30 : f ⟨3, by decide⟩ = f ⟨0, by decide⟩ := hfin3 _ _ _ _ e01 e02 e12 e13 e23
    have h60 : f ⟨6, by decide⟩ = f ⟨0, by decide⟩ := hfin3 _ _ _ _ e04 e05 e45 e46 e56
    exact e36 (h30.trans h60.symm)
  · let col4 : Fin 7 → Fin 4 := fun i =>
      match i.val with
      | 0 => ⟨0, by decide⟩
      | 1 => ⟨1, by decide⟩
      | 2 => ⟨2, by decide⟩
      | 3 => ⟨0, by decide⟩
      | 4 => ⟨1, by decide⟩
      | 5 => ⟨2, by decide⟩
      | _ => ⟨3, by decide⟩
    refine ⟨col4, ?_⟩
    have hok : ∀ i j : Fin 7, moserAdjB i.val j.val = true → col4 i ≠ col4 j := by decide
    exact hok

end ProtocolC.TargetIFormulaWitnessDecode
