/-
  Protocol C — Constructive Exact Rational Interval Arithmetic, 2D Sign Certification,
  Radical Enclosures (`√2, √3, √5, √11, √15`), & Alternating Taylor Bracket Bounds
  ====================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` ONLY — ZERO Mathlib, ZERO external imports,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

  Formally establishes the constructive rational interval & certification engine used in `R2`
  positive-chord orientation checks and `E8` finite-arithmetic transfer:
    1. **Exact Constructive Rationals (`RatQ`) & Ordered Field Algebra**:
       - `RatQ := (num : Int, den : Nat, den_pos : 0 < den)` with `qEq`, `qLe`, `qLt`, `qAdd`,
         `qNeg`, `qSub`, `qMul`, `qAbs`, `qMin`, `qMax`.
       - Full preorder, totality, ring axioms (`qEq`), additive/multiplicative monotonicity
         (for both nonneg and nonpos factors), and exact sign characterizations.
    2. **Verified Sound Rational Interval Arithmetic (`RatInterval`)**:
       - `iConst`, `iAdd`, `iNeg`, `iSub`, exact 4-corner `iMul`, tight nonneg `iSq`, `iWidth`,
         `iContainsZero`.
       - Soundness theorems `inInterval_const`, `inInterval_add`, `inInterval_neg`,
         `inInterval_sub`, `inInterval_mul`, `inInterval_sq`, `iWidth_add`, `iWidth_sub`,
         `iPositive_implies_gt_zero`, `iNegative_implies_lt_zero`.
    3. **2D Rational-Interval Determinant, Dot-Product & Margin Certification (`R2` / `E8`)**:
       - `Vec2Q`, `Vec2I`, `det2`/`det2I`, `dot2`/`dot2I`, `sqNorm2`/`sqNorm2I`.
       - `det2I_sound`, `dot2I_sound`, `sqNorm2I_sound`, `det2I_certifies_nonzero`,
         `dot2I_certifies_margin`, `dot2I_certifies_abs_margin`.
    4. **Radical Enclosures (`√2, √3, √5, √11, √15`) & Alternating Taylor Brackets (`sin`/`cos`/`arcsin`)**:
       - Kernel-verified `10⁻⁸`-width (≤ `10⁻⁷`) exact enclosures for `√2, √3, √5, √11, √15`.
       - Exact alternating-series bracket theorem (`altSum_even_antitone`, `altSum_odd_monotone`,
         `altSum_odd_le_even`, `altSum_gap_even_odd`, `altBracket_nested`), instantiated to
         `cosTaylor` and `sinTaylor` on `[0, 1]`, plus monotone/tail-bounded `arcsinTaylor`!
-/

namespace ProtocolC.RationalIntervalArithmetic

/-! ## Section 1: Exact Constructive Rationals (`RatQ`) & Ordered Field Algebra -/

/-- Constructive integer cancellation helpers (pure `Init`, zero `Classical.choice`). -/
private theorem int_mul_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | negSucc _ => omega
  | ofNat m =>
      cases b with
      | negSucc _ => omega
      | ofNat n =>
          have hm : 0 < m := Int.ofNat_lt.mp ha
          have hn : 0 < n := Int.ofNat_lt.mp hb
          exact Int.ofNat_lt.mpr (Nat.mul_pos hm hn)

private theorem int_le_of_mul_le_mul_right {a b d : Int} (hd : 0 < d) (h : a * d ≤ b * d) :
    a ≤ b := by
  cases hdiff : b - a with
  | ofNat k =>
      have hk : (0 : Int) ≤ Int.ofNat k := Int.natCast_nonneg k
      rw [← hdiff] at hk
      omega
  | negSucc k =>
      exfalso
      have hba : (b - a) * d = b * d - a * d := Int.sub_mul b a d
      have hpos : 0 < ((k + 1 : Nat) : Int) * d := int_mul_pos_of_pos (by omega) hd
      have hneg : Int.negSucc k * d = -(((k + 1 : Nat) : Int) * d) := by
        have h1 : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [h1, Int.neg_mul]
      rw [hdiff, hneg] at hba
      omega

private theorem int_lt_of_mul_lt_mul_right {a b d : Int} (hd : 0 < d) (h : a * d < b * d) :
    a < b := by
  cases hdiff : b - a with
  | ofNat k =>
      cases k with
      | zero =>
          have heq : a = b := by
            have h0 : b - a = 0 := hdiff
            omega
          rw [heq] at h
          omega
      | succ j =>
          have hpos : (0 : Int) < Int.ofNat (j + 1) := Int.ofNat_lt.mpr (Nat.succ_pos j)
          rw [← hdiff] at hpos
          omega
  | negSucc k =>
      exfalso
      have hba : (b - a) * d = b * d - a * d := Int.sub_mul b a d
      have hpos : 0 < ((k + 1 : Nat) : Int) * d := int_mul_pos_of_pos (by omega) hd
      have hneg : Int.negSucc k * d = -(((k + 1 : Nat) : Int) * d) := by
        have h1 : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [h1, Int.neg_mul]
      rw [hdiff, hneg] at hba
      omega

private theorem int_eq_of_mul_eq_mul_right {a b d : Int} (hd : 0 < d) (h : a * d = b * d) :
    a = b := by
  have h1 : a ≤ b := int_le_of_mul_le_mul_right hd (by omega)
  have h2 : b ≤ a := int_le_of_mul_le_mul_right hd (by omega)
  omega

private theorem int_mul_le_mul_of_nonpos_left {a b c : Int} (hc : c ≤ 0) (hab : a ≤ b) :
    c * b ≤ c * a := by
  have hnc : 0 ≤ -c := by omega
  have h1 : (-c) * a ≤ (-c) * b := Int.mul_le_mul_of_nonneg_left hab hnc
  rw [Int.neg_mul, Int.neg_mul] at h1
  omega

private theorem int_mul_le_mul_of_nonpos_right {a b c : Int} (hc : c ≤ 0) (hab : a ≤ b) :
    b * c ≤ a * c := by
  rw [Int.mul_comm b c, Int.mul_comm a c]
  exact int_mul_le_mul_of_nonpos_left hc hab

private theorem int_mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat n =>
      exact Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg n)
  | negSucc n =>
      have h1 : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
      rw [h1, Int.neg_mul_neg]
      exact Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

/-- Exact constructive rational `num / den` with strictly positive natural denominator. -/
structure RatQ where
  num     : Int
  den     : Nat
  den_pos : 0 < den
  deriving DecidableEq, Repr

theorem RatQ.den_int_pos (q : RatQ) : (0 : Int) < (q.den : Int) :=
  Int.ofNat_lt.mpr q.den_pos

theorem RatQ.den_int_nonneg (q : RatQ) : (0 : Int) ≤ (q.den : Int) :=
  Int.natCast_nonneg q.den

def qZero : RatQ := ⟨0, 1, by decide⟩
def qOne  : RatQ := ⟨1, 1, by decide⟩
def ofNat (n : Nat) : RatQ := ⟨(n : Int), 1, by decide⟩
def ofInt (z : Int) : RatQ := ⟨z, 1, by decide⟩

/-- Semantic rational equality `a.num * b.den = b.num * a.den`. -/
def qEq (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

/-- Semantic rational ordering `a.num * b.den ≤ b.num * a.den`. -/
def qLe (a b : RatQ) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

/-- Semantic strict rational ordering `a.num * b.den < b.num * a.den`. -/
def qLt (a b : RatQ) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

instance (a b : RatQ) : Decidable (qEq a b) := inferInstanceAs (Decidable (_ = _))
instance (a b : RatQ) : Decidable (qLe a b) := inferInstanceAs (Decidable (_ ≤ _))
instance (a b : RatQ) : Decidable (qLt a b) := inferInstanceAs (Decidable (_ < _))

def qAdd (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qNeg (a : RatQ) : RatQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def qSub (a b : RatQ) : RatQ :=
  qAdd a (qNeg b)

def qMul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qAbs (a : RatQ) : RatQ :=
  ⟨if 0 ≤ a.num then a.num else -a.num, a.den, a.den_pos⟩

def qMin (a b : RatQ) : RatQ :=
  if qLe a b then a else b

def qMax (a b : RatQ) : RatQ :=
  if qLe a b then b else a

/-! ### Exact Order, Sign, & Equivalence Laws for `RatQ` -/

theorem qEq_refl (a : RatQ) : qEq a a := rfl

theorem qEq_symm {a b : RatQ} (h : qEq a b) : qEq b a := h.symm

theorem qEq_trans {a b c : RatQ} (hab : qEq a b) (hbc : qEq b c) : qEq a c := by
  unfold qEq at hab hbc ⊢
  apply int_eq_of_mul_eq_mul_right b.den_int_pos
  calc a.num * (c.den : Int) * (b.den : Int)
      = (a.num * (b.den : Int)) * (c.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
    _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
    _ = (b.num * (c.den : Int)) * (a.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
    _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [hbc]
    _ = c.num * (a.den : Int) * (b.den : Int) := by
          rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]

theorem qLe_refl (a : RatQ) : qLe a a := Int.le_refl _

theorem qLe_antisymm {a b : RatQ} (hab : qLe a b) (hba : qLe b a) : qEq a b := by
  unfold qLe at hab hba
  unfold qEq
  omega

theorem qLe_trans {a b c : RatQ} (hab : qLe a b) (hbc : qLe b c) : qLe a c := by
  unfold qLe at hab hbc ⊢
  apply int_le_of_mul_le_mul_right b.den_int_pos
  have h1 : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab c.den_int_nonneg
  have h2 : (b.num * (c.den : Int)) * (a.den : Int) ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc a.den_int_nonneg
  have r1 : a.num * (c.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have r2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have r3 : (c.num * (b.den : Int)) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [r1, ← r3]
  rw [r2] at h1
  exact Int.le_trans h1 h2

theorem qLe_total (a b : RatQ) : qLe a b ∨ qLe b a :=
  Int.le_total _ _

theorem qLe_of_qLt {a b : RatQ} (h : qLt a b) : qLe a b := by
  unfold qLt at h; unfold qLe; omega

theorem qLe_of_qEq {a b : RatQ} (h : qEq a b) : qLe a b := by
  unfold qEq at h; unfold qLe; omega

theorem qLt_of_qLt_of_qLe {a b c : RatQ} (hab : qLt a b) (hbc : qLe b c) : qLt a c := by
  unfold qLt at hab ⊢; unfold qLe at hbc
  apply int_lt_of_mul_lt_mul_right b.den_int_pos
  have h1 : (a.num * (b.den : Int)) * (c.den : Int) < (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_lt_mul_of_pos_right hab c.den_int_pos
  have h2 : (b.num * (c.den : Int)) * (a.den : Int) ≤ (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hbc a.den_int_nonneg
  have r1 : a.num * (c.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have r2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have r3 : (c.num * (b.den : Int)) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [r1, ← r3]
  rw [r2] at h1
  omega

theorem qLt_of_qLe_of_qLt {a b c : RatQ} (hab : qLe a b) (hbc : qLt b c) : qLt a c := by
  unfold qLe at hab; unfold qLt at hbc ⊢
  apply int_lt_of_mul_lt_mul_right b.den_int_pos
  have h1 : (a.num * (b.den : Int)) * (c.den : Int) ≤ (b.num * (a.den : Int)) * (c.den : Int) :=
    Int.mul_le_mul_of_nonneg_right hab c.den_int_nonneg
  have h2 : (b.num * (c.den : Int)) * (a.den : Int) < (c.num * (b.den : Int)) * (a.den : Int) :=
    Int.mul_lt_mul_of_pos_right hbc a.den_int_pos
  have r1 : a.num * (c.den : Int) * (b.den : Int) = (a.num * (b.den : Int)) * (c.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc]
  have r2 : (b.num * (a.den : Int)) * (c.den : Int) = (b.num * (c.den : Int)) * (a.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc]
  have r3 : (c.num * (b.den : Int)) * (a.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    rw [Int.mul_assoc, Int.mul_comm (b.den : Int) (a.den : Int), ← Int.mul_assoc]
  rw [r1, ← r3]
  rw [r2] at h1
  omega

theorem qNe_of_qLt {a b : RatQ} (h : qLt a b) : ¬ qEq a b := by
  unfold qLt at h; unfold qEq; omega

theorem qNe_of_qGt {a b : RatQ} (h : qLt b a) : ¬ qEq a b := by
  unfold qLt at h; unfold qEq; omega

theorem qEq_qZero_iff (a : RatQ) : qEq a qZero ↔ a.num = 0 := by
  unfold qEq qZero; simp

theorem qZero_le_iff (a : RatQ) : qLe qZero a ↔ 0 ≤ a.num := by
  unfold qLe qZero; simp

theorem qLe_qZero_iff (a : RatQ) : qLe a qZero ↔ a.num ≤ 0 := by
  unfold qLe qZero; simp

theorem qZero_lt_iff (a : RatQ) : qLt qZero a ↔ 0 < a.num := by
  unfold qLt qZero; simp

theorem qLt_qZero_iff (a : RatQ) : qLt a qZero ↔ a.num < 0 := by
  unfold qLt qZero; simp

/-! ### `qMin` / `qMax` Lattice Lemmas -/

theorem qMin_le_left (a b : RatQ) : qLe (qMin a b) a := by
  unfold qMin
  split
  · exact qLe_refl a
  · rename_i hnot
    rcases qLe_total a b with h | h
    · exact False.elim (hnot h)
    · exact h

theorem qMin_le_right (a b : RatQ) : qLe (qMin a b) b := by
  unfold qMin
  split
  · assumption
  · exact qLe_refl b

theorem le_qMin {x a b : RatQ} (ha : qLe x a) (hb : qLe x b) : qLe x (qMin a b) := by
  unfold qMin
  split
  · exact ha
  · exact hb

theorem le_qMax_left (a b : RatQ) : qLe a (qMax a b) := by
  unfold qMax
  split
  · assumption
  · exact qLe_refl a

theorem le_qMax_right (a b : RatQ) : qLe b (qMax a b) := by
  unfold qMax
  split
  · exact qLe_refl b
  · rename_i hnot
    rcases qLe_total a b with h | h
    · exact False.elim (hnot h)
    · exact h

theorem qMax_le {a b x : RatQ} (ha : qLe a x) (hb : qLe b x) : qLe (qMax a b) x := by
  unfold qMax
  split
  · exact hb
  · exact ha

/-! ### Exact Ring Laws & Order Monotonicity for `RatQ` -/

theorem qAdd_comm (a b : RatQ) : qEq (qAdd a b) (qAdd b a) := by
  unfold qEq qAdd
  simp only [Int.natCast_mul]
  rw [Int.add_comm (a.num * (b.den : Int)), Int.mul_comm (b.den : Int) (a.den : Int)]

theorem qAdd_assoc (a b c : RatQ) : qEq (qAdd (qAdd a b) c) (qAdd a (qAdd b c)) := by
  unfold qEq qAdd
  simp only [Int.natCast_mul]
  have hden : ((a.den : Int) * (b.den : Int)) * (c.den : Int) =
      (a.den : Int) * ((b.den : Int) * (c.den : Int)) := Int.mul_assoc _ _ _
  have hnum :
      (a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) +
        c.num * ((a.den : Int) * (b.den : Int)) =
      a.num * ((b.den : Int) * (c.den : Int)) +
        (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) := by
    simp only [Int.add_mul]
    have t1 : a.num * (b.den : Int) * (c.den : Int) = a.num * ((b.den : Int) * (c.den : Int)) :=
      Int.mul_assoc _ _ _
    have t2 : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by
      rw [Int.mul_assoc b.num, Int.mul_comm (a.den : Int) (c.den : Int), ← Int.mul_assoc b.num]
    have t3 : c.num * ((a.den : Int) * (b.den : Int)) = c.num * (b.den : Int) * (a.den : Int) := by
      rw [Int.mul_comm (a.den : Int) (b.den : Int), ← Int.mul_assoc c.num]
    rw [t1, t2, t3, Int.add_assoc]
  rw [hnum, hden]

theorem qAdd_zero (a : RatQ) : qEq (qAdd a qZero) a := by
  unfold qEq qAdd qZero
  simp

theorem qAdd_neg_self (a : RatQ) : qEq (qAdd a (qNeg a)) qZero := by
  unfold qEq qAdd qNeg qZero
  simp only [Int.natCast_mul, Int.neg_mul, Int.zero_mul]
  omega

theorem qAdd_congr_right {s a b : RatQ} (h : qEq a b) : qEq (qAdd s a) (qAdd s b) := by
  unfold qEq at h ⊢
  unfold qAdd
  simp only [Int.natCast_mul, Int.add_mul]
  have e1 : s.num * (a.den : Int) * ((s.den : Int) * (b.den : Int)) =
      s.num * (b.den : Int) * ((s.den : Int) * (a.den : Int)) := by
    rw [Int.mul_assoc s.num, Int.mul_assoc s.num]
    congr 1
    rw [Int.mul_left_comm (a.den : Int) (s.den : Int),
      Int.mul_comm (a.den : Int) (b.den : Int),
      ← Int.mul_left_comm (b.den : Int) (s.den : Int)]
  have e2 : a.num * (s.den : Int) * ((s.den : Int) * (b.den : Int)) =
      (a.num * (b.den : Int)) * ((s.den : Int) * (s.den : Int)) := by
    rw [Int.mul_assoc a.num, Int.mul_comm (s.den : Int) ((s.den : Int) * (b.den : Int)),
      Int.mul_assoc (s.den : Int), Int.mul_comm (b.den : Int) (s.den : Int),
      ← Int.mul_assoc (s.den : Int), Int.mul_comm ((s.den : Int) * (s.den : Int)) (b.den : Int),
      ← Int.mul_assoc a.num]
  have e3 : b.num * (s.den : Int) * ((s.den : Int) * (a.den : Int)) =
      (b.num * (a.den : Int)) * ((s.den : Int) * (s.den : Int)) := by
    rw [Int.mul_assoc b.num, Int.mul_comm (s.den : Int) ((s.den : Int) * (a.den : Int)),
      Int.mul_assoc (s.den : Int), Int.mul_comm (a.den : Int) (s.den : Int),
      ← Int.mul_assoc (s.den : Int), Int.mul_comm ((s.den : Int) * (s.den : Int)) (a.den : Int),
      ← Int.mul_assoc b.num]
  rw [e1, e2, e3, h]

theorem qSub_self (a : RatQ) : qEq (qSub a a) qZero :=
  qAdd_neg_self a

theorem qNeg_neg (a : RatQ) : qNeg (qNeg a) = a := by
  cases a with
  | mk num den hpos =>
      simp only [qNeg, Int.neg_neg]

theorem qMul_comm (a b : RatQ) : qEq (qMul a b) (qMul b a) := by
  unfold qEq qMul
  simp only [Int.natCast_mul]
  rw [Int.mul_comm a.num b.num, Int.mul_comm (b.den : Int) (a.den : Int)]

theorem qMul_assoc (a b c : RatQ) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  unfold qEq qMul
  simp only [Int.natCast_mul]
  rw [Int.mul_assoc a.num b.num c.num, Int.mul_assoc (a.den : Int) (b.den : Int) (c.den : Int)]

theorem qMul_one (a : RatQ) : qEq (qMul a qOne) a := by
  unfold qEq qMul qOne
  simp

theorem qMul_zero (a : RatQ) : qEq (qMul a qZero) qZero := by
  unfold qEq qMul qZero
  simp

theorem qAdd_le_add {a b c d : RatQ} (hab : qLe a b) (hcd : qLe c d) :
    qLe (qAdd a c) (qAdd b d) := by
  unfold qLe at hab hcd ⊢
  unfold qAdd
  simp only [Int.natCast_mul, Int.add_mul]
  have h1 : (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) ≤
      (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hab (Int.mul_nonneg c.den_int_nonneg d.den_int_nonneg)
  have h2 : (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) ≤
      (d.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int)) :=
    Int.mul_le_mul_of_nonneg_right hcd (Int.mul_nonneg a.den_int_nonneg b.den_int_nonneg)
  have e1 : a.num * (c.den : Int) * ((b.den : Int) * (d.den : Int)) =
      (a.num * (b.den : Int)) * ((c.den : Int) * (d.den : Int)) := by
    rw [Int.mul_assoc a.num, Int.mul_left_comm (c.den : Int) (b.den : Int), ← Int.mul_assoc a.num]
  have e2 : b.num * (d.den : Int) * ((a.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int)) * ((c.den : Int) * (d.den : Int)) := by
    rw [Int.mul_assoc b.num, Int.mul_left_comm (d.den : Int) (a.den : Int),
      Int.mul_comm (d.den : Int) (c.den : Int), ← Int.mul_assoc b.num]
  have e3 : c.num * (a.den : Int) * ((b.den : Int) * (d.den : Int)) =
      (c.num * (d.den : Int)) * ((a.den : Int) * (b.den : Int)) := by
    rw [Int.mul_assoc c.num, Int.mul_comm (b.den : Int) (d.den : Int),
      Int.mul_left_comm (a.den : Int) (d.den : Int), ← Int.mul_assoc c.num]
  have e4 : d.num * (c.den : Int) * ((a.den : Int) * (b.den : Int)) =
      d.num * (b.den : Int) * ((a.den : Int) * (c.den : Int)) := by
    rw [Int.mul_assoc d.num, Int.mul_comm (a.den : Int) (b.den : Int),
      Int.mul_left_comm (c.den : Int) (b.den : Int),
      Int.mul_comm (c.den : Int) (a.den : Int), ← Int.mul_assoc d.num]
  rw [e1, e2, e3, ← e4]
  omega

theorem qNeg_le_neg {a b : RatQ} (h : qLe a b) : qLe (qNeg b) (qNeg a) := by
  unfold qLe at h ⊢
  unfold qNeg
  simp only [Int.neg_mul]
  omega

theorem qSub_le_sub {a b c d : RatQ} (hab : qLe a b) (hcd : qLe c d) :
    qLe (qSub a d) (qSub b c) :=
  qAdd_le_add hab (qNeg_le_neg hcd)

theorem qMul_le_mul_of_nonneg_left {a b c : RatQ} (hc : qLe qZero c) (hab : qLe a b) :
    qLe (qMul c a) (qMul c b) := by
  have hc0 : 0 ≤ c.num := (qZero_le_iff c).mp hc
  unfold qLe at hab ⊢
  unfold qMul
  simp only [Int.natCast_mul]
  have h1 : (c.num * (c.den : Int)) * (a.num * (b.den : Int)) ≤
      (c.num * (c.den : Int)) * (b.num * (a.den : Int)) :=
    Int.mul_le_mul_of_nonneg_left hab (Int.mul_nonneg hc0 c.den_int_nonneg)
  have e1 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
      (c.num * (c.den : Int)) * (a.num * (b.den : Int)) := by
    rw [Int.mul_assoc c.num, Int.mul_left_comm a.num (c.den : Int), ← Int.mul_assoc c.num]
  have e2 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
      (c.num * (c.den : Int)) * (b.num * (a.den : Int)) := by
    rw [Int.mul_assoc c.num, Int.mul_left_comm b.num (c.den : Int), ← Int.mul_assoc c.num]
  rw [e1, e2]
  exact h1

theorem qMul_le_mul_of_nonneg_right {a b c : RatQ} (hc : qLe qZero c) (hab : qLe a b) :
    qLe (qMul a c) (qMul b c) :=
  qLe_trans (qLe_of_qEq (qMul_comm a c))
    (qLe_trans (qMul_le_mul_of_nonneg_left hc hab) (qLe_of_qEq (qMul_comm c b)))

theorem qMul_le_mul_of_nonpos_left {a b c : RatQ} (hc : qLe c qZero) (hab : qLe a b) :
    qLe (qMul c b) (qMul c a) := by
  have hc0 : c.num ≤ 0 := (qLe_qZero_iff c).mp hc
  unfold qLe at hab ⊢
  unfold qMul
  simp only [Int.natCast_mul]
  have hcc : c.num * (c.den : Int) ≤ 0 := by
    have h := int_mul_le_mul_of_nonpos_left hc0 c.den_int_nonneg
    simpa using h
  have h1 : (c.num * (c.den : Int)) * (b.num * (a.den : Int)) ≤
      (c.num * (c.den : Int)) * (a.num * (b.den : Int)) :=
    int_mul_le_mul_of_nonpos_left hcc hab
  have e1 : c.num * b.num * ((c.den : Int) * (a.den : Int)) =
      (c.num * (c.den : Int)) * (b.num * (a.den : Int)) := by
    rw [Int.mul_assoc c.num, Int.mul_left_comm b.num (c.den : Int), ← Int.mul_assoc c.num]
  have e2 : c.num * a.num * ((c.den : Int) * (b.den : Int)) =
      (c.num * (c.den : Int)) * (a.num * (b.den : Int)) := by
    rw [Int.mul_assoc c.num, Int.mul_left_comm a.num (c.den : Int), ← Int.mul_assoc c.num]
  rw [e1, e2]
  exact h1

theorem qMul_le_mul_of_nonpos_right {a b c : RatQ} (hc : qLe c qZero) (hab : qLe a b) :
    qLe (qMul b c) (qMul a c) :=
  qLe_trans (qLe_of_qEq (qMul_comm b c))
    (qLe_trans (qMul_le_mul_of_nonpos_left hc hab) (qLe_of_qEq (qMul_comm c a)))

theorem qZero_le_mul_self (a : RatQ) : qLe qZero (qMul a a) := by
  rw [qZero_le_iff]
  exact int_mul_self_nonneg a.num

theorem qZero_le_qAbs (a : RatQ) : qLe qZero (qAbs a) := by
  rw [qZero_le_iff]
  unfold qAbs
  dsimp only
  split <;> omega

theorem qLe_qAbs (a : RatQ) : qLe a (qAbs a) := by
  unfold qLe qAbs
  dsimp only
  split
  · exact Int.le_refl _
  · rename_i hneg
    have h1 : a.num ≤ -a.num := by omega
    exact Int.mul_le_mul_of_nonneg_right h1 a.den_int_nonneg

theorem qNeg_le_qAbs (a : RatQ) : qLe (qNeg a) (qAbs a) := by
  unfold qLe qNeg qAbs
  dsimp only
  split
  · rename_i hnn
    have h1 : -a.num ≤ a.num := by omega
    exact Int.mul_le_mul_of_nonneg_right h1 a.den_int_nonneg
  · exact Int.le_refl _

/-! ## Section 2: Verified Sound Rational Interval Arithmetic (`RatInterval`) -/

/-- Exact closed rational interval `[lo, hi]` with certified `lo ≤ hi`. -/
structure RatInterval where
  lo    : RatQ
  hi    : RatQ
  valid : qLe lo hi

/-- Interval membership `I.lo ≤ q ≤ I.hi`. -/
def InInterval (q : RatQ) (I : RatInterval) : Prop :=
  qLe I.lo q ∧ qLe q I.hi

def iConst (q : RatQ) : RatInterval :=
  ⟨q, q, qLe_refl q⟩

def iAdd (I J : RatInterval) : RatInterval :=
  ⟨qAdd I.lo J.lo, qAdd I.hi J.hi, qAdd_le_add I.valid J.valid⟩

def iNeg (I : RatInterval) : RatInterval :=
  ⟨qNeg I.hi, qNeg I.lo, qNeg_le_neg I.valid⟩

def iSub (I J : RatInterval) : RatInterval :=
  iAdd I (iNeg J)

def iMin4 (a b c d : RatQ) : RatQ :=
  qMin (qMin a b) (qMin c d)

def iMax4 (a b c d : RatQ) : RatQ :=
  qMax (qMax a b) (qMax c d)

private theorem iMin4_le_1 (a b c d : RatQ) : qLe (iMin4 a b c d) a :=
  qLe_trans (qMin_le_left _ _) (qMin_le_left _ _)

private theorem iMin4_le_2 (a b c d : RatQ) : qLe (iMin4 a b c d) b :=
  qLe_trans (qMin_le_left _ _) (qMin_le_right _ _)

private theorem iMin4_le_3 (a b c d : RatQ) : qLe (iMin4 a b c d) c :=
  qLe_trans (qMin_le_right _ _) (qMin_le_left _ _)

private theorem iMin4_le_4 (a b c d : RatQ) : qLe (iMin4 a b c d) d :=
  qLe_trans (qMin_le_right _ _) (qMin_le_right _ _)

private theorem le_iMax4_1 (a b c d : RatQ) : qLe a (iMax4 a b c d) :=
  qLe_trans (le_qMax_left _ _) (le_qMax_left _ _)

private theorem le_iMax4_2 (a b c d : RatQ) : qLe b (iMax4 a b c d) :=
  qLe_trans (le_qMax_right _ _) (le_qMax_left _ _)

private theorem le_iMax4_3 (a b c d : RatQ) : qLe c (iMax4 a b c d) :=
  qLe_trans (le_qMax_left _ _) (le_qMax_right _ _)

private theorem le_iMax4_4 (a b c d : RatQ) : qLe d (iMax4 a b c d) :=
  qLe_trans (le_qMax_right _ _) (le_qMax_right _ _)

/-- Exact 4-corner interval multiplication. -/
def iMul (I J : RatInterval) : RatInterval :=
  let c1 := qMul I.lo J.lo
  let c2 := qMul I.lo J.hi
  let c3 := qMul I.hi J.lo
  let c4 := qMul I.hi J.hi
  ⟨iMin4 c1 c2 c3 c4, iMax4 c1 c2 c3 c4, qLe_trans (iMin4_le_1 c1 c2 c3 c4) (le_iMax4_1 c1 c2 c3 c4)⟩

/-- Tight nonneg interval squaring (`[lo², hi²]` if `0 ≤ lo`, `[hi², lo²]` if `hi ≤ 0`, else `[0, max(lo², hi²)]`). -/
def iSq (I : RatInterval) : RatInterval :=
  if hlo : qLe qZero I.lo then
    ⟨qMul I.lo I.lo, qMul I.hi I.hi,
      qLe_trans (qMul_le_mul_of_nonneg_left hlo I.valid)
        (qMul_le_mul_of_nonneg_right (qLe_trans hlo I.valid) I.valid)⟩
  else if hhi : qLe I.hi qZero then
    ⟨qMul I.hi I.hi, qMul I.lo I.lo,
      qLe_trans (qMul_le_mul_of_nonpos_left hhi I.valid)
        (qMul_le_mul_of_nonpos_right (qLe_trans I.valid hhi) I.valid)⟩
  else
    ⟨qZero, qMax (qMul I.lo I.lo) (qMul I.hi I.hi),
      qLe_trans (qZero_le_mul_self I.lo) (le_qMax_left _ _)⟩

/-- Exact interval width `hi - lo`. -/
def iWidth (I : RatInterval) : RatQ :=
  qSub I.hi I.lo

/-- Whether `0 ∈ I`. -/
def iContainsZero (I : RatInterval) : Prop :=
  InInterval qZero I

/-! ### Interval Soundness & Width Theorems -/

theorem inInterval_const (q : RatQ) : InInterval q (iConst q) :=
  ⟨qLe_refl q, qLe_refl q⟩

theorem inInterval_add {x y : RatQ} {I J : RatInterval}
    (hx : InInterval x I) (hy : InInterval y J) :
    InInterval (qAdd x y) (iAdd I J) :=
  ⟨qAdd_le_add hx.1 hy.1, qAdd_le_add hx.2 hy.2⟩

theorem inInterval_neg {x : RatQ} {I : RatInterval} (hx : InInterval x I) :
    InInterval (qNeg x) (iNeg I) :=
  ⟨qNeg_le_neg hx.2, qNeg_le_neg hx.1⟩

theorem inInterval_sub {x y : RatQ} {I J : RatInterval}
    (hx : InInterval x I) (hy : InInterval y J) :
    InInterval (qSub x y) (iSub I J) :=
  inInterval_add hx (inInterval_neg hy)

/-- Helper: multiplying a fixed `c` by `y ∈ [lo, hi]` lies between `c * lo` and `c * hi`. -/
private theorem qMul_between_left (c : RatQ) {y lo hi : RatQ} (hlo : qLe lo y) (hhi : qLe y hi) :
    qLe (qMin (qMul c lo) (qMul c hi)) (qMul c y) ∧
    qLe (qMul c y) (qMax (qMul c lo) (qMul c hi)) := by
  rcases qLe_total qZero c with hnn | hnp
  · exact ⟨qLe_trans (qMin_le_left _ _) (qMul_le_mul_of_nonneg_left hnn hlo),
      qLe_trans (qMul_le_mul_of_nonneg_left hnn hhi) (le_qMax_right _ _)⟩
  · exact ⟨qLe_trans (qMin_le_right _ _) (qMul_le_mul_of_nonpos_left hnp hhi),
      qLe_trans (qMul_le_mul_of_nonpos_left hnp hlo) (le_qMax_left _ _)⟩

/-- Helper: multiplying `x ∈ [lo, hi]` by a fixed `c` lies between `lo * c` and `hi * c`. -/
private theorem qMul_between_right (c : RatQ) {x lo hi : RatQ} (hlo : qLe lo x) (hhi : qLe x hi) :
    qLe (qMin (qMul lo c) (qMul hi c)) (qMul x c) ∧
    qLe (qMul x c) (qMax (qMul lo c) (qMul hi c)) := by
  rcases qLe_total qZero c with hnn | hnp
  · exact ⟨qLe_trans (qMin_le_left _ _) (qMul_le_mul_of_nonneg_right hnn hlo),
      qLe_trans (qMul_le_mul_of_nonneg_right hnn hhi) (le_qMax_right _ _)⟩
  · exact ⟨qLe_trans (qMin_le_right _ _) (qMul_le_mul_of_nonpos_right hnp hhi),
      qLe_trans (qMul_le_mul_of_nonpos_right hnp hlo) (le_qMax_left _ _)⟩

/-- **Exact 4-Corner Interval Multiplication Soundness (`inInterval_mul`)**. -/
theorem inInterval_mul {x y : RatQ} {I J : RatInterval}
    (hx : InInterval x I) (hy : InInterval y J) :
    InInterval (qMul x y) (iMul I J) := by
  have hxy := qMul_between_right y hx.1 hx.2
  have hlo := qMul_between_left I.lo hy.1 hy.2
  have hhi := qMul_between_left I.hi hy.1 hy.2
  unfold iMul InInterval
  dsimp only
  constructor
  · have hlo_min : qLe (iMin4 (qMul I.lo J.lo) (qMul I.lo J.hi) (qMul I.hi J.lo) (qMul I.hi J.hi))
        (qMul I.lo y) :=
      qLe_trans (le_qMin (iMin4_le_1 _ _ _ _) (iMin4_le_2 _ _ _ _)) hlo.1
    have hhi_min : qLe (iMin4 (qMul I.lo J.lo) (qMul I.lo J.hi) (qMul I.hi J.lo) (qMul I.hi J.hi))
        (qMul I.hi y) :=
      qLe_trans (le_qMin (iMin4_le_3 _ _ _ _) (iMin4_le_4 _ _ _ _)) hhi.1
    exact qLe_trans (le_qMin hlo_min hhi_min) hxy.1
  · have hlo_max : qLe (qMul I.lo y)
        (iMax4 (qMul I.lo J.lo) (qMul I.lo J.hi) (qMul I.hi J.lo) (qMul I.hi J.hi)) :=
      qLe_trans hlo.2 (qMax_le (le_iMax4_1 _ _ _ _) (le_iMax4_2 _ _ _ _))
    have hhi_max : qLe (qMul I.hi y)
        (iMax4 (qMul I.lo J.lo) (qMul I.lo J.hi) (qMul I.hi J.lo) (qMul I.hi J.hi)) :=
      qLe_trans hhi.2 (qMax_le (le_iMax4_3 _ _ _ _) (le_iMax4_4 _ _ _ _))
    exact qLe_trans hxy.2 (qMax_le hlo_max hhi_max)

/-- **Exact Tight Squaring Soundness (`inInterval_sq`)**. -/
theorem inInterval_sq {x : RatQ} {I : RatInterval} (hx : InInterval x I) :
    InInterval (qMul x x) (iSq I) := by
  unfold iSq InInterval
  split
  · rename_i hlo
    have hx0 : qLe qZero x := qLe_trans hlo hx.1
    have hhi0 : qLe qZero I.hi := qLe_trans hx0 hx.2
    exact ⟨qLe_trans (qMul_le_mul_of_nonneg_left hlo hx.1) (qMul_le_mul_of_nonneg_right hx0 hx.1),
      qLe_trans (qMul_le_mul_of_nonneg_left hx0 hx.2) (qMul_le_mul_of_nonneg_right hhi0 hx.2)⟩
  · split
    · rename_i hlo hhi
      have hx0 : qLe x qZero := qLe_trans hx.2 hhi
      have hlo0 : qLe I.lo qZero := qLe_trans hx.1 hx0
      exact ⟨qLe_trans (qMul_le_mul_of_nonpos_left hhi hx.2) (qMul_le_mul_of_nonpos_right hx0 hx.2),
        qLe_trans (qMul_le_mul_of_nonpos_left hx0 hx.1) (qMul_le_mul_of_nonpos_right hlo0 hx.1)⟩
    · rename_i hlo hhi
      constructor
      · exact qZero_le_mul_self x
      · rcases qLe_total qZero x with hx0 | hx0
        · have hhi0 : qLe qZero I.hi := qLe_trans hx0 hx.2
          have hsq : qLe (qMul x x) (qMul I.hi I.hi) :=
            qLe_trans (qMul_le_mul_of_nonneg_left hx0 hx.2) (qMul_le_mul_of_nonneg_right hhi0 hx.2)
          exact qLe_trans hsq (le_qMax_right _ _)
        · have hlo0 : qLe I.lo qZero := qLe_trans hx.1 hx0
          have hsq : qLe (qMul x x) (qMul I.lo I.lo) :=
            qLe_trans (qMul_le_mul_of_nonpos_left hx0 hx.1) (qMul_le_mul_of_nonpos_right hlo0 hx.1)
          exact qLe_trans hsq (le_qMax_left _ _)

theorem iWidth_nonneg (I : RatInterval) : qLe qZero (iWidth I) := by
  unfold iWidth qSub qLe qAdd qNeg qZero
  have hv := I.valid
  unfold qLe at hv
  simp only [Int.natCast_mul, Int.zero_mul, Int.neg_mul]
  omega

/-- Exact interval width additivity: `width(I + J) = width(I) + width(J)`. -/
theorem iWidth_add (I J : RatInterval) :
    qEq (iWidth (iAdd I J)) (qAdd (iWidth I) (iWidth J)) := by
  unfold iWidth iAdd qSub qAdd qNeg qEq
  simp only [Int.natCast_mul]
  have hden : ((I.hi.den : Int) * (J.hi.den : Int)) * ((I.lo.den : Int) * (J.lo.den : Int)) =
      ((I.hi.den : Int) * (I.lo.den : Int)) * ((J.hi.den : Int) * (J.lo.den : Int)) := by
    rw [Int.mul_assoc (I.hi.den : Int), Int.mul_left_comm (J.hi.den : Int) (I.lo.den : Int),
      ← Int.mul_assoc (I.hi.den : Int)]
  have hnum :
      (I.hi.num * (J.hi.den : Int) + J.hi.num * (I.hi.den : Int)) * ((I.lo.den : Int) * (J.lo.den : Int)) +
        -(I.lo.num * (J.lo.den : Int) + J.lo.num * (I.lo.den : Int)) * ((I.hi.den : Int) * (J.hi.den : Int)) =
      (I.hi.num * (I.lo.den : Int) + -I.lo.num * (I.hi.den : Int)) * ((J.hi.den : Int) * (J.lo.den : Int)) +
        (J.hi.num * (J.lo.den : Int) + -J.lo.num * (J.hi.den : Int)) * ((I.hi.den : Int) * (I.lo.den : Int)) := by
    have t1 : I.hi.num * (J.hi.den : Int) * ((I.lo.den : Int) * (J.lo.den : Int)) =
        I.hi.num * (I.lo.den : Int) * ((J.hi.den : Int) * (J.lo.den : Int)) := by
      rw [Int.mul_assoc I.hi.num, Int.mul_left_comm (J.hi.den : Int) (I.lo.den : Int),
        ← Int.mul_assoc I.hi.num]
    have t2 : J.hi.num * (I.hi.den : Int) * ((I.lo.den : Int) * (J.lo.den : Int)) =
        J.hi.num * (J.lo.den : Int) * ((I.hi.den : Int) * (I.lo.den : Int)) := by
      rw [Int.mul_assoc J.hi.num, Int.mul_comm (I.lo.den : Int) (J.lo.den : Int),
        Int.mul_left_comm (I.hi.den : Int) (J.lo.den : Int), ← Int.mul_assoc J.hi.num]
    have t3 : I.lo.num * (J.lo.den : Int) * ((I.hi.den : Int) * (J.hi.den : Int)) =
        I.lo.num * (I.hi.den : Int) * ((J.hi.den : Int) * (J.lo.den : Int)) := by
      rw [Int.mul_assoc I.lo.num, Int.mul_left_comm (J.lo.den : Int) (I.hi.den : Int),
        Int.mul_comm (J.lo.den : Int) (J.hi.den : Int), ← Int.mul_assoc I.lo.num]
    have t4 : J.lo.num * (I.lo.den : Int) * ((I.hi.den : Int) * (J.hi.den : Int)) =
        J.lo.num * (J.hi.den : Int) * ((I.hi.den : Int) * (I.lo.den : Int)) := by
      rw [Int.mul_assoc J.lo.num, Int.mul_comm (I.hi.den : Int) (J.hi.den : Int),
        Int.mul_left_comm (I.lo.den : Int) (J.hi.den : Int),
        Int.mul_comm (I.lo.den : Int) (I.hi.den : Int), ← Int.mul_assoc J.lo.num]
    simp only [Int.neg_add, Int.add_mul, Int.neg_mul]
    rw [t1, t2, t3, t4]
    omega
  rw [hnum, hden]

theorem iWidth_neg (I : RatInterval) : qEq (iWidth (iNeg I)) (iWidth I) := by
  unfold iWidth iNeg qSub qAdd qNeg qEq
  simp only [Int.natCast_mul, Int.neg_neg, Int.neg_mul]
  rw [Int.add_comm (-(I.lo.num * (I.hi.den : Int))), Int.mul_comm (I.lo.den : Int) (I.hi.den : Int)]

theorem iWidth_sub (I J : RatInterval) :
    qEq (iWidth (iSub I J)) (qAdd (iWidth I) (iWidth J)) := by
  unfold iSub
  exact qEq_trans (iWidth_add I (iNeg J)) (qAdd_congr_right (iWidth_neg J))

/-- **Positive Interval Sign Certification (`iPositive_implies_gt_zero`)**. -/
theorem iPositive_implies_gt_zero {q : RatQ} {I : RatInterval}
    (hpos : qLt qZero I.lo) (hq : InInterval q I) : qLt qZero q :=
  qLt_of_qLt_of_qLe hpos hq.1

/-- **Negative Interval Sign Certification (`iNegative_implies_lt_zero`)**. -/
theorem iNegative_implies_lt_zero {q : RatQ} {I : RatInterval}
    (hneg : qLt I.hi qZero) (hq : InInterval q I) : qLt q qZero :=
  qLt_of_qLe_of_qLt hq.2 hneg

theorem iDisjoint_zero_of_sign {I : RatInterval}
    (h : qLt qZero I.lo ∨ qLt I.hi qZero) : ¬ iContainsZero I := by
  intro hz
  rcases h with hpos | hneg
  · have := iPositive_implies_gt_zero hpos hz
    exact qNe_of_qLt this (qEq_refl qZero)
  · have := iNegative_implies_lt_zero hneg hz
    exact qNe_of_qLt this (qEq_refl qZero)

/-! ## Section 3: 2D Rational-Interval Determinant, Dot-Product & Margin Certification -/

abbrev Vec2Q := RatQ × RatQ
abbrev Vec2I := RatInterval × RatInterval

def InVec2I (p : Vec2Q) (u : Vec2I) : Prop :=
  InInterval p.1 u.1 ∧ InInterval p.2 u.2

def det2 (p q : Vec2Q) : RatQ :=
  qSub (qMul p.1 q.2) (qMul p.2 q.1)

def dot2 (p q : Vec2Q) : RatQ :=
  qAdd (qMul p.1 q.1) (qMul p.2 q.2)

def sqNorm2 (p : Vec2Q) : RatQ :=
  qAdd (qMul p.1 p.1) (qMul p.2 p.2)

def det2I (u v : Vec2I) : RatInterval :=
  iSub (iMul u.1 v.2) (iMul u.2 v.1)

def dot2I (u v : Vec2I) : RatInterval :=
  iAdd (iMul u.1 v.1) (iMul u.2 v.2)

def sqNorm2I (u : Vec2I) : RatInterval :=
  iAdd (iSq u.1) (iSq u.2)

theorem det2I_sound {p q : Vec2Q} {u v : Vec2I}
    (hp : InVec2I p u) (hq : InVec2I q v) :
    InInterval (det2 p q) (det2I u v) :=
  inInterval_sub (inInterval_mul hp.1 hq.2) (inInterval_mul hp.2 hq.1)

theorem dot2I_sound {p q : Vec2Q} {u v : Vec2I}
    (hp : InVec2I p u) (hq : InVec2I q v) :
    InInterval (dot2 p q) (dot2I u v) :=
  inInterval_add (inInterval_mul hp.1 hq.1) (inInterval_mul hp.2 hq.2)

theorem sqNorm2I_sound {p : Vec2Q} {u : Vec2I} (hp : InVec2I p u) :
    InInterval (sqNorm2 p) (sqNorm2I u) :=
  inInterval_add (inInterval_sq hp.1) (inInterval_sq hp.2)

/-- **2D Determinant Non-Zero Sign Certification (`det2I_certifies_nonzero`)**:
    Certifies `det(p, q) ≠ 0` uniformly over all `p ∈ u, q ∈ v` from interval endpoints! -/
theorem det2I_certifies_nonzero {u v : Vec2I}
    (hsign : qLt qZero (det2I u v).lo ∨ qLt (det2I u v).hi qZero) :
    ∀ p q : Vec2Q, InVec2I p u → InVec2I q v → ¬ qEq (det2 p q) qZero := by
  intro p q hp hq
  have hmem := det2I_sound hp hq
  rcases hsign with hpos | hneg
  · exact qNe_of_qGt (iPositive_implies_gt_zero hpos hmem)
  · exact qNe_of_qLt (iNegative_implies_lt_zero hneg hmem)

/-- **2D Dot-Product Lower-Margin Certification (`dot2I_certifies_margin`)**. -/
theorem dot2I_certifies_margin {u v : Vec2I} {c : RatQ}
    (hlo : qLe c (dot2I u v).lo) :
    ∀ p q : Vec2Q, InVec2I p u → InVec2I q v → qLe c (dot2 p q) := by
  intro p q hp hq
  exact qLe_trans hlo (dot2I_sound hp hq).1

/-- **2D Dot-Product Absolute-Margin Certification (`dot2I_certifies_abs_margin`)**:
    Certifies `|H · p| ≥ c` uniformly whenever either `(dot2I u v).lo ≥ c` or `(dot2I u v).hi ≤ -c`! -/
theorem dot2I_certifies_abs_margin {u v : Vec2I} {c : RatQ}
    (hmargin : qLe c (dot2I u v).lo ∨ qLe (dot2I u v).hi (qNeg c)) :
    ∀ p q : Vec2Q, InVec2I p u → InVec2I q v → qLe c (qAbs (dot2 p q)) := by
  intro p q hp hq
  have hmem := dot2I_sound hp hq
  rcases hmargin with hpos | hneg
  · exact qLe_trans (qLe_trans hpos hmem.1) (qLe_qAbs (dot2 p q))
  · have hle : qLe (dot2 p q) (qNeg c) := qLe_trans hmem.2 hneg
    have hge : qLe c (qNeg (dot2 p q)) := by
      have := qNeg_le_neg hle
      rwa [qNeg_neg] at this
    exact qLe_trans hge (qNeg_le_qAbs (dot2 p q))

theorem sqNorm2I_certifies_bounds {u : Vec2I} {lo hi : RatQ}
    (hlo : qLe lo (sqNorm2I u).lo) (hhi : qLe (sqNorm2I u).hi hi) :
    ∀ p : Vec2Q, InVec2I p u → qLe lo (sqNorm2 p) ∧ qLe (sqNorm2 p) hi := by
  intro p hp
  have hmem := sqNorm2I_sound hp
  exact ⟨qLe_trans hlo hmem.1, qLe_trans hmem.2 hhi⟩

/-! ## Section 4: Radical Enclosures (`√2, √3, √5, √11, √15`) & Alternating Taylor Brackets -/

/-- Exact rational square-root interval specification: `0 ≤ lo`, `lo² ≤ d ≤ hi²`. -/
def IsSqrtEnclosure (d : Nat) (I : RatInterval) : Prop :=
  qLe qZero I.lo ∧ qLe (qMul I.lo I.lo) (ofNat d) ∧ qLe (ofNat d) (qMul I.hi I.hi)

/-- Certified `10⁻⁷` tolerance bound `1 / 10^7`. -/
def tol1e7 : RatQ := ⟨1, 10000000, by decide⟩

/-- Common scale `10^8` for `10⁻⁸`-width (≤ `10⁻⁷`) radical enclosures. -/
private abbrev radDen : Nat := 100000000

def sqrt2I  : RatInterval := ⟨⟨141421356, radDen, by decide⟩, ⟨141421357, radDen, by decide⟩, by decide⟩
def sqrt3I  : RatInterval := ⟨⟨173205080, radDen, by decide⟩, ⟨173205081, radDen, by decide⟩, by decide⟩
def sqrt5I  : RatInterval := ⟨⟨223606797, radDen, by decide⟩, ⟨223606798, radDen, by decide⟩, by decide⟩
def sqrt11I : RatInterval := ⟨⟨331662479, radDen, by decide⟩, ⟨331662480, radDen, by decide⟩, by decide⟩
def sqrt15I : RatInterval := ⟨⟨387298334, radDen, by decide⟩, ⟨387298335, radDen, by decide⟩, by decide⟩

theorem sqrt2I_spec : IsSqrtEnclosure 2 sqrt2I ∧ qLe (iWidth sqrt2I) tol1e7 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> decide

theorem sqrt3I_spec : IsSqrtEnclosure 3 sqrt3I ∧ qLe (iWidth sqrt3I) tol1e7 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> decide

theorem sqrt5I_spec : IsSqrtEnclosure 5 sqrt5I ∧ qLe (iWidth sqrt5I) tol1e7 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> decide

theorem sqrt11I_spec : IsSqrtEnclosure 11 sqrt11I ∧ qLe (iWidth sqrt11I) tol1e7 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> decide

theorem sqrt15I_spec : IsSqrtEnclosure 15 sqrt15I ∧ qLe (iWidth sqrt15I) tol1e7 := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> decide

/-- Any nonnegative rational `r` with `lo² ≤ r² ≤ hi²` (in particular `r² = d`) lies in the enclosure. -/
theorem inInterval_of_sq_bounds {r : RatQ} {I : RatInterval}
    (hr0 : qLe qZero r) (hlo0 : qLe qZero I.lo)
    (hlo : qLe (qMul I.lo I.lo) (qMul r r)) (hhi : qLe (qMul r r) (qMul I.hi I.hi)) :
    InInterval r I := by
  constructor
  · rcases qLe_total I.lo r with h | h
    · exact h
    · have hhi_r : qLe (qMul r r) (qMul I.lo I.lo) :=
        qLe_trans (qMul_le_mul_of_nonneg_left hr0 h) (qMul_le_mul_of_nonneg_right hlo0 h)
      have heq : qEq (qMul r r) (qMul I.lo I.lo) := qLe_antisymm hhi_r hlo
      -- Since `r ≤ I.lo` and `r² = I.lo²`, we must have `qEq r I.lo`
      unfold qLe at h ⊢; unfold qEq qMul at heq
      simp only [Int.natCast_mul] at heq
      have hrn : 0 ≤ r.num := (qZero_le_iff r).mp hr0
      have hln : 0 ≤ I.lo.num := (qZero_le_iff I.lo).mp hlo0
      have hdiff : (I.lo.num * (r.den : Int) - r.num * (I.lo.den : Int)) *
          (I.lo.num * (r.den : Int) + r.num * (I.lo.den : Int)) = 0 := by
        have e1 : (I.lo.num * (r.den : Int)) * (I.lo.num * (r.den : Int)) =
            I.lo.num * I.lo.num * ((r.den : Int) * (r.den : Int)) := by
          rw [Int.mul_assoc I.lo.num, Int.mul_left_comm (r.den : Int) I.lo.num, ← Int.mul_assoc I.lo.num]
        have e2 : (r.num * (I.lo.den : Int)) * (r.num * (I.lo.den : Int)) =
            r.num * r.num * ((I.lo.den : Int) * (I.lo.den : Int)) := by
          rw [Int.mul_assoc r.num, Int.mul_left_comm (I.lo.den : Int) r.num, ← Int.mul_assoc r.num]
        have e3 : (I.lo.num * (r.den : Int)) * (r.num * (I.lo.den : Int)) =
            (r.num * (I.lo.den : Int)) * (I.lo.num * (r.den : Int)) := Int.mul_comm _ _
        simp only [Int.sub_mul, Int.mul_add, e1, e2, e3]
        omega
      rcases Int.mul_eq_zero.mp hdiff with hz | hz
      · omega
      · have h1 : 0 ≤ I.lo.num * (r.den : Int) := Int.mul_nonneg hln r.den_int_nonneg
        have h2 : 0 ≤ r.num * (I.lo.den : Int) := Int.mul_nonneg hrn I.lo.den_int_nonneg
        omega
  · rcases qLe_total r I.hi with h | h
    · exact h
    · have hhi0 : qLe qZero I.hi := qLe_trans hlo0 I.valid
      have hge : qLe (qMul I.hi I.hi) (qMul r r) :=
        qLe_trans (qMul_le_mul_of_nonneg_left hhi0 h) (qMul_le_mul_of_nonneg_right hr0 h)
      have heq : qEq (qMul r r) (qMul I.hi I.hi) := qLe_antisymm hhi hge
      unfold qLe at h ⊢; unfold qEq qMul at heq
      simp only [Int.natCast_mul] at heq
      have hrn : 0 ≤ r.num := (qZero_le_iff r).mp hr0
      have hhn : 0 ≤ I.hi.num := (qZero_le_iff I.hi).mp hhi0
      have hdiff : (r.num * (I.hi.den : Int) - I.hi.num * (r.den : Int)) *
          (r.num * (I.hi.den : Int) + I.hi.num * (r.den : Int)) = 0 := by
        have e1 : (r.num * (I.hi.den : Int)) * (r.num * (I.hi.den : Int)) =
            r.num * r.num * ((I.hi.den : Int) * (I.hi.den : Int)) := by
          rw [Int.mul_assoc r.num, Int.mul_left_comm (I.hi.den : Int) r.num, ← Int.mul_assoc r.num]
        have e2 : (I.hi.num * (r.den : Int)) * (I.hi.num * (r.den : Int)) =
            I.hi.num * I.hi.num * ((r.den : Int) * (r.den : Int)) := by
          rw [Int.mul_assoc I.hi.num, Int.mul_left_comm (r.den : Int) I.hi.num, ← Int.mul_assoc I.hi.num]
        have e3 : (r.num * (I.hi.den : Int)) * (I.hi.num * (r.den : Int)) =
            (I.hi.num * (r.den : Int)) * (r.num * (I.hi.den : Int)) := Int.mul_comm _ _
        simp only [Int.sub_mul, Int.mul_add, e1, e2, e3]
        omega
      rcases Int.mul_eq_zero.mp hdiff with hz | hz
      · omega
      · have h1 : 0 ≤ r.num * (I.hi.den : Int) := Int.mul_nonneg hrn I.hi.den_int_nonneg
        have h2 : 0 ≤ I.hi.num * (r.den : Int) := Int.mul_nonneg hhn r.den_int_nonneg
        omega

/-! ### Exact Alternating-Series Bracket Engine (`altSum`, `altBracket`) -/

/-- Exact alternating partial sum `∑_{k=0}^{n} (-1)^k a_k`. -/
def altSum (a : Nat → RatQ) : Nat → RatQ
  | 0     => a 0
  | n + 1 => if (n + 1) % 2 = 0 then qAdd (altSum a n) (a (n + 1)) else qSub (altSum a n) (a (n + 1))

theorem altSum_even_succ (a : Nat → RatQ) (k : Nat) :
    altSum a (2 * k + 1) = qSub (altSum a (2 * k)) (a (2 * k + 1)) := by
  conv => lhs; unfold altSum
  have hodd : (2 * k + 1) % 2 ≠ 0 := by omega
  simp only [hodd, ↓reduceIte]

theorem altSum_odd_succ (a : Nat → RatQ) (k : Nat) :
    altSum a (2 * k + 2) = qAdd (altSum a (2 * k + 1)) (a (2 * k + 2)) := by
  conv => lhs; unfold altSum
  have heven : (2 * k + 2) % 2 = 0 := by omega
  simp only [heven, ↓reduceIte]

/-- Helper: `(s - u) + v ≤ s` whenever `v ≤ u`. -/
private theorem qAdd_qSub_le {s u v : RatQ} (hvu : qLe v u) :
    qLe (qAdd (qSub s u) v) s := by
  have h1 : qLe (qAdd (qSub s u) v) (qAdd (qSub s u) u) :=
    qAdd_le_add (qLe_refl _) hvu
  have h2 : qEq (qAdd (qSub s u) u) s := by
    unfold qSub
    apply qEq_trans (qAdd_assoc s (qNeg u) u)
    have h0 : qEq (qAdd (qNeg u) u) qZero :=
      qEq_trans (qAdd_comm (qNeg u) u) (qAdd_neg_self u)
    exact qEq_trans (qAdd_congr_right h0) (qAdd_zero s)
  exact qLe_trans h1 (qLe_of_qEq h2)

/-- Helper: `s ≤ (s + u) - v` whenever `v ≤ u`. -/
private theorem le_qSub_qAdd {s u v : RatQ} (hvu : qLe v u) :
    qLe s (qSub (qAdd s u) v) := by
  have h1 : qLe (qSub (qAdd s u) u) (qSub (qAdd s u) v) :=
    qSub_le_sub (qLe_refl _) hvu
  have h2 : qEq s (qSub (qAdd s u) u) := by
    unfold qSub
    apply qEq_symm
    apply qEq_trans (qAdd_assoc s u (qNeg u))
    exact qEq_trans (qAdd_congr_right (qAdd_neg_self u)) (qAdd_zero s)
  exact qLe_trans (qLe_of_qEq h2) h1

/-- Helper: `s - u ≤ s` whenever `0 ≤ u`. -/
private theorem qSub_le_self {s u : RatQ} (hu : qLe qZero u) : qLe (qSub s u) s := by
  have h1 : qLe (qSub s u) (qSub s qZero) := qSub_le_sub (qLe_refl s) hu
  have h2 : qEq (qSub s qZero) s := by
    unfold qSub qNeg qAdd qZero qEq
    simp
  exact qLe_trans h1 (qLe_of_qEq h2)

/-- Helper: `s - (s - u) = u`. -/
private theorem qSub_qSub_self (s u : RatQ) : qEq (qSub s (qSub s u)) u := by
  unfold qSub qAdd qNeg qEq
  simp only [Int.natCast_mul, Int.add_mul, Int.neg_mul, Int.neg_add, Int.neg_neg]
  have e1 : s.num * ((s.den : Int) * (u.den : Int)) * (u.den : Int) =
      s.num * (u.den : Int) * (s.den : Int) * (u.den : Int) := by
    rw [Int.mul_comm (s.den : Int) (u.den : Int), ← Int.mul_assoc s.num (u.den : Int) (s.den : Int)]
  have e2 : u.num * (s.den : Int) * (s.den : Int) * (u.den : Int) =
      u.num * ((s.den : Int) * ((s.den : Int) * (u.den : Int))) := by
    rw [Int.mul_assoc u.num (s.den : Int) (s.den : Int),
      Int.mul_assoc u.num ((s.den : Int) * (s.den : Int)) (u.den : Int),
      Int.mul_assoc (s.den : Int) (s.den : Int) (u.den : Int)]
  rw [e1, ← e2]
  omega

/-- **Even Partial Sums Are Antitone (`altSum_even_antitone`)**: `j ≤ k → S(2k) ≤ S(2j)`. -/
theorem altSum_even_antitone {a : Nat → RatQ}
    (hdec : ∀ n : Nat, qLe qZero (a (n + 1)) ∧ qLe (a (n + 1)) (a n))
    {j k : Nat} (hjk : j ≤ k) :
    qLe (altSum a (2 * k)) (altSum a (2 * j)) := by
  induction hjk with
  | refl => exact qLe_refl _
  | @step m _ ih =>
      have hstep : qLe (altSum a (2 * (m + 1))) (altSum a (2 * m)) := by
        have heq : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [heq, altSum_odd_succ, altSum_even_succ]
        exact qAdd_qSub_le (hdec (2 * m + 1)).2
      exact qLe_trans hstep ih

/-- **Odd Partial Sums Are Monotone (`altSum_odd_monotone`)**: `j ≤ k → S(2j+1) ≤ S(2k+1)`. -/
theorem altSum_odd_monotone {a : Nat → RatQ}
    (hdec : ∀ n : Nat, qLe qZero (a (n + 1)) ∧ qLe (a (n + 1)) (a n))
    {j k : Nat} (hjk : j ≤ k) :
    qLe (altSum a (2 * j + 1)) (altSum a (2 * k + 1)) := by
  induction hjk with
  | refl => exact qLe_refl _
  | @step m _ ih =>
      have hstep : qLe (altSum a (2 * m + 1)) (altSum a (2 * (m + 1) + 1)) := by
        have heq : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
        have heq2 : 2 * m + 2 = 2 * (m + 1) := by omega
        rw [heq]
        have h1 : altSum a (2 * m + 3) = qSub (altSum a (2 * m + 2)) (a (2 * m + 3)) := by
          rw [heq2]; exact altSum_even_succ a (m + 1)
        rw [h1, altSum_odd_succ]
        exact le_qSub_qAdd (hdec (2 * m + 2)).2
      exact qLe_trans ih hstep

/-- **Universal Odd ≤ Even Bracket Theorem (`altSum_odd_le_even`)**:
    For EVERY `j, k : Nat`, `altSum a (2 * j + 1) ≤ altSum a (2 * k)`! -/
theorem altSum_odd_le_even {a : Nat → RatQ}
    (hdec : ∀ n : Nat, qLe qZero (a (n + 1)) ∧ qLe (a (n + 1)) (a n))
    (j k : Nat) :
    qLe (altSum a (2 * j + 1)) (altSum a (2 * k)) := by
  let M := max j k
  have h1 : qLe (altSum a (2 * j + 1)) (altSum a (2 * M + 1)) :=
    altSum_odd_monotone hdec (Nat.le_max_left j k)
  have h2 : qLe (altSum a (2 * M + 1)) (altSum a (2 * M)) := by
    rw [altSum_even_succ]
    exact qSub_le_self (hdec (2 * M)).1
  have h3 : qLe (altSum a (2 * M)) (altSum a (2 * k)) :=
    altSum_even_antitone hdec (Nat.le_max_right j k)
  exact qLe_trans (qLe_trans h1 h2) h3

/-- Exact bracket gap `S(2k) - S(2k+1) = a(2k+1)`. -/
theorem altSum_gap_even_odd (a : Nat → RatQ) (k : Nat) :
    qEq (qSub (altSum a (2 * k)) (altSum a (2 * k + 1))) (a (2 * k + 1)) := by
  rw [altSum_even_succ]
  exact qSub_qSub_self (altSum a (2 * k)) (a (2 * k + 1))

/-- Certified `k`-th alternating-series enclosure interval `[S(2k+1), S(2k)]` of width `a(2k+1)`. -/
def altBracket (a : Nat → RatQ)
    (hdec : ∀ n : Nat, qLe qZero (a (n + 1)) ∧ qLe (a (n + 1)) (a n)) (k : Nat) : RatInterval :=
  ⟨altSum a (2 * k + 1), altSum a (2 * k), altSum_odd_le_even hdec k k⟩

theorem altBracket_width (a : Nat → RatQ)
    (hdec : ∀ n : Nat, qLe qZero (a (n + 1)) ∧ qLe (a (n + 1)) (a n)) (k : Nat) :
    qEq (iWidth (altBracket a hdec k)) (a (2 * k + 1)) :=
  altSum_gap_even_odd a k

theorem altBracket_nested (a : Nat → RatQ)
    (hdec : ∀ n : Nat, qLe qZero (a (n + 1)) ∧ qLe (a (n + 1)) (a n))
    {j k : Nat} (hjk : j ≤ k) :
    qLe (altBracket a hdec j).lo (altBracket a hdec k).lo ∧
    qLe (altBracket a hdec k).hi (altBracket a hdec j).hi :=
  ⟨altSum_odd_monotone hdec hjk, altSum_even_antitone hdec hjk⟩

/-! ### Exact Rational Taylor Sums & Bracket Instantiations for `cos`, `sin`, & `arcsin` -/

def fact : Nat → Nat
  | 0     => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

def qPow (x : RatQ) : Nat → RatQ
  | 0     => qOne
  | n + 1 => qMul (qPow x n) x

theorem qPow_nonneg {x : RatQ} (hx : qLe qZero x) (n : Nat) : qLe qZero (qPow x n) := by
  induction n with
  | zero => unfold qPow qLe qZero qOne; decide
  | succ k ih =>
      unfold qPow
      have h0 : qLe (qMul qZero x) (qMul (qPow x k) x) := qMul_le_mul_of_nonneg_right hx ih
      have hz : qEq qZero (qMul qZero x) := qEq_symm (qEq_trans (qMul_comm qZero x) (qMul_zero x))
      exact qLe_trans (qLe_of_qEq hz) h0

theorem qPow_le_self_of_le_one {x : RatQ} (hx0 : qLe qZero x) (hx1 : qLe x qOne) (n : Nat) :
    qLe (qPow x (n + 1)) (qPow x n) := by
  simp only [qPow]
  have hnn := qPow_nonneg hx0 n
  have h1 := qMul_le_mul_of_nonneg_left hnn hx1
  exact qLe_trans h1 (qLe_of_qEq (qMul_one (qPow x n)))

/-- Exact `k`-th unsigned term `x^(2k) / (2k)!` of `cos x`. -/
def cosTerm (x : RatQ) (k : Nat) : RatQ :=
  let p := qPow x (2 * k)
  ⟨p.num, p.den * fact (2 * k), Nat.mul_pos p.den_pos (fact_pos (2 * k))⟩

/-- Exact `n`-th alternating Taylor partial sum of `cos x`. -/
def cosTaylor (x : RatQ) (n : Nat) : RatQ :=
  altSum (cosTerm x) n

/-- Exact `k`-th unsigned term `x^(2k+1) / (2k+1)!` of `sin x`. -/
def sinTerm (x : RatQ) (k : Nat) : RatQ :=
  let p := qPow x (2 * k + 1)
  ⟨p.num, p.den * fact (2 * k + 1), Nat.mul_pos p.den_pos (fact_pos (2 * k + 1))⟩

/-- Exact `n`-th alternating Taylor partial sum of `sin x`. -/
def sinTaylor (x : RatQ) (n : Nat) : RatQ :=
  altSum (sinTerm x) n

/-- Helper: dividing by a larger positive natural denominator shrinks a nonnegative rational. -/
private theorem qDivNat_le_of_le {a b : RatQ} {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (hb0 : qLe qZero b) (hab : qLe a b) (hmn : m ≤ n) :
    qLe ⟨a.num, a.den * n, Nat.mul_pos a.den_pos hn⟩
        ⟨b.num, b.den * m, Nat.mul_pos b.den_pos hm⟩ := by
  unfold qLe at hab ⊢
  simp only [Int.natCast_mul]
  have hbn : 0 ≤ b.num := (qZero_le_iff b).mp hb0
  have h1 : a.num * ((b.den : Int) * (m : Int)) ≤ b.num * ((a.den : Int) * (m : Int)) := by
    have := Int.mul_le_mul_of_nonneg_right hab (Int.natCast_nonneg m)
    rw [Int.mul_assoc a.num, Int.mul_assoc b.num] at this
    exact this
  have h2 : b.num * ((a.den : Int) * (m : Int)) ≤ b.num * ((a.den : Int) * (n : Int)) := by
    have hmn_int : (m : Int) ≤ (n : Int) := Int.ofNat_le.mpr hmn
    have h3 : (a.den : Int) * (m : Int) ≤ (a.den : Int) * (n : Int) :=
      Int.mul_le_mul_of_nonneg_left hmn_int a.den_int_nonneg
    exact Int.mul_le_mul_of_nonneg_left h3 hbn
  exact Int.le_trans h1 h2

private theorem fact_mono {m n : Nat} (h : m ≤ n) : fact m ≤ fact n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
      simp only [fact]
      exact Nat.le_trans ih (Nat.le_mul_of_pos_left (fact k) (Nat.succ_pos k))

/-- **Exact Monotone Decreasing Criterion for `cosTerm` on `[0, 1]`**:
    For every `0 ≤ x ≤ 1`, `0 ≤ cosTerm x (k + 1) ≤ cosTerm x k`. -/
theorem cosTerm_decreasing_on_unit {x : RatQ} (hx0 : qLe qZero x) (hx1 : qLe x qOne) :
    ∀ k : Nat, qLe qZero (cosTerm x (k + 1)) ∧ qLe (cosTerm x (k + 1)) (cosTerm x k) := by
  intro k
  constructor
  · rw [qZero_le_iff]
    exact (qZero_le_iff (qPow x (2 * (k + 1)))).mp (qPow_nonneg hx0 _)
  · unfold cosTerm
    have hpow : qLe (qPow x (2 * (k + 1))) (qPow x (2 * k)) := by
      have heq : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [heq]
      exact qLe_trans (qPow_le_self_of_le_one hx0 hx1 (2 * k + 1))
        (qPow_le_self_of_le_one hx0 hx1 (2 * k))
    exact qDivNat_le_of_le (fact_pos (2 * k)) (fact_pos (2 * (k + 1)))
      (qPow_nonneg hx0 (2 * k)) hpow (fact_mono (by omega))

/-- **Exact Monotone Decreasing Criterion for `sinTerm` on `[0, 1]`**:
    For every `0 ≤ x ≤ 1`, `0 ≤ sinTerm x (k + 1) ≤ sinTerm x k`. -/
theorem sinTerm_decreasing_on_unit {x : RatQ} (hx0 : qLe qZero x) (hx1 : qLe x qOne) :
    ∀ k : Nat, qLe qZero (sinTerm x (k + 1)) ∧ qLe (sinTerm x (k + 1)) (sinTerm x k) := by
  intro k
  constructor
  · rw [qZero_le_iff]
    exact (qZero_le_iff (qPow x (2 * (k + 1) + 1))).mp (qPow_nonneg hx0 _)
  · unfold sinTerm
    have hpow : qLe (qPow x (2 * (k + 1) + 1)) (qPow x (2 * k + 1)) := by
      have heq : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      rw [heq]
      exact qLe_trans (qPow_le_self_of_le_one hx0 hx1 (2 * k + 2))
        (qPow_le_self_of_le_one hx0 hx1 (2 * k + 1))
    exact qDivNat_le_of_le (fact_pos (2 * k + 1)) (fact_pos (2 * (k + 1) + 1))
      (qPow_nonneg hx0 (2 * k + 1)) hpow (fact_mono (by omega))

/-- Certified `cos x` alternating Taylor bracket `[cosTaylor x (2k+1), cosTaylor x (2k)]` for `x ∈ [0, 1]`. -/
def cosBracket {x : RatQ} (hx0 : qLe qZero x) (hx1 : qLe x qOne) (k : Nat) : RatInterval :=
  altBracket (cosTerm x) (cosTerm_decreasing_on_unit hx0 hx1) k

/-- Certified `sin x` alternating Taylor bracket `[sinTaylor x (2k+1), sinTaylor x (2k)]` for `x ∈ [0, 1]`. -/
def sinBracket {x : RatQ} (hx0 : qLe qZero x) (hx1 : qLe x qOne) (k : Nat) : RatInterval :=
  altBracket (sinTerm x) (sinTerm_decreasing_on_unit hx0 hx1) k

theorem cosTaylor_odd_le_even {x : RatQ} (hx0 : qLe qZero x) (hx1 : qLe x qOne) (j k : Nat) :
    qLe (cosTaylor x (2 * j + 1)) (cosTaylor x (2 * k)) :=
  altSum_odd_le_even (cosTerm_decreasing_on_unit hx0 hx1) j k

theorem sinTaylor_odd_le_even {x : RatQ} (hx0 : qLe qZero x) (hx1 : qLe x qOne) (j k : Nat) :
    qLe (sinTaylor x (2 * j + 1)) (sinTaylor x (2 * k)) :=
  altSum_odd_le_even (sinTerm_decreasing_on_unit hx0 hx1) j k

/-- Double factorials for exact `arcsin` Taylor coefficients `(2k-1)!! / ((2k)!! * (2k+1))`. -/
def oddDoubleFact : Nat → Nat
  | 0     => 1
  | k + 1 => (2 * k + 1) * oddDoubleFact k

def evenDoubleFact : Nat → Nat
  | 0     => 1
  | k + 1 => (2 * k + 2) * evenDoubleFact k

theorem evenDoubleFact_pos (k : Nat) : 0 < evenDoubleFact k := by
  induction k with
  | zero => decide
  | succ j ih => exact Nat.mul_pos (by omega) ih

/-- Exact `k`-th term `(2k-1)!! * x^(2k+1) / ((2k)!! * (2k+1))` of `arcsin x`. -/
def arcsinTerm (x : RatQ) (k : Nat) : RatQ :=
  let p := qPow x (2 * k + 1)
  ⟨(oddDoubleFact k : Int) * p.num,
   p.den * evenDoubleFact k * (2 * k + 1),
   Nat.mul_pos (Nat.mul_pos p.den_pos (evenDoubleFact_pos k)) (by omega)⟩

/-- Exact `n`-th Taylor partial sum `∑_{k=0}^{n} arcsinTerm x k` of `arcsin x`. -/
def arcsinTaylor (x : RatQ) : Nat → RatQ
  | 0     => arcsinTerm x 0
  | n + 1 => qAdd (arcsinTaylor x n) (arcsinTerm x (n + 1))

theorem arcsinTerm_nonneg {x : RatQ} (hx0 : qLe qZero x) (k : Nat) :
    qLe qZero (arcsinTerm x k) := by
  rw [qZero_le_iff]
  unfold arcsinTerm
  dsimp only
  have hp : 0 ≤ (qPow x (2 * k + 1)).num := (qZero_le_iff _).mp (qPow_nonneg hx0 _)
  exact Int.mul_nonneg (Int.natCast_nonneg _) hp

/-- **Monotone Lower-Bound Theorem for `arcsinTaylor` (`arcsinTaylor_monotone`)**:
    For every `x ≥ 0` and `j ≤ k`, `arcsinTaylor x j ≤ arcsinTaylor x k`! -/
theorem arcsinTaylor_monotone {x : RatQ} (hx0 : qLe qZero x) {j k : Nat} (hjk : j ≤ k) :
    qLe (arcsinTaylor x j) (arcsinTaylor x k) := by
  induction hjk with
  | refl => exact qLe_refl _
  | @step m _ ih =>
      simp only [arcsinTaylor]
      have hadd : qLe (qAdd (arcsinTaylor x m) qZero)
          (qAdd (arcsinTaylor x m) (arcsinTerm x (m + 1))) :=
        qAdd_le_add (qLe_refl _) (arcsinTerm_nonneg hx0 (m + 1))
      have hstep : qLe (arcsinTaylor x m) (qAdd (arcsinTaylor x m) (arcsinTerm x (m + 1))) :=
        qLe_trans (qLe_of_qEq (qEq_symm (qAdd_zero _))) hadd
      exact qLe_trans ih hstep

/-- Exact `arcsin` term contraction by `x²`: `arcsinTerm x (k + 1) ≤ (x * x) * arcsinTerm x k` for `x ≥ 0`. -/
theorem arcsinTerm_step_le_mul_sq {x : RatQ} (hx0 : qLe qZero x) (k : Nat) :
    qLe (arcsinTerm x (k + 1)) (qMul (qMul x x) (arcsinTerm x k)) := by
  unfold arcsinTerm qMul qLe
  simp only [Int.natCast_mul]
  have hpow_eq : qEq (qPow x (2 * (k + 1) + 1)) (qMul (qMul x x) (qPow x (2 * k + 1))) := by
    have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    rw [heq]
    simp only [qPow]
    exact qEq_trans (qMul_assoc (qPow x (2 * k + 1)) x x) (qMul_comm (qPow x (2 * k + 1)) (qMul x x))
  unfold qEq qMul at hpow_eq
  simp only [Int.natCast_mul] at hpow_eq
  have hcoeff : oddDoubleFact (k + 1) * (evenDoubleFact k * (2 * k + 1)) ≤
      oddDoubleFact k * (evenDoubleFact (k + 1) * (2 * (k + 1) + 1)) := by
    simp only [oddDoubleFact, evenDoubleFact]
    have h1 : (2 * k + 1) * (2 * k + 1) ≤ (2 * k + 2) * (2 * (k + 1) + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have h2 : oddDoubleFact k * evenDoubleFact k * ((2 * k + 1) * (2 * k + 1)) ≤
        oddDoubleFact k * evenDoubleFact k * ((2 * k + 2) * (2 * (k + 1) + 1)) :=
      Nat.mul_le_mul_left _ h1
    have lhs_eq : (2 * k + 1) * oddDoubleFact k * (evenDoubleFact k * (2 * k + 1)) =
        oddDoubleFact k * evenDoubleFact k * ((2 * k + 1) * (2 * k + 1)) := by
      calc (2 * k + 1) * oddDoubleFact k * (evenDoubleFact k * (2 * k + 1))
          = oddDoubleFact k * (2 * k + 1) * (evenDoubleFact k * (2 * k + 1)) := by
              rw [Nat.mul_comm (2 * k + 1) (oddDoubleFact k)]
        _ = oddDoubleFact k * ((2 * k + 1) * (evenDoubleFact k * (2 * k + 1))) := Nat.mul_assoc _ _ _
        _ = oddDoubleFact k * (evenDoubleFact k * ((2 * k + 1) * (2 * k + 1))) := by
              rw [Nat.mul_left_comm (2 * k + 1) (evenDoubleFact k) (2 * k + 1)]
        _ = oddDoubleFact k * evenDoubleFact k * ((2 * k + 1) * (2 * k + 1)) :=
              (Nat.mul_assoc _ _ _).symm
    have rhs_eq : oddDoubleFact k * ((2 * k + 2) * evenDoubleFact k * (2 * (k + 1) + 1)) =
        oddDoubleFact k * evenDoubleFact k * ((2 * k + 2) * (2 * (k + 1) + 1)) := by
      calc oddDoubleFact k * ((2 * k + 2) * evenDoubleFact k * (2 * (k + 1) + 1))
          = oddDoubleFact k * (evenDoubleFact k * (2 * k + 2) * (2 * (k + 1) + 1)) := by
              rw [Nat.mul_comm (2 * k + 2) (evenDoubleFact k)]
        _ = oddDoubleFact k * (evenDoubleFact k * ((2 * k + 2) * (2 * (k + 1) + 1))) := by
              rw [Nat.mul_assoc (evenDoubleFact k)]
        _ = oddDoubleFact k * evenDoubleFact k * ((2 * k + 2) * (2 * (k + 1) + 1)) :=
              (Nat.mul_assoc _ _ _).symm
    rw [lhs_eq, rhs_eq]
    exact h2
  have hcoeff_int :
      ((oddDoubleFact (k + 1) : Int) * ((evenDoubleFact k : Int) * ((2 * k + 1 : Nat) : Int))) ≤
      ((oddDoubleFact k : Int) * ((evenDoubleFact (k + 1) : Int) * ((2 * (k + 1) + 1 : Nat) : Int))) := by
    have := Int.ofNat_le.mpr hcoeff
    simpa only [Int.natCast_mul] using this
  have hnum_nn : 0 ≤ (qPow x (2 * (k + 1) + 1)).num * ((x.den : Int) * (x.den : Int) * (qPow x (2 * k + 1)).den) := by
    have hp := (qZero_le_iff _).mp (qPow_nonneg hx0 (2 * (k + 1) + 1))
    exact Int.mul_nonneg hp (Int.mul_nonneg (Int.mul_nonneg x.den_int_nonneg x.den_int_nonneg)
      (qPow x (2 * k + 1)).den_int_nonneg)
  have hmain := Int.mul_le_mul_of_nonneg_right hcoeff_int hnum_nn
  have hlhs :
      (oddDoubleFact (k + 1) : Int) * (qPow x (2 * (k + 1) + 1)).num *
        ((x.den : Int) * (x.den : Int) * ((qPow x (2 * k + 1)).den * (evenDoubleFact k : Int) * ((2 * k + 1 : Nat) : Int))) =
      (oddDoubleFact (k + 1) : Int) * ((evenDoubleFact k : Int) * ((2 * k + 1 : Nat) : Int)) *
        ((qPow x (2 * (k + 1) + 1)).num * ((x.den : Int) * (x.den : Int) * (qPow x (2 * k + 1)).den)) := by
    have a1 : (x.den : Int) * (x.den : Int) * ((qPow x (2 * k + 1)).den * (evenDoubleFact k : Int) * ((2 * k + 1 : Nat) : Int)) =
        ((x.den : Int) * (x.den : Int) * (qPow x (2 * k + 1)).den) * ((evenDoubleFact k : Int) * ((2 * k + 1 : Nat) : Int)) := by
      rw [Int.mul_assoc ((qPow x (2 * k + 1)).den : Int), ← Int.mul_assoc ((x.den : Int) * (x.den : Int))]
    rw [a1, Int.mul_assoc (oddDoubleFact (k + 1) : Int), Int.mul_assoc (oddDoubleFact (k + 1) : Int)]
    congr 1
    rw [Int.mul_comm ((x.den : Int) * (x.den : Int) * (qPow x (2 * k + 1)).den),
      Int.mul_left_comm (qPow x (2 * (k + 1) + 1)).num]
  have hrhs :
      x.num * x.num * ((oddDoubleFact k : Int) * (qPow x (2 * k + 1)).num) *
        ((qPow x (2 * (k + 1) + 1)).den * (evenDoubleFact (k + 1) : Int) * ((2 * (k + 1) + 1 : Nat) : Int)) =
      (oddDoubleFact k : Int) * ((evenDoubleFact (k + 1) : Int) * ((2 * (k + 1) + 1 : Nat) : Int)) *
        ((qPow x (2 * (k + 1) + 1)).num * ((x.den : Int) * (x.den : Int) * (qPow x (2 * k + 1)).den)) := by
    rw [hpow_eq]
    have a1 : (qPow x (2 * (k + 1) + 1)).den * (evenDoubleFact (k + 1) : Int) * ((2 * (k + 1) + 1 : Nat) : Int) =
        (qPow x (2 * (k + 1) + 1)).den * ((evenDoubleFact (k + 1) : Int) * ((2 * (k + 1) + 1 : Nat) : Int)) :=
      Int.mul_assoc _ _ _
    have a2 : x.num * x.num * ((oddDoubleFact k : Int) * (qPow x (2 * k + 1)).num) =
        (oddDoubleFact k : Int) * (x.num * x.num * (qPow x (2 * k + 1)).num) := by
      rw [Int.mul_left_comm]
    rw [a1, a2, Int.mul_assoc (oddDoubleFact k : Int), Int.mul_assoc (oddDoubleFact k : Int)]
    congr 1
    rw [Int.mul_comm ((qPow x (2 * (k + 1) + 1)).den : Int),
      Int.mul_left_comm (x.num * x.num * (qPow x (2 * k + 1)).num)]
  rw [hlhs, hrhs]
  exact hmain

end ProtocolC.RationalIntervalArithmetic
