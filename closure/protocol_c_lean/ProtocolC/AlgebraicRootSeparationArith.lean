/-
  Protocol C — Exact Algebraic Height, Cauchy Root Bound, Liouville Separation,
  & `T = (4 * h)^(10 * m^4)` Zero-Forcing Gap Arithmetic
  ==============================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{AlgebraicUnitDistanceCertificate,
  AlgebraicPlaneAndPolynomialArith, RationalIntervalArithmetic}` ONLY — ZERO Mathlib,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

  Formally certifies the constructive algebraic-number height, root-separation, and
  zero-forcing gap inequalities used in `A1Decoder` (`TargetIFormula`) and exact
  algebraic unit-distance separation:
    1. **Integer Polynomial Height, L1-Norm, Multiplication Bounds & Rational Cauchy Root Bound**:
       - `polyHeight P` (`max_j |c_j|`), `polyL1Norm P` (`∑_j |c_j|`),
         `polyL1Norm P ≤ P.length * polyHeight P`, `polyHeight P ≤ polyL1Norm P`.
       - Exact addition, scaling, and convolution multiplication bounds:
         `polyL1Norm (polyAdd P Q) ≤ polyL1Norm P + polyL1Norm Q`,
         `polyL1Norm (polyScale c P) = c.natAbs * polyL1Norm P`,
         `polyL1Norm (polyMul P Q) ≤ polyL1Norm P * polyL1Norm Q`,
         `polyHeight (polyMul P Q) ≤ polyL1Norm P * polyHeight Q`.
       - Exact **Rational Cauchy Root Bound**: if `evalRatNum P a b = 0` with `0 < b` and
         `lastCoeff P ≠ 0`, then `a.natAbs < b * (1 + polyHeight P)` (and `≤ b * (1 + polyHeight P)`).
       - Exact **Reciprocal Cauchy Nonzero Lower Bound**: if `evalRatNum P a b = 0` with `a ≠ 0`,
         `0 < b`, and `P.head? ≠ some 0`, then `b < a.natAbs * (1 + polyHeight P)`
         (i.e. `|a / b| > 1 / (1 + polyHeight P)`).
    2. **Exact Liouville Rational-Approximation & Zero-Forcing Lower Bound**:
       - Fundamental integer-denominator gap: `evalRatNum P a b ≠ 0 → 1 ≤ (evalRatNum P a b).natAbs`,
         lifted constructively to `RatQ`: `|P(a/b)| ≥ 1 / b^d`.
       - Exact polynomial evaluation bound `evalRatNum_abs_le` and algebraic Lipschitz bound
         `evalRatNum_lipschitz`: `|evalRatNum P u B - evalRatNum P v B| ≤ d * L1(P) * (R*B)^(d-1) * |u-v|`.
       - **Exact Liouville Separation Theorem (`liouville_separation_int` & `liouville_separation_ratQ`)**:
         if `evalRatNum P a b ≠ 0` and `evalRatNum P nr dr = 0` (`0 < b`, `0 < dr`, `|a/b|, |nr/dr| ≤ R`),
         then `|nr/dr - a/b| ≥ 1 / (d * polyL1Norm P * R^(d - 1) * b^d)` (and on `[a/b, (a+2)/b]`
         with `|a| ≤ R * b`, `2 ≤ b`, `|r - a/b| ≥ 1 / (d * polyL1Norm P * (R + 1)^d * b^d)`).
    3. **Exact `T = (4 * h)^(10 * m^4)` Zero-Forcing Gap Theorem (`targetIFormula_T_dominates_liouville`)**:
       - For all `1 ≤ m`, `2 ≤ h`:
         `(m + 1) * h * (h + 2)^m < T`, `128 * h * (m * h)^(4 * m^2) < T`,
         `(2 * h)^(4 * m^2) < T`, and every nonzero algebraic root/discrepancy of degree `≤ m^4`
         and height `≤ (4 * h)^(2 * m^2)` satisfies `|α| > 1 / T` and every Liouville gap for
         degree `≤ m^2`, height `≤ (4 * h)^(2 * m^2)`, denominator `b ≤ (4 * h)^(2 * m^2)`
         strictly exceeds `1 / T`.
    4. **Concrete Kernel Examples (`√3`, `√11`, `√33` & Sharp Pell Convergents)**:
       - Constructive proof that `a² - p * b² ≠ 0` and `1 ≤ |a² - p * b²|` for all `a : Int`,
         `0 < b`, for `p ∈ {3, 11, 33}`, plus exact `rfl` Pell-convergent sharpness checks
         (`7/4`, `26/15`, `97/56` for `√3`; `10/3`, `199/60` for `√11`).
-/

import ProtocolC.AlgebraicUnitDistanceCertificate
import ProtocolC.AlgebraicPlaneAndPolynomialArith
import ProtocolC.RationalIntervalArithmetic

namespace ProtocolC.AlgebraicRootSeparationArith

open ProtocolC.AlgebraicUnitDistanceCertificate
open ProtocolC.AlgebraicPlaneAndPolynomialArith
open ProtocolC.RationalIntervalArithmetic

/-! ## Section 1: Integer Polynomial Height, L1-Norm, & Rational Cauchy Root Bound -/

/-- Exact naive height `H(P) = max_j |c_j|` of an integer polynomial `P ∈ ℤ[x]`. -/
def polyHeight (P : IntPoly) : Nat := maxCoeff P

/-- Exact L1 norm `‖P‖₁ = ∑_j |c_j|` of an integer polynomial `P ∈ ℤ[x]`. -/
def polyL1Norm : IntPoly → Nat
  | [] => 0
  | a :: cs => a.natAbs + polyL1Norm cs

theorem polyHeight_nil : polyHeight [] = 0 := rfl

theorem polyHeight_cons (a : Int) (cs : IntPoly) :
    polyHeight (a :: cs) = max a.natAbs (polyHeight cs) := rfl

theorem polyHeight_le_l1Norm (P : IntPoly) : polyHeight P ≤ polyL1Norm P := by
  induction P with
  | nil => exact Nat.le_refl 0
  | cons a cs ih =>
    simp only [polyHeight, maxCoeff, polyL1Norm] at ih ⊢
    omega

theorem polyL1Norm_le_len_mul_height (P : IntPoly) :
    polyL1Norm P ≤ P.length * polyHeight P := by
  induction P with
  | nil => simp [polyL1Norm, polyHeight, maxCoeff]
  | cons a cs ih =>
    simp only [polyL1Norm, List.length_cons, polyHeight, maxCoeff] at ih ⊢
    have h1 : a.natAbs ≤ max a.natAbs (maxCoeff cs) := Nat.le_max_left _ _
    have h2 : maxCoeff cs ≤ max a.natAbs (maxCoeff cs) := Nat.le_max_right _ _
    have h3 : cs.length * maxCoeff cs ≤ cs.length * max a.natAbs (maxCoeff cs) :=
      Nat.mul_le_mul_left cs.length h2
    have h4 : (cs.length + 1) * max a.natAbs (maxCoeff cs) =
        cs.length * max a.natAbs (maxCoeff cs) + max a.natAbs (maxCoeff cs) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

theorem polyHeight_add_le (P Q : IntPoly) :
    polyHeight (polyAdd P Q) ≤ polyHeight P + polyHeight Q := by
  induction P generalizing Q with
  | nil =>
    simp only [polyAdd, polyHeight, maxCoeff, Nat.zero_add]
    exact Nat.le_refl _
  | cons a as ih =>
    cases Q with
    | nil =>
      simp only [polyAdd, polyHeight, maxCoeff, Nat.add_zero]
      exact Nat.le_refl _
    | cons b bs =>
      have hrec := ih bs
      simp only [polyAdd, polyHeight, maxCoeff] at hrec ⊢
      have hab : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
      omega

theorem polyL1Norm_add_le (P Q : IntPoly) :
    polyL1Norm (polyAdd P Q) ≤ polyL1Norm P + polyL1Norm Q := by
  induction P generalizing Q with
  | nil => simp [polyAdd, polyL1Norm]
  | cons a as ih =>
    cases Q with
    | nil => simp [polyAdd, polyL1Norm]
    | cons b bs =>
      have hrec := ih bs
      simp only [polyAdd, polyL1Norm]
      have hab : (a + b).natAbs ≤ a.natAbs + b.natAbs := Int.natAbs_add_le a b
      omega

theorem polyL1Norm_scale (c : Int) (P : IntPoly) :
    polyL1Norm (polyScale c P) = c.natAbs * polyL1Norm P := by
  induction P with
  | nil => simp [polyScale, polyL1Norm]
  | cons a as ih =>
    simp only [polyScale, polyL1Norm, Int.natAbs_mul, ih, Nat.mul_add]

theorem polyHeight_scale (c : Int) (P : IntPoly) :
    polyHeight (polyScale c P) = c.natAbs * polyHeight P := by
  induction P with
  | nil => simp [polyScale, polyHeight, maxCoeff]
  | cons a as ih =>
    simp only [polyScale, polyHeight, maxCoeff, Int.natAbs_mul] at ih ⊢
    rw [ih]
    by_cases h : a.natAbs ≤ maxCoeff as
    · have hm : c.natAbs * a.natAbs ≤ c.natAbs * maxCoeff as := Nat.mul_le_mul_left _ h
      rw [Nat.max_eq_right h, Nat.max_eq_right hm]
    · have h' : maxCoeff as ≤ a.natAbs := by omega
      have hm : c.natAbs * maxCoeff as ≤ c.natAbs * a.natAbs := Nat.mul_le_mul_left _ h'
      rw [Nat.max_eq_left h', Nat.max_eq_left hm]

theorem polyL1Norm_mul_le (P Q : IntPoly) :
    polyL1Norm (polyMul P Q) ≤ polyL1Norm P * polyL1Norm Q := by
  induction P with
  | nil => simp [polyMul, polyL1Norm]
  | cons a as ih =>
    simp only [polyMul, polyL1Norm]
    have hadd := polyL1Norm_add_le (polyScale a Q) (0 :: polyMul as Q)
    have hsc := polyL1Norm_scale a Q
    have h0 : polyL1Norm (0 :: polyMul as Q) = polyL1Norm (polyMul as Q) := by
      simp [polyL1Norm]
    rw [hsc, h0] at hadd
    rw [Nat.add_mul]
    exact Nat.le_trans hadd (Nat.add_le_add_left ih _)

theorem polyHeight_mul_le (P Q : IntPoly) :
    polyHeight (polyMul P Q) ≤ polyL1Norm P * polyHeight Q := by
  induction P with
  | nil => simp [polyMul, polyHeight, maxCoeff, polyL1Norm]
  | cons a as ih =>
    simp only [polyMul, polyL1Norm]
    have hadd := polyHeight_add_le (polyScale a Q) (0 :: polyMul as Q)
    have hsc := polyHeight_scale a Q
    have h0 : polyHeight (0 :: polyMul as Q) = polyHeight (polyMul as Q) := by
      simp [polyHeight, maxCoeff]
    rw [hsc, h0] at hadd
    rw [Nat.add_mul]
    exact Nat.le_trans hadd (Nat.add_le_add_left ih _)

theorem polyHeight_append (P Q : IntPoly) :
    polyHeight (P ++ Q) = max (polyHeight P) (polyHeight Q) := by
  induction P with
  | nil => simp [polyHeight, maxCoeff]
  | cons a as ih =>
    simp only [List.cons_append, polyHeight, maxCoeff] at ih ⊢
    rw [ih]
    omega

theorem polyHeight_reverse (P : IntPoly) : polyHeight P.reverse = polyHeight P := by
  induction P with
  | nil => rfl
  | cons a as ih =>
    rw [List.reverse_cons, polyHeight_append, ih]
    simp only [polyHeight, maxCoeff]
    omega

theorem polyL1Norm_append (P Q : IntPoly) :
    polyL1Norm (P ++ Q) = polyL1Norm P + polyL1Norm Q := by
  induction P with
  | nil => simp [polyL1Norm]
  | cons a as ih =>
    simp only [List.cons_append, polyL1Norm, ih, Nat.add_assoc]

theorem polyL1Norm_reverse (P : IntPoly) : polyL1Norm P.reverse = polyL1Norm P := by
  induction P with
  | nil => rfl
  | cons a as ih =>
    rw [List.reverse_cons, polyL1Norm_append, ih]
    simp only [polyL1Norm]
    omega

/-- Helper: inductive lower bound for homogeneous evaluation outside the Cauchy disk. -/
private theorem evalRatNum_cauchy_lower (P : IntPoly) (M : Nat) (a : Int) (b : Nat)
    (hne : lastCoeff P ≠ 0) (hmax : polyHeight P ≤ M)
    (hbig : b * (1 + M) ≤ a.natAbs) :
    b ^ (P.length - 1) ≤ (evalRatNum P a (b : Int)).natAbs := by
  induction P with
  | nil => exact False.elim (hne rfl)
  | cons c rest ih =>
    cases rest with
    | nil =>
      simp only [evalRatNum, List.length_singleton, Nat.sub_self, Nat.pow_zero]
      simp only [lastCoeff] at hne
      omega
    | cons c1 rest' =>
      have hne' : lastCoeff (c1 :: rest') ≠ 0 := hne
      have hc_le : c.natAbs ≤ M := by
        simp only [polyHeight, maxCoeff] at hmax
        omega
      have hmax' : polyHeight (c1 :: rest') ≤ M := by
        simp only [polyHeight, maxCoeff] at hmax ⊢
        omega
      have hrec : b ^ rest'.length ≤ (evalRatNum (c1 :: rest') a (b : Int)).natAbs := by
        simpa using ih hne' hmax'
      change b ^ (rest'.length + 1) ≤
        (c * (b : Int) ^ (rest'.length + 1) + a * evalRatNum (c1 :: rest') a (b : Int)).natAbs
      have hterm1 : (c * (b : Int) ^ (rest'.length + 1)).natAbs ≤ M * b ^ (rest'.length + 1) := by
        rw [Int.natAbs_mul, int_natAbs_pow, Int.natAbs_natCast]
        exact Nat.mul_le_mul_right _ hc_le
      have hterm2 : (1 + M) * b ^ (rest'.length + 1) ≤
          (a * evalRatNum (c1 :: rest') a (b : Int)).natAbs := by
        rw [Int.natAbs_mul]
        have hmul := Nat.mul_le_mul hbig hrec
        have hrew : b * (1 + M) * b ^ rest'.length = (1 + M) * b ^ (rest'.length + 1) := by
          rw [Nat.pow_succ, Nat.mul_comm b (1 + M), Nat.mul_assoc (1 + M) b (b ^ rest'.length),
              Nat.mul_comm b (b ^ rest'.length)]
        rw [← hrew]
        exact hmul
      have htri : (a * evalRatNum (c1 :: rest') a (b : Int)).natAbs ≤
          (c * (b : Int) ^ (rest'.length + 1) + a * evalRatNum (c1 :: rest') a (b : Int)).natAbs +
          (c * (b : Int) ^ (rest'.length + 1)).natAbs := by
        have hsub : a * evalRatNum (c1 :: rest') a (b : Int) =
            (c * (b : Int) ^ (rest'.length + 1) + a * evalRatNum (c1 :: rest') a (b : Int)) +
            (-(c * (b : Int) ^ (rest'.length + 1))) := by omega
        calc (a * evalRatNum (c1 :: rest') a (b : Int)).natAbs
            = ((c * (b : Int) ^ (rest'.length + 1) + a * evalRatNum (c1 :: rest') a (b : Int)) +
               (-(c * (b : Int) ^ (rest'.length + 1)))).natAbs := congrArg Int.natAbs hsub
          _ ≤ (c * (b : Int) ^ (rest'.length + 1) + a * evalRatNum (c1 :: rest') a (b : Int)).natAbs +
              (-(c * (b : Int) ^ (rest'.length + 1))).natAbs := Int.natAbs_add_le _ _
          _ = (c * (b : Int) ^ (rest'.length + 1) + a * evalRatNum (c1 :: rest') a (b : Int)).natAbs +
              (c * (b : Int) ^ (rest'.length + 1)).natAbs := by rw [Int.natAbs_neg]
      have hsplit : (1 + M) * b ^ (rest'.length + 1) =
          b ^ (rest'.length + 1) + M * b ^ (rest'.length + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Exact Rational Cauchy Root Bound (Strict):**
    If `evalRatNum P a b = 0` with `0 < b` and nonzero leading coefficient `lastCoeff P ≠ 0`,
    then `|a| < b * (1 + polyHeight P)`. -/
theorem rational_cauchy_root_bound_lt (P : IntPoly) (a : Int) (b : Nat)
    (hb : 0 < b) (hne : lastCoeff P ≠ 0) (hroot : evalRatNum P a (b : Int) = 0) :
    a.natAbs < b * (1 + polyHeight P) := by
  by_cases hbig : b * (1 + polyHeight P) ≤ a.natAbs
  · exfalso
    have hlow := evalRatNum_cauchy_lower P (polyHeight P) a b hne (Nat.le_refl _) hbig
    rw [hroot] at hlow
    have hpos : 0 < b ^ (P.length - 1) := Nat.pow_pos hb
    omega
  · omega

/-- **Exact Rational Cauchy Root Bound (`≤` Form):**
    If `evalRatNum P a b = 0` with `0 < b` and `lastCoeff P ≠ 0`, then `|a| ≤ b * (1 + polyHeight P)`. -/
theorem rational_cauchy_root_bound (P : IntPoly) (a : Int) (b : Nat)
    (hb : 0 < b) (hne : lastCoeff P ≠ 0) (hroot : evalRatNum P a (b : Int) = 0) :
    a.natAbs ≤ b * (1 + polyHeight P) :=
  Nat.le_of_lt (rational_cauchy_root_bound_lt P a b hb hne hroot)

/-- Exact evaluation formula for appending a top-degree term `c` to a non-empty polynomial. -/
theorem evalRatNum_append_singleton : ∀ (P : IntPoly) (c x y : Int),
    P ≠ [] →
    evalRatNum (P ++ [c]) x y = evalRatNum P x y * y + c * x ^ P.length
  | [], _, _, _, h => False.elim (h rfl)
  | [a], c, x, y, _ => by
    simp only [List.singleton_append, evalRatNum, List.length_singleton, List.length_nil,
      Nat.zero_add, Int.pow_one]
    rw [Int.mul_comm x c]
  | a :: b :: cs, c, x, y, _ => by
    have ih := evalRatNum_append_singleton (b :: cs) c x y (by simp)
    change evalRatNum (a :: ((b :: cs) ++ [c])) x y = _
    simp only [List.cons_append, evalRatNum, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add] at ih ⊢
    rw [ih, Int.mul_add, Int.add_mul, Int.pow_succ y (cs.length + 1), Int.pow_succ x (cs.length + 1)]
    have h1 : a * (y ^ (cs.length + 1) * y) = a * y ^ (cs.length + 1) * y :=
      (Int.mul_assoc a (y ^ (cs.length + 1)) y).symm
    have h2 : x * (evalRatNum (b :: cs) x y * y) = x * evalRatNum (b :: cs) x y * y :=
      (Int.mul_assoc x _ y).symm
    have h3 : x * (c * x ^ (cs.length + 1)) = c * (x ^ (cs.length + 1) * x) := by
      rw [Int.mul_left_comm x c, Int.mul_comm x (x ^ (cs.length + 1))]
    rw [h1, h2, h3]
    omega

/-- Exact reciprocal symmetry of homogeneous evaluation:
    `evalRatNum P.reverse y x = evalRatNum P x y` for every `P : IntPoly`. -/
theorem evalRatNum_reverse (P : IntPoly) (x y : Int) :
    evalRatNum P.reverse y x = evalRatNum P x y := by
  induction P with
  | nil => rfl
  | cons a cs ih =>
    cases cs with
    | nil => rfl
    | cons b rest =>
      rw [List.reverse_cons]
      have hne : (b :: rest).reverse ≠ [] := by simp
      rw [evalRatNum_append_singleton _ a y x hne, ih, List.length_reverse]
      simp only [evalRatNum, List.length_cons]
      rw [Int.mul_comm (evalRatNum (b :: rest) x y) x]
      omega

theorem lastCoeff_reverse_cons (a : Int) (cs : IntPoly) :
    lastCoeff (a :: cs).reverse = a := by
  rw [List.reverse_cons]
  have hlast : ∀ (L : IntPoly) (c : Int), lastCoeff (L ++ [c]) = c := by
    intro L c
    induction L with
    | nil => rfl
    | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys => exact ih
  exact hlast cs.reverse a

/-- **Exact Reciprocal Cauchy Nonzero Root Lower Bound:**
    If `a / b` (`a ≠ 0`, `0 < b`) is a root of `c₀ :: cs` with `c₀ ≠ 0`, then
    `b < |a| * (1 + polyHeight (c₀ :: cs))` (equivalently `|a / b| > 1 / (1 + H(P))`). -/
theorem nonzero_root_reciprocal_cauchy_lower_bound (c0 : Int) (cs : IntPoly)
    (a : Int) (b : Nat) (ha : a ≠ 0) (hc0 : c0 ≠ 0)
    (hroot : evalRatNum (c0 :: cs) a (b : Int) = 0) :
    b < a.natAbs * (1 + polyHeight (c0 :: cs)) := by
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hrev_root : evalRatNum (c0 :: cs).reverse (b : Int) a = 0 := by
    rw [evalRatNum_reverse]
    exact hroot
  have hrev_last : lastCoeff (c0 :: cs).reverse ≠ 0 := by
    rw [lastCoeff_reverse_cons]
    exact hc0
  -- Handle sign of `a` via `evalRatNum_scale` by `-1` or directly by splitting `a = |a|` vs `-|a|`
  have hneg_eval : ∀ (Q : IntPoly) (x y : Int),
      evalRatNum Q (-x) (-y) = (if (Q.length - 1) % 2 = 0 then 1 else -1) * evalRatNum Q x y := by
    intro Q x y
    induction Q with
    | nil => simp [evalRatNum]
    | cons u rest ih =>
      cases rest with
      | nil => simp [evalRatNum]
      | cons v rest' =>
        simp only [evalRatNum, List.length_cons, Nat.add_sub_cancel] at ih ⊢
        rw [ih]
        have hpow_neg : ∀ n : Nat, (-y) ^ n = (if n % 2 = 0 then 1 else -1) * y ^ n := by
          intro n
          induction n with
          | zero => simp
          | succ k ihk =>
            rw [Int.pow_succ, Int.pow_succ, ihk]
            by_cases hk : k % 2 = 0
            · have hk1 : (k + 1) % 2 ≠ 0 := by omega
              simp only [hk, hk1, ↓reduceIte, Int.one_mul, Int.mul_neg, Int.neg_mul]
            · have hk1 : (k + 1) % 2 = 0 := by omega
              simp only [hk, hk1, ↓reduceIte, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.one_mul]
        rw [hpow_neg (rest'.length + 1)]
        by_cases hp : rest'.length % 2 = 0
        · have hp1 : (rest'.length + 1) % 2 ≠ 0 := by omega
          simp only [hp, hp1, ↓reduceIte, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.mul_add]
        · have hp1 : (rest'.length + 1) % 2 = 0 := by omega
          simp only [hp, hp1, ↓reduceIte, Int.one_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg,
            Int.mul_add]
  have hrev_abs_root : evalRatNum (c0 :: cs).reverse (if 0 ≤ a then (b : Int) else -(b : Int))
      (a.natAbs : Int) = 0 := by
    by_cases hsign : 0 ≤ a
    · have ha_eq : (a.natAbs : Int) = a := Int.natAbs_of_nonneg hsign
      simp only [hsign, ↓reduceIte, ha_eq]
      exact hrev_root
    · have ha_eq : (a.natAbs : Int) = -a := by omega
      simp only [hsign, ↓reduceIte, ha_eq]
      rw [hneg_eval, hrev_root, Int.mul_zero]
  have hbound := rational_cauchy_root_bound_lt (c0 :: cs).reverse
    (if 0 ≤ a then (b : Int) else -(b : Int)) a.natAbs ha_pos hrev_last hrev_abs_root
  rw [polyHeight_reverse] at hbound
  have hb_abs : (if 0 ≤ a then (b : Int) else -(b : Int)).natAbs = b := by
    split <;> simp [Int.natAbs_neg, Int.natAbs_natCast]
  rw [hb_abs] at hbound
  exact hbound

/-! ## Section 2: Exact Liouville Rational-Approximation & Zero-Forcing Lower Bound -/

/-- Rational polynomial value `P(a/b) = evalRatNum P a b / b^d` as an exact `RatQ`. -/
def evalRatQ (P : IntPoly) (a : Int) (b : Nat) (hb : 0 < b) : RatQ :=
  ⟨evalRatNum P a (b : Int), b ^ (P.length - 1), Nat.pow_pos hb⟩

/-- **Fundamental Integer-Denominator Separation (`evalRatNum_ne_zero_ge_one`):**
    If `evalRatNum P a b ≠ 0`, then `1 ≤ |evalRatNum P a b|` (hence `|P(a/b)| ≥ 1 / b^d`). -/
theorem evalRatNum_ne_zero_ge_one (P : IntPoly) (a b : Int)
    (hne : evalRatNum P a b ≠ 0) :
    1 ≤ (evalRatNum P a b).natAbs ∧ 1 ≤ intAbs (evalRatNum P a b) := by
  have h1 : 1 ≤ (evalRatNum P a b).natAbs := Int.natAbs_pos.mpr hne
  have h2 : 1 ≤ intAbs (evalRatNum P a b) := by
    unfold intAbs
    split <;> omega
  exact ⟨h1, h2⟩

/-- Exact `RatQ` form of the integer-denominator lower bound:
    `evalRatNum P a b ≠ 0 → 1 / b^d ≤ |P(a/b)|`. -/
theorem evalRatQ_ne_zero_ge_inv_pow (P : IntPoly) (a : Int) (b : Nat) (hb : 0 < b)
    (hne : evalRatNum P a (b : Int) ≠ 0) :
    qLe ⟨1, b ^ (P.length - 1), Nat.pow_pos hb⟩ (qAbs (evalRatQ P a b hb)) := by
  unfold qLe qAbs evalRatQ
  dsimp only
  have hge := (evalRatNum_ne_zero_ge_one P a (b : Int) hne).2
  change 1 * ((b ^ (P.length - 1) : Nat) : Int) ≤
    intAbs (evalRatNum P a (b : Int)) * ((b ^ (P.length - 1) : Nat) : Int)
  exact Int.mul_le_mul_of_nonneg_right hge (Int.natCast_nonneg _)

/-- Exact homogeneity scaling identity for `evalRatNum`:
    `evalRatNum P (x * k) (y * k) = k ^ (P.length - 1) * evalRatNum P x y`. -/
theorem evalRatNum_scale (P : IntPoly) (x y k : Int) :
    evalRatNum P (x * k) (y * k) = k ^ (P.length - 1) * evalRatNum P x y := by
  induction P with
  | nil => simp [evalRatNum]
  | cons a rest ih =>
    cases rest with
    | nil => simp [evalRatNum]
    | cons b rest' =>
      simp only [evalRatNum, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      rw [ih]
      have hpow_mul : ∀ n : Nat, (y * k) ^ n = y ^ n * k ^ n := by
        intro n
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [Int.pow_succ, Int.pow_succ, Int.pow_succ, ihm]
          rw [Int.mul_assoc (y ^ m) (k ^ m) (y * k),
              Int.mul_left_comm (k ^ m) y k,
              ← Int.mul_assoc (y ^ m) y (k ^ m * k),
              Int.mul_comm (k ^ m) k]
      rw [hpow_mul (rest'.length + 1), Int.mul_add]
      have t1 : a * (y ^ (rest'.length + 1) * k ^ (rest'.length + 1)) =
          k ^ (rest'.length + 1) * (a * y ^ (rest'.length + 1)) := by
        rw [Int.mul_comm (y ^ (rest'.length + 1)) (k ^ (rest'.length + 1)),
            Int.mul_left_comm a (k ^ (rest'.length + 1))]
      have t2 : x * k * (k ^ rest'.length * evalRatNum (b :: rest') x y) =
          k ^ (rest'.length + 1) * (x * evalRatNum (b :: rest') x y) := by
        rw [Int.pow_succ, Int.mul_assoc x k, ← Int.mul_assoc k (k ^ rest'.length),
            Int.mul_comm k (k ^ rest'.length), Int.mul_left_comm x (k ^ rest'.length * k)]
      rw [t1, t2]

/-- Exact upper bound on `|evalRatNum P u B|` when `|u| ≤ R * B` (`1 ≤ R`):
    `|evalRatNum P u B| ≤ polyL1Norm P * (R * B) ^ (P.length - 1)`. -/
theorem evalRatNum_abs_le (P : IntPoly) (u : Int) (B R : Nat)
    (hR : 1 ≤ R) (hu : u.natAbs ≤ R * B) :
    (evalRatNum P u (B : Int)).natAbs ≤ polyL1Norm P * (R * B) ^ (P.length - 1) := by
  induction P with
  | nil => simp [evalRatNum, polyL1Norm]
  | cons a rest ih =>
    cases rest with
    | nil => simp [evalRatNum, polyL1Norm]
    | cons b rest' =>
      simp only [evalRatNum, polyL1Norm, List.length_cons, Nat.add_sub_cancel] at ih ⊢
      have htri := Int.natAbs_add_le (a * (B : Int) ^ (rest'.length + 1))
        (u * evalRatNum (b :: rest') u (B : Int))
      have hB_le : B ≤ R * B := by
        have h1 : 1 * B ≤ R * B := Nat.mul_le_mul_right B hR
        simpa using h1
      have h1 : (a * (B : Int) ^ (rest'.length + 1)).natAbs ≤
          a.natAbs * (R * B) ^ (rest'.length + 1) := by
        rw [Int.natAbs_mul, int_natAbs_pow, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left a.natAbs (Nat.pow_le_pow_left hB_le _)
      have h2 : (u * evalRatNum (b :: rest') u (B : Int)).natAbs ≤
          (b.natAbs + polyL1Norm rest') * (R * B) ^ (rest'.length + 1) := by
        rw [Int.natAbs_mul]
        have hm := Nat.mul_le_mul hu ih
        have hrew : (R * B) * ((b.natAbs + polyL1Norm rest') * (R * B) ^ rest'.length) =
            (b.natAbs + polyL1Norm rest') * (R * B) ^ (rest'.length + 1) := by
          rw [Nat.pow_succ, Nat.mul_left_comm (R * B) (b.natAbs + polyL1Norm rest'),
              Nat.mul_comm (R * B) ((R * B) ^ rest'.length)]
        rw [← hrew]
        exact hm
      rw [Nat.add_mul]
      exact Nat.le_trans htri (Nat.add_le_add h1 h2)

/-- **Exact Algebraic Polynomial Lipschitz Inequality (ZERO Real Analysis):**
    For any `P : IntPoly`, `1 ≤ R`, and `|u|, |v| ≤ R * B`:
      `|evalRatNum P u B - evalRatNum P v B| ≤ (P.length - 1) * polyL1Norm P * (R * B)^(P.length - 2) * |u - v|`. -/
theorem evalRatNum_lipschitz (P : IntPoly) (u v : Int) (B R : Nat)
    (hR : 1 ≤ R) (hu : u.natAbs ≤ R * B) (hv : v.natAbs ≤ R * B) :
    (evalRatNum P u (B : Int) - evalRatNum P v (B : Int)).natAbs ≤
      (P.length - 1) * polyL1Norm P * (R * B) ^ (P.length - 2) * (u - v).natAbs := by
  induction P with
  | nil => simp [evalRatNum]
  | cons a rest ih =>
    cases rest with
    | nil => simp [evalRatNum]
    | cons b rest' =>
      cases rest' with
      | nil =>
        -- Degree 1: `(a * B + u * b) - (a * B + v * b) = (u - v) * b`
        simp only [evalRatNum, polyL1Norm, List.length_cons, List.length_nil]
        have hdiff : a * (B : Int) ^ 1 + u * b - (a * (B : Int) ^ 1 + v * b) = (u - v) * b := by
          rw [Int.sub_mul]; omega
        rw [hdiff, Int.natAbs_mul, Nat.mul_comm (u - v).natAbs b.natAbs]
        have h1 : b.natAbs ≤ 1 * (a.natAbs + (b.natAbs + 0)) * (R * B) ^ 0 := by
          simp only [Nat.pow_zero, Nat.mul_one, Nat.one_mul, Nat.add_zero]
          omega
        exact Nat.mul_le_mul_right _ h1
      | cons c rest'' =>
        -- Degree ≥ 2: `evalRatNum (a :: q) u B - evalRatNum (a :: q) v B =`
        -- `(u - v) * evalRatNum q u B + v * (evalRatNum q u B - evalRatNum q v B)`
        let q := b :: c :: rest''
        have hsplit : evalRatNum (a :: q) u (B : Int) - evalRatNum (a :: q) v (B : Int) =
            (u - v) * evalRatNum q u (B : Int) +
            v * (evalRatNum q u (B : Int) - evalRatNum q v (B : Int)) := by
          change (a * (B : Int) ^ ((c :: rest'').length + 1) + u * evalRatNum q u (B : Int)) -
                 (a * (B : Int) ^ ((c :: rest'').length + 1) + v * evalRatNum q v (B : Int)) = _
          rw [Int.sub_mul, Int.mul_sub]
          omega
        rw [hsplit]
        have htri := Int.natAbs_add_le
          ((u - v) * evalRatNum q u (B : Int))
          (v * (evalRatNum q u (B : Int) - evalRatNum q v (B : Int)))
        have hval := evalRatNum_abs_le q u B R hR hu
        have hterm1 : ((u - v) * evalRatNum q u (B : Int)).natAbs ≤
            polyL1Norm q * (R * B) ^ (rest''.length + 1) * (u - v).natAbs := by
          rw [Int.natAbs_mul, Nat.mul_comm (u - v).natAbs]
          exact Nat.mul_le_mul_right _ (by simpa [q] using hval)
        have hterm2 : (v * (evalRatNum q u (B : Int) - evalRatNum q v (B : Int))).natAbs ≤
            (rest''.length + 1) * polyL1Norm q * (R * B) ^ (rest''.length + 1) * (u - v).natAbs := by
          rw [Int.natAbs_mul]
          have hih' : (evalRatNum q u (B : Int) - evalRatNum q v (B : Int)).natAbs ≤
              (rest''.length + 1) * polyL1Norm q * (R * B) ^ rest''.length * (u - v).natAbs := by
            simpa [q] using ih
          have hm := Nat.mul_le_mul hv hih'
          have hrew : (R * B) * ((rest''.length + 1) * polyL1Norm q * (R * B) ^ rest''.length * (u - v).natAbs) =
              (rest''.length + 1) * polyL1Norm q * (R * B) ^ (rest''.length + 1) * (u - v).natAbs := by
            rw [Nat.pow_succ, ← Nat.mul_assoc (R * B) ((rest''.length + 1) * polyL1Norm q * (R * B) ^ rest''.length),
                Nat.mul_left_comm (R * B) ((rest''.length + 1) * polyL1Norm q) ((R * B) ^ rest''.length),
                Nat.mul_comm (R * B) ((R * B) ^ rest''.length),
                ← Nat.mul_assoc ((rest''.length + 1) * polyL1Norm q) ((R * B) ^ rest''.length) (R * B)]
          rw [← hrew]
          exact hm
        have hsum : polyL1Norm q * (R * B) ^ (rest''.length + 1) * (u - v).natAbs +
            (rest''.length + 1) * polyL1Norm q * (R * B) ^ (rest''.length + 1) * (u - v).natAbs =
            (rest''.length + 2) * polyL1Norm q * (R * B) ^ (rest''.length + 1) * (u - v).natAbs := by
          have h2 : rest''.length + 2 = 1 + (rest''.length + 1) := by omega
          have h1 : (rest''.length + 2) * polyL1Norm q =
              polyL1Norm q + (rest''.length + 1) * polyL1Norm q := by
            rw [h2, Nat.add_mul, Nat.one_mul]
          rw [h1, Nat.add_mul (polyL1Norm q), Nat.add_mul (polyL1Norm q * (R * B) ^ (rest''.length + 1))]
        have hmono : polyL1Norm q ≤ polyL1Norm (a :: q) := by
          simp only [polyL1Norm]; omega
        have hstep : (rest''.length + 2) * polyL1Norm q * (R * B) ^ (rest''.length + 1) * (u - v).natAbs ≤
            (rest''.length + 2) * polyL1Norm (a :: q) * (R * B) ^ (rest''.length + 1) * (u - v).natAbs :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmono))
        have hcomb := Nat.le_trans htri (Nat.add_le_add hterm1 hterm2)
        rw [hsum] at hcomb
        have hres := Nat.le_trans hcomb hstep
        simpa [q] using hres

/-- **Exact Cleared-Denominator Liouville Separation Theorem (`liouville_separation_int`):**
    If `P ∈ ℤ[x]` has degree `d = P.length - 1 ≥ 1`, `evalRatNum P a b ≠ 0` (`0 < b`),
    `evalRatNum P nr dr = 0` (`0 < dr`), and both `a/b` and `nr/dr` lie in `[-R, R]` (`1 ≤ R`),
    then:
      `dr ≤ (d * polyL1Norm P * R ^ (d - 1) * b ^ (d - 1)) * (a * dr - nr * b).natAbs`
    (equivalently `|a / b - nr / dr| ≥ 1 / (d * polyL1Norm P * R ^ (d - 1) * b ^ d)`). -/
theorem liouville_separation_int (P : IntPoly) (a nr : Int) (b dr R : Nat)
    (hdeg : 2 ≤ P.length) (hdr : 0 < dr) (hR : 1 ≤ R)
    (haR : a.natAbs ≤ R * b) (hrR : nr.natAbs ≤ R * dr)
    (hne : evalRatNum P a (b : Int) ≠ 0)
    (hroot : evalRatNum P nr (dr : Int) = 0) :
    dr ≤ ((P.length - 1) * polyL1Norm P * R ^ (P.length - 2) * b ^ (P.length - 2)) *
         (a * (dr : Int) - nr * (b : Int)).natAbs := by
  let B : Nat := b * dr
  let u : Int := a * (dr : Int)
  let v : Int := nr * (b : Int)
  have hu : u.natAbs ≤ R * B := by
    simp only [u, B, Int.natAbs_mul, Int.natAbs_natCast]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right dr haR
  have hv : v.natAbs ≤ R * B := by
    simp only [v, B, Int.natAbs_mul, Int.natAbs_natCast]
    have h1 := Nat.mul_le_mul_right b hrR
    rw [Nat.mul_assoc R dr b, Nat.mul_comm dr b] at h1
    exact h1
  have hu_eval : evalRatNum P u (B : Int) = ((dr : Int) ^ (P.length - 1)) * evalRatNum P a (b : Int) := by
    have hB : (B : Int) = (b : Int) * (dr : Int) := by simp [B]
    rw [hB]
    exact evalRatNum_scale P a (b : Int) (dr : Int)
  have hv_eval : evalRatNum P v (B : Int) = 0 := by
    have hB : (B : Int) = (dr : Int) * (b : Int) := by simp [B, Int.mul_comm]
    rw [hB, evalRatNum_scale P nr (dr : Int) (b : Int), hroot, Int.mul_zero]
  have hlip := evalRatNum_lipschitz P u v B R hR hu hv
  rw [hu_eval, hv_eval, Int.sub_zero, Int.natAbs_mul, int_natAbs_pow, Int.natAbs_natCast] at hlip
  have hge1 : 1 ≤ (evalRatNum P a (b : Int)).natAbs := (evalRatNum_ne_zero_ge_one P a (b : Int) hne).1
  have hlow : dr ^ (P.length - 1) ≤ dr ^ (P.length - 1) * (evalRatNum P a (b : Int)).natAbs := by
    have h := Nat.mul_le_mul_left (dr ^ (P.length - 1)) hge1
    simpa using h
  have hcomb := Nat.le_trans hlow hlip
  -- Cancel `dr ^ (P.length - 2) > 0` from both sides
  have hd_split : P.length - 1 = (P.length - 2) + 1 := by omega
  have hpow_lhs : dr ^ (P.length - 1) = dr ^ (P.length - 2) * dr := by
    rw [hd_split, Nat.pow_succ]
  have hpow_rhs : (R * B) ^ (P.length - 2) =
      dr ^ (P.length - 2) * (R ^ (P.length - 2) * b ^ (P.length - 2)) := by
    simp only [B]
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_comm (b ^ (P.length - 2)) (dr ^ (P.length - 2)),
        ← Nat.mul_assoc, Nat.mul_comm (R ^ (P.length - 2)) (dr ^ (P.length - 2)), Nat.mul_assoc]
  rw [hpow_lhs, hpow_rhs] at hcomb
  have hrew_rhs :
      (P.length - 1) * polyL1Norm P * (dr ^ (P.length - 2) * (R ^ (P.length - 2) * b ^ (P.length - 2))) *
        (u - v).natAbs =
      dr ^ (P.length - 2) *
        (((P.length - 1) * polyL1Norm P * R ^ (P.length - 2) * b ^ (P.length - 2)) * (u - v).natAbs) := by
    rw [Nat.mul_left_comm ((P.length - 1) * polyL1Norm P) (dr ^ (P.length - 2)),
        Nat.mul_assoc (dr ^ (P.length - 2)),
        Nat.mul_assoc ((P.length - 1) * polyL1Norm P) (R ^ (P.length - 2)) (b ^ (P.length - 2))]
  rw [hrew_rhs] at hcomb
  exact Nat.le_of_mul_le_mul_left hcomb (Nat.pow_pos hdr)

private theorem polyL1Norm_pos_of_evalRatNum_ne_zero {P : IntPoly} {a b : Int}
    (hne : evalRatNum P a b ≠ 0) : 0 < polyL1Norm P := by
  induction P with
  | nil => exact False.elim (hne rfl)
  | cons u rs ih =>
    cases rs with
    | nil =>
      simp only [evalRatNum] at hne
      simp only [polyL1Norm]
      omega
    | cons v rs' =>
      by_cases hu : u = 0
      · simp only [evalRatNum, hu, Int.zero_mul, Int.zero_add] at hne
        have hne' : evalRatNum (v :: rs') a b ≠ 0 := fun h0 => hne (by rw [h0, Int.mul_zero])
        have hpos := ih hne'
        simp only [polyL1Norm] at hpos ⊢
        omega
      · simp only [polyL1Norm]
        omega

/-- **Exact `RatQ` Liouville Separation Theorem (`liouville_separation_ratQ`):**
    With `M := d * polyL1Norm P * (R + 1) ^ d` (`d = P.length - 1 ≥ 1`), whenever
    `evalRatNum P a b ≠ 0` and `evalRatNum P nr dr = 0` on `[a/b, (a + 2)/b]` with `|a| ≤ R * b`,
    `2 ≤ b`, `0 < dr`, we have the exact `RatQ` lower bound:
      `1 / (M * b ^ d) ≤ |nr / dr - a / b|`! -/
theorem liouville_separation_ratQ (P : IntPoly) (a nr : Int) (b dr R : Nat)
    (hdeg : 2 ≤ P.length) (hb2 : 2 ≤ b) (hdr : 0 < dr)
    (haR : a.natAbs ≤ R * b)
    (hlo : a * (dr : Int) ≤ nr * (b : Int))
    (hhi : nr * (b : Int) ≤ (a + 2) * (dr : Int))
    (hne : evalRatNum P a (b : Int) ≠ 0)
    (hroot : evalRatNum P nr (dr : Int) = 0) :
    let d := P.length - 1
    let M := d * polyL1Norm P * (R + 1) ^ d
    have hMpos : 0 < M * b ^ d :=
      Nat.mul_pos
        (Nat.mul_pos (Nat.mul_pos (by omega : 0 < d) (polyL1Norm_pos_of_evalRatNum_ne_zero hne))
          (Nat.pow_pos (Nat.succ_pos R)))
        (Nat.pow_pos (by omega : 0 < b))
    qLe ⟨1, M * b ^ d, hMpos⟩ (qAbs (qSub ⟨nr, dr, hdr⟩ ⟨a, b, by omega⟩)) := by
  intro d M hMpos
  have hb : 0 < b := by omega
  -- Bound `|a| ≤ (R + 1) * b` and `|nr| ≤ (R + 1) * dr` from `a/b ≤ nr/dr ≤ (a + 2)/b` and `2 ≤ b`
  have haR1 : a.natAbs ≤ (R + 1) * b := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hrR1 : nr.natAbs ≤ (R + 1) * dr := by
    have hnb : nr.natAbs * b ≤ (R + 1) * dr * b := by
      have h1 : (nr * (b : Int)).natAbs ≤ (R * b + 2) * dr := by
        have ha_int_le : -((R * b : Nat) : Int) ≤ a ∧ a ≤ ((R * b : Nat) : Int) := by
          have : a.natAbs ≤ R * b := haR
          omega
        have hlo' : -(((R * b + 2) * dr : Nat) : Int) ≤ nr * (b : Int) := by
          have hm : -((R * b : Nat) : Int) * (dr : Int) ≤ a * (dr : Int) :=
            Int.mul_le_mul_of_nonneg_right ha_int_le.1 (Int.natCast_nonneg dr)
          have hcast : (((R * b + 2) * dr : Nat) : Int) =
              ((R * b : Nat) : Int) * (dr : Int) + 2 * (dr : Int) := by
            rw [Nat.add_mul]
            push_cast
            rfl
          rw [Int.neg_mul] at hm
          rw [hcast]
          have hdr0 : (0 : Int) ≤ (dr : Int) := Int.natCast_nonneg dr
          omega
        have hhi' : nr * (b : Int) ≤ (((R * b + 2) * dr : Nat) : Int) := by
          have hm : (a + 2) * (dr : Int) ≤ (((R * b : Nat) : Int) + 2) * (dr : Int) :=
            Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg dr)
          have hcast : (((R * b + 2) * dr : Nat) : Int) =
              (((R * b : Nat) : Int) + 2) * (dr : Int) := by push_cast; rfl
          rw [hcast]
          exact Int.le_trans hhi hm
        omega
      rw [Int.natAbs_mul, Int.natAbs_natCast] at h1
      have h2 : (R * b + 2) * dr ≤ (R + 1) * dr * b := by
        have h3 : R * b + 2 ≤ (R + 1) * b := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h4 := Nat.mul_le_mul_right dr h3
        rw [Nat.mul_right_comm (R + 1) b dr] at h4
        exact h4
      exact Nat.le_trans h1 h2
    exact Nat.le_of_mul_le_mul_right hnb hb
  have hsep := liouville_separation_int P a nr b dr (R + 1) hdeg hdr (Nat.succ_pos R)
    haR1 hrR1 hne hroot
  -- Strengthen `R1 ^ (d - 1)` to `R1 ^ d` (`1 ≤ R + 1`)
  have hpow_le : (R + 1) ^ (P.length - 2) ≤ (R + 1) ^ d :=
    Nat.pow_le_pow_right (Nat.succ_pos R) (by omega)
  have hsep2 : dr ≤ (M * b ^ (P.length - 2)) * (a * (dr : Int) - nr * (b : Int)).natAbs := by
    have hcoeff : (P.length - 1) * polyL1Norm P * (R + 1) ^ (P.length - 2) * b ^ (P.length - 2) ≤
        M * b ^ (P.length - 2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow_le)
    exact Nat.le_trans hsep (Nat.mul_le_mul_right _ hcoeff)
  -- Convert to `qLe ⟨1, M * b ^ d, hMpos⟩ (qAbs (qSub ⟨nr, dr, hdr⟩ ⟨a, b, hb⟩))`
  unfold qLe qAbs qSub qAdd qNeg
  dsimp only
  have hnum_abs : intAbs (nr * (b : Int) + -a * (dr : Int)) =
      ((a * (dr : Int) - nr * (b : Int)).natAbs : Int) := by
    unfold intAbs
    rw [Int.neg_mul]
    split <;> omega
  change 1 * ((dr * b : Nat) : Int) ≤
    intAbs (nr * (b : Int) + -a * (dr : Int)) * ((M * b ^ d : Nat) : Int)
  rw [hnum_abs, Int.one_mul]
  have hnat : dr * b ≤ (a * (dr : Int) - nr * (b : Int)).natAbs * (M * b ^ d) := by
    have hm := Nat.mul_le_mul_right b hsep2
    have hpow_b : b ^ (P.length - 2) * b = b ^ d := by
      have hd_eq : d = (P.length - 2) + 1 := by omega
      rw [hd_eq, Nat.pow_succ]
    have hrew : M * b ^ (P.length - 2) * (a * (dr : Int) - nr * (b : Int)).natAbs * b =
        (a * (dr : Int) - nr * (b : Int)).natAbs * (M * b ^ d) := by
      rw [Nat.mul_right_comm (M * b ^ (P.length - 2)) _ b,
          Nat.mul_assoc M (b ^ (P.length - 2)) b, hpow_b, Nat.mul_comm]
    rw [hrew] at hm
    exact hm
  exact_mod_cast hnat

/-! ## Section 3: Exact `T = (4 * h)^(10 * m^4)` Zero-Forcing Gap Theorem -/

/-- The `TargetIFormula` precision modulus `T(m, h) = (4 * h) ^ (10 * m ^ 4)`. -/
def targetPrecisionT (m h : Nat) : Nat := (4 * h) ^ (10 * m ^ 4)

theorem targetPrecisionT_pos (m h : Nat) (hh : 2 ≤ h) : 0 < targetPrecisionT m h :=
  Nat.pow_pos (by omega : 0 < 4 * h)

/-- Helper: `n + 1 ≤ 2 ^ n` for all `n ≥ 1`. -/
theorem succ_le_two_pow : ∀ n : Nat, 1 ≤ n → n + 1 ≤ 2 ^ n
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := succ_le_two_pow (k + 1) (by omega)
    rw [Nat.pow_succ]
    omega

/-- Helper: `n ≤ 8 ^ (n - 1)` for all `n ≥ 1`. -/
theorem le_eight_pow_pred : ∀ n : Nat, 1 ≤ n → n ≤ 8 ^ (n - 1)
  | 0, h => by omega
  | 1, _ => by decide
  | k + 2, _ => by
    have ih := le_eight_pow_pred (k + 1) (by omega)
    have h1 : k + 2 - 1 = (k + 1 - 1) + 1 := by omega
    rw [h1, Nat.pow_succ]
    omega

/-- Helper: power-tower monotonicity `m ≤ m^2 ≤ m^3 ≤ m^4` for `1 ≤ m`. -/
theorem m_pow_chain {m : Nat} (hm : 1 ≤ m) :
    m ≤ m ^ 2 ∧ m ^ 2 ≤ m ^ 3 ∧ m ^ 3 ≤ m ^ 4 := by
  have h1 : m ^ 1 ≤ m ^ 2 := Nat.pow_le_pow_right hm (by decide)
  have h2 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm (by decide)
  have h3 : m ^ 3 ≤ m ^ 4 := Nat.pow_le_pow_right hm (by decide)
  simpa using And.intro h1 (And.intro h2 h3)

/-- **Exact `TargetIFormula` Modulus Domination Suite (`targetIFormula_T_dominates_liouville`):**
    For ALL `m ≥ 1` and `h ≥ 2`, `T = (4 * h)^(10 * m^4)` strictly dominates:
    1. `(m + 1) * h * (h + 2)^m < T`
    2. `128 * h * (m * h)^(4 * m^2) < T`
    3. `(2 * h)^(4 * m^2) < T`
    4. `1 + (4 * h)^(2 * m^2) < T` (reciprocal-Cauchy zero-forcing bound)
    5. `m^2 * (m^2 + 1) * (4 * h)^(2 * m^2) * (4 * h)^(m^2) * (4 * h)^(2 * m^4) < T`
       (full Liouville separation denominator bound for degree `≤ m^2`, height `≤ (4*h)^(2*m^2)`). -/
theorem targetIFormula_T_dominates_liouville {m h : Nat} (hm : 1 ≤ m) (hh : 2 ≤ h) :
    (m + 1) * h * (h + 2) ^ m < targetPrecisionT m h ∧
    128 * h * (m * h) ^ (4 * m ^ 2) < targetPrecisionT m h ∧
    (2 * h) ^ (4 * m ^ 2) < targetPrecisionT m h ∧
    1 + (4 * h) ^ (2 * m ^ 2) < targetPrecisionT m h ∧
    m ^ 2 * (m ^ 2 + 1) * (4 * h) ^ (2 * m ^ 2) * (4 * h) ^ (m ^ 2) * (4 * h) ^ (2 * m ^ 4) <
      targetPrecisionT m h := by
  have h4h_ge8 : 8 ≤ 4 * h := by omega
  have h4h_gt1 : 1 < 4 * h := by omega
  have ⟨hm12, hm23, hm34⟩ := m_pow_chain hm
  have hm4_pos : 1 ≤ m ^ 4 := Nat.le_trans hm (Nat.le_trans hm12 (Nat.le_trans hm23 hm34))
  -- (1) `(m + 1) * h * (h + 2)^m < (4 * h)^(10 * m^4)`
  have h1 : (m + 1) * h * (h + 2) ^ m < targetPrecisionT m h := by
    have ha : m + 1 ≤ (4 * h) ^ m :=
      Nat.le_trans (succ_le_two_pow m hm) (Nat.pow_le_pow_left (by omega : 2 ≤ 4 * h) m)
    have hb : h < 4 * h := by omega
    have hc : (h + 2) ^ m ≤ (4 * h) ^ m := Nat.pow_le_pow_left (by omega : h + 2 ≤ 4 * h) m
    have hprod1 : (m + 1) * h < (4 * h) ^ m * (4 * h) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right h ha)
        (Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (by omega : 0 < 4 * h)))
    have hprod2 : (m + 1) * h * (h + 2) ^ m < (4 * h) ^ m * (4 * h) * (4 * h) ^ m :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hc)
        (Nat.mul_lt_mul_of_pos_right hprod1 (Nat.pow_pos (by omega : 0 < 4 * h)))
    have hexp : (4 * h) ^ m * (4 * h) * (4 * h) ^ m = (4 * h) ^ (2 * m + 1) := by
      rw [← Nat.pow_succ, ← Nat.pow_add]
      congr 1; omega
    rw [hexp] at hprod2
    have hpow_le : (4 * h) ^ (2 * m + 1) ≤ targetPrecisionT m h :=
      Nat.pow_le_pow_right (by omega : 0 < 4 * h) (by omega)
    exact Nat.lt_of_lt_of_le hprod2 hpow_le
  -- (2) `128 * h * (m * h)^(4 * m^2) < (4 * h)^(10 * m^4)`
  have h2 : 128 * h * (m * h) ^ (4 * m ^ 2) < targetPrecisionT m h := by
    have h128 : 128 * h < (4 * h) ^ 3 := by
      have hsq : 64 ≤ (4 * h) * (4 * h) := Nat.mul_le_mul h4h_ge8 h4h_ge8
      have h3 : (4 * h) ^ 3 = (4 * h) * (4 * h) * (4 * h) := by
        rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
      rw [h3]
      have h32 : 32 * (4 * h) < 64 * (4 * h) := Nat.mul_lt_mul_of_pos_right (by decide) (by omega)
      have h64 : 64 * (4 * h) ≤ (4 * h) * (4 * h) * (4 * h) := Nat.mul_le_mul_right (4 * h) hsq
      omega
    have hmh : m * h ≤ (4 * h) ^ m := by
      have hm_le : m ≤ (4 * h) ^ (m - 1) :=
        Nat.le_trans (le_eight_pow_pred m hm) (Nat.pow_le_pow_left h4h_ge8 (m - 1))
      have hprod := Nat.mul_le_mul hm_le (by omega : h ≤ 4 * h)
      have hpow : (4 * h) ^ (m - 1) * (4 * h) = (4 * h) ^ m := by
        rw [← Nat.pow_succ]
        congr 1
        omega
      rw [hpow] at hprod
      exact hprod
    have hmh_pow : (m * h) ^ (4 * m ^ 2) ≤ (4 * h) ^ (4 * m ^ 3) := by
      have hp1 := Nat.pow_le_pow_left hmh (4 * m ^ 2)
      rw [← Nat.pow_mul] at hp1
      have hexp : m * (4 * m ^ 2) = 4 * m ^ 3 := by
        rw [Nat.mul_left_comm m 4 (m ^ 2), Nat.pow_succ m 2, Nat.mul_comm m (m ^ 2)]
      rw [hexp] at hp1
      exact hp1
    have hcomb : 128 * h * (m * h) ^ (4 * m ^ 2) < (4 * h) ^ 3 * (4 * h) ^ (4 * m ^ 3) :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hmh_pow)
        (Nat.mul_lt_mul_of_pos_right h128 (Nat.pow_pos (by omega : 0 < 4 * h)))
    rw [← Nat.pow_add] at hcomb
    have hpow_le : (4 * h) ^ (3 + 4 * m ^ 3) ≤ targetPrecisionT m h :=
      Nat.pow_le_pow_right (by omega : 0 < 4 * h) (by omega)
    exact Nat.lt_of_lt_of_le hcomb hpow_le
  -- (3) `(2 * h)^(4 * m^2) < (4 * h)^(10 * m^4)`
  have h3 : (2 * h) ^ (4 * m ^ 2) < targetPrecisionT m h := by
    have hle1 : (2 * h) ^ (4 * m ^ 2) ≤ (4 * h) ^ (4 * m ^ 2) :=
      Nat.pow_le_pow_left (by omega : 2 * h ≤ 4 * h) _
    have hlt2 : (4 * h) ^ (4 * m ^ 2) < targetPrecisionT m h :=
      Nat.pow_lt_pow_right h4h_gt1 (by omega : 4 * m ^ 2 < 10 * m ^ 4)
    exact Nat.lt_of_le_of_lt hle1 hlt2
  -- (4) `1 + (4 * h)^(2 * m^2) < (4 * h)^(10 * m^4)`
  have h4 : 1 + (4 * h) ^ (2 * m ^ 2) < targetPrecisionT m h := by
    have hpos : 1 ≤ (4 * h) ^ (2 * m ^ 2) := Nat.pow_pos (by omega : 0 < 4 * h)
    have hle : (4 * h) ^ (2 * m ^ 2 + 1) ≤ targetPrecisionT m h :=
      Nat.pow_le_pow_right (by omega : 0 < 4 * h) (by omega)
    have hstrict : 1 + (4 * h) ^ (2 * m ^ 2) < (4 * h) ^ (2 * m ^ 2 + 1) := by
      have hge8 : (4 * h) ^ (2 * m ^ 2) * 8 ≤ (4 * h) ^ (2 * m ^ 2 + 1) := by
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul_left _ h4h_ge8
      omega
    exact Nat.lt_of_lt_of_le hstrict hle
  -- (5) Full Liouville denominator `< T`
  have h5 : m ^ 2 * (m ^ 2 + 1) * (4 * h) ^ (2 * m ^ 2) * (4 * h) ^ (m ^ 2) * (4 * h) ^ (2 * m ^ 4) <
      targetPrecisionT m h := by
    have hm2_pos : 1 ≤ m ^ 2 := Nat.le_trans hm hm12
    have hm2_le : m ^ 2 ≤ (4 * h) ^ (m ^ 2) :=
      Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (succ_le_two_pow (m ^ 2) hm2_pos)))
        (Nat.pow_le_pow_left (by omega : 2 ≤ 4 * h) (m ^ 2))
    have hm2p1_le : m ^ 2 + 1 ≤ (4 * h) ^ (m ^ 2) :=
      Nat.le_trans (succ_le_two_pow (m ^ 2) hm2_pos)
        (Nat.pow_le_pow_left (by omega : 2 ≤ 4 * h) (m ^ 2))
    have hpref : m ^ 2 * (m ^ 2 + 1) ≤ (4 * h) ^ (2 * m ^ 2) := by
      have hm := Nat.mul_le_mul hm2_le hm2p1_le
      rw [← Nat.pow_add] at hm
      have h2m : m ^ 2 + m ^ 2 = 2 * m ^ 2 := by omega
      rw [h2m] at hm
      exact hm
    have hall_le :
        m ^ 2 * (m ^ 2 + 1) * (4 * h) ^ (2 * m ^ 2) * (4 * h) ^ (m ^ 2) * (4 * h) ^ (2 * m ^ 4) ≤
        (4 * h) ^ (5 * m ^ 2 + 2 * m ^ 4) := by
      have s1 := Nat.mul_le_mul_right ((4 * h) ^ (2 * m ^ 2)) hpref
      have s2 := Nat.mul_le_mul_right ((4 * h) ^ (m ^ 2)) s1
      have s3 := Nat.mul_le_mul_right ((4 * h) ^ (2 * m ^ 4)) s2
      rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add] at s3
      have hexp : 2 * m ^ 2 + 2 * m ^ 2 + m ^ 2 + 2 * m ^ 4 = 5 * m ^ 2 + 2 * m ^ 4 := by omega
      rw [hexp] at s3
      exact s3
    have hlt_T : (4 * h) ^ (5 * m ^ 2 + 2 * m ^ 4) < targetPrecisionT m h :=
      Nat.pow_lt_pow_right h4h_gt1 (by omega : 5 * m ^ 2 + 2 * m ^ 4 < 10 * m ^ 4)
    exact Nat.lt_of_le_of_lt hall_le hlt_T
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **Exact Algebraic Zero-Forcing Gap Theorem (`algebraic_norm_zero_forcing_gap`):**
    Any nonzero rational root `a / b` (`a ≠ 0`, `0 < b`) of an integer polynomial `c₀ :: cs`
    with `c₀ ≠ 0` and height `polyHeight (c₀ :: cs) ≤ (4 * h) ^ (2 * m ^ 2)` (`1 ≤ m`, `2 ≤ h`)
    is strictly bounded away from `0` by `1 / T`:
      `1 / targetPrecisionT m h < |a / b|` in `RatQ`! -/
theorem algebraic_norm_zero_forcing_gap {m h : Nat} (hm : 1 ≤ m) (hh : 2 ≤ h)
    (c0 : Int) (cs : IntPoly) (a : Int) (b : Nat)
    (ha : a ≠ 0) (hb : 0 < b) (hc0 : c0 ≠ 0)
    (hH : polyHeight (c0 :: cs) ≤ (4 * h) ^ (2 * m ^ 2))
    (hroot : evalRatNum (c0 :: cs) a (b : Int) = 0) :
    qLt ⟨1, targetPrecisionT m h, targetPrecisionT_pos m h hh⟩ (qAbs ⟨a, b, hb⟩) := by
  have hcauchy := nonzero_root_reciprocal_cauchy_lower_bound c0 cs a b ha hc0 hroot
  have hdom := (targetIFormula_T_dominates_liouville hm hh).2.2.2.1
  have hb_lt : b < a.natAbs * targetPrecisionT m h := by
    have h1 : 1 + polyHeight (c0 :: cs) < targetPrecisionT m h := by omega
    have h2 : a.natAbs * (1 + polyHeight (c0 :: cs)) < a.natAbs * targetPrecisionT m h :=
      Nat.mul_lt_mul_of_pos_left h1 (Int.natAbs_pos.mpr ha)
    exact Nat.lt_trans hcauchy h2
  unfold qLt qAbs
  dsimp only
  have habs_eq : (if 0 ≤ a then a else -a) = (a.natAbs : Int) := by split <;> omega
  rw [habs_eq, Int.one_mul]
  exact_mod_cast hb_lt

/-- **Exact Liouville Zero-Forcing Gap Exceeds `1 / T` (`liouville_gap_exceeds_inv_T`):**
    For `1 ≤ m`, `2 ≤ h`, any polynomial `P ∈ ℤ[x]` with `1 ≤ d ≤ m^2` (`d = P.length - 1`),
    `polyHeight P ≤ (4 * h)^(2 * m^2)`, and rational approximation `a / b` (`2 ≤ b ≤ (4 * h)^(2 * m^2)`,
    `|a| ≤ (4 * h - 1) * b`) bracketing a root `nr / dr` on `[a/b, (a+2)/b]` with `evalRatNum P a b ≠ 0`
    satisfies the strict `RatQ` separation:
      `1 / targetPrecisionT m h < |nr / dr - a / b|`! -/
theorem liouville_gap_exceeds_inv_T {m h : Nat} (hm : 1 ≤ m) (hh : 2 ≤ h)
    (P : IntPoly) (a nr : Int) (b dr : Nat)
    (hdeg_lo : 2 ≤ P.length) (hdeg_hi : P.length - 1 ≤ m ^ 2)
    (hH : polyHeight P ≤ (4 * h) ^ (2 * m ^ 2))
    (hb2 : 2 ≤ b) (hb_hi : b ≤ (4 * h) ^ (2 * m ^ 2)) (hdr : 0 < dr)
    (haR : a.natAbs ≤ (4 * h - 1) * b)
    (hlo : a * (dr : Int) ≤ nr * (b : Int))
    (hhi : nr * (b : Int) ≤ (a + 2) * (dr : Int))
    (hne : evalRatNum P a (b : Int) ≠ 0)
    (hroot : evalRatNum P nr (dr : Int) = 0) :
    qLt ⟨1, targetPrecisionT m h, targetPrecisionT_pos m h hh⟩
      (qAbs (qSub ⟨nr, dr, hdr⟩ ⟨a, b, by omega⟩)) := by
  have hliouv := liouville_separation_ratQ P a nr b dr (4 * h - 1) hdeg_lo hb2 hdr haR hlo hhi hne hroot
  dsimp only at hliouv
  let d := P.length - 1
  have hR1 : (4 * h - 1) + 1 = 4 * h := by omega
  have hL1_le : polyL1Norm P ≤ (m ^ 2 + 1) * (4 * h) ^ (2 * m ^ 2) := by
    have h1 := polyL1Norm_le_len_mul_height P
    have hlen : P.length ≤ m ^ 2 + 1 := by omega
    exact Nat.le_trans h1 (Nat.mul_le_mul hlen hH)
  have hM_le : d * polyL1Norm P * ((4 * h - 1) + 1) ^ d * b ^ d < targetPrecisionT m h := by
    rw [hR1]
    have hpow_R : (4 * h) ^ d ≤ (4 * h) ^ (m ^ 2) :=
      Nat.pow_le_pow_right (by omega : 0 < 4 * h) hdeg_hi
    have hpow_b : b ^ d ≤ (4 * h) ^ (2 * m ^ 4) := by
      have p1 : b ^ d ≤ ((4 * h) ^ (2 * m ^ 2)) ^ d := Nat.pow_le_pow_left hb_hi d
      rw [← Nat.pow_mul] at p1
      have hexp : 2 * m ^ 2 * d ≤ 2 * m ^ 4 := by
        have hm2sq : m ^ 2 * m ^ 2 = m ^ 4 := by
          rw [← Nat.pow_add]
        have h1 : 2 * m ^ 2 * d ≤ 2 * m ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ hdeg_hi
        rw [Nat.mul_assoc 2 (m ^ 2) (m ^ 2), hm2sq] at h1
        exact h1
      exact Nat.le_trans p1 (Nat.pow_le_pow_right (by omega : 0 < 4 * h) hexp)
    have h1 : d * polyL1Norm P ≤ m ^ 2 * ((m ^ 2 + 1) * (4 * h) ^ (2 * m ^ 2)) :=
      Nat.mul_le_mul hdeg_hi hL1_le
    rw [← Nat.mul_assoc] at h1
    have h2 : d * polyL1Norm P * (4 * h) ^ d * b ^ d ≤
        m ^ 2 * (m ^ 2 + 1) * (4 * h) ^ (2 * m ^ 2) * (4 * h) ^ (m ^ 2) * (4 * h) ^ (2 * m ^ 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul h1 hpow_R) hpow_b
    exact Nat.lt_of_le_of_lt h2 (targetIFormula_T_dominates_liouville hm hh).2.2.2.2
  have hlt_left :
      qLt ⟨1, targetPrecisionT m h, targetPrecisionT_pos m h hh⟩
        ⟨1, d * polyL1Norm P * ((4 * h - 1) + 1) ^ d * b ^ d,
          Nat.mul_pos
            (Nat.mul_pos (Nat.mul_pos (by omega : 0 < d) (polyL1Norm_pos_of_evalRatNum_ne_zero hne))
              (Nat.pow_pos (by omega)))
            (Nat.pow_pos (by omega))⟩ := by
    unfold qLt
    dsimp only
    rw [Int.one_mul, Int.one_mul]
    exact_mod_cast hM_le
  exact qLt_of_qLt_of_qLe hlt_left hliouv

/-! ## Section 4: Concrete Kernel Irrationality & Liouville Separation (`√3`, `√11`, `√33`) -/

/-- General constructive irrationality of `√p` whenever `r² ≡ 0 (mod p) → r ≡ 0 (mod p)`:
    for ALL `a : Int` and `b : Nat` (`0 < b`), `a * a - p * b * b ≠ 0`! -/
theorem sqfree_mod_irrational (p : Nat) (hp : 1 < p)
    (hmod : ∀ r : Fin p, (r.val * r.val) % p = 0 → r.val = 0) :
    ∀ (b : Nat), 0 < b → ∀ (a : Int), a * a - (p : Int) * (b : Int) * (b : Int) ≠ 0 := by
  -- Strong induction on `b : Nat`
  suffices hstrong : ∀ (N b : Nat), b ≤ N → 0 < b →
      ∀ (a : Nat), a * a ≠ p * (b * b) by
    intro b hb a heq
    have ha_nat : a.natAbs * a.natAbs = p * (b * b) := by
      have hsq : (a * a).natAbs = ((p : Int) * (b : Int) * (b : Int)).natAbs := by
        have h1 : a * a = (p : Int) * (b : Int) * (b : Int) := by omega
        exact congrArg Int.natAbs h1
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast,
          Nat.mul_assoc] at hsq
      exact hsq
    exact hstrong b b (Nat.le_refl b) hb a.natAbs ha_nat
  intro N
  induction N with
  | zero =>
    intro b hbN hb0
    omega
  | succ N ih =>
    intro b hbN hb0 a haeq
    have hp0 : 0 < p := by omega
    have hmod_a : (a % p * (a % p)) % p = 0 := by
      have h1 : (a * a) % p = 0 := by
        rw [haeq, Nat.mul_mod_right]
      rw [Nat.mul_mod] at h1
      exact h1
    have ha_rem0 : a % p = 0 := hmod ⟨a % p, Nat.mod_lt a hp0⟩ hmod_a
    have ha_eq : a = p * (a / p) := by
      have hdiv := Nat.div_add_mod a p
      omega
    let a' := a / p
    have ha_eq' : a = p * a' := ha_eq
    have hb_sq : b * b = p * (a' * a') := by
      rw [ha_eq'] at haeq
      have h1 : p * a' * (p * a') = p * (p * (a' * a')) := by
        rw [Nat.mul_assoc p a' (p * a'), Nat.mul_left_comm a' p a', ← Nat.mul_assoc p p (a' * a'),
            Nat.mul_assoc p p (a' * a')]
      rw [h1] at haeq
      have h2 := Nat.eq_of_mul_eq_mul_left hp0 haeq
      exact h2.symm
    have hmod_b : (b % p * (b % p)) % p = 0 := by
      have h1 : (b * b) % p = 0 := by
        rw [hb_sq, Nat.mul_mod_right]
      rw [Nat.mul_mod] at h1
      exact h1
    have hb_rem0 : b % p = 0 := hmod ⟨b % p, Nat.mod_lt b hp0⟩ hmod_b
    have hb_eq : b = p * (b / p) := by
      have hdiv := Nat.div_add_mod b p
      omega
    let b' := b / p
    have hb_eq' : b = p * b' := hb_eq
    have hb'_pos : 0 < b' := by
      by_cases hz : b' = 0
      · rw [hz, Nat.mul_zero] at hb_eq'; omega
      · exact Nat.pos_of_ne_zero hz
    have hb'_lt : b' < b := by
      have h2 : 2 * b' ≤ p * b' := Nat.mul_le_mul_right b' hp
      omega
    have ha'_eq : a' * a' = p * (b' * b') := by
      rw [hb_eq'] at hb_sq
      have h1 : p * b' * (p * b') = p * (p * (b' * b')) := by
        rw [Nat.mul_assoc p b' (p * b'), Nat.mul_left_comm b' p b', ← Nat.mul_assoc p p (b' * b'),
            Nat.mul_assoc p p (b' * b')]
      rw [h1] at hb_sq
      exact (Nat.eq_of_mul_eq_mul_left hp0 hb_sq).symm
    exact ih b' (by omega) hb'_pos a' ha'_eq

/-- Minimal polynomial `x² - 3` of `√3`. -/
def polySqrt3 : IntPoly := [-3, 0, 1]

/-- Minimal polynomial `x² - 11` of `√11`. -/
def polySqrt11 : IntPoly := [-11, 0, 1]

/-- Minimal polynomial `x² - 33` of `√33`. -/
def polySqrt33 : IntPoly := [-33, 0, 1]

theorem evalRatNum_polySqrt3 (a b : Int) :
    evalRatNum polySqrt3 a b = a * a - 3 * b * b := by
  simp only [polySqrt3, evalRatNum, List.length_singleton, Int.zero_mul, Int.zero_add,
    Int.mul_one, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [Int.neg_mul, ← Int.mul_assoc 3 b b]
  omega

theorem evalRatNum_polySqrt11 (a b : Int) :
    evalRatNum polySqrt11 a b = a * a - 11 * b * b := by
  simp only [polySqrt11, evalRatNum, List.length_singleton, Int.zero_mul, Int.zero_add,
    Int.mul_one, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [Int.neg_mul, ← Int.mul_assoc 11 b b]
  omega

theorem evalRatNum_polySqrt33 (a b : Int) :
    evalRatNum polySqrt33 a b = a * a - 33 * b * b := by
  simp only [polySqrt33, evalRatNum, List.length_singleton, Int.zero_mul, Int.zero_add,
    Int.mul_one, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [Int.neg_mul, ← Int.mul_assoc 33 b b]
  omega

/-- **Constructive Liouville Separation for `√3`:**
    For ALL `a : Int` and `b : Nat` (`0 < b`), `|a² - 3b²| ≥ 1`, hence `|(a/b)² - 3| ≥ 1 / b²`! -/
theorem sqrt3_rational_separation (a : Int) (b : Nat) (hb : 0 < b) :
    evalRatNum polySqrt3 a (b : Int) ≠ 0 ∧
    1 ≤ (a * a - 3 * (b : Int) * (b : Int)).natAbs ∧
    qLe ⟨1, b ^ 2, Nat.pow_pos hb⟩ (qAbs (evalRatQ polySqrt3 a b hb)) := by
  have hne_raw : a * a - (3 : Int) * (b : Int) * (b : Int) ≠ 0 :=
    sqfree_mod_irrational 3 (by decide) (by decide) b hb a
  have hne : evalRatNum polySqrt3 a (b : Int) ≠ 0 := by
    rw [evalRatNum_polySqrt3]; exact hne_raw
  exact ⟨hne, Int.natAbs_pos.mpr hne_raw, evalRatQ_ne_zero_ge_inv_pow polySqrt3 a b hb hne⟩

/-- **Constructive Liouville Separation for `√11`:**
    For ALL `a : Int` and `b : Nat` (`0 < b`), `|a² - 11b²| ≥ 1`, hence `|(a/b)² - 11| ≥ 1 / b²`! -/
theorem sqrt11_rational_separation (a : Int) (b : Nat) (hb : 0 < b) :
    evalRatNum polySqrt11 a (b : Int) ≠ 0 ∧
    1 ≤ (a * a - 11 * (b : Int) * (b : Int)).natAbs ∧
    qLe ⟨1, b ^ 2, Nat.pow_pos hb⟩ (qAbs (evalRatQ polySqrt11 a b hb)) := by
  have hne_raw : a * a - (11 : Int) * (b : Int) * (b : Int) ≠ 0 :=
    sqfree_mod_irrational 11 (by decide) (by decide) b hb a
  have hne : evalRatNum polySqrt11 a (b : Int) ≠ 0 := by
    rw [evalRatNum_polySqrt11]; exact hne_raw
  exact ⟨hne, Int.natAbs_pos.mpr hne_raw, evalRatQ_ne_zero_ge_inv_pow polySqrt11 a b hb hne⟩

/-- **Constructive Liouville Separation for `√33`:**
    For ALL `a : Int` and `b : Nat` (`0 < b`), `|a² - 33b²| ≥ 1`, hence `|(a/b)² - 33| ≥ 1 / b²`! -/
theorem sqrt33_rational_separation (a : Int) (b : Nat) (hb : 0 < b) :
    evalRatNum polySqrt33 a (b : Int) ≠ 0 ∧
    1 ≤ (a * a - 33 * (b : Int) * (b : Int)).natAbs ∧
    qLe ⟨1, b ^ 2, Nat.pow_pos hb⟩ (qAbs (evalRatQ polySqrt33 a b hb)) := by
  have hne_raw : a * a - (33 : Int) * (b : Int) * (b : Int) ≠ 0 :=
    sqfree_mod_irrational 33 (by decide) (by decide) b hb a
  have hne : evalRatNum polySqrt33 a (b : Int) ≠ 0 := by
    rw [evalRatNum_polySqrt33]; exact hne_raw
  exact ⟨hne, Int.natAbs_pos.mpr hne_raw, evalRatQ_ne_zero_ge_inv_pow polySqrt33 a b hb hne⟩

/-- **Kernel-Verified (`rfl`) Sharpness of the Liouville Gap via Pell Convergents:**
    - `√3` Pell convergents `7/4`, `26/15`, `97/56` attain `|a² - 3b²| = 1`.
    - `√11` Pell convergents `10/3`, `199/60` attain `|a² - 11b²| = 1`.
    - `√33` Pell convergent `23/4` attains `|a² - 33b²| = 1`.
    - Polynomial heights and L1 norms are exact by `rfl`. -/
theorem pell_convergents_sharp_liouville_examples :
    evalRatNum polySqrt3 7 4 = 1 ∧
    evalRatNum polySqrt3 26 15 = 1 ∧
    evalRatNum polySqrt3 97 56 = 1 ∧
    evalRatNum polySqrt11 10 3 = 1 ∧
    evalRatNum polySqrt11 199 60 = 1 ∧
    evalRatNum polySqrt33 23 4 = 1 ∧
    polyHeight polySqrt3 = 3 ∧
    polyL1Norm polySqrt3 = 4 ∧
    polyHeight polySqrt11 = 11 ∧
    polyL1Norm polySqrt11 = 12 ∧
    polyHeight polySqrt33 = 33 ∧
    polyL1Norm polySqrt33 = 34 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ProtocolC.AlgebraicRootSeparationArith
