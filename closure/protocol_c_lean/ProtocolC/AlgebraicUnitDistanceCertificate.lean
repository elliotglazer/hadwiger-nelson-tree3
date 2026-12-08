/-
  Protocol C — Exact Rational Perturbation Soundness & Algebraic Unit-Distance Certificates
  =========================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetIFormulaWitnessDecode,
  AlgebraicPlaneAndPolynomialArith, RationalIntervalArithmetic}` ONLY — ZERO Mathlib,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

  Formally certifies the exact arithmetic and algebraic unit-distance layer bridging
  `TargetCalculus.edgeNearbyRel` / `I_sat_arith` and exact algebraic planar realizations:
    1. **Exact `edgeNearbyRel` Rational Perturbation Soundness**:
       - Exact integer characterization of `TargetCalculus.edgeNearbyRel h q x X y Y`:
         `|((x : Int) - X)² + ((y : Int) - Y)² - q²| < 32 * h * q`.
       - Cleared-denominator integer perturbation bound: whenever rational points `(x_r, y_r)`
         and `(X_r, Y_r)` approximate `(x/q, y/q)` and `(X/q, Y/q)` within `2/q` in each
         coordinate (`x, X, y, Y ≤ h * q`, `2 ≤ h`, `1 ≤ q`), their squared distance satisfies
         `|(x_r - X_r)² + (y_r - Y_r)² - 1| < 64 * h / q`.
       - Direct `TargetIFormula` precision corollary: under `128 * (h * T) < q` (`0 < T`),
         `|(x_r - X_r)² + (y_r - Y_r)² - 1| < 1 / (2 * T) < 1 / T`, lifted constructively to
         arbitrary `RationalIntervalArithmetic.RatQ` coordinates (`qLt`, `qAbs`, `qSub`, `qSqDist`).
    2. **Exact Biquadratic Ring `ℤ[√3, √11]` (`Biquad311`) Algebra & Moser Spindle Certificate**:
       - Commutative ring laws on `Biquad311` (`add_comm`, `add_assoc`, `sub_self`, `mul_comm`,
         `mul_assoc`, `left_distrib`, `sqDist_symm`).
       - Pairwise distinctness of all 7 Moser spindle vertices in `(1/12)ℤ[√3, √11]²`, exact
         unit squared distance `⟨144, 0, 0, 0⟩` on all 11 edges, graph-edge correspondence with
         `moserSpindleGraph`, and `χ(Moser) = 4`.
    3. **Exact Algebraic Equilateral Diamond (4v, 5e) & Golomb Graph (10v, 18e) in `(1/12)ℤ[√3, √11]²`**:
       - 4-vertex equilateral diamond: all 4 vertices distinct, all 5 edges at exact squared
         distance `144`, `χ(Diamond) = 3`, and tip-color forcing under any 3-coloring.
       - 10-vertex, 18-edge Golomb graph: all 10 vertices distinct, all 18 edges at exact
         squared distance `144`, constructive non-3-colorability (`¬ KColorable 3 golombGraph`),
         and explicit proper 4-coloring (`χ(Golomb) = 4`).
    4. **Exact `SO(2, ℚ)` Rational Rotation Action on `Biquad311 × Biquad311`**:
       - `scaleInt` and `applyRatRotBiquad (r : RatRot)` with exact group composition
         `applyRatRotBiquad_comp`, exact inverse scaling `applyRatRotBiquad_inv`, exact
         squared-distance preservation `sqDist (rot p) (rot q) = (rotDen r)² * sqDist p q`,
         and pairwise distinctness preservation for `rotDen r ≠ 0`.
       - Concrete multi-spindle & Golomb rotation certificates for `(3/5, 4/5)` (`⟨2, 1⟩`,
         unit `sqDist = 3600 = 60²`) and `(5/13, 12/13)` (`⟨3, 2⟩`, unit `sqDist = 24336 = 156²`).
-/

import ProtocolC.TargetIFormulaWitnessDecode
import ProtocolC.AlgebraicPlaneAndPolynomialArith
import ProtocolC.RationalIntervalArithmetic

namespace ProtocolC.AlgebraicUnitDistanceCertificate

open ProtocolC.TargetCalculus
open ProtocolC.TargetIFormulaWitnessDecode
open ProtocolC.AlgebraicPlaneAndPolynomialArith
open ProtocolC.RationalIntervalArithmetic

/-! ## Section 1: Exact `edgeNearbyRel` Rational Perturbation Soundness -/

/-- Exact integer absolute value (pure `Init`, constructive). -/
def intAbs (z : Int) : Int :=
  if 0 ≤ z then z else -z

theorem intAbs_nonneg (z : Int) : 0 ≤ intAbs z := by
  unfold intAbs
  split <;> omega

theorem intAbs_le_iff {z b : Int} : intAbs z ≤ b ↔ -b ≤ z ∧ z ≤ b := by
  unfold intAbs
  split <;> omega

theorem intAbs_lt_iff {z b : Int} : intAbs z < b ↔ -b < z ∧ z < b := by
  unfold intAbs
  split <;> omega

theorem intAbs_add_le (a b : Int) : intAbs (a + b) ≤ intAbs a + intAbs b := by
  unfold intAbs
  split <;> split <;> split <;> omega

theorem intAbs_sub_le (a b : Int) : intAbs (a - b) ≤ intAbs a + intAbs b := by
  unfold intAbs
  split <;> split <;> split <;> omega

theorem intAbs_mul (a b : Int) : intAbs (a * b) = intAbs a * intAbs b := by
  unfold intAbs
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := Int.mul_nonneg ha hb
    simp only [ha, hb, hab, ↓reduceIte]
  · have hnb : 0 ≤ -b := by omega
    have hprod : 0 ≤ a * (-b) := Int.mul_nonneg ha hnb
    rw [Int.mul_neg] at hprod
    by_cases h0 : a * b = 0
    · have ha0 : a = 0 := by
        cases Int.mul_eq_zero.mp h0 with
        | inl h => exact h
        | inr h => omega
      subst ha0
      simp only [Int.zero_mul, Int.le_refl, ↓reduceIte]
    · have hab : ¬ (0 ≤ a * b) := by omega
      simp only [ha, hb, hab, ↓reduceIte, Int.mul_neg]
  · have hna : 0 ≤ -a := by omega
    have hprod : 0 ≤ (-a) * b := Int.mul_nonneg hna hb
    rw [Int.neg_mul] at hprod
    by_cases h0 : a * b = 0
    · have hb0 : b = 0 := by
        cases Int.mul_eq_zero.mp h0 with
        | inl h => omega
        | inr h => exact h
      subst hb0
      simp only [Int.mul_zero, Int.le_refl, ↓reduceIte]
    · have hab : ¬ (0 ≤ a * b) := by omega
      simp only [ha, hb, hab, ↓reduceIte, Int.neg_mul]
  · have hna : 0 ≤ -a := by omega
    have hnb : 0 ≤ -b := by omega
    have hab : 0 ≤ a * b := by
      have h := Int.mul_nonneg hna hnb
      rw [Int.neg_mul_neg] at h
      exact h
    simp only [ha, hb, hab, ↓reduceIte, Int.neg_mul_neg]

theorem intAbs_of_nonneg {z : Int} (hz : 0 ≤ z) : intAbs z = z := by
  unfold intAbs
  simp only [hz, ↓reduceIte]

private theorem int_mul_le_mul_nonneg {a b c d : Int}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a ≤ b) (hcd : c ≤ d) :
    a * c ≤ b * d := by
  have h1 : a * c ≤ b * c := Int.mul_le_mul_of_nonneg_right hab hc
  have hb : 0 ≤ b := Int.le_trans ha hab
  have h2 : b * c ≤ b * d := Int.mul_le_mul_of_nonneg_left hcd hb
  exact Int.le_trans h1 h2

private theorem int_mul_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  cases a with
  | negSucc _ => omega
  | ofNat m =>
      cases b with
      | negSucc _ => omega
      | ofNat n =>
          exact Int.ofNat_lt.mpr (Nat.mul_pos (Int.ofNat_lt.mp ha) (Int.ofNat_lt.mp hb))

private theorem int_lt_of_mul_lt_mul_left {a b c : Int} (hc : 0 < c) (h : c * a < c * b) :
    a < b := by
  cases hdiff : b - a with
  | ofNat k =>
      cases k with
      | zero =>
          have h0 : b - a = 0 := hdiff
          have heq : a = b := by omega
          rw [heq] at h
          omega
      | succ j =>
          have hpos : (0 : Int) < Int.ofNat (j + 1) := Int.ofNat_lt.mpr (Nat.succ_pos j)
          rw [← hdiff] at hpos
          omega
  | negSucc k =>
      exfalso
      have hba : c * (b - a) = c * b - c * a := Int.mul_sub c b a
      have hpos : 0 < c * ((k + 1 : Nat) : Int) := int_mul_pos hc (by omega)
      have hneg : c * Int.negSucc k = -(c * ((k + 1 : Nat) : Int)) := by
        have h1 : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        rw [h1, Int.mul_neg]
      rw [hdiff, hneg] at hba
      omega

/-- Exact integer characterization of `TargetCalculus.edgeNearbyRel`:
    `edgeNearbyRel h q x X y Y ↔ |((x : Int) - X)² + ((y : Int) - Y)² - q²| < 32 * h * q`. -/
theorem edgeNearbyRel_iff_int_abs (h q x X y Y : Nat) :
    edgeNearbyRel h q x X y Y ↔
      intAbs ((((x : Int) - (X : Int)) * ((x : Int) - (X : Int)) +
               ((y : Int) - (Y : Int)) * ((y : Int) - (Y : Int))) -
              (q : Int) * (q : Int)) < 32 * (h : Int) * (q : Int) := by
  unfold edgeNearbyRel
  rw [intAbs_lt_iff]
  have hsqX : ((x : Int) - (X : Int)) * ((x : Int) - (X : Int)) =
      (x : Int) * (x : Int) + (X : Int) * (X : Int) - 2 * ((x : Int) * (X : Int)) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have hcomm : (X : Int) * (x : Int) = (x : Int) * (X : Int) := Int.mul_comm _ _
    omega
  have hsqY : ((y : Int) - (Y : Int)) * ((y : Int) - (Y : Int)) =
      (y : Int) * (y : Int) + (Y : Int) * (Y : Int) - 2 * ((y : Int) * (Y : Int)) := by
    simp only [Int.sub_mul, Int.mul_sub]
    have hcomm : (Y : Int) * (y : Int) = (y : Int) * (Y : Int) := Int.mul_comm _ _
    omega
  rw [hsqX, hsqY]
  have hcast1 : (((x * x + X * X) + (y * y + Y * Y) : Nat) : Int) =
      ((x : Int) * (x : Int) + (X : Int) * (X : Int)) +
      ((y : Int) * (y : Int) + (Y : Int) * (Y : Int)) := by
    push_cast
    rfl
  have hcast2 : ((q * q + 2 * (x * X + y * Y) : Nat) : Int) =
      (q : Int) * (q : Int) + 2 * ((x : Int) * (X : Int) + (y : Int) * (Y : Int)) := by
    push_cast
    rfl
  have hcast3 : ((32 * (h * q) : Nat) : Int) = 32 * (h : Int) * (q : Int) := by
    push_cast
    rw [Int.mul_assoc]
  constructor
  · intro ⟨h1, h2⟩
    have hi1 : (((x * x + X * X) + (y * y + Y * Y) : Nat) : Int) <
        ((q * q + 2 * (x * X + y * Y) : Nat) : Int) + ((32 * (h * q) : Nat) : Int) := by
      exact_mod_cast h1
    have hi2 : ((q * q + 2 * (x * X + y * Y) : Nat) : Int) <
        (((x * x + X * X) + (y * y + Y * Y) : Nat) : Int) + ((32 * (h * q) : Nat) : Int) := by
      exact_mod_cast h2
    rw [hcast1, hcast2, hcast3] at hi1 hi2
    omega
  · intro ⟨h1, h2⟩
    have hi1 : (((x * x + X * X) + (y * y + Y * Y) : Nat) : Int) <
        ((q * q + 2 * (x * X + y * Y) : Nat) : Int) + ((32 * (h * q) : Nat) : Int) := by
      rw [hcast1, hcast2, hcast3]
      omega
    have hi2 : ((q * q + 2 * (x * X + y * Y) : Nat) : Int) <
        (((x * x + X * X) + (y * y + Y * Y) : Nat) : Int) + ((32 * (h * q) : Nat) : Int) := by
      rw [hcast1, hcast2, hcast3]
      omega
    exact ⟨by exact_mod_cast hi1, by exact_mod_cast hi2⟩

/-- One-dimensional squared-difference perturbation lemma:
    if `|nx * q - x * D| ≤ 2 * D`, `|nX * q - X * D| ≤ 2 * D`, `x, X ≤ h * q`, `0 < D`, then
    `|((nx - nX) * q)² - ((x - X) * D)²| ≤ 8 * h * q * D² + 16 * D²`. -/
theorem sqDiff_perturbation_1d {h q x X : Nat} {nx nX D : Int}
    (hD : 0 < D)
    (hxB : x ≤ h * q) (hXB : X ≤ h * q)
    (hxA : intAbs (nx * (q : Int) - (x : Int) * D) ≤ 2 * D)
    (hXA : intAbs (nX * (q : Int) - (X : Int) * D) ≤ 2 * D) :
    intAbs (((nx - nX) * (q : Int)) * ((nx - nX) * (q : Int)) -
            (((x : Int) - (X : Int)) * D) * (((x : Int) - (X : Int)) * D)) ≤
      8 * (h : Int) * (q : Int) * (D * D) + 16 * (D * D) := by
  let dr : Int := (nx - nX) * (q : Int)
  let d0 : Int := ((x : Int) - (X : Int)) * D
  let e : Int := dr - d0
  have he_eq : e = (nx * (q : Int) - (x : Int) * D) - (nX * (q : Int) - (X : Int) * D) := by
    simp only [e, dr, d0, Int.sub_mul]
    omega
  have he_bound : intAbs e ≤ 4 * D := by
    rw [he_eq]
    have htri := intAbs_sub_le (nx * (q : Int) - (x : Int) * D) (nX * (q : Int) - (X : Int) * D)
    omega
  have hd0_bound : intAbs d0 ≤ (h : Int) * (q : Int) * D := by
    have hD0 : 0 ≤ D := by omega
    have hdiff : intAbs ((x : Int) - (X : Int)) ≤ (h : Int) * (q : Int) := by
      rw [intAbs_le_iff]
      have hxI : (x : Int) ≤ (h : Int) * (q : Int) := by exact_mod_cast hxB
      have hXI : (X : Int) ≤ (h : Int) * (q : Int) := by exact_mod_cast hXB
      omega
    have habs : intAbs d0 = intAbs ((x : Int) - (X : Int)) * D := by
      simp only [d0, intAbs_mul, intAbs_of_nonneg hD0]
    rw [habs]
    exact Int.mul_le_mul_of_nonneg_right hdiff hD0
  have hsum_eq : dr + d0 = (d0 + d0) + e := by
    simp only [e]; omega
  have hsum_bound : intAbs (dr + d0) ≤ 2 * (h : Int) * (q : Int) * D + 4 * D := by
    rw [hsum_eq]
    have h1 := intAbs_add_le (d0 + d0) e
    have h2 := intAbs_add_le d0 d0
    have h2hqD : 2 * (h : Int) * (q : Int) * D = 2 * ((h : Int) * (q : Int) * D) := by
      rw [Int.mul_assoc 2, Int.mul_assoc 2]
    omega
  have hfact : dr * dr - d0 * d0 = e * (dr + d0) := by
    simp only [e, Int.sub_mul, Int.mul_add]
    have hc : d0 * dr = dr * d0 := Int.mul_comm d0 dr
    omega
  change intAbs (dr * dr - d0 * d0) ≤ 8 * (h : Int) * (q : Int) * (D * D) + 16 * (D * D)
  rw [hfact, intAbs_mul]
  have hmul := int_mul_le_mul_nonneg (intAbs_nonneg e) (intAbs_nonneg (dr + d0)) he_bound hsum_bound
  have hrhs : 4 * D * (2 * (h : Int) * (q : Int) * D + 4 * D) =
      8 * (h : Int) * (q : Int) * (D * D) + 16 * (D * D) := by
    rw [Int.mul_add]
    have t1 : 4 * D * (2 * (h : Int) * (q : Int) * D) = 8 * (h : Int) * (q : Int) * (D * D) := by
      have s1 : 2 * (h : Int) * (q : Int) * D = (2 * ((h : Int) * (q : Int))) * D := by
        rw [Int.mul_assoc 2 (h : Int) (q : Int)]
      rw [s1, ← Int.mul_assoc (4 * D) (2 * ((h : Int) * (q : Int))) D,
          Int.mul_assoc 4 D (2 * ((h : Int) * (q : Int))),
          Int.mul_comm D (2 * ((h : Int) * (q : Int))),
          ← Int.mul_assoc 4 (2 * ((h : Int) * (q : Int))) D,
          Int.mul_assoc (4 * (2 * ((h : Int) * (q : Int)))) D D,
          ← Int.mul_assoc 4 2 ((h : Int) * (q : Int))]
      have h8 : (4 : Int) * 2 = 8 := rfl
      rw [h8, ← Int.mul_assoc 8 (h : Int) (q : Int)]
    have t2 : 4 * D * (4 * D) = 16 * (D * D) := by
      rw [Int.mul_assoc 4 D (4 * D), Int.mul_left_comm D 4 D, ← Int.mul_assoc 4 4]
      rfl
    rw [t1, t2]
  rw [hrhs] at hmul
  exact hmul

/-- **Exact Cleared-Denominator Rational Perturbation Soundness for `edgeNearbyRel`:**
    If `edgeNearbyRel h q x X y Y` holds with `2 ≤ h`, `1 ≤ q`, `x, X, y, Y ≤ h * q`,
    and integer numerators `nx, nX, ny, nY` over denominator `D > 0` satisfy
    `|nx/D - x/q| ≤ 2/q` (i.e. `|nx * q - x * D| ≤ 2 * D`) and similarly for `X, y, Y`,
    then:
      `q * |((nx - nX)² + (ny - nY)²) - D²| < 64 * h * D²`
    (equivalently `|(x_r - X_r)² + (y_r - Y_r)² - 1| < 64 * h / q`). -/
theorem edgeNearbyRel_rational_perturbation_int
    {h q x X y Y : Nat} {nx nX ny nY D : Int}
    (hh : 2 ≤ h) (hq : 1 ≤ q) (hD : 0 < D)
    (hxB : x ≤ h * q) (hXB : X ≤ h * q) (hyB : y ≤ h * q) (hYB : Y ≤ h * q)
    (hxA : intAbs (nx * (q : Int) - (x : Int) * D) ≤ 2 * D)
    (hXA : intAbs (nX * (q : Int) - (X : Int) * D) ≤ 2 * D)
    (hyA : intAbs (ny * (q : Int) - (y : Int) * D) ≤ 2 * D)
    (hYA : intAbs (nY * (q : Int) - (Y : Int) * D) ≤ 2 * D)
    (hedge : edgeNearbyRel h q x X y Y) :
    (q : Int) * intAbs (((nx - nX) * (nx - nX) + (ny - nY) * (ny - nY)) - D * D) <
      64 * (h : Int) * (D * D) := by
  have hpx := sqDiff_perturbation_1d hD hxB hXB hxA hXA
  have hpy := sqDiff_perturbation_1d hD hyB hYB hyA hYA
  have hbase := (edgeNearbyRel_iff_int_abs h q x X y Y).mp hedge
  have hDD_pos : 0 < D * D := int_mul_pos hD hD
  have hDD_nonneg : 0 ≤ D * D := by omega
  have hbaseD : intAbs ((((x : Int) - (X : Int)) * D) * (((x : Int) - (X : Int)) * D) +
                        (((y : Int) - (Y : Int)) * D) * (((y : Int) - (Y : Int)) * D) -
                        ((q : Int) * D) * ((q : Int) * D)) <
                32 * (h : Int) * (q : Int) * (D * D) := by
    have hfactor :
        (((x : Int) - (X : Int)) * D) * (((x : Int) - (X : Int)) * D) +
        (((y : Int) - (Y : Int)) * D) * (((y : Int) - (Y : Int)) * D) -
        ((q : Int) * D) * ((q : Int) * D) =
        ((((x : Int) - (X : Int)) * ((x : Int) - (X : Int)) +
          ((y : Int) - (Y : Int)) * ((y : Int) - (Y : Int))) -
         (q : Int) * (q : Int)) * (D * D) := by
      have s1 : (((x : Int) - (X : Int)) * D) * (((x : Int) - (X : Int)) * D) =
          (((x : Int) - (X : Int)) * ((x : Int) - (X : Int))) * (D * D) := by
        rw [Int.mul_assoc, Int.mul_left_comm D, ← Int.mul_assoc]
      have s2 : (((y : Int) - (Y : Int)) * D) * (((y : Int) - (Y : Int)) * D) =
          (((y : Int) - (Y : Int)) * ((y : Int) - (Y : Int))) * (D * D) := by
        rw [Int.mul_assoc, Int.mul_left_comm D, ← Int.mul_assoc]
      have s3 : ((q : Int) * D) * ((q : Int) * D) = ((q : Int) * (q : Int)) * (D * D) := by
        rw [Int.mul_assoc, Int.mul_left_comm D, ← Int.mul_assoc]
      rw [s1, s2, s3, ← Int.add_mul, ← Int.sub_mul]
    rw [hfactor, intAbs_mul, intAbs_of_nonneg hDD_nonneg]
    exact Int.mul_lt_mul_of_pos_right hbase hDD_pos
  -- Combine the three error pieces via triangle inequality
  let A : Int := ((nx - nX) * (q : Int)) * ((nx - nX) * (q : Int)) -
                 (((x : Int) - (X : Int)) * D) * (((x : Int) - (X : Int)) * D)
  let B : Int := ((ny - nY) * (q : Int)) * ((ny - nY) * (q : Int)) -
                 (((y : Int) - (Y : Int)) * D) * (((y : Int) - (Y : Int)) * D)
  let C : Int := (((x : Int) - (X : Int)) * D) * (((x : Int) - (X : Int)) * D) +
                 (((y : Int) - (Y : Int)) * D) * (((y : Int) - (Y : Int)) * D) -
                 ((q : Int) * D) * ((q : Int) * D)
  have hsum_eq :
      ((nx - nX) * (q : Int)) * ((nx - nX) * (q : Int)) +
      ((ny - nY) * (q : Int)) * ((ny - nY) * (q : Int)) -
      ((q : Int) * D) * ((q : Int) * D) = (A + B) + C := by
    simp only [A, B, C]
    omega
  have htri1 : intAbs ((A + B) + C) ≤ intAbs (A + B) + intAbs C := intAbs_add_le (A + B) C
  have htri2 : intAbs (A + B) ≤ intAbs A + intAbs B := intAbs_add_le A B
  have h2le : (2 : Int) ≤ (h : Int) * (q : Int) := by
    have hhI : (2 : Int) ≤ (h : Int) := by exact_mod_cast hh
    have hqI : (1 : Int) ≤ (q : Int) := by exact_mod_cast hq
    have hm := int_mul_le_mul_nonneg (by omega : (0 : Int) ≤ 2) (by omega : (0 : Int) ≤ 1) hhI hqI
    omega
  have h32 : 32 * (D * D) ≤ 16 * (h : Int) * (q : Int) * (D * D) := by
    have h1 : (32 : Int) ≤ 16 * (h : Int) * (q : Int) := by
      have hmul : 16 * (2 : Int) ≤ 16 * ((h : Int) * (q : Int)) :=
        Int.mul_le_mul_of_nonneg_left h2le (by omega)
      rw [← Int.mul_assoc] at hmul
      omega
    exact Int.mul_le_mul_of_nonneg_right h1 hDD_nonneg
  have htot :
      intAbs (((nx - nX) * (q : Int)) * ((nx - nX) * (q : Int)) +
              ((ny - nY) * (q : Int)) * ((ny - nY) * (q : Int)) -
              ((q : Int) * D) * ((q : Int) * D)) <
      64 * (h : Int) * (q : Int) * (D * D) := by
    rw [hsum_eq]
    have hA : intAbs A ≤ 8 * (h : Int) * (q : Int) * (D * D) + 16 * (D * D) := hpx
    have hB : intAbs B ≤ 8 * (h : Int) * (q : Int) * (D * D) + 16 * (D * D) := hpy
    have hC : intAbs C < 32 * (h : Int) * (q : Int) * (D * D) := hbaseD
    have f8 : 8 * (h : Int) * (q : Int) * (D * D) = 8 * ((h : Int) * (q : Int) * (D * D)) := by
      rw [Int.mul_assoc 8, Int.mul_assoc 8]
    have f16 : 16 * (h : Int) * (q : Int) * (D * D) = 16 * ((h : Int) * (q : Int) * (D * D)) := by
      rw [Int.mul_assoc 16, Int.mul_assoc 16]
    have f32 : 32 * (h : Int) * (q : Int) * (D * D) = 32 * ((h : Int) * (q : Int) * (D * D)) := by
      rw [Int.mul_assoc 32, Int.mul_assoc 32]
    have f64 : 64 * (h : Int) * (q : Int) * (D * D) = 64 * ((h : Int) * (q : Int) * (D * D)) := by
      rw [Int.mul_assoc 64, Int.mul_assoc 64]
    omega
  -- Factor out `q * q` on the LHS and cancel one factor of `q > 0`
  have hlhs_factor :
      ((nx - nX) * (q : Int)) * ((nx - nX) * (q : Int)) +
      ((ny - nY) * (q : Int)) * ((ny - nY) * (q : Int)) -
      ((q : Int) * D) * ((q : Int) * D) =
      ((q : Int) * (q : Int)) * (((nx - nX) * (nx - nX) + (ny - nY) * (ny - nY)) - D * D) := by
    have s1 : ((nx - nX) * (q : Int)) * ((nx - nX) * (q : Int)) =
        ((q : Int) * (q : Int)) * ((nx - nX) * (nx - nX)) := by
      rw [Int.mul_assoc (nx - nX) (q : Int), Int.mul_left_comm (q : Int) (nx - nX) (q : Int),
          ← Int.mul_assoc (nx - nX) (nx - nX), Int.mul_comm]
    have s2 : ((ny - nY) * (q : Int)) * ((ny - nY) * (q : Int)) =
        ((q : Int) * (q : Int)) * ((ny - nY) * (ny - nY)) := by
      rw [Int.mul_assoc (ny - nY) (q : Int), Int.mul_left_comm (q : Int) (ny - nY) (q : Int),
          ← Int.mul_assoc (ny - nY) (ny - nY), Int.mul_comm]
    have s3 : ((q : Int) * D) * ((q : Int) * D) = ((q : Int) * (q : Int)) * (D * D) := by
      rw [Int.mul_assoc (q : Int) D, Int.mul_left_comm D (q : Int) D, ← Int.mul_assoc (q : Int)]
    rw [s1, s2, s3, ← Int.mul_add, ← Int.mul_sub]
  rw [hlhs_factor, intAbs_mul] at htot
  have hq_pos : (0 : Int) < (q : Int) := by exact_mod_cast hq
  have hqq_nonneg : (0 : Int) ≤ (q : Int) * (q : Int) := Int.mul_nonneg (by omega) (by omega)
  rw [intAbs_of_nonneg hqq_nonneg, Int.mul_assoc] at htot
  have hrhs_re : 64 * (h : Int) * (q : Int) * (D * D) =
      (q : Int) * (64 * (h : Int) * (D * D)) := by
    rw [Int.mul_assoc (64 * (h : Int)) (q : Int) (D * D),
        Int.mul_left_comm (64 * (h : Int)) (q : Int) (D * D)]
  rw [hrhs_re] at htot
  exact int_lt_of_mul_lt_mul_left hq_pos htot

/-- **Exact `TargetIFormula` Precision Corollary (`128 * (h * T) < q`):**
    Under the `I_sat_arith` modulus bound `128 * (h * T) < q` (`0 < T`), the cleared-denominator
    perturbation bound tightens to `(2 * T) * |((nx - nX)² + (ny - nY)²) - D²| < D²`
    (and hence `T * |((nx - nX)² + (ny - nY)²) - D²| < D²`, i.e., error `< 1 / (2T) < 1 / T`). -/
theorem edgeNearbyRel_lt_inv_two_T_int
    {h q T x X y Y : Nat} {nx nX ny nY D : Int}
    (hh : 2 ≤ h) (hqT : 128 * (h * T) < q) (hD : 0 < D)
    (hxB : x ≤ h * q) (hXB : X ≤ h * q) (hyB : y ≤ h * q) (hYB : Y ≤ h * q)
    (hxA : intAbs (nx * (q : Int) - (x : Int) * D) ≤ 2 * D)
    (hXA : intAbs (nX * (q : Int) - (X : Int) * D) ≤ 2 * D)
    (hyA : intAbs (ny * (q : Int) - (y : Int) * D) ≤ 2 * D)
    (hYA : intAbs (nY * (q : Int) - (Y : Int) * D) ≤ 2 * D)
    (hedge : edgeNearbyRel h q x X y Y) :
    2 * (T : Int) * intAbs (((nx - nX) * (nx - nX) + (ny - nY) * (ny - nY)) - D * D) < D * D := by
  have hq1 : 1 ≤ q := by omega
  have hmain := edgeNearbyRel_rational_perturbation_int hh hq1 hD hxB hXB hyB hYB
    hxA hXA hyA hYA hedge
  let E : Int := intAbs (((nx - nX) * (nx - nX) + (ny - nY) * (ny - nY)) - D * D)
  have hE0 : 0 ≤ E := intAbs_nonneg _
  have hmain' : (q : Int) * E < 64 * (h : Int) * (D * D) := hmain
  have hqI : 128 * (h : Int) * (T : Int) < (q : Int) := by
    have h1 : ((128 * (h * T) : Nat) : Int) < (q : Int) := by exact_mod_cast hqT
    push_cast at h1
    rw [← Int.mul_assoc] at h1
    exact h1
  have h64h_pos : (0 : Int) < 64 * (h : Int) := by
    have hhI : (2 : Int) ≤ (h : Int) := by exact_mod_cast hh
    omega
  have hstep1 : 128 * (h : Int) * (T : Int) * E ≤ (q : Int) * E :=
    Int.mul_le_mul_of_nonneg_right (by omega : 128 * (h : Int) * (T : Int) ≤ (q : Int)) hE0
  have hstep2 : 128 * (h : Int) * (T : Int) * E < 64 * (h : Int) * (D * D) :=
    Int.lt_of_le_of_lt hstep1 hmain'
  have hrew : 128 * (h : Int) * (T : Int) * E = (64 * (h : Int)) * (2 * (T : Int) * E) := by
    have h128 : (128 : Int) * (h : Int) = (64 * (h : Int)) * 2 := by
      rw [Int.mul_right_comm 64 (h : Int) 2]
      rfl
    rw [h128, Int.mul_assoc (64 * (h : Int)) 2 (T : Int),
        Int.mul_assoc (64 * (h : Int)) (2 * (T : Int)) E]
  rw [hrew] at hstep2
  exact int_lt_of_mul_lt_mul_left h64h_pos hstep2

/-- Exact squared Euclidean distance on `RatQ × RatQ`. -/
def qSqDist (p q : RatQ × RatQ) : RatQ :=
  let dx := qSub p.1 q.1
  let dy := qSub p.2 q.2
  qAdd (qMul dx dx) (qMul dy dy)

/-- Helper connecting `qLe (qAbs (qSub a ⟨x, q, hq⟩)) ⟨2, q, hq⟩` to `|a.num * q - x * a.den| ≤ 2 * a.den`. -/
theorem qAbs_sub_grid_le_two_over_q {a : RatQ} {x q : Nat} (hq : 0 < q)
    (h : qLe (qAbs (qSub a ⟨(x : Int), q, hq⟩)) ⟨2, q, hq⟩) :
    intAbs (a.num * (q : Int) - (x : Int) * (a.den : Int)) ≤ 2 * (a.den : Int) := by
  unfold qLe qAbs qSub qAdd qNeg at h
  dsimp only at h
  have hnum : a.num * (q : Int) + -(x : Int) * (a.den : Int) =
      a.num * (q : Int) - (x : Int) * (a.den : Int) := by
    rw [Int.neg_mul]
    omega
  rw [hnum] at h
  change intAbs (a.num * (q : Int) - (x : Int) * (a.den : Int)) * (q : Int) ≤
      2 * ((a.den * q : Nat) : Int) at h
  have hcast : ((a.den * q : Nat) : Int) = (a.den : Int) * (q : Int) := by push_cast; rfl
  rw [hcast, ← Int.mul_assoc] at h
  have hqI : (0 : Int) < (q : Int) := Int.ofNat_lt.mpr hq
  -- Cancel `q > 0` on the right
  by_cases hle : intAbs (a.num * (q : Int) - (x : Int) * (a.den : Int)) ≤ 2 * (a.den : Int)
  · exact hle
  · exfalso
    have hgt : 2 * (a.den : Int) < intAbs (a.num * (q : Int) - (x : Int) * (a.den : Int)) := by omega
    have hmul := Int.mul_lt_mul_of_pos_right hgt hqI
    omega

/-- **Constructive `RatQ` Lift of `edgeNearbyRel` Rational Perturbation Soundness (`< 64 * h / q`):**
    For ANY four `RatQ` coordinates `xr, yr, Xr, Yr` (with arbitrary distinct denominators)
    approximating `(x/q, y/q)` and `(X/q, Y/q)` within `2/q` in each coordinate,
    `edgeNearbyRel h q x X y Y` guarantees:
      `|qSqDist (xr, yr) (Xr, Yr) - 1| < 64 * h / q`
    as an exact `RationalIntervalArithmetic.qLt` inequality! -/
theorem edgeNearbyRel_ratQ_perturbation_lt_64h_over_q
    {h q x X y Y : Nat} (hh : 2 ≤ h) (hq : 0 < q)
    {xr yr Xr Yr : RatQ}
    (hxB : x ≤ h * q) (hXB : X ≤ h * q) (hyB : y ≤ h * q) (hYB : Y ≤ h * q)
    (hxA : qLe (qAbs (qSub xr ⟨(x : Int), q, hq⟩)) ⟨2, q, hq⟩)
    (hXA : qLe (qAbs (qSub Xr ⟨(X : Int), q, hq⟩)) ⟨2, q, hq⟩)
    (hyA : qLe (qAbs (qSub yr ⟨(y : Int), q, hq⟩)) ⟨2, q, hq⟩)
    (hYA : qLe (qAbs (qSub Yr ⟨(Y : Int), q, hq⟩)) ⟨2, q, hq⟩)
    (hedge : edgeNearbyRel h q x X y Y) :
    qLt (qAbs (qSub (qSqDist (xr, yr) (Xr, Yr)) qOne)) ⟨64 * (h : Int), q, hq⟩ := by
  have hxI := qAbs_sub_grid_le_two_over_q hq hxA
  have hXI := qAbs_sub_grid_le_two_over_q hq hXA
  have hyI := qAbs_sub_grid_le_two_over_q hq hyA
  have hYI := qAbs_sub_grid_le_two_over_q hq hYA
  let dxDen : Nat := xr.den * Xr.den
  let dyDen : Nat := yr.den * Yr.den
  let Dnat : Nat := dxDen * dyDen
  have hdxDen_pos : 0 < dxDen := Nat.mul_pos xr.den_pos Xr.den_pos
  have hdyDen_pos : 0 < dyDen := Nat.mul_pos yr.den_pos Yr.den_pos
  have hDnat_pos : 0 < Dnat := Nat.mul_pos hdxDen_pos hdyDen_pos
  let D : Int := (Dnat : Int)
  have hD_pos : 0 < D := Int.ofNat_lt.mpr hDnat_pos
  let nx : Int := xr.num * ((Xr.den * dyDen : Nat) : Int)
  let nX : Int := Xr.num * ((xr.den * dyDen : Nat) : Int)
  let ny : Int := yr.num * ((Yr.den * dxDen : Nat) : Int)
  let nY : Int := Yr.num * ((yr.den * dxDen : Nat) : Int)
  -- Scale each coordinate approximation bound up to common denominator `D`
  have hD_x : D = (xr.den : Int) * ((Xr.den * dyDen : Nat) : Int) := by
    simp only [D, Dnat, dxDen]; push_cast; rw [Int.mul_assoc]
  have hD_X : D = (Xr.den : Int) * ((xr.den * dyDen : Nat) : Int) := by
    simp only [D, Dnat, dxDen]; push_cast
    rw [Int.mul_comm (xr.den : Int) (Xr.den : Int), Int.mul_assoc]
  have hD_y : D = (yr.den : Int) * ((Yr.den * dxDen : Nat) : Int) := by
    simp only [D, Dnat, dyDen]; push_cast
    rw [Int.mul_comm (dxDen : Int), Int.mul_assoc]
  have hD_Y : D = (Yr.den : Int) * ((yr.den * dxDen : Nat) : Int) := by
    simp only [D, Dnat, dyDen]; push_cast
    rw [Int.mul_comm (dxDen : Int), Int.mul_comm (yr.den : Int) (Yr.den : Int), Int.mul_assoc]
  have hscale : ∀ (u v m : Int) (hm : 0 ≤ m),
      intAbs (u - v) ≤ 2 * (m : Int) → ∀ (k : Int), 0 ≤ k →
      intAbs (u * k - v * k) ≤ 2 * (m * k) := by
    intro u v m _ huv k hk
    rw [← Int.sub_mul, intAbs_mul, intAbs_of_nonneg hk, ← Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right huv hk
  have hxD : intAbs (nx * (q : Int) - (x : Int) * D) ≤ 2 * D := by
    have hs := hscale (xr.num * (q : Int)) ((x : Int) * (xr.den : Int)) (xr.den : Int)
      xr.den_int_nonneg hxI ((Xr.den * dyDen : Nat) : Int) (Int.natCast_nonneg _)
    have h1 : xr.num * (q : Int) * ((Xr.den * dyDen : Nat) : Int) = nx * (q : Int) := by
      simp only [nx]; rw [Int.mul_right_comm]
    have h2 : (x : Int) * (xr.den : Int) * ((Xr.den * dyDen : Nat) : Int) = (x : Int) * D := by
      rw [hD_x, Int.mul_assoc]
    rw [h1, h2, ← hD_x] at hs
    exact hs
  have hXD : intAbs (nX * (q : Int) - (X : Int) * D) ≤ 2 * D := by
    have hs := hscale (Xr.num * (q : Int)) ((X : Int) * (Xr.den : Int)) (Xr.den : Int)
      Xr.den_int_nonneg hXI ((xr.den * dyDen : Nat) : Int) (Int.natCast_nonneg _)
    have h1 : Xr.num * (q : Int) * ((xr.den * dyDen : Nat) : Int) = nX * (q : Int) := by
      simp only [nX]; rw [Int.mul_right_comm]
    have h2 : (X : Int) * (Xr.den : Int) * ((xr.den * dyDen : Nat) : Int) = (X : Int) * D := by
      rw [hD_X, Int.mul_assoc]
    rw [h1, h2, ← hD_X] at hs
    exact hs
  have hyD : intAbs (ny * (q : Int) - (y : Int) * D) ≤ 2 * D := by
    have hs := hscale (yr.num * (q : Int)) ((y : Int) * (yr.den : Int)) (yr.den : Int)
      yr.den_int_nonneg hyI ((Yr.den * dxDen : Nat) : Int) (Int.natCast_nonneg _)
    have h1 : yr.num * (q : Int) * ((Yr.den * dxDen : Nat) : Int) = ny * (q : Int) := by
      simp only [ny]; rw [Int.mul_right_comm]
    have h2 : (y : Int) * (yr.den : Int) * ((Yr.den * dxDen : Nat) : Int) = (y : Int) * D := by
      rw [hD_y, Int.mul_assoc]
    rw [h1, h2, ← hD_y] at hs
    exact hs
  have hYD : intAbs (nY * (q : Int) - (Y : Int) * D) ≤ 2 * D := by
    have hs := hscale (Yr.num * (q : Int)) ((Y : Int) * (Yr.den : Int)) (Yr.den : Int)
      Yr.den_int_nonneg hYI ((yr.den * dxDen : Nat) : Int) (Int.natCast_nonneg _)
    have h1 : Yr.num * (q : Int) * ((yr.den * dxDen : Nat) : Int) = nY * (q : Int) := by
      simp only [nY]; rw [Int.mul_right_comm]
    have h2 : (Y : Int) * (Yr.den : Int) * ((yr.den * dxDen : Nat) : Int) = (Y : Int) * D := by
      rw [hD_Y, Int.mul_assoc]
    rw [h1, h2, ← hD_Y] at hs
    exact hs
  have hmain := edgeNearbyRel_rational_perturbation_int hh hq hD_pos hxB hXB hyB hYB
    hxD hXD hyD hYD hedge
  -- Relate `qSub (qSqDist (xr, yr) (Xr, Yr)) qOne` directly to `(nx - nX)² + (ny - nY)² - D²`
  simp only [qLt, qAbs, qSqDist, qSub, qAdd, qMul, qNeg, qOne]
  have hDD_eq : D * D =
      ((xr.den * Xr.den * (xr.den * Xr.den) * (yr.den * Yr.den * (yr.den * Yr.den)) : Nat) : Int) := by
    simp only [D, Dnat, dxDen, dyDen]
    push_cast
    rw [Int.mul_assoc ((xr.den : Int) * (Xr.den : Int)),
        Int.mul_left_comm ((yr.den : Int) * (Yr.den : Int)) ((xr.den : Int) * (Xr.den : Int)),
        ← Int.mul_assoc ((xr.den : Int) * (Xr.den : Int))]
  have hnum_eq :
      ((xr.num * (Xr.den : Int) + -Xr.num * (xr.den : Int)) *
         (xr.num * (Xr.den : Int) + -Xr.num * (xr.den : Int)) *
         ((yr.den * Yr.den * (yr.den * Yr.den) : Nat) : Int) +
       (yr.num * (Yr.den : Int) + -Yr.num * (yr.den : Int)) *
         (yr.num * (Yr.den : Int) + -Yr.num * (yr.den : Int)) *
         ((xr.den * Xr.den * (xr.den * Xr.den) : Nat) : Int)) * ((1 : Nat) : Int) +
      -1 * ((xr.den * Xr.den * (xr.den * Xr.den) * (yr.den * Yr.den * (yr.den * Yr.den)) : Nat) : Int) =
      ((nx - nX) * (nx - nX) + (ny - nY) * (ny - nY)) - D * D := by
    have hx_sub : nx - nX = (xr.num * (Xr.den : Int) + -Xr.num * (xr.den : Int)) * (dyDen : Int) := by
      simp only [nx, nX, Int.add_mul, Int.neg_mul]
      push_cast
      rw [Int.mul_assoc xr.num (Xr.den : Int), Int.mul_assoc Xr.num (xr.den : Int)]
      omega
    have hy_sub : ny - nY = (yr.num * (Yr.den : Int) + -Yr.num * (yr.den : Int)) * (dxDen : Int) := by
      simp only [ny, nY, Int.add_mul, Int.neg_mul]
      push_cast
      rw [Int.mul_assoc yr.num (Yr.den : Int), Int.mul_assoc Yr.num (yr.den : Int)]
      omega
    have hx_sq : (nx - nX) * (nx - nX) =
        (xr.num * (Xr.den : Int) + -Xr.num * (xr.den : Int)) *
        (xr.num * (Xr.den : Int) + -Xr.num * (xr.den : Int)) *
        ((yr.den * Yr.den * (yr.den * Yr.den) : Nat) : Int) := by
      rw [hx_sub]
      simp only [dyDen]
      push_cast
      rw [Int.mul_assoc, Int.mul_left_comm ((yr.den : Int) * (Yr.den : Int)), ← Int.mul_assoc]
    have hy_sq : (ny - nY) * (ny - nY) =
        (yr.num * (Yr.den : Int) + -Yr.num * (yr.den : Int)) *
        (yr.num * (Yr.den : Int) + -Yr.num * (yr.den : Int)) *
        ((xr.den * Xr.den * (xr.den * Xr.den) : Nat) : Int) := by
      rw [hy_sub]
      simp only [dxDen]
      push_cast
      rw [Int.mul_assoc, Int.mul_left_comm ((xr.den : Int) * (Xr.den : Int)), ← Int.mul_assoc]
    rw [hx_sq, hy_sq, hDD_eq]
    omega
  have hden_eq :
      ((xr.den * Xr.den * (xr.den * Xr.den) * (yr.den * Yr.den * (yr.den * Yr.den)) * 1 : Nat) : Int) =
      D * D := by
    rw [Nat.mul_one]
    exact hDD_eq.symm
  rw [hnum_eq, hden_eq]
  change intAbs (((nx - nX) * (nx - nX) + (ny - nY) * (ny - nY)) - D * D) * (q : Int) <
      64 * (h : Int) * (D * D)
  rw [Int.mul_comm]
  exact hmain

/-- **Constructive `RatQ` Lift Under `I_sat_arith` Precision (`128 * (h * T) < q`):**
    Under `128 * (h * T) < q`, the squared-distance discrepancy of the rational approximation
    is strictly smaller than `1 / T` in `RatQ` (`qLt (qAbs (qSub (qSqDist ...) qOne)) ⟨1, T, hT⟩`)! -/
theorem edgeNearbyRel_ratQ_perturbation_lt_inv_T
    {h q T x X y Y : Nat} (hh : 2 ≤ h) (hT : 0 < T) (hqT : 128 * (h * T) < q)
    {xr yr Xr Yr : RatQ}
    (hxB : x ≤ h * q) (hXB : X ≤ h * q) (hyB : y ≤ h * q) (hYB : Y ≤ h * q)
    (hxA : qLe (qAbs (qSub xr ⟨(x : Int), q, by omega⟩)) ⟨2, q, by omega⟩)
    (hXA : qLe (qAbs (qSub Xr ⟨(X : Int), q, by omega⟩)) ⟨2, q, by omega⟩)
    (hyA : qLe (qAbs (qSub yr ⟨(y : Int), q, by omega⟩)) ⟨2, q, by omega⟩)
    (hYA : qLe (qAbs (qSub Yr ⟨(Y : Int), q, by omega⟩)) ⟨2, q, by omega⟩)
    (hedge : edgeNearbyRel h q x X y Y) :
    qLt (qAbs (qSub (qSqDist (xr, yr) (Xr, Yr)) qOne)) ⟨1, T, hT⟩ := by
  have hq : 0 < q := by omega
  have h1 := edgeNearbyRel_ratQ_perturbation_lt_64h_over_q hh hq hxB hXB hyB hYB
    hxA hXA hyA hYA hedge
  have h2 : qLe ⟨64 * (h : Int), q, hq⟩ ⟨1, T, hT⟩ := by
    unfold qLe
    dsimp only
    have hqI : 128 * (h : Int) * (T : Int) < (q : Int) := by
      have h' : ((128 * (h * T) : Nat) : Int) < (q : Int) := by exact_mod_cast hqT
      push_cast at h'
      rw [← Int.mul_assoc] at h'
      exact h'
    have h64 : 64 * (h : Int) * (T : Int) ≤ 128 * (h : Int) * (T : Int) := by
      have hh0 : (0 : Int) ≤ (h : Int) := Int.natCast_nonneg h
      have hT0 : (0 : Int) ≤ (T : Int) := Int.natCast_nonneg T
      have hht0 : (0 : Int) ≤ (h : Int) * (T : Int) := Int.mul_nonneg hh0 hT0
      rw [Int.mul_assoc 64, Int.mul_assoc 128]
      omega
    omega
  exact qLt_of_qLt_of_qLe h1 h2

/-! ## Section 2: `Biquad311` Ring Axioms & Exact Moser Spindle Certificate -/

theorem b311_add_comm (x y : Biquad311) : Biquad311.add x y = Biquad311.add y x := by
  cases x; cases y
  simp only [Biquad311.add, Biquad311.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem b311_add_assoc (x y z : Biquad311) :
    Biquad311.add (Biquad311.add x y) z = Biquad311.add x (Biquad311.add y z) := by
  cases x; cases y; cases z
  simp only [Biquad311.add, Biquad311.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem b311_sub_self (x : Biquad311) : Biquad311.sub x x = ⟨0, 0, 0, 0⟩ := by
  cases x
  simp only [Biquad311.sub, Biquad311.mk.injEq]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem b311_mul_comm (x y : Biquad311) : Biquad311.mul x y = Biquad311.mul y x := by
  rcases x with ⟨xa, xb, xc, xe⟩
  rcases y with ⟨ya, yb, yc, ye⟩
  simp only [Biquad311.mul, Biquad311.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : xa * ya = ya * xa := Int.mul_comm _ _
    have h2 : 3 * xb * yb = 3 * yb * xb := by rw [Int.mul_assoc, Int.mul_comm xb yb, ← Int.mul_assoc]
    have h3 : 11 * xc * yc = 11 * yc * xc := by rw [Int.mul_assoc, Int.mul_comm xc yc, ← Int.mul_assoc]
    have h4 : 33 * xe * ye = 33 * ye * xe := by rw [Int.mul_assoc, Int.mul_comm xe ye, ← Int.mul_assoc]
    omega
  · have h1 : xa * yb = yb * xa := Int.mul_comm _ _
    have h2 : xb * ya = ya * xb := Int.mul_comm _ _
    have h3 : 11 * xc * ye = 11 * ye * xc := by rw [Int.mul_assoc, Int.mul_comm xc ye, ← Int.mul_assoc]
    have h4 : 11 * xe * yc = 11 * yc * xe := by rw [Int.mul_assoc, Int.mul_comm xe yc, ← Int.mul_assoc]
    omega
  · have h1 : xa * yc = yc * xa := Int.mul_comm _ _
    have h2 : xc * ya = ya * xc := Int.mul_comm _ _
    have h3 : 3 * xb * ye = 3 * ye * xb := by rw [Int.mul_assoc, Int.mul_comm xb ye, ← Int.mul_assoc]
    have h4 : 3 * xe * yb = 3 * yb * xe := by rw [Int.mul_assoc, Int.mul_comm xe yb, ← Int.mul_assoc]
    omega
  · have h1 : xa * ye = ye * xa := Int.mul_comm _ _
    have h2 : xe * ya = ya * xe := Int.mul_comm _ _
    have h3 : xb * yc = yc * xb := Int.mul_comm _ _
    have h4 : xc * yb = yb * xc := Int.mul_comm _ _
    omega

theorem b311_left_distrib (x y z : Biquad311) :
    Biquad311.mul x (Biquad311.add y z) = Biquad311.add (Biquad311.mul x y) (Biquad311.mul x z) := by
  rcases x with ⟨xa, xb, xc, xe⟩
  rcases y with ⟨ya, yb, yc, ye⟩
  rcases z with ⟨za, zb, zc, ze⟩
  simp only [Biquad311.mul, Biquad311.add, Biquad311.mk.injEq, Int.mul_add]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem b311_right_distrib (x y z : Biquad311) :
    Biquad311.mul (Biquad311.add x y) z = Biquad311.add (Biquad311.mul x z) (Biquad311.mul y z) := by
  rw [b311_mul_comm, b311_left_distrib, b311_mul_comm z x, b311_mul_comm z y]

theorem b311_mul_sub_left (x y z : Biquad311) :
    Biquad311.mul x (Biquad311.sub y z) = Biquad311.sub (Biquad311.mul x y) (Biquad311.mul x z) := by
  rcases x with ⟨xa, xb, xc, xe⟩
  rcases y with ⟨ya, yb, yc, ye⟩
  rcases z with ⟨za, zb, zc, ze⟩
  simp only [Biquad311.mul, Biquad311.sub, Biquad311.mk.injEq, Int.mul_sub]
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem b311_mul_sub_right (x y z : Biquad311) :
    Biquad311.mul (Biquad311.sub x y) z = Biquad311.sub (Biquad311.mul x z) (Biquad311.mul y z) := by
  rw [b311_mul_comm, b311_mul_sub_left, b311_mul_comm z x, b311_mul_comm z y]

private def q3Add (u v : Int × Int) : Int × Int := (u.1 + v.1, u.2 + v.2)
private def q3Mul (u v : Int × Int) : Int × Int := (u.1 * v.1 + 3 * u.2 * v.2, u.1 * v.2 + u.2 * v.1)
private def q3Sc11 (u : Int × Int) : Int × Int := (11 * u.1, 11 * u.2)

private theorem q3Add_comm (u v : Int × Int) : q3Add u v = q3Add v u := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  simp only [q3Add, Prod.mk.injEq]; exact ⟨by omega, by omega⟩

private theorem q3Add_assoc (u v w : Int × Int) :
    q3Add (q3Add u v) w = q3Add u (q3Add v w) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩
  simp only [q3Add, Prod.mk.injEq]; exact ⟨by omega, by omega⟩

private theorem q3Mul_add_left (u v w : Int × Int) :
    q3Mul u (q3Add v w) = q3Add (q3Mul u v) (q3Mul u w) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩
  simp only [q3Mul, q3Add, Prod.mk.injEq, Int.mul_add]; exact ⟨by omega, by omega⟩

private theorem q3Mul_add_right (u v w : Int × Int) :
    q3Mul (q3Add u v) w = q3Add (q3Mul u w) (q3Mul v w) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩
  simp only [q3Mul, q3Add, Prod.mk.injEq, Int.add_mul, Int.mul_add]; exact ⟨by omega, by omega⟩

private theorem q3Sc11_add (u v : Int × Int) :
    q3Sc11 (q3Add u v) = q3Add (q3Sc11 u) (q3Sc11 v) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  simp only [q3Sc11, q3Add, Int.mul_add]

private theorem q3Mul_sc11_left (u v : Int × Int) :
    q3Mul (q3Sc11 u) v = q3Sc11 (q3Mul u v) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  simp only [q3Mul, q3Sc11, Prod.mk.injEq, Int.mul_add]
  have h1 : 11 * u1 * v1 = 11 * (u1 * v1) := Int.mul_assoc 11 u1 v1
  have h2 : 3 * (11 * u2) * v2 = 11 * (3 * u2 * v2) := by
    rw [Int.mul_left_comm 3 11 u2, Int.mul_assoc 11 (3 * u2) v2]
  have h3 : 11 * u1 * v2 = 11 * (u1 * v2) := Int.mul_assoc 11 u1 v2
  have h4 : 11 * u2 * v1 = 11 * (u2 * v1) := Int.mul_assoc 11 u2 v1
  rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩

private theorem q3Mul_sc11_right (u v : Int × Int) :
    q3Mul u (q3Sc11 v) = q3Sc11 (q3Mul u v) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  simp only [q3Mul, q3Sc11, Prod.mk.injEq, Int.mul_add]
  have h1 : u1 * (11 * v1) = 11 * (u1 * v1) := Int.mul_left_comm u1 11 v1
  have h2 : 3 * u2 * (11 * v2) = 11 * (3 * u2 * v2) := Int.mul_left_comm (3 * u2) 11 v2
  have h3 : u1 * (11 * v2) = 11 * (u1 * v2) := Int.mul_left_comm u1 11 v2
  have h4 : u2 * (11 * v1) = 11 * (u2 * v1) := Int.mul_left_comm u2 11 v1
  rw [h1, h2, h3, h4]; exact ⟨rfl, rfl⟩

private theorem q3Mul_assoc (u v w : Int × Int) :
    q3Mul (q3Mul u v) w = q3Mul u (q3Mul v w) := by
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩; rcases w with ⟨w1, w2⟩
  simp only [q3Mul, Prod.mk.injEq, Int.add_mul, Int.mul_add, Int.mul_assoc]
  have h1 : u1 * (3 * (v2 * w2)) = 3 * (u1 * (v2 * w2)) := Int.mul_left_comm u1 3 (v2 * w2)
  have h2 : u2 * (3 * (v2 * w2)) = 3 * (u2 * (v2 * w2)) := Int.mul_left_comm u2 3 (v2 * w2)
  rw [h1, h2]
  exact ⟨by omega, by omega⟩

private def b311ToPair (x : Biquad311) : (Int × Int) × (Int × Int) :=
  ((x.a, x.b), (x.c, x.e))

private theorem b311ToPair_mul (x y : Biquad311) :
    b311ToPair (Biquad311.mul x y) =
      (q3Add (q3Mul (b311ToPair x).1 (b311ToPair y).1)
             (q3Sc11 (q3Mul (b311ToPair x).2 (b311ToPair y).2)),
       q3Add (q3Mul (b311ToPair x).1 (b311ToPair y).2)
             (q3Mul (b311ToPair x).2 (b311ToPair y).1)) := by
  rcases x with ⟨xa, xb, xc, xe⟩
  rcases y with ⟨ya, yb, yc, ye⟩
  simp only [b311ToPair, Biquad311.mul, q3Add, q3Mul, q3Sc11, Prod.mk.injEq, Int.mul_add]
  have h1 : 11 * (3 * xe * ye) = 33 * xe * ye := by
    rw [← Int.mul_assoc 11 (3 * xe) ye, ← Int.mul_assoc 11 3 xe]; rfl
  have h2 : 11 * (xc * yc) = 11 * xc * yc := (Int.mul_assoc 11 xc yc).symm
  have h3 : 11 * (xc * ye) = 11 * xc * ye := (Int.mul_assoc 11 xc ye).symm
  have h4 : 11 * (xe * yc) = 11 * xe * yc := (Int.mul_assoc 11 xe yc).symm
  rw [h1, h2, h3, h4]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem b311ToPair_inj {x y : Biquad311} (h : b311ToPair x = b311ToPair y) : x = y := by
  rcases x with ⟨xa, xb, xc, xe⟩; rcases y with ⟨ya, yb, yc, ye⟩
  simp only [b311ToPair, Prod.mk.injEq] at h
  rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl

theorem b311_mul_assoc (x y z : Biquad311) :
    Biquad311.mul (Biquad311.mul x y) z = Biquad311.mul x (Biquad311.mul y z) := by
  apply b311ToPair_inj
  rw [b311ToPair_mul, b311ToPair_mul, b311ToPair_mul, b311ToPair_mul]
  dsimp only
  simp only [q3Mul_add_left, q3Mul_add_right, q3Sc11_add, q3Mul_sc11_left, q3Mul_sc11_right,
    q3Mul_assoc]
  have swap4 : ∀ a b c d : Int × Int,
      q3Add (q3Add a b) (q3Add c d) = q3Add (q3Add a c) (q3Add d b) := by
    intro a b c d
    rw [q3Add_assoc a b (q3Add c d), ← q3Add_assoc b c d, q3Add_comm b c,
        q3Add_assoc c b d, q3Add_comm b d, ← q3Add_assoc a c (q3Add d b)]
  refine Prod.ext ?_ ?_
  · exact swap4 _ _ _ _
  · exact swap4 _ _ _ _

theorem b311_sq_sub_comm (x y : Biquad311) :
    Biquad311.mul (Biquad311.sub x y) (Biquad311.sub x y) =
    Biquad311.mul (Biquad311.sub y x) (Biquad311.sub y x) := by
  rcases x with ⟨xa, xb, xc, xe⟩
  rcases y with ⟨ya, yb, yc, ye⟩
  simp only [Biquad311.sub, Biquad311.mul, Biquad311.mk.injEq]
  have hneg : ∀ (u v r s : Int), (u - v) * (r - s) = (v - u) * (s - r) := by
    intro u v r s
    have h1 : u - v = -(v - u) := by omega
    have h2 : r - s = -(s - r) := by omega
    rw [h1, h2, Int.neg_mul_neg]
  have hneg3 : ∀ (k u v r s : Int), k * (u - v) * (r - s) = k * (v - u) * (s - r) := by
    intro k u v r s
    rw [Int.mul_assoc k, hneg u v r s, ← Int.mul_assoc k]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hneg xa ya xa ya, hneg3 3 xb yb xb yb, hneg3 11 xc yc xc yc, hneg3 33 xe ye xe ye]
  · rw [hneg xa ya xb yb, hneg xb yb xa ya, hneg3 11 xc yc xe ye, hneg3 11 xe ye xc yc]
  · rw [hneg xa ya xc yc, hneg xc yc xa ya, hneg3 3 xb yb xe ye, hneg3 3 xe ye xb yb]
  · rw [hneg xa ya xe ye, hneg xe ye xa ya, hneg xb yb xc yc, hneg xc yc xb yb]

theorem b311_sqDist_symm (p q : Biquad311 × Biquad311) :
    Biquad311.sqDist p q = Biquad311.sqDist q p := by
  unfold Biquad311.sqDist
  dsimp only
  rw [b311_sq_sub_comm p.1 q.1, b311_sq_sub_comm p.2 q.2]

/-- All 7 vertices of the Moser spindle in `(1/12)ℤ[√3, √11]²` are pairwise distinct. -/
theorem moserVertex_pairwise_distinct :
    ∀ i j : Fin 7, i ≠ j → moserVertex i ≠ moserVertex j := by
  decide

/-- Exact correspondence between `moserSpindleGraph.adj` and the 11 algebraic unit-distance
    edges in `moserEdges`: every edge of `moserSpindleGraph` has exact algebraic squared
    distance `⟨144, 0, 0, 0⟩`! -/
theorem moserSpindleGraph_exact_unit_distance :
    ∀ i j : Fin 7, moserSpindleGraph.adj i j →
      Biquad311.sqDist (moserVertex i) (moserVertex j) = ⟨144, 0, 0, 0⟩ := by
  have hmem : ∀ i j : Fin 7, moserAdjB i.val j.val = true →
      (i, j) ∈ moserEdges ∨ (j, i) ∈ moserEdges := by decide
  intro i j hadj
  cases hmem i j hadj with
  | inl h => exact moserSpindle_all_unit_distances (i, j) h
  | inr h => rw [b311_sqDist_symm]; exact moserSpindle_all_unit_distances (j, i) h

/-- **Complete Exact Algebraic Moser Spindle Certificate (7 Vertices, 11 Unit Edges, `χ = 4`):**
    Combines exact vertex distinctness, all 11 algebraic unit distances in `(1/12)ℤ[√3, √11]²`,
    exact graph adjacency matching, and `¬ KColorable 3 moserSpindleGraph ∧ KColorable 4`. -/
theorem moserSpindle_exact_certificate :
    moserEdges.length = 11 ∧
    (∀ i j : Fin 7, i ≠ j → moserVertex i ≠ moserVertex j) ∧
    (∀ e ∈ moserEdges, Biquad311.sqDist (moserVertex e.1) (moserVertex e.2) = ⟨144, 0, 0, 0⟩) ∧
    (∀ i j : Fin 7, moserSpindleGraph.adj i j →
      Biquad311.sqDist (moserVertex i) (moserVertex j) = ⟨144, 0, 0, 0⟩) ∧
    ¬ KColorable 3 moserSpindleGraph ∧
    KColorable 4 moserSpindleGraph :=
  ⟨rfl, moserVertex_pairwise_distinct, moserSpindle_all_unit_distances,
   moserSpindleGraph_exact_unit_distance,
   moser_spindle_chromatic_four.1, moser_spindle_chromatic_four.2⟩

/-! ## Section 3: Exact Algebraic Equilateral Diamond (4v, 5e) & Golomb Graph (10v, 18e) -/

/-- The 4-vertex equilateral diamond (`K₄ - e`) in `(1/12)ℤ[√3, √11]²` (left half of Moser spindle). -/
def diamondVertex : Fin 4 → Biquad311 × Biquad311
  | ⟨0, _⟩ => moserVertex ⟨0, by decide⟩
  | ⟨1, _⟩ => moserVertex ⟨1, by decide⟩
  | ⟨2, _⟩ => moserVertex ⟨2, by decide⟩
  | ⟨3, _⟩ => moserVertex ⟨3, by decide⟩

def diamondEdges : List (Fin 4 × Fin 4) :=
  [(⟨0, by decide⟩, ⟨1, by decide⟩),
   (⟨0, by decide⟩, ⟨2, by decide⟩),
   (⟨1, by decide⟩, ⟨2, by decide⟩),
   (⟨1, by decide⟩, ⟨3, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩)]

def diamondAdjB (i j : Nat) : Bool :=
  (i == 0 && j == 1) || (i == 1 && j == 0) ||
  (i == 0 && j == 2) || (i == 2 && j == 0) ||
  (i == 1 && j == 2) || (i == 2 && j == 1) ||
  (i == 1 && j == 3) || (i == 3 && j == 1) ||
  (i == 2 && j == 3) || (i == 3 && j == 2)

def diamondGraph : FinGraph 4 where
  adj i j := diamondAdjB i.val j.val = true
  symm i j h := by
    have hs : ∀ a b : Fin 4, diamondAdjB a.val b.val = true → diamondAdjB b.val a.val = true := by
      decide
    exact hs i j h
  loopless i h := by
    have hl : ∀ a : Fin 4, diamondAdjB a.val a.val = false := by decide
    rw [hl i] at h
    cases h

theorem diamond_exact_certificate :
    diamondEdges.length = 5 ∧
    (∀ i j : Fin 4, i ≠ j → diamondVertex i ≠ diamondVertex j) ∧
    (∀ e ∈ diamondEdges, Biquad311.sqDist (diamondVertex e.1) (diamondVertex e.2) = ⟨144, 0, 0, 0⟩) ∧
    (∀ i j : Fin 4, diamondGraph.adj i j →
      Biquad311.sqDist (diamondVertex i) (diamondVertex j) = ⟨144, 0, 0, 0⟩) ∧
    (∀ f : Fin 4 → Fin 3, (∀ i j : Fin 4, diamondGraph.adj i j → f i ≠ f j) →
      f ⟨0, by decide⟩ = f ⟨3, by decide⟩) ∧
    KColorable 3 diamondGraph := by
  have hdj : ∀ i j : Fin 4, diamondAdjB i.val j.val = true →
      Biquad311.sqDist (diamondVertex i) (diamondVertex j) = ⟨144, 0, 0, 0⟩ := by decide
  refine ⟨rfl, by decide, by decide, hdj, ?_, ?_⟩
  · intro f hf
    have e01 : f ⟨0, by decide⟩ ≠ f ⟨1, by decide⟩ := hf _ _ rfl
    have e02 : f ⟨0, by decide⟩ ≠ f ⟨2, by decide⟩ := hf _ _ rfl
    have e12 : f ⟨1, by decide⟩ ≠ f ⟨2, by decide⟩ := hf _ _ rfl
    have e13 : f ⟨1, by decide⟩ ≠ f ⟨3, by decide⟩ := hf _ _ rfl
    have e23 : f ⟨2, by decide⟩ ≠ f ⟨3, by decide⟩ := hf _ _ rfl
    have h0 := (f ⟨0, by decide⟩).isLt
    have h1 := (f ⟨1, by decide⟩).isLt
    have h2 := (f ⟨2, by decide⟩).isLt
    have h3 := (f ⟨3, by decide⟩).isLt
    have n01 : (f ⟨0, by decide⟩).val ≠ (f ⟨1, by decide⟩).val := fun h => e01 (Fin.ext h)
    have n02 : (f ⟨0, by decide⟩).val ≠ (f ⟨2, by decide⟩).val := fun h => e02 (Fin.ext h)
    have n12 : (f ⟨1, by decide⟩).val ≠ (f ⟨2, by decide⟩).val := fun h => e12 (Fin.ext h)
    have n13 : (f ⟨1, by decide⟩).val ≠ (f ⟨3, by decide⟩).val := fun h => e13 (Fin.ext h)
    have n23 : (f ⟨2, by decide⟩).val ≠ (f ⟨3, by decide⟩).val := fun h => e23 (Fin.ext h)
    exact Fin.ext (by omega)
  · let col3 : Fin 4 → Fin 3 := fun i =>
      match i.val with
      | 0 => ⟨0, by decide⟩
      | 1 => ⟨1, by decide⟩
      | 2 => ⟨2, by decide⟩
      | _ => ⟨0, by decide⟩
    refine ⟨col3, ?_⟩
    have hok : ∀ i j : Fin 4, diamondAdjB i.val j.val = true → col3 i ≠ col3 j := by decide
    exact hok

/-- **Exact 10-Vertex Golomb Graph Embedding in `(1/12)ℤ[√3, √11]²`** (unit squared distance `144`):
    - `0`: center `(0, 0)`
    - `1..6`: regular unit hexagon `(12,0), (6,6√3), (-6,6√3), (-12,0), (-6,-6√3), (6,-6√3)`
    - `7, 8, 9`: inner equilateral triangle of side 1 rotated so `d(7,1) = d(8,3) = d(9,5) = 1`:
      - `7 = (2, 2√11)`
      - `8 = (-1 - √33, √3 - √11)`
      - `9 = (-1 + √33, -√3 - √11)` -/
def golombVertex : Fin 10 → Biquad311 × Biquad311
  | ⟨0, _⟩ => (⟨0, 0, 0, 0⟩,   ⟨0, 0, 0, 0⟩)
  | ⟨1, _⟩ => (⟨12, 0, 0, 0⟩,  ⟨0, 0, 0, 0⟩)
  | ⟨2, _⟩ => (⟨6, 0, 0, 0⟩,   ⟨0, 6, 0, 0⟩)
  | ⟨3, _⟩ => (⟨-6, 0, 0, 0⟩,  ⟨0, 6, 0, 0⟩)
  | ⟨4, _⟩ => (⟨-12, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩)
  | ⟨5, _⟩ => (⟨-6, 0, 0, 0⟩,  ⟨0, -6, 0, 0⟩)
  | ⟨6, _⟩ => (⟨6, 0, 0, 0⟩,   ⟨0, -6, 0, 0⟩)
  | ⟨7, _⟩ => (⟨2, 0, 0, 0⟩,   ⟨0, 0, 2, 0⟩)
  | ⟨8, _⟩ => (⟨-1, 0, 0, -1⟩, ⟨0, 1, -1, 0⟩)
  | ⟨9, _⟩ => (⟨-1, 0, 0, 1⟩,  ⟨0, -1, -1, 0⟩)

/-- The exact 18 unit-distance edges of the Golomb graph. -/
def golombEdges : List (Fin 10 × Fin 10) :=
  -- 6 radial spokes from center 0
  [(⟨0, by decide⟩, ⟨1, by decide⟩),
   (⟨0, by decide⟩, ⟨2, by decide⟩),
   (⟨0, by decide⟩, ⟨3, by decide⟩),
   (⟨0, by decide⟩, ⟨4, by decide⟩),
   (⟨0, by decide⟩, ⟨5, by decide⟩),
   (⟨0, by decide⟩, ⟨6, by decide⟩),
   -- 6 outer hexagon edges
   (⟨1, by decide⟩, ⟨2, by decide⟩),
   (⟨2, by decide⟩, ⟨3, by decide⟩),
   (⟨3, by decide⟩, ⟨4, by decide⟩),
   (⟨4, by decide⟩, ⟨5, by decide⟩),
   (⟨5, by decide⟩, ⟨6, by decide⟩),
   (⟨6, by decide⟩, ⟨1, by decide⟩),
   -- 3 inner triangle edges
   (⟨7, by decide⟩, ⟨8, by decide⟩),
   (⟨8, by decide⟩, ⟨9, by decide⟩),
   (⟨9, by decide⟩, ⟨7, by decide⟩),
   -- 3 inner-to-outer unit spokes
   (⟨7, by decide⟩, ⟨1, by decide⟩),
   (⟨8, by decide⟩, ⟨3, by decide⟩),
   (⟨9, by decide⟩, ⟨5, by decide⟩)]

def golombAdjB (i j : Nat) : Bool :=
  golombEdges.any (fun e => (e.1.val == i && e.2.val == j) || (e.1.val == j && e.2.val == i))

def golombGraph : FinGraph 10 where
  adj i j := golombAdjB i.val j.val = true
  symm i j h := by
    unfold golombAdjB at h ⊢
    obtain ⟨e, he, hmatch⟩ := List.any_eq_true.mp h
    apply List.any_eq_true.mpr
    refine ⟨e, he, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch ⊢
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
  loopless i h := by
    unfold golombAdjB at h
    obtain ⟨e, he, hmatch⟩ := List.any_eq_true.mp h
    have hne : ∀ x ∈ golombEdges, x.1.val ≠ x.2.val := by decide
    have hne_e := hne e he
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem golomb_vertex_pairwise_distinct :
    ∀ i j : Fin 10, i ≠ j → golombVertex i ≠ golombVertex j := by
  decide

theorem golomb_all_18_unit_distances :
    ∀ e ∈ golombEdges, Biquad311.sqDist (golombVertex e.1) (golombVertex e.2) = ⟨144, 0, 0, 0⟩ := by
  decide

theorem golombGraph_exact_unit_distance :
    ∀ i j : Fin 10, golombGraph.adj i j →
      Biquad311.sqDist (golombVertex i) (golombVertex j) = ⟨144, 0, 0, 0⟩ := by
  intro i j hadj
  obtain ⟨e, he, hmatch⟩ := List.any_eq_true.mp hadj
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
  rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hi : e.1 = i := Fin.ext h1
    have hj : e.2 = j := Fin.ext h2
    rw [← hi, ← hj]
    exact golomb_all_18_unit_distances e he
  · have hj : e.1 = j := Fin.ext h1
    have hi : e.2 = i := Fin.ext h2
    rw [b311_sqDist_symm, ← hj, ← hi]
    exact golomb_all_18_unit_distances e he

/-- **Constructive 4-Chromaticity of the 10-Vertex, 18-Edge Golomb Graph (`χ(Golomb) = 4`):**
    No 3-coloring exists (the wheel `{0, 1..6}` forces `f 1 = f 3 = f 5`, excluding that color
    from the inner triangle `{7, 8, 9}`), while `[0, 1, 2, 1, 2, 1, 2, 0, 2, 3]` is a valid
    4-coloring! -/
theorem golomb_chromatic_four :
    ¬ KColorable 3 golombGraph ∧ KColorable 4 golombGraph := by
  constructor
  · intro ⟨f, hf⟩
    have e01 : f ⟨0, by decide⟩ ≠ f ⟨1, by decide⟩ := hf _ _ rfl
    have e02 : f ⟨0, by decide⟩ ≠ f ⟨2, by decide⟩ := hf _ _ rfl
    have e03 : f ⟨0, by decide⟩ ≠ f ⟨3, by decide⟩ := hf _ _ rfl
    have e04 : f ⟨0, by decide⟩ ≠ f ⟨4, by decide⟩ := hf _ _ rfl
    have e05 : f ⟨0, by decide⟩ ≠ f ⟨5, by decide⟩ := hf _ _ rfl
    have e12 : f ⟨1, by decide⟩ ≠ f ⟨2, by decide⟩ := hf _ _ rfl
    have e23 : f ⟨2, by decide⟩ ≠ f ⟨3, by decide⟩ := hf _ _ rfl
    have e34 : f ⟨3, by decide⟩ ≠ f ⟨4, by decide⟩ := hf _ _ rfl
    have e45 : f ⟨4, by decide⟩ ≠ f ⟨5, by decide⟩ := hf _ _ rfl
    have e78 : f ⟨7, by decide⟩ ≠ f ⟨8, by decide⟩ := hf _ _ rfl
    have e89 : f ⟨8, by decide⟩ ≠ f ⟨9, by decide⟩ := hf _ _ rfl
    have e97 : f ⟨9, by decide⟩ ≠ f ⟨7, by decide⟩ := hf _ _ rfl
    have e71 : f ⟨7, by decide⟩ ≠ f ⟨1, by decide⟩ := hf _ _ rfl
    have e83 : f ⟨8, by decide⟩ ≠ f ⟨3, by decide⟩ := hf _ _ rfl
    have e95 : f ⟨9, by decide⟩ ≠ f ⟨5, by decide⟩ := hf _ _ rfl
    have h0 := (f ⟨0, by decide⟩).isLt
    have h1 := (f ⟨1, by decide⟩).isLt
    have h2 := (f ⟨2, by decide⟩).isLt
    have h3 := (f ⟨3, by decide⟩).isLt
    have h4 := (f ⟨4, by decide⟩).isLt
    have h5 := (f ⟨5, by decide⟩).isLt
    have h7 := (f ⟨7, by decide⟩).isLt
    have h8 := (f ⟨8, by decide⟩).isLt
    have h9 := (f ⟨9, by decide⟩).isLt
    have n01 : (f ⟨0, by decide⟩).val ≠ (f ⟨1, by decide⟩).val := fun h => e01 (Fin.ext h)
    have n02 : (f ⟨0, by decide⟩).val ≠ (f ⟨2, by decide⟩).val := fun h => e02 (Fin.ext h)
    have n03 : (f ⟨0, by decide⟩).val ≠ (f ⟨3, by decide⟩).val := fun h => e03 (Fin.ext h)
    have n04 : (f ⟨0, by decide⟩).val ≠ (f ⟨4, by decide⟩).val := fun h => e04 (Fin.ext h)
    have n05 : (f ⟨0, by decide⟩).val ≠ (f ⟨5, by decide⟩).val := fun h => e05 (Fin.ext h)
    have n12 : (f ⟨1, by decide⟩).val ≠ (f ⟨2, by decide⟩).val := fun h => e12 (Fin.ext h)
    have n23 : (f ⟨2, by decide⟩).val ≠ (f ⟨3, by decide⟩).val := fun h => e23 (Fin.ext h)
    have n34 : (f ⟨3, by decide⟩).val ≠ (f ⟨4, by decide⟩).val := fun h => e34 (Fin.ext h)
    have n45 : (f ⟨4, by decide⟩).val ≠ (f ⟨5, by decide⟩).val := fun h => e45 (Fin.ext h)
    have n78 : (f ⟨7, by decide⟩).val ≠ (f ⟨8, by decide⟩).val := fun h => e78 (Fin.ext h)
    have n89 : (f ⟨8, by decide⟩).val ≠ (f ⟨9, by decide⟩).val := fun h => e89 (Fin.ext h)
    have n97 : (f ⟨9, by decide⟩).val ≠ (f ⟨7, by decide⟩).val := fun h => e97 (Fin.ext h)
    have n71 : (f ⟨7, by decide⟩).val ≠ (f ⟨1, by decide⟩).val := fun h => e71 (Fin.ext h)
    have n83 : (f ⟨8, by decide⟩).val ≠ (f ⟨3, by decide⟩).val := fun h => e83 (Fin.ext h)
    have n95 : (f ⟨9, by decide⟩).val ≠ (f ⟨5, by decide⟩).val := fun h => e95 (Fin.ext h)
    have hfin3_step : ∀ a b c d : Nat, a < 3 → b < 3 → c < 3 → d < 3 →
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → c ≠ d → b = d := by
      intro a b c d _ _ _ _ _ _ _ _ _; omega
    have h13 : (f ⟨1, by decide⟩).val = (f ⟨3, by decide⟩).val :=
      hfin3_step _ _ _ _ h0 h1 h2 h3 n01 n02 n03 n12 n23
    have h35 : (f ⟨3, by decide⟩).val = (f ⟨5, by decide⟩).val :=
      hfin3_step _ _ _ _ h0 h3 h4 h5 n03 n04 n05 n34 n45
    have htri : ∀ c x y z : Nat, c < 3 → x < 3 → y < 3 → z < 3 →
        x ≠ c → y ≠ c → z ≠ c → x ≠ y → y ≠ z → z ≠ x → False := by
      intro c x y z _ _ _ _ _ _ _ _ _ _; omega
    exact htri (f ⟨1, by decide⟩).val (f ⟨7, by decide⟩).val (f ⟨8, by decide⟩).val (f ⟨9, by decide⟩).val
      h1 h7 h8 h9 n71 (h13 ▸ n83) ((h13.trans h35) ▸ n95) n78 n89 n97
  · let col4 : Fin 10 → Fin 4 := fun i =>
      match i.val with
      | 0 => ⟨0, by decide⟩
      | 1 => ⟨1, by decide⟩
      | 2 => ⟨2, by decide⟩
      | 3 => ⟨1, by decide⟩
      | 4 => ⟨2, by decide⟩
      | 5 => ⟨1, by decide⟩
      | 6 => ⟨2, by decide⟩
      | 7 => ⟨0, by decide⟩
      | 8 => ⟨2, by decide⟩
      | _ => ⟨3, by decide⟩
    refine ⟨col4, ?_⟩
    have hedge : ∀ e ∈ golombEdges, col4 e.1 ≠ col4 e.2 := by decide
    intro i j hadj
    obtain ⟨e, he, hmatch⟩ := List.any_eq_true.mp hadj
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
    rcases hmatch with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hi : e.1 = i := Fin.ext h1
      have hj : e.2 = j := Fin.ext h2
      rw [← hi, ← hj]
      exact hedge e he
    · have hj : e.1 = j := Fin.ext h1
      have hi : e.2 = i := Fin.ext h2
      rw [← hj, ← hi]
      exact (hedge e he).symm

/-- **Complete Exact Algebraic Golomb Graph Certificate (10 Vertices, 18 Unit Edges, `χ = 4`).** -/
theorem golomb_exact_certificate :
    golombEdges.length = 18 ∧
    (∀ i j : Fin 10, i ≠ j → golombVertex i ≠ golombVertex j) ∧
    (∀ e ∈ golombEdges, Biquad311.sqDist (golombVertex e.1) (golombVertex e.2) = ⟨144, 0, 0, 0⟩) ∧
    (∀ i j : Fin 10, golombGraph.adj i j →
      Biquad311.sqDist (golombVertex i) (golombVertex j) = ⟨144, 0, 0, 0⟩) ∧
    ¬ KColorable 3 golombGraph ∧
    KColorable 4 golombGraph :=
  ⟨rfl, golomb_vertex_pairwise_distinct, golomb_all_18_unit_distances,
   golombGraph_exact_unit_distance, golomb_chromatic_four.1, golomb_chromatic_four.2⟩

/-! ## Section 4: Exact `SO(2, ℚ)` Rational Rotation Action on `Biquad311 × Biquad311` -/

/-- Exact integer scalar multiplication on `Biquad311`. -/
def scaleInt (k : Int) (x : Biquad311) : Biquad311 :=
  ⟨k * x.a, k * x.b, k * x.c, k * x.e⟩

theorem scaleInt_add (k : Int) (x y : Biquad311) :
    scaleInt k (Biquad311.add x y) = Biquad311.add (scaleInt k x) (scaleInt k y) := by
  cases x; cases y
  simp only [scaleInt, Biquad311.add, Int.mul_add]

theorem scaleInt_sub (k : Int) (x y : Biquad311) :
    scaleInt k (Biquad311.sub x y) = Biquad311.sub (scaleInt k x) (scaleInt k y) := by
  cases x; cases y
  simp only [scaleInt, Biquad311.sub, Int.mul_sub]

theorem scaleInt_add_scalar (j k : Int) (x : Biquad311) :
    Biquad311.add (scaleInt j x) (scaleInt k x) = scaleInt (j + k) x := by
  cases x
  simp only [scaleInt, Biquad311.add, Int.add_mul]

theorem scaleInt_sub_scalar (j k : Int) (x : Biquad311) :
    Biquad311.sub (scaleInt j x) (scaleInt k x) = scaleInt (j - k) x := by
  cases x
  simp only [scaleInt, Biquad311.sub, Int.sub_mul]

theorem scaleInt_comp (j k : Int) (x : Biquad311) :
    scaleInt j (scaleInt k x) = scaleInt (j * k) x := by
  cases x
  simp only [scaleInt, Int.mul_assoc]

theorem scaleInt_mul_scaleInt (j k : Int) (x y : Biquad311) :
    Biquad311.mul (scaleInt j x) (scaleInt k y) = scaleInt (j * k) (Biquad311.mul x y) := by
  rcases x with ⟨xa, xb, xc, xe⟩
  rcases y with ⟨ya, yb, yc, ye⟩
  simp only [scaleInt, Biquad311.mul, Biquad311.mk.injEq, Int.mul_add]
  have h0 : ∀ (u v : Int), j * u * (k * v) = j * k * (u * v) := by
    intro u v
    rw [Int.mul_assoc j u (k * v), Int.mul_left_comm u k v, ← Int.mul_assoc j k (u * v)]
  have h1 : ∀ (c u v : Int), c * (j * u) * (k * v) = j * k * (c * u * v) := by
    intro c u v
    rw [Int.mul_left_comm c j u, Int.mul_assoc j (c * u) (k * v),
        Int.mul_left_comm (c * u) k v, ← Int.mul_assoc j k (c * u * v)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0, h1 3, h1 11, h1 33]
  · rw [h0, h0, h1 11, h1 11]
  · rw [h0, h0, h1 3, h1 3]
  · rw [h0, h0, h0, h0]

theorem scaleInt_injective {k : Int} (hk : k ≠ 0) {x y : Biquad311}
    (h : scaleInt k x = scaleInt k y) : x = y := by
  rcases x with ⟨xa, xb, xc, xe⟩
  rcases y with ⟨ya, yb, yc, ye⟩
  simp only [scaleInt, Biquad311.mk.injEq] at h
  have hcancel : ∀ (u v : Int), k * u = k * v → u = v := by
    intro u v huv
    have h0 : k * (u - v) = 0 := by rw [Int.mul_sub]; omega
    cases Int.mul_eq_zero.mp h0 with
    | inl hkz => exact absurd hkz hk
    | inr huv0 => omega
  rw [hcancel xa ya h.1, hcancel xb yb h.2.1, hcancel xc yc h.2.2.1, hcancel xe ye h.2.2.2]

/-- Exact scaled `SO(2, ℚ)` rational rotation action on `Biquad311 × Biquad311`:
    `(x, y) ↦ (rotCosNum r · x - rotSinNum r · y, rotSinNum r · x + rotCosNum r · y)`. -/
def applyRatRotBiquad (r : RatRot) (p : Biquad311 × Biquad311) : Biquad311 × Biquad311 :=
  (Biquad311.sub (scaleInt (rotCosNum r) p.1) (scaleInt (rotSinNum r) p.2),
   Biquad311.add (scaleInt (rotSinNum r) p.1) (scaleInt (rotCosNum r) p.2))

/-- Exact `SO(2, ℚ)` group-action composition law on `Biquad311 × Biquad311`. -/
theorem applyRatRotBiquad_comp (r1 r2 : RatRot) (p : Biquad311 × Biquad311) :
    applyRatRotBiquad r1 (applyRatRotBiquad r2 p) = applyRatRotBiquad (rotComp r1 r2) p := by
  have ⟨hcos, hsin⟩ := rotComp_cos_sin r1 r2
  rcases p with ⟨⟨xa, xb, xc, xe⟩, ⟨ya, yb, yc, ye⟩⟩
  simp only [applyRatRotBiquad, scaleInt, Biquad311.add, Biquad311.sub, hcos, hsin,
    Prod.mk.injEq, Biquad311.mk.injEq, Int.mul_sub, Int.mul_add, Int.sub_mul, Int.add_mul]
  have hring1 : ∀ (c1 s1 c2 s2 u v : Int),
      c1 * (c2 * u) - c1 * (s2 * v) - (s1 * (s2 * u) + s1 * (c2 * v)) =
      c1 * c2 * u - s1 * s2 * u - (s1 * c2 * v + c1 * s2 * v) := by
    intro c1 s1 c2 s2 u v
    rw [← Int.mul_assoc c1 c2 u, ← Int.mul_assoc c1 s2 v,
        ← Int.mul_assoc s1 s2 u, ← Int.mul_assoc s1 c2 v]
    omega
  have hring2 : ∀ (c1 s1 c2 s2 u v : Int),
      s1 * (c2 * u) - s1 * (s2 * v) + (c1 * (s2 * u) + c1 * (c2 * v)) =
      s1 * c2 * u + c1 * s2 * u + (c1 * c2 * v - s1 * s2 * v) := by
    intro c1 s1 c2 s2 u v
    rw [← Int.mul_assoc s1 c2 u, ← Int.mul_assoc s1 s2 v,
        ← Int.mul_assoc c1 s2 u, ← Int.mul_assoc c1 c2 v]
    omega
  refine ⟨⟨hring1 _ _ _ _ _ _, hring1 _ _ _ _ _ _, hring1 _ _ _ _ _ _, hring1 _ _ _ _ _ _⟩,
          ⟨hring2 _ _ _ _ _ _, hring2 _ _ _ _ _ _, hring2 _ _ _ _ _ _, hring2 _ _ _ _ _ _⟩⟩

/-- Exact inverse-rotation scaling identity on `Biquad311 × Biquad311`:
    applying `⟨r.m, -r.n⟩` after `r` scales both coordinates by `(rotDen r)²`. -/
theorem applyRatRotBiquad_inv (r : RatRot) (p : Biquad311 × Biquad311) :
    applyRatRotBiquad ⟨r.m, -r.n⟩ (applyRatRotBiquad r p) =
      (scaleInt (rotDen r * rotDen r) p.1, scaleInt (rotDen r * rotDen r) p.2) := by
  have hpyth := ratRot_pythagorean r
  have hcos_inv : rotCosNum ⟨r.m, -r.n⟩ = rotCosNum r := by
    simp only [rotCosNum, Int.neg_mul_neg]
  have hsin_inv : rotSinNum ⟨r.m, -r.n⟩ = -rotSinNum r := by
    simp only [rotSinNum, Int.mul_neg]
  rcases p with ⟨⟨xa, xb, xc, xe⟩, ⟨ya, yb, yc, ye⟩⟩
  simp only [applyRatRotBiquad, hcos_inv, hsin_inv, scaleInt, Biquad311.add, Biquad311.sub,
    Prod.mk.injEq, Biquad311.mk.injEq]
  let c := rotCosNum r
  let s := rotSinNum r
  have hpyth' : c * c + s * s = rotDen r * rotDen r := hpyth
  have hx_id : ∀ (u v : Int),
      c * (c * u - s * v) - (-s) * (s * u + c * v) = (rotDen r * rotDen r) * u := by
    intro u v
    rw [← hpyth', Int.mul_sub, Int.neg_mul, Int.mul_add, Int.add_mul,
        ← Int.mul_assoc c c u, ← Int.mul_assoc c s v,
        ← Int.mul_assoc s s u, ← Int.mul_assoc s c v, Int.mul_comm s c]
    omega
  have hy_id : ∀ (u v : Int),
      (-s) * (c * u - s * v) + c * (s * u + c * v) = (rotDen r * rotDen r) * v := by
    intro u v
    rw [← hpyth', Int.neg_mul, Int.mul_sub, Int.mul_add, Int.add_mul,
        ← Int.mul_assoc s c u, ← Int.mul_assoc s s v,
        ← Int.mul_assoc c s u, ← Int.mul_assoc c c v, Int.mul_comm s c]
    omega
  exact ⟨⟨hx_id _ _, hx_id _ _, hx_id _ _, hx_id _ _⟩,
         ⟨hy_id _ _, hy_id _ _, hy_id _ _, hy_id _ _⟩⟩

/-- **Exact Squared-Distance Preservation under `SO(2, ℚ)` on `Biquad311 × Biquad311`:**
    `Biquad311.sqDist (applyRatRotBiquad r p) (applyRatRotBiquad r q) =`
    `scaleInt (rotDen r * rotDen r) (Biquad311.sqDist p q)`. -/
theorem applyRatRotBiquad_preserves_sqDist (r : RatRot) (p q : Biquad311 × Biquad311) :
    Biquad311.sqDist (applyRatRotBiquad r p) (applyRatRotBiquad r q) =
      scaleInt (rotDen r * rotDen r) (Biquad311.sqDist p q) := by
  have hpyth := ratRot_pythagorean r
  let c := rotCosNum r
  let s := rotSinNum r
  let dx := Biquad311.sub p.1 q.1
  let dy := Biquad311.sub p.2 q.2
  have hdr1 : Biquad311.sub (applyRatRotBiquad r p).1 (applyRatRotBiquad r q).1 =
      Biquad311.sub (scaleInt c dx) (scaleInt s dy) := by
    rcases p with ⟨⟨x1a, x1b, x1c, x1e⟩, ⟨y1a, y1b, y1c, y1e⟩⟩
    rcases q with ⟨⟨x2a, x2b, x2c, x2e⟩, ⟨y2a, y2b, y2c, y2e⟩⟩
    simp only [applyRatRotBiquad, scaleInt, c, s, dx, dy, Biquad311.sub, Biquad311.mk.injEq, Int.mul_sub]
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hdr2 : Biquad311.sub (applyRatRotBiquad r p).2 (applyRatRotBiquad r q).2 =
      Biquad311.add (scaleInt s dx) (scaleInt c dy) := by
    rcases p with ⟨⟨x1a, x1b, x1c, x1e⟩, ⟨y1a, y1b, y1c, y1e⟩⟩
    rcases q with ⟨⟨x2a, x2b, x2c, x2e⟩, ⟨y2a, y2b, y2c, y2e⟩⟩
    simp only [applyRatRotBiquad, scaleInt, c, s, dx, dy, Biquad311.sub, Biquad311.add,
      Biquad311.mk.injEq, Int.mul_sub]
    exact ⟨by omega, by omega, by omega, by omega⟩
  unfold Biquad311.sqDist
  dsimp only
  rw [hdr1, hdr2]
  -- Expand `(c·dx - s·dy)² + (s·dx + c·dy)²` in the commutative ring `Biquad311`
  have hsq_sub : ∀ u v : Biquad311,
      Biquad311.mul (Biquad311.sub u v) (Biquad311.sub u v) =
      Biquad311.sub (Biquad311.sub (Biquad311.mul u u) (Biquad311.mul u v))
                    (Biquad311.sub (Biquad311.mul u v) (Biquad311.mul v v)) := by
    intro u v
    rw [b311_mul_sub_right, b311_mul_sub_left, b311_mul_sub_left, b311_mul_comm v u]
  have hsq_add : ∀ u v : Biquad311,
      Biquad311.mul (Biquad311.add u v) (Biquad311.add u v) =
      Biquad311.add (Biquad311.add (Biquad311.mul u u) (Biquad311.mul u v))
                    (Biquad311.add (Biquad311.mul u v) (Biquad311.mul v v)) := by
    intro u v
    rw [b311_right_distrib, b311_left_distrib, b311_left_distrib, b311_mul_comm v u]
  rw [hsq_sub, hsq_add,
      scaleInt_mul_scaleInt c c dx dx, scaleInt_mul_scaleInt c s dx dy,
      scaleInt_mul_scaleInt s s dy dy, scaleInt_mul_scaleInt s s dx dx,
      scaleInt_mul_scaleInt s c dx dy, scaleInt_mul_scaleInt c c dy dy]
  have hsc : s * c = c * s := Int.mul_comm s c
  rw [hsc]
  have hcancel : ∀ (A1 A2 B1 B2 M : Biquad311),
      Biquad311.add (Biquad311.sub (Biquad311.sub A1 M) (Biquad311.sub M B1))
                    (Biquad311.add (Biquad311.add A2 M) (Biquad311.add M B2)) =
      Biquad311.add (Biquad311.add A1 A2) (Biquad311.add B1 B2) := by
    intro ⟨a1,a2,a3,a4⟩ ⟨b1,b2,b3,b4⟩ ⟨c1,c2,c3,c4⟩ ⟨d1,d2,d3,d4⟩ ⟨m1,m2,m3,m4⟩
    simp only [Biquad311.add, Biquad311.sub, Biquad311.mk.injEq]
    exact ⟨by omega, by omega, by omega, by omega⟩
  rw [hcancel, scaleInt_add_scalar (c * c) (s * s), scaleInt_add_scalar (s * s) (c * c)]
  have hss : s * s + c * c = c * c + s * s := Int.add_comm _ _
  rw [hss, ← scaleInt_add]
  have hpyth' : c * c + s * s = rotDen r * rotDen r := hpyth
  rw [hpyth']

/-- **Exact Pairwise-Distinctness Preservation under `SO(2, ℚ)` on `Biquad311 × Biquad311`:**
    Any non-degenerate rational rotation (`rotDen r ≠ 0`) is injective on `Biquad311 × Biquad311`. -/
theorem applyRatRotBiquad_injective {r : RatRot} (hr : rotDen r ≠ 0)
    {p q : Biquad311 × Biquad311}
    (h : applyRatRotBiquad r p = applyRatRotBiquad r q) : p = q := by
  have hinv := congrArg (applyRatRotBiquad ⟨r.m, -r.n⟩) h
  rw [applyRatRotBiquad_inv, applyRatRotBiquad_inv] at hinv
  have hsq : rotDen r * rotDen r ≠ 0 := fun h0 =>
    match Int.mul_eq_zero.mp h0 with
    | Or.inl h1 => hr h1
    | Or.inr h2 => hr h2
  have hp1 : p.1 = q.1 := scaleInt_injective hsq (congrArg Prod.fst hinv)
  have hp2 : p.2 = q.2 := scaleInt_injective hsq (congrArg Prod.snd hinv)
  exact Prod.ext hp1 hp2

/-- Concrete Pythagorean rotation `(3/5, 4/5)` via `RatRot ⟨2, 1⟩` (`den = 5`, `den² = 25`). -/
def rot345 : RatRot := ⟨2, 1⟩

/-- Concrete Pythagorean rotation `(5/13, 12/13)` via `RatRot ⟨3, 2⟩` (`den = 13`, `den² = 169`). -/
def rot51213 : RatRot := ⟨3, 2⟩

theorem rot345_params :
    rotCosNum rot345 = 3 ∧ rotSinNum rot345 = 4 ∧ rotDen rot345 = 5 :=
  ⟨rfl, rfl, rfl⟩

theorem rot51213_params :
    rotCosNum rot51213 = 5 ∧ rotSinNum rot51213 = 12 ∧ rotDen rot51213 = 13 :=
  ⟨rfl, rfl, rfl⟩

/-- **Exact Rotated Moser Spindle Certificate (`(3/5, 4/5)` in `(1/60)ℤ[√3, √11]²`, `60² = 3600`):**
    All 7 rotated vertices are pairwise distinct and all 11 edges have exact algebraic squared
    distance `⟨3600, 0, 0, 0⟩`. -/
theorem rotated_moser_345_exact :
    (∀ i j : Fin 7, i ≠ j →
      applyRatRotBiquad rot345 (moserVertex i) ≠ applyRatRotBiquad rot345 (moserVertex j)) ∧
    (∀ e ∈ moserEdges,
      Biquad311.sqDist (applyRatRotBiquad rot345 (moserVertex e.1))
                       (applyRatRotBiquad rot345 (moserVertex e.2)) = ⟨3600, 0, 0, 0⟩) := by
  constructor
  · intro i j hij heq
    exact moserVertex_pairwise_distinct i j hij
      (applyRatRotBiquad_injective (by decide : rotDen rot345 ≠ 0) heq)
  · intro e he
    rw [applyRatRotBiquad_preserves_sqDist, moserSpindle_all_unit_distances e he]
    rfl

/-- **Exact Rotated Moser Spindle Certificate (`(5/13, 12/13)` in `(1/156)ℤ[√3, √11]²`, `156² = 24336`):**
    All 7 rotated vertices are pairwise distinct and all 11 edges have exact algebraic squared
    distance `⟨24336, 0, 0, 0⟩`. -/
theorem rotated_moser_51213_exact :
    (∀ i j : Fin 7, i ≠ j →
      applyRatRotBiquad rot51213 (moserVertex i) ≠ applyRatRotBiquad rot51213 (moserVertex j)) ∧
    (∀ e ∈ moserEdges,
      Biquad311.sqDist (applyRatRotBiquad rot51213 (moserVertex e.1))
                       (applyRatRotBiquad rot51213 (moserVertex e.2)) = ⟨24336, 0, 0, 0⟩) := by
  constructor
  · intro i j hij heq
    exact moserVertex_pairwise_distinct i j hij
      (applyRatRotBiquad_injective (by decide : rotDen rot51213 ≠ 0) heq)
  · intro e he
    rw [applyRatRotBiquad_preserves_sqDist, moserSpindle_all_unit_distances e he]
    rfl

/-- **Exact Rotated Golomb Graph Certificate (`(3/5, 4/5)` in `(1/60)ℤ[√3, √11]²`, `60² = 3600`):**
    All 10 rotated vertices are pairwise distinct and all 18 edges have exact algebraic squared
    distance `⟨3600, 0, 0, 0⟩`. -/
theorem rotated_golomb_345_exact :
    (∀ i j : Fin 10, i ≠ j →
      applyRatRotBiquad rot345 (golombVertex i) ≠ applyRatRotBiquad rot345 (golombVertex j)) ∧
    (∀ e ∈ golombEdges,
      Biquad311.sqDist (applyRatRotBiquad rot345 (golombVertex e.1))
                       (applyRatRotBiquad rot345 (golombVertex e.2)) = ⟨3600, 0, 0, 0⟩) := by
  constructor
  · intro i j hij heq
    exact golomb_vertex_pairwise_distinct i j hij
      (applyRatRotBiquad_injective (by decide : rotDen rot345 ≠ 0) heq)
  · intro e he
    rw [applyRatRotBiquad_preserves_sqDist, golomb_all_18_unit_distances e he]
    rfl

end ProtocolC.AlgebraicUnitDistanceCertificate
