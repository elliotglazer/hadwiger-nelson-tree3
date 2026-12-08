/-!
# Protocol C Pure-Lean Module (`PC-CHEB-WHT`):
# Exact Integer Chebyshev Polynomials, Dirichlet/Fejér Telescoping & Walsh–Hadamard Fourier Arithmetic

Self-contained pure `Init` Lean 4 (`v4.30.0-rc2`, ZERO Mathlib, ZERO external imports,
100% constructive `#print axioms ⊆ {propext, Quot.sound}`).

## Contents
1. **Exact Integer Chebyshev `T_n` / `U_n` & Homogeneous Scaled `chebTHom` / `chebUHom`**:
   - Evaluation identities (`chebT_eval_one`, `chebT_eval_neg_one`, `chebU_eval_one`,
     `chebU_eval_neg_one`, `chebT_neg`).
   - Exact product-to-sum (`chebT_product_identity`), coupled `T`/`U` recurrences,
     exact Pell identity (`cheb_pell_identity`), and exact composition (`chebT_comp`).
   - Homogeneous scaled `chebTHom` / `chebUHom` (`chebTHom_one`, `chebUHom_one`,
     `chebTHom_scale`, `chebHom_pell_identity`, and **`chebHom_pythagorean`**:
     for any `c, s, D : Int` with `c^2 + s^2 = D^2`,
     `(chebTHom (n + 1) c D)^2 + (s * chebUHom n c D)^2 = (D^(n + 1))^2`).
   - Exact Pythagorean multi-angle addition (`chebHom_angle_add_cos`).
2. **Exact Telescoping Dirichlet–Chebyshev & Fejér–Chebyshev Identities (`C1–C9`)**:
   - `dirichletCheb`, `fejerCheb`, `dirichletCheb_telescoping`, `fejerCheb_telescoping`,
     `dirichletCheb_eval_one`, `fejerCheb_eval_one`.
   - Homogeneous scaled `dirichletChebHom`, `fejerChebHom`, exact telescoping
     `dirichletChebHom_telescoping`, `fejerChebHom_telescoping`, and constructive algebraic
     Fejér kernel nonnegativity `fejerChebHom_nonneg` for every Pythagorean angle.
3. **Exact Walsh–Hadamard Fourier Analysis on Binary Cubes `{0, 1}^d` (`R2` Binary Word Streams)**:
   - Computable `Vec2 d := Fin d → Bool` with constructive `DecidableEq`, cube summation
     `sumCube`, XOR group operations, character `whtChi`, and transform `wht`.
   - `wht_orthogonality`, `wht_involution`, `wht_plancherel`, `wht_parseval`,
     `wht_zero_mode`, `wht_linear`, `wht_xor_convolution`, and `wht_single_mode_energy_le`.
-/

namespace ProtocolC.ChebyshevAndWalshFourierArith

/-! ## Section 0: Small Constructive Integer Algebra Helpers -/

private theorem int_sq_eq (a : Int) : a ^ 2 = a * a := by
  simp [Int.pow_succ, Int.pow_zero]

private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  cases h : decide (0 ≤ a) with
  | true =>
      have ha := of_decide_eq_true h
      exact Int.mul_nonneg ha ha
  | false =>
      have ha : 0 ≤ -a := by have := of_decide_eq_false h; omega
      have hp := Int.mul_nonneg ha ha
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at hp
      exact hp

private theorem int_pell_step_alg (x T U : Int) :
    (x * T + (x * x - 1) * U) * (x * T + (x * x - 1) * U) -
    (x * x - 1) * ((x * U + T) * (x * U + T)) =
    T * T - (x * x - 1) * (U * U) := by
  have h1 : (x * T + (x * x - 1) * U) * (x * T + (x * x - 1) * U) =
      x * x * (T * T) + 2 * x * (x * x - 1) * (T * U) +
      (x * x - 1) * (x * x - 1) * (U * U) := by
    simp only [Int.add_mul, Int.mul_add]
    have ha : x * T * (x * T) = x * x * (T * T) := by
      rw [Int.mul_assoc, Int.mul_left_comm T x T, ← Int.mul_assoc]
    have hb : x * T * ((x * x - 1) * U) = x * (x * x - 1) * (T * U) := by
      rw [Int.mul_assoc, Int.mul_left_comm T (x * x - 1) U, ← Int.mul_assoc]
    have hc : (x * x - 1) * U * (x * T) = x * (x * x - 1) * (T * U) := by
      rw [Int.mul_comm ((x * x - 1) * U) (x * T), hb]
    have hd : (x * x - 1) * U * ((x * x - 1) * U) =
        (x * x - 1) * (x * x - 1) * (U * U) := by
      rw [Int.mul_assoc, Int.mul_left_comm U (x * x - 1) U, ← Int.mul_assoc]
    rw [ha, hb, hc, hd]
    have h2 : 2 * x * (x * x - 1) * (T * U) =
        x * (x * x - 1) * (T * U) + x * (x * x - 1) * (T * U) := by
      have : (2 : Int) * x = x + x := by omega
      rw [this, Int.add_mul, Int.add_mul]
    rw [h2]
    omega
  have h2 : (x * x - 1) * ((x * U + T) * (x * U + T)) =
      (x * x - 1) * (x * x) * (U * U) + 2 * x * (x * x - 1) * (T * U) +
      (x * x - 1) * (T * T) := by
    have hsq : (x * U + T) * (x * U + T) =
        x * x * (U * U) + (x * (T * U) + x * (T * U)) + T * T := by
      simp only [Int.add_mul, Int.mul_add]
      have ha : x * U * (x * U) = x * x * (U * U) := by
        rw [Int.mul_assoc, Int.mul_left_comm U x U, ← Int.mul_assoc]
      have hb : x * U * T = x * (T * U) := by
        rw [Int.mul_assoc, Int.mul_comm U T]
      have hc : T * (x * U) = x * (T * U) := by
        rw [Int.mul_left_comm]
      rw [ha, hb, hc]
      omega
    rw [hsq, Int.mul_add, Int.mul_add, Int.mul_add]
    have hp1 : (x * x - 1) * (x * x * (U * U)) = (x * x - 1) * (x * x) * (U * U) := by
      rw [← Int.mul_assoc]
    have hp2 : (x * x - 1) * (x * (T * U)) = x * (x * x - 1) * (T * U) := by
      rw [← Int.mul_assoc, Int.mul_comm (x * x - 1) x]
    have hp3 : 2 * x * (x * x - 1) * (T * U) =
        x * (x * x - 1) * (T * U) + x * (x * x - 1) * (T * U) := by
      have : (2 : Int) * x = x + x := by omega
      rw [this, Int.add_mul, Int.add_mul]
    rw [hp1, hp2, hp3]
  have hT : x * x * (T * T) - (x * x - 1) * (T * T) = T * T := by
    rw [← Int.sub_mul]
    have : x * x - (x * x - 1) = 1 := by omega
    rw [this, Int.one_mul]
  have hU : (x * x - 1) * (x * x - 1) * (U * U) - (x * x - 1) * (x * x) * (U * U) =
      -((x * x - 1) * (U * U)) := by
    rw [← Int.sub_mul, ← Int.mul_sub]
    have : (x * x - 1) - x * x = -1 := by omega
    rw [this, Int.mul_neg, Int.mul_one, Int.neg_mul]
  rw [h1, h2]
  omega

private theorem int_hom_pell_step_alg (c D T U : Int) :
    (c * T + (c * c - D * D) * U) * (c * T + (c * c - D * D) * U) -
    (c * c - D * D) * ((c * U + T) * (c * U + T)) =
    D * D * (T * T - (c * c - D * D) * (U * U)) := by
  let K : Int := c * c - D * D
  change (c * T + K * U) * (c * T + K * U) - K * ((c * U + T) * (c * U + T)) =
    D * D * (T * T - K * (U * U))
  have h1 : (c * T + K * U) * (c * T + K * U) =
      c * c * (T * T) + (c * K * (T * U) + c * K * (T * U)) + K * K * (U * U) := by
    simp only [Int.add_mul, Int.mul_add]
    have ha : c * T * (c * T) = c * c * (T * T) := by
      rw [Int.mul_assoc, Int.mul_left_comm T c T, ← Int.mul_assoc]
    have hb : c * T * (K * U) = c * K * (T * U) := by
      rw [Int.mul_assoc, Int.mul_left_comm T K U, ← Int.mul_assoc]
    have hc : K * U * (c * T) = c * K * (T * U) := by
      rw [Int.mul_comm (K * U) (c * T), hb]
    have hd : K * U * (K * U) = K * K * (U * U) := by
      rw [Int.mul_assoc, Int.mul_left_comm U K U, ← Int.mul_assoc]
    rw [ha, hb, hc, hd]
    omega
  have h2 : K * ((c * U + T) * (c * U + T)) =
      K * (c * c) * (U * U) + (c * K * (T * U) + c * K * (T * U)) + K * (T * T) := by
    have hsq : (c * U + T) * (c * U + T) =
        c * c * (U * U) + (c * (T * U) + c * (T * U)) + T * T := by
      simp only [Int.add_mul, Int.mul_add]
      have ha : c * U * (c * U) = c * c * (U * U) := by
        rw [Int.mul_assoc, Int.mul_left_comm U c U, ← Int.mul_assoc]
      have hb : c * U * T = c * (T * U) := by
        rw [Int.mul_assoc, Int.mul_comm U T]
      have hc : T * (c * U) = c * (T * U) := by
        rw [Int.mul_left_comm]
      rw [ha, hb, hc]
      omega
    rw [hsq, Int.mul_add, Int.mul_add, Int.mul_add]
    have hp1 : K * (c * c * (U * U)) = K * (c * c) * (U * U) := by rw [← Int.mul_assoc]
    have hp2 : K * (c * (T * U)) = c * K * (T * U) := by
      rw [← Int.mul_assoc, Int.mul_comm K c]
    rw [hp1, hp2]
  have hT : c * c * (T * T) - K * (T * T) = D * D * (T * T) := by
    rw [← Int.sub_mul]
    have hsub : c * c - K = D * D := by dsimp only [K]; omega
    rw [hsub]
  have hU : K * K * (U * U) - K * (c * c) * (U * U) = -(D * D * (K * (U * U))) := by
    rw [← Int.sub_mul, ← Int.mul_sub]
    have hsub : K - c * c = -(D * D) := by dsimp only [K]; omega
    rw [hsub, Int.mul_neg, Int.neg_mul, Int.mul_comm K (D * D), Int.mul_assoc]
  rw [h1, h2, Int.mul_sub (D * D)]
  omega

private theorem int_le_of_sq_le_sq {a b : Int} (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  cases hcmp : decide (a ≤ b) with
  | true => exact of_decide_eq_true hcmp
  | false =>
      have hgt : b < a := by have := of_decide_eq_false hcmp; omega
      have hpos : 0 < a - b := by omega
      have hsum : 0 < a + b := by omega
      have hdiff : (a - b) * (a + b) = a * a - b * b := by
        simp only [Int.sub_mul, Int.mul_add]
        rw [Int.mul_comm b a]
        omega
      have hprod_pos : 0 < (a - b) * (a + b) := Int.mul_pos hpos hsum
      omega

private theorem int_nonneg_of_mul_nonneg {k y : Int} (hk : 0 < k) (h : 0 ≤ k * y) : 0 ≤ y := by
  cases hy : decide (0 ≤ y) with
  | true => exact of_decide_eq_true hy
  | false =>
      have hneg : y < 0 := by have := of_decide_eq_false hy; omega
      have hpos : 0 < -y := by omega
      have hp : 0 < k * (-y) := Int.mul_pos hk hpos
      rw [Int.mul_neg] at hp
      omega

/-! ## Section 1: Exact Integer Chebyshev Polynomials `chebT` & `chebU` and Homogeneous `chebTHom` / `chebUHom` -/

/-- Exact integer Chebyshev polynomial of the first kind `T_n(x)`. -/
def chebT : Nat → Int → Int
  | 0, _     => 1
  | 1, x     => x
  | n + 2, x => 2 * x * chebT (n + 1) x - chebT n x

/-- Exact integer Chebyshev polynomial of the second kind `U_n(x)`. -/
def chebU : Nat → Int → Int
  | 0, _     => 1
  | 1, x     => 2 * x
  | n + 2, x => 2 * x * chebU (n + 1) x - chebU n x

theorem chebT_zero (x : Int) : chebT 0 x = 1 := rfl
theorem chebT_one (x : Int) : chebT 1 x = x := rfl
theorem chebT_succ_succ (n : Nat) (x : Int) :
    chebT (n + 2) x = 2 * x * chebT (n + 1) x - chebT n x := rfl

theorem chebU_zero (x : Int) : chebU 0 x = 1 := rfl
theorem chebU_one (x : Int) : chebU 1 x = 2 * x := rfl
theorem chebU_succ_succ (n : Nat) (x : Int) :
    chebU (n + 2) x = 2 * x * chebU (n + 1) x - chebU n x := rfl

/-- Exact evaluation `T_n(1) = 1`. -/
theorem chebT_eval_one (n : Nat) : chebT n 1 = 1 := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | m + 2 =>
          rw [chebT_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
          omega

/-- Exact evaluation `T_n(-1) = (-1)^n`. -/
theorem chebT_eval_neg_one (n : Nat) : chebT n (-1) = (-1 : Int) ^ n := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | m + 2 =>
          rw [chebT_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
          rw [Int.pow_succ (-1) (m + 1), Int.pow_succ (-1) m]
          omega

/-- Exact evaluation `U_n(1) = n + 1`. -/
theorem chebU_eval_one (n : Nat) : chebU n 1 = (n : Int) + 1 := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | m + 2 =>
          rw [chebU_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
          omega

/-- Exact evaluation `U_n(-1) = (-1)^n * (n + 1)`. -/
theorem chebU_eval_neg_one (n : Nat) : chebU n (-1) = (-1 : Int) ^ n * ((n : Int) + 1) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | m + 2 =>
          rw [chebU_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
          rw [Int.pow_succ (-1) (m + 1), Int.pow_succ (-1) m]
          have h1 : (-1 : Int) ^ m * (-1) * ((m : Int) + 2) =
              -((-1 : Int) ^ m * ((m : Int) + 2)) := by
            rw [Int.mul_neg, Int.mul_one, Int.neg_mul]
          have h2 : (-1 : Int) ^ m * (-1) * (-1) * (((m + 2 : Nat) : Int) + 1) =
              (-1 : Int) ^ m * ((m : Int) + 3) := by
            rw [Int.mul_assoc ((-1 : Int) ^ m), show (-1 : Int) * (-1) = 1 from rfl, Int.mul_one]
            congr 1
          rw [h2]
          have h3 : 2 * (-1 : Int) * ((-1 : Int) ^ m * (-1) * (((m + 1 : Nat) : Int) + 1)) =
              2 * ((-1 : Int) ^ m * ((m : Int) + 2)) := by
            have heq : (((m + 1 : Nat) : Int) + 1) = (m : Int) + 2 := by omega
            rw [heq, h1, Int.mul_neg]
            have : (2 : Int) * (-1) = -2 := rfl
            rw [this, Int.neg_mul, Int.neg_neg]
          rw [h3]
          simp only [Int.mul_add]
          omega

/-- Exact parity symmetry `T_n(-x) = (-1)^n * T_n(x)`. -/
theorem chebT_neg (n : Nat) (x : Int) : chebT n (-x) = (-1 : Int) ^ n * chebT n x := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 => simp [chebT]
      | 1 => simp [chebT]
      | m + 2 =>
          rw [chebT_succ_succ, ih (m + 1) (by omega), ih m (by omega), chebT_succ_succ]
          rw [Int.pow_succ (-1) (m + 1), Int.pow_succ (-1) m]
          have h1 : (-1 : Int) ^ m * (-1) * (-1) = (-1 : Int) ^ m := by
            rw [Int.mul_assoc, show (-1 : Int) * (-1) = 1 from rfl, Int.mul_one]
          rw [h1, Int.mul_sub]
          have h2 : 2 * (-x) * ((-1 : Int) ^ m * (-1) * chebT (m + 1) x) =
              (-1 : Int) ^ m * (2 * x * chebT (m + 1) x) := by
            rw [Int.mul_neg 2 x, Int.mul_neg ((-1 : Int) ^ m) 1, Int.mul_one,
                Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.neg_neg]
            rw [← Int.mul_assoc, Int.mul_comm (2 * x) ((-1 : Int) ^ m), Int.mul_assoc]
          rw [h2]

/-- Coupled recurrence: `U_{n+1}(x) = x * U_n(x) + T_{n+1}(x)`. -/
theorem chebU_succ_eq (n : Nat) (x : Int) :
    chebU (n + 1) x = x * chebU n x + chebT (n + 1) x := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 =>
          simp only [chebU, chebT, Int.mul_one]
          have : (2 : Int) * x = x + x := by omega
          rw [this]
      | 1 =>
          simp only [chebU, chebT]
          have h1 : 2 * x * (2 * x) = x * (2 * x) + 2 * x * x := by
            rw [Int.mul_assoc 2 x (2 * x), Int.mul_left_comm x 2 x,
                ← Int.mul_assoc 2 2 (x * x)]
            have h4 : (2 : Int) * 2 * (x * x) = 2 * (x * x) + 2 * (x * x) := by
              rw [← Int.add_mul]; rfl
            rw [h4, Int.mul_assoc 2 x x]
          rw [h1]
          omega
      | m + 2 =>
          have h1 := ih (m + 1) (by omega)
          have h0 := ih m (by omega)
          have hL : chebU (m + 3) x = 2 * x * chebU (m + 2) x - chebU (m + 1) x := rfl
          have hU : chebU (m + 2) x = 2 * x * chebU (m + 1) x - chebU m x := rfl
          have hT : chebT (m + 3) x = 2 * x * chebT (m + 2) x - chebT (m + 1) x := rfl
          calc chebU (m + 3) x
              = 2 * x * chebU (m + 2) x - chebU (m + 1) x := hL
            _ = 2 * x * (x * chebU (m + 1) x + chebT (m + 2) x) -
                (x * chebU m x + chebT (m + 1) x) := by rw [h1, h0]
            _ = x * (2 * x * chebU (m + 1) x - chebU m x) +
                (2 * x * chebT (m + 2) x - chebT (m + 1) x) := by
                  simp only [Int.mul_add, Int.mul_sub]
                  rw [Int.mul_left_comm (2 * x) x (chebU (m + 1) x)]
                  omega
            _ = x * chebU (m + 2) x + chebT (m + 3) x := by rw [← hU, ← hT]

/-- Coupled recurrence: `T_{n+2}(x) = x * T_{n+1}(x) + (x^2 - 1) * U_n(x)`. -/
theorem chebT_succ_succ_eq (n : Nat) (x : Int) :
    chebT (n + 2) x = x * chebT (n + 1) x + (x * x - 1) * chebU n x := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 =>
          simp only [chebT, chebU, Int.mul_one]
          have h2 : 2 * x * x = x * x + x * x := by
            rw [show (2 : Int) * x = x + x from by omega, Int.add_mul]
          rw [h2]
          omega
      | 1 =>
          simp only [chebT, chebU]
          simp only [Int.mul_sub, Int.sub_mul, Int.one_mul]
          have h1 : 2 * x * (2 * x * x) = x * (2 * x * x) + x * x * (2 * x) := by
            have ha : 2 * x * (2 * x * x) = 2 * (2 * (x * (x * x))) := by
              rw [Int.mul_assoc 2 x (2 * x * x), Int.mul_assoc 2 x x, Int.mul_left_comm x 2 (x * x)]
            have hb : x * (2 * x * x) = 2 * (x * (x * x)) := by
              rw [Int.mul_assoc 2 x x, Int.mul_left_comm]
            have hc : x * x * (2 * x) = 2 * (x * (x * x)) := by
              rw [Int.mul_comm (x * x) (2 * x), Int.mul_assoc 2 x (x * x)]
            rw [ha, hb, hc]
            omega
          rw [h1]
          omega
      | m + 2 =>
          have h1 := ih (m + 1) (by omega)
          have h0 := ih m (by omega)
          have hL : chebT (m + 4) x = 2 * x * chebT (m + 3) x - chebT (m + 2) x := rfl
          have hT : chebT (m + 3) x = 2 * x * chebT (m + 2) x - chebT (m + 1) x := rfl
          have hU : chebU (m + 2) x = 2 * x * chebU (m + 1) x - chebU m x := rfl
          calc chebT (m + 4) x
              = 2 * x * chebT (m + 3) x - chebT (m + 2) x := hL
            _ = 2 * x * (x * chebT (m + 2) x + (x * x - 1) * chebU (m + 1) x) -
                (x * chebT (m + 1) x + (x * x - 1) * chebU m x) := by rw [h1, h0]
            _ = x * (2 * x * chebT (m + 2) x - chebT (m + 1) x) +
                (x * x - 1) * (2 * x * chebU (m + 1) x - chebU m x) := by
                  simp only [Int.mul_add, Int.mul_sub]
                  rw [Int.mul_left_comm (2 * x) x (chebT (m + 2) x),
                      Int.mul_left_comm (2 * x) (x * x - 1) (chebU (m + 1) x)]
                  omega
            _ = x * chebT (m + 3) x + (x * x - 1) * chebU (m + 2) x := by rw [← hT, ← hU]

/-- **Exact Chebyshev Pell Identity (`cheb_pell_identity`)**:
    `(T_{n+1}(x))^2 - (x^2 - 1) * (U_n(x))^2 = 1` for every `n : Nat` and `x : Int`. -/
theorem cheb_pell_identity (n : Nat) (x : Int) :
    (chebT (n + 1) x) ^ 2 - (x ^ 2 - 1) * (chebU n x) ^ 2 = 1 := by
  simp only [int_sq_eq]
  induction n with
  | zero =>
      simp only [chebT, chebU, Int.mul_one]
      omega
  | succ k ih =>
      rw [chebT_succ_succ_eq k x, chebU_succ_eq k x]
      rw [int_pell_step_alg x (chebT (k + 1) x) (chebU k x)]
      exact ih

/-- Ordered Chebyshev product-to-sum (`b ≤ a`): `2 * T_a(x) * T_b(x) = T_{a+b}(x) + T_{a-b}(x)`. -/
theorem chebT_product_ge (a b : Nat) (h : b ≤ a) (x : Int) :
    2 * chebT a x * chebT b x = chebT (a + b) x + chebT (a - b) x := by
  induction b using Nat.strongRecOn generalizing a with
  | ind k ih =>
      match k with
      | 0 =>
          simp only [chebT, Int.mul_one, Nat.add_zero, Nat.sub_zero]
          omega
      | 1 =>
          match a with
          | 0 => omega
          | m + 1 =>
              have hadd : m + 1 + 1 = m + 2 := rfl
              have hsub : m + 1 - 1 = m := by omega
              rw [hadd, hsub, chebT_succ_succ, chebT_one]
              rw [Int.mul_assoc 2 (chebT (m + 1) x) x, Int.mul_comm (chebT (m + 1) x) x,
                  ← Int.mul_assoc 2 x (chebT (m + 1) x)]
              omega
      | m + 2 =>
          rw [chebT_succ_succ m x, Int.mul_sub]
          have hlin : 2 * chebT a x * (2 * x * chebT (m + 1) x) =
              2 * x * (2 * chebT a x * chebT (m + 1) x) := by
            rw [Int.mul_left_comm (2 * chebT a x) (2 * x) (chebT (m + 1) x)]
          rw [hlin]
          rw [ih (m + 1) (by omega) a (by omega)]
          rw [ih m (by omega) a (by omega)]
          rw [Int.mul_add]
          have hplus : a + (m + 2) = (a + m) + 2 := by omega
          have hplus1 : a + (m + 1) = (a + m) + 1 := by omega
          have hminus1 : a - (m + 1) = (a - (m + 2)) + 1 := by omega
          have hminus0 : a - m = (a - (m + 2)) + 2 := by omega
          rw [hplus, hplus1, hminus1, hminus0]
          rw [chebT_succ_succ (a + m) x, chebT_succ_succ (a - (m + 2)) x]
          omega

/-- **Exact Chebyshev Product-to-Sum Identity (`chebT_product_identity`)**:
    `2 * T_m(x) * T_n(x) = T_{m+n}(x) + T_{|m-n|}(x)` for all `m, n : Nat` and `x : Int`. -/
theorem chebT_product_identity (m n : Nat) (x : Int) :
    2 * chebT m x * chebT n x = chebT (m + n) x + chebT (if m ≥ n then m - n else n - m) x := by
  cases h : decide (m ≥ n) with
  | true =>
      have hge : m ≥ n := of_decide_eq_true h
      rw [if_pos hge]
      exact chebT_product_ge m n hge x
  | false =>
      have hnot : ¬ (m ≥ n) := of_decide_eq_false h
      have hle : m ≤ n := by omega
      rw [if_neg hnot, Nat.add_comm m n]
      have hcomm : 2 * chebT m x * chebT n x = 2 * chebT n x * chebT m x := by
        rw [Int.mul_assoc, Int.mul_comm (chebT m x) (chebT n x), ← Int.mul_assoc]
      rw [hcomm]
      exact chebT_product_ge n m hle x

/-- **Exact Chebyshev Composition Identity (`chebT_comp`)**:
    `T_m(T_n(x)) = T_{m * n}(x)` for all `m, n : Nat` and `x : Int`. -/
theorem chebT_comp (m n : Nat) (x : Int) :
    chebT m (chebT n x) = chebT (m * n) x := by
  induction m using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 => simp [chebT]
      | 1 => simp [chebT]
      | r + 2 =>
          rw [chebT_succ_succ, ih (r + 1) (by omega), ih r (by omega)]
          have hge : n ≤ (r + 1) * n := by
            have : (r + 1) * n = r * n + n := Nat.succ_mul r n
            omega
          have hprod := chebT_product_ge ((r + 1) * n) n hge x
          have hcomm : 2 * chebT n x * chebT ((r + 1) * n) x =
              2 * chebT ((r + 1) * n) x * chebT n x := by
            rw [Int.mul_assoc, Int.mul_comm (chebT n x) (chebT ((r + 1) * n) x), ← Int.mul_assoc]
          have hadd : (r + 1) * n + n = (r + 2) * n := by
            rw [Nat.succ_mul (r + 1) n]
          have hsub : (r + 1) * n - n = r * n := by
            rw [Nat.succ_mul r n]; omega
          rw [hcomm, hprod, hadd, hsub]
          omega

/-- Homogeneous scaled integer Chebyshev polynomial of the first kind:
    `chebTHom n c D = D^n * T_n(c / D)`. -/
def chebTHom : Nat → Int → Int → Int
  | 0, _, _     => 1
  | 1, c, _     => c
  | n + 2, c, D => 2 * c * chebTHom (n + 1) c D - D * D * chebTHom n c D

/-- Homogeneous scaled integer Chebyshev polynomial of the second kind:
    `chebUHom n c D = D^n * U_n(c / D)`. -/
def chebUHom : Nat → Int → Int → Int
  | 0, _, _     => 1
  | 1, c, _     => 2 * c
  | n + 2, c, D => 2 * c * chebUHom (n + 1) c D - D * D * chebUHom n c D

theorem chebTHom_zero (c D : Int) : chebTHom 0 c D = 1 := rfl
theorem chebTHom_one_idx (c D : Int) : chebTHom 1 c D = c := rfl
theorem chebTHom_succ_succ (n : Nat) (c D : Int) :
    chebTHom (n + 2) c D = 2 * c * chebTHom (n + 1) c D - D * D * chebTHom n c D := rfl

theorem chebUHom_zero (c D : Int) : chebUHom 0 c D = 1 := rfl
theorem chebUHom_one_idx (c D : Int) : chebUHom 1 c D = 2 * c := rfl
theorem chebUHom_succ_succ (n : Nat) (c D : Int) :
    chebUHom (n + 2) c D = 2 * c * chebUHom (n + 1) c D - D * D * chebUHom n c D := rfl

/-- Specialization `D = 1` recovers `chebT`. -/
theorem chebTHom_denom_one (n : Nat) (x : Int) : chebTHom n x 1 = chebT n x := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | m + 2 =>
          rw [chebTHom_succ_succ, chebT_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
          simp

/-- Specialization `D = 1` recovers `chebU`. -/
theorem chebUHom_denom_one (n : Nat) (x : Int) : chebUHom n x 1 = chebU n x := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 => rfl
      | 1 => rfl
      | m + 2 =>
          rw [chebUHom_succ_succ, chebU_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
          simp

/-- Exact degree-`n` homogeneity: `chebTHom n (k * c) (k * D) = k^n * chebTHom n c D`. -/
theorem chebTHom_scale (n : Nat) (k c D : Int) :
    chebTHom n (k * c) (k * D) = k ^ n * chebTHom n c D := by
  induction n using Nat.strongRecOn with
  | ind j ih =>
      match j with
      | 0 => simp [chebTHom]
      | 1 => simp [chebTHom, Int.pow_succ, Int.pow_zero]
      | m + 2 =>
          rw [chebTHom_succ_succ, ih (m + 1) (by omega), ih m (by omega), chebTHom_succ_succ]
          rw [Int.pow_succ k (m + 1), Int.pow_succ k m, Int.mul_sub]
          have h1 : 2 * (k * c) * (k ^ m * k * chebTHom (m + 1) c D) =
              k ^ m * k * k * (2 * c * chebTHom (m + 1) c D) := by
            rw [Int.mul_left_comm 2 k c, Int.mul_assoc k (2 * c),
                Int.mul_left_comm (2 * c) (k ^ m * k) (chebTHom (m + 1) c D),
                ← Int.mul_assoc k (k ^ m * k), Int.mul_comm k (k ^ m * k), Int.mul_assoc]
          have h2 : k * D * (k * D) * (k ^ m * chebTHom m c D) =
              k ^ m * k * k * (D * D * chebTHom m c D) := by
            have hkk : k * D * (k * D) = k * k * (D * D) := by
              rw [Int.mul_assoc, Int.mul_left_comm D k D, ← Int.mul_assoc]
            rw [hkk, Int.mul_assoc, Int.mul_left_comm (D * D) (k ^ m) (chebTHom m c D),
                ← Int.mul_assoc, Int.mul_comm (k * k) (k ^ m), ← Int.mul_assoc (k ^ m) k k]
          rw [h1, h2]

/-- Exact evaluation on diagonal `c = D`: `chebTHom n D D = D ^ n`. -/
theorem chebTHom_diag (n : Nat) (D : Int) : chebTHom n D D = D ^ n := by
  have h := chebTHom_scale n D 1 1
  simp only [Int.mul_one, chebTHom_denom_one, chebT_eval_one] at h
  exact h

/-- Coupled homogeneous recurrence: `chebUHom (n + 1) c D = c * chebUHom n c D + chebTHom (n + 1) c D`. -/
theorem chebUHom_succ_eq (n : Nat) (c D : Int) :
    chebUHom (n + 1) c D = c * chebUHom n c D + chebTHom (n + 1) c D := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 =>
          simp only [chebUHom, chebTHom, Int.mul_one]
          have : (2 : Int) * c = c + c := by omega
          rw [this]
      | 1 =>
          simp only [chebUHom, chebTHom]
          have h1 : 2 * c * (2 * c) = c * (2 * c) + 2 * c * c := by
            rw [Int.mul_assoc 2 c (2 * c), Int.mul_left_comm c 2 c,
                ← Int.mul_assoc 2 2 (c * c)]
            have h4 : (2 : Int) * 2 * (c * c) = 2 * (c * c) + 2 * (c * c) := by
              rw [← Int.add_mul]; rfl
            rw [h4, Int.mul_assoc 2 c c]
          rw [h1]
          omega
      | m + 2 =>
          have h1 := ih (m + 1) (by omega)
          have h0 := ih m (by omega)
          have hL : chebUHom (m + 3) c D = 2 * c * chebUHom (m + 2) c D - D * D * chebUHom (m + 1) c D := rfl
          have hU : chebUHom (m + 2) c D = 2 * c * chebUHom (m + 1) c D - D * D * chebUHom m c D := rfl
          have hT : chebTHom (m + 3) c D = 2 * c * chebTHom (m + 2) c D - D * D * chebTHom (m + 1) c D := rfl
          calc chebUHom (m + 3) c D
              = 2 * c * chebUHom (m + 2) c D - D * D * chebUHom (m + 1) c D := hL
            _ = 2 * c * (c * chebUHom (m + 1) c D + chebTHom (m + 2) c D) -
                D * D * (c * chebUHom m c D + chebTHom (m + 1) c D) := by rw [h1, h0]
            _ = c * (2 * c * chebUHom (m + 1) c D - D * D * chebUHom m c D) +
                (2 * c * chebTHom (m + 2) c D - D * D * chebTHom (m + 1) c D) := by
                  simp only [Int.mul_add, Int.mul_sub]
                  rw [Int.mul_left_comm (2 * c) c (chebUHom (m + 1) c D),
                      Int.mul_left_comm (D * D) c (chebUHom m c D)]
                  omega
            _ = c * chebUHom (m + 2) c D + chebTHom (m + 3) c D := by rw [← hU, ← hT]

/-- Coupled homogeneous recurrence:
    `chebTHom (n + 2) c D = c * chebTHom (n + 1) c D + (c^2 - D^2) * chebUHom n c D`. -/
theorem chebTHom_succ_succ_eq (n : Nat) (c D : Int) :
    chebTHom (n + 2) c D = c * chebTHom (n + 1) c D + (c * c - D * D) * chebUHom n c D := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 =>
          simp only [chebTHom, chebUHom, Int.mul_one]
          have h2 : 2 * c * c = c * c + c * c := by
            rw [show (2 : Int) * c = c + c from by omega, Int.add_mul]
          rw [h2]
          omega
      | 1 =>
          simp only [chebTHom, chebUHom, Int.mul_one]
          simp only [Int.mul_sub, Int.sub_mul]
          have h1 : 2 * c * (2 * c * c) = c * (2 * c * c) + c * c * (2 * c) := by
            have ha : 2 * c * (2 * c * c) = 2 * (2 * (c * (c * c))) := by
              rw [Int.mul_assoc 2 c (2 * c * c), Int.mul_assoc 2 c c, Int.mul_left_comm c 2 (c * c)]
            have hb : c * (2 * c * c) = 2 * (c * (c * c)) := by
              rw [Int.mul_assoc 2 c c, Int.mul_left_comm]
            have hc : c * c * (2 * c) = 2 * (c * (c * c)) := by
              rw [Int.mul_comm (c * c) (2 * c), Int.mul_assoc 2 c (c * c)]
            rw [ha, hb, hc]
            omega
          have hDD : D * D * (2 * c) = 2 * (D * D * c) := by
            rw [Int.mul_left_comm]
          have h2c : 2 * c * (D * D) = 2 * (D * D * c) := by
            rw [Int.mul_assoc, Int.mul_comm c (D * D)]
          have hcD : c * (D * D) = D * D * c := Int.mul_comm _ _
          rw [h1, hDD, h2c, hcD]
          omega
      | m + 2 =>
          have h1 := ih (m + 1) (by omega)
          have h0 := ih m (by omega)
          have hL : chebTHom (m + 4) c D = 2 * c * chebTHom (m + 3) c D - D * D * chebTHom (m + 2) c D := rfl
          have hT : chebTHom (m + 3) c D = 2 * c * chebTHom (m + 2) c D - D * D * chebTHom (m + 1) c D := rfl
          have hU : chebUHom (m + 2) c D = 2 * c * chebUHom (m + 1) c D - D * D * chebUHom m c D := rfl
          calc chebTHom (m + 4) c D
              = 2 * c * chebTHom (m + 3) c D - D * D * chebTHom (m + 2) c D := hL
            _ = 2 * c * (c * chebTHom (m + 2) c D + (c * c - D * D) * chebUHom (m + 1) c D) -
                D * D * (c * chebTHom (m + 1) c D + (c * c - D * D) * chebUHom m c D) := by rw [h1, h0]
            _ = c * (2 * c * chebTHom (m + 2) c D - D * D * chebTHom (m + 1) c D) +
                (c * c - D * D) * (2 * c * chebUHom (m + 1) c D - D * D * chebUHom m c D) := by
                  simp only [Int.mul_add, Int.mul_sub]
                  rw [Int.mul_left_comm (2 * c) c (chebTHom (m + 2) c D),
                      Int.mul_left_comm (D * D) c (chebTHom (m + 1) c D),
                      Int.mul_left_comm (2 * c) (c * c - D * D) (chebUHom (m + 1) c D),
                      Int.mul_left_comm (D * D) (c * c - D * D) (chebUHom m c D)]
                  omega
            _ = c * chebTHom (m + 3) c D + (c * c - D * D) * chebUHom (m + 2) c D := by rw [← hT, ← hU]

/-- **Exact Homogeneous Pell Identity (`chebHom_pell_identity`)**:
    `(chebTHom (n + 1) c D)^2 - (c^2 - D^2) * (chebUHom n c D)^2 = (D^(n + 1))^2`
    for ALL `n : Nat` and ALL `c, D : Int`! -/
theorem chebHom_pell_identity (n : Nat) (c D : Int) :
    (chebTHom (n + 1) c D) ^ 2 - (c ^ 2 - D ^ 2) * (chebUHom n c D) ^ 2 = (D ^ (n + 1)) ^ 2 := by
  simp only [int_sq_eq]
  induction n with
  | zero =>
      simp only [chebTHom, chebUHom, Int.pow_succ, Int.pow_zero, Int.one_mul, Int.mul_one]
      omega
  | succ k ih =>
      rw [chebTHom_succ_succ_eq k c D, chebUHom_succ_eq k c D]
      rw [int_hom_pell_step_alg c D (chebTHom (k + 1) c D) (chebUHom k c D)]
      rw [ih, Int.pow_succ D (k + 1)]
      have hcomm : D ^ (k + 1) * D * (D ^ (k + 1) * D) = D * D * (D ^ (k + 1) * D ^ (k + 1)) := by
        rw [Int.mul_assoc (D ^ (k + 1)) D (D ^ (k + 1) * D)]
        rw [Int.mul_left_comm D (D ^ (k + 1)) D]
        rw [← Int.mul_assoc (D ^ (k + 1)) (D ^ (k + 1)) (D * D)]
        rw [Int.mul_comm (D ^ (k + 1) * D ^ (k + 1)) (D * D)]
      rw [hcomm]

/-- **Exact Integer Pythagorean Multi-Angle Identity (`chebHom_pythagorean`)**:
    For ANY Pythagorean triple `(c, s, D)` satisfying `c^2 + s^2 = D^2` and ANY `n : Nat`,
    `(chebTHom (n + 1) c D)^2 + (s * chebUHom n c D)^2 = (D^(n + 1))^2`
    (exact integer-scaled `cos²((n+1)θ) + sin²((n+1)θ) = 1`)! -/
theorem chebHom_pythagorean (n : Nat) (c s D : Int) (hpyth : c ^ 2 + s ^ 2 = D ^ 2) :
    (chebTHom (n + 1) c D) ^ 2 + (s * chebUHom n c D) ^ 2 = (D ^ (n + 1)) ^ 2 := by
  have hpell := chebHom_pell_identity n c D
  have hsub : c ^ 2 - D ^ 2 = -(s ^ 2) := by omega
  rw [hsub, Int.neg_mul, Int.sub_neg] at hpell
  have hsq : (s * chebUHom n c D) ^ 2 = s ^ 2 * (chebUHom n c D) ^ 2 := by
    simp only [int_sq_eq]
    rw [Int.mul_assoc, Int.mul_left_comm (chebUHom n c D) s (chebUHom n c D), ← Int.mul_assoc]
  rw [hsq]
  exact hpell

/-- **Pythagorean Chebyshev Magnitude Bound (`chebTHom_le_pow_of_pythagorean`)**:
    For any Pythagorean triple `c^2 + s^2 = D^2` with `0 ≤ D`,
    `chebTHom n c D ≤ D ^ n` for every `n : Nat`. -/
theorem chebTHom_le_pow_of_pythagorean (n : Nat) (c s D : Int)
    (hD : 0 ≤ D) (hpyth : c ^ 2 + s ^ 2 = D ^ 2) :
    chebTHom n c D ≤ D ^ n := by
  cases n with
  | zero => simp [chebTHom]
  | succ k =>
      have hp := chebHom_pythagorean k c s D hpyth
      have hsq_nonneg : 0 ≤ (s * chebUHom k c D) ^ 2 := by
        rw [int_sq_eq]; exact int_mul_self_nonneg _
      have hle_sq : chebTHom (k + 1) c D * chebTHom (k + 1) c D ≤
          D ^ (k + 1) * D ^ (k + 1) := by
        simp only [int_sq_eq] at hp hsq_nonneg
        omega
      have hpow_nonneg : 0 ≤ D ^ (k + 1) := Int.pow_nonneg hD
      exact int_le_of_sq_le_sq hpow_nonneg hle_sq

/-- Exact Pythagorean multi-angle cosine addition formula (`chebHom_angle_add`):
    `chebTHom (m + n + 2) c D = chebTHom (m + 1) c D * chebTHom (n + 1) c D - s^2 * chebUHom m c D * chebUHom n c D`
    for any `c^2 + s^2 = D^2`! -/
theorem chebHom_angle_add (m n : Nat) (c s D : Int) (hpyth : c ^ 2 + s ^ 2 = D ^ 2) :
    chebTHom (m + n + 2) c D =
      chebTHom (m + 1) c D * chebTHom (n + 1) c D -
      s ^ 2 * chebUHom m c D * chebUHom n c D := by
  have hc2 : c * c - D * D = -(s * s) := by
    simp only [int_sq_eq] at hpyth; omega
  rw [int_sq_eq s]
  induction m using Nat.strongRecOn with
  | ind k ih =>
      match k with
      | 0 =>
          have hidx : 0 + n + 2 = n + 2 := by omega
          rw [hidx, chebTHom_succ_succ_eq n c D, hc2]
          simp only [chebTHom, chebUHom, Int.mul_one, Int.neg_mul]
          omega
      | 1 =>
          have hidx : 1 + n + 2 = n + 3 := by omega
          rw [hidx, chebTHom_succ_succ (n + 1) c D, chebTHom_succ_succ_eq n c D, hc2]
          simp only [chebTHom, chebUHom, Int.mul_one]
          simp only [Int.mul_add, Int.sub_mul, Int.neg_mul, Int.mul_neg]
          have h1 : 2 * c * (c * chebTHom (n + 1) c D) = 2 * c * c * chebTHom (n + 1) c D := by
            rw [← Int.mul_assoc]
          have h2 : 2 * c * (s * s * chebUHom n c D) = s * s * (2 * c) * chebUHom n c D := by
            rw [← Int.mul_assoc, Int.mul_comm (2 * c) (s * s)]
          rw [h1, h2]
          omega
      | r + 2 =>
          have hidx : r + 2 + n + 2 = (r + n + 2) + 2 := by omega
          have hidx1 : (r + n + 2) + 1 = (r + 1) + n + 2 := by omega
          rw [hidx, chebTHom_succ_succ (r + n + 2) c D, hidx1]
          rw [ih (r + 1) (by omega), ih r (by omega)]
          rw [chebTHom_succ_succ (r + 1) c D, chebUHom_succ_succ r c D]
          have hr2 : r + 1 + 1 = r + 2 := rfl
          rw [hr2]
          simp only [Int.mul_sub, Int.sub_mul]
          have ha : 2 * c * (chebTHom (r + 2) c D * chebTHom (n + 1) c D) =
              2 * c * chebTHom (r + 2) c D * chebTHom (n + 1) c D := by rw [← Int.mul_assoc]
          have hb : D * D * (chebTHom (r + 1) c D * chebTHom (n + 1) c D) =
              D * D * chebTHom (r + 1) c D * chebTHom (n + 1) c D := by rw [← Int.mul_assoc]
          have hc : 2 * c * (s * s * chebUHom (r + 1) c D * chebUHom n c D) =
              s * s * (2 * c * chebUHom (r + 1) c D) * chebUHom n c D := by
            rw [← Int.mul_assoc (2 * c), ← Int.mul_assoc (2 * c),
                Int.mul_comm (2 * c) (s * s), Int.mul_assoc (s * s) (2 * c) (chebUHom (r + 1) c D)]
          have hd : D * D * (s * s * chebUHom r c D * chebUHom n c D) =
              s * s * (D * D * chebUHom r c D) * chebUHom n c D := by
            rw [← Int.mul_assoc (D * D), ← Int.mul_assoc (D * D),
                Int.mul_comm (D * D) (s * s), Int.mul_assoc (s * s) (D * D) (chebUHom r c D)]
          rw [ha, hb, hc, hd]
          omega

/-! ## Section 2: Exact Telescoping Dirichlet–Chebyshev & Fejér–Chebyshev Identities (`C1–C9`) -/

/-- Partial sum `∑_{k=1}^N chebT k x`. -/
def sumChebT : Nat → Int → Int
  | 0, _     => 0
  | N + 1, x => sumChebT N x + chebT (N + 1) x

/-- Exact integer Dirichlet–Chebyshev kernel `D_N(x) = 1 + 2 * ∑_{k=1}^N T_k(x)`. -/
def dirichletCheb (N : Nat) (x : Int) : Int :=
  1 + 2 * sumChebT N x

/-- Exact integer Fejér–Chebyshev cumulative kernel `F_N(x) = ∑_{m=0}^N D_m(x)`. -/
def fejerCheb : Nat → Int → Int
  | 0, x     => dirichletCheb 0 x
  | N + 1, x => fejerCheb N x + dirichletCheb (N + 1) x

theorem dirichletCheb_zero (x : Int) : dirichletCheb 0 x = 1 := rfl
theorem dirichletCheb_succ (N : Nat) (x : Int) :
    dirichletCheb (N + 1) x = dirichletCheb N x + 2 * chebT (N + 1) x := by
  unfold dirichletCheb
  simp only [sumChebT]
  omega

theorem dirichletCheb_eval_one (N : Nat) : dirichletCheb N 1 = 2 * (N : Int) + 1 := by
  induction N with
  | zero => rfl
  | succ k ih =>
      rw [dirichletCheb_succ, ih, chebT_eval_one]
      omega

theorem fejerCheb_eval_one (N : Nat) : fejerCheb N 1 = ((N : Int) + 1) ^ 2 := by
  rw [int_sq_eq]
  induction N with
  | zero => rfl
  | succ k ih =>
      simp only [fejerCheb, ih, dirichletCheb_eval_one]
      have hsq : (((k + 1 : Nat) : Int) + 1) * (((k + 1 : Nat) : Int) + 1) =
          ((k : Int) + 1) * ((k : Int) + 1) + (2 * ((k + 1 : Nat) : Int) + 1) := by
        have hk : (((k + 1 : Nat) : Int) + 1) = ((k : Int) + 1) + 1 := by omega
        rw [hk, Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
        omega
      rw [hsq]

/-- **Exact Dirichlet–Chebyshev Telescoping Identity (`dirichletCheb_telescoping`)**:
    `(1 - x) * dirichletCheb N x = chebT N x - chebT (N + 1) x`
    (exact integer form of `(1 - cos θ) D_N(θ) = cos(Nθ) - cos((N+1)θ)`). -/
theorem dirichletCheb_telescoping (N : Nat) (x : Int) :
    (1 - x) * dirichletCheb N x = chebT N x - chebT (N + 1) x := by
  induction N with
  | zero =>
      simp [dirichletCheb, sumChebT, chebT]
  | succ k ih =>
      rw [dirichletCheb_succ, Int.mul_add, ih, chebT_succ_succ]
      rw [Int.sub_mul, Int.one_mul]
      have hcomm : x * (2 * chebT (k + 1) x) = 2 * x * chebT (k + 1) x := by
        rw [← Int.mul_assoc, Int.mul_comm x 2]
      rw [hcomm]
      omega

/-- **Exact Fejér–Chebyshev Telescoping Identity (`fejerCheb_telescoping`)**:
    `(1 - x) * fejerCheb N x = 1 - chebT (N + 1) x`
    (exact integer form of `(1 - cos θ) (N+1) F_N(θ) = 1 - cos((N+1)θ)`). -/
theorem fejerCheb_telescoping (N : Nat) (x : Int) :
    (1 - x) * fejerCheb N x = 1 - chebT (N + 1) x := by
  induction N with
  | zero =>
      simp [fejerCheb, dirichletCheb, sumChebT, chebT]
  | succ k ih =>
      simp only [fejerCheb, Int.mul_add, ih, dirichletCheb_telescoping]
      omega

/-- Homogeneous scaled Dirichlet–Chebyshev kernel (`D^N * D_N(c / D)`). -/
def dirichletChebHom : Nat → Int → Int → Int
  | 0, _, _     => 1
  | N + 1, c, D => D * dirichletChebHom N c D + 2 * chebTHom (N + 1) c D

/-- Homogeneous scaled Fejér–Chebyshev kernel (`D^N * F_N(c / D)`). -/
def fejerChebHom : Nat → Int → Int → Int
  | 0, _, _     => 1
  | N + 1, c, D => D * fejerChebHom N c D + dirichletChebHom (N + 1) c D

theorem dirichletChebHom_denom_one (N : Nat) (x : Int) :
    dirichletChebHom N x 1 = dirichletCheb N x := by
  induction N with
  | zero => rfl
  | succ k ih =>
      simp only [dirichletChebHom, ih, Int.one_mul, chebTHom_denom_one, dirichletCheb_succ]

theorem fejerChebHom_denom_one (N : Nat) (x : Int) :
    fejerChebHom N x 1 = fejerCheb N x := by
  induction N with
  | zero => rfl
  | succ k ih =>
      simp only [fejerChebHom, ih, Int.one_mul, dirichletChebHom_denom_one, fejerCheb]

theorem dirichletChebHom_diag (N : Nat) (D : Int) :
    dirichletChebHom N D D = (2 * (N : Int) + 1) * D ^ N := by
  induction N with
  | zero => simp [dirichletChebHom]
  | succ k ih =>
      simp only [dirichletChebHom, ih, chebTHom_diag, Int.pow_succ]
      rw [← Int.mul_assoc, Int.mul_comm D (2 * (k : Int) + 1), Int.mul_assoc,
          Int.mul_comm D (D ^ k), ← Int.add_mul]
      congr 1

theorem fejerChebHom_diag (N : Nat) (D : Int) :
    fejerChebHom N D D = ((N : Int) + 1) ^ 2 * D ^ N := by
  rw [int_sq_eq]
  induction N with
  | zero => simp [fejerChebHom]
  | succ k ih =>
      simp only [fejerChebHom, ih, dirichletChebHom_diag, Int.pow_succ]
      rw [← Int.mul_assoc D (((k : Int) + 1) * ((k : Int) + 1)),
          Int.mul_comm D (((k : Int) + 1) * ((k : Int) + 1)),
          Int.mul_assoc (((k : Int) + 1) * ((k : Int) + 1)),
          Int.mul_comm D (D ^ k), ← Int.add_mul]
      congr 1
      have hk : (((k + 1 : Nat) : Int) + 1) = ((k : Int) + 1) + 1 := by omega
      rw [hk]
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega

/-- Exact homogeneous Dirichlet telescoping:
    `(D - c) * dirichletChebHom N c D = D * chebTHom N c D - chebTHom (N + 1) c D`. -/
theorem dirichletChebHom_telescoping (N : Nat) (c D : Int) :
    (D - c) * dirichletChebHom N c D = D * chebTHom N c D - chebTHom (N + 1) c D := by
  induction N with
  | zero =>
      simp [dirichletChebHom, chebTHom]
  | succ k ih =>
      simp only [dirichletChebHom, Int.mul_add]
      rw [Int.mul_left_comm (D - c) D (dirichletChebHom k c D), ih, Int.mul_sub]
      rw [chebTHom_succ_succ, Int.sub_mul]
      have h1 : D * (D * chebTHom k c D) = D * D * chebTHom k c D := by rw [Int.mul_assoc]
      have h2 : D * (2 * chebTHom (k + 1) c D) = 2 * (D * chebTHom (k + 1) c D) := by
        rw [Int.mul_left_comm]
      have h3 : c * (2 * chebTHom (k + 1) c D) = 2 * c * chebTHom (k + 1) c D := by
        rw [← Int.mul_assoc, Int.mul_comm c 2]
      rw [h1, h2, h3]
      omega

/-- Exact homogeneous Fejér telescoping:
    `(D - c) * fejerChebHom N c D = D ^ (N + 1) - chebTHom (N + 1) c D`. -/
theorem fejerChebHom_telescoping (N : Nat) (c D : Int) :
    (D - c) * fejerChebHom N c D = D ^ (N + 1) - chebTHom (N + 1) c D := by
  induction N with
  | zero =>
      simp [fejerChebHom, chebTHom, Int.pow_succ, Int.pow_zero]
  | succ k ih =>
      simp only [fejerChebHom, Int.mul_add]
      rw [Int.mul_left_comm (D - c) D (fejerChebHom k c D), ih, Int.mul_sub]
      rw [dirichletChebHom_telescoping, Int.pow_succ D (k + 1), Int.mul_comm D (D ^ (k + 1))]
      omega

/-- **Constructive Algebraic Fejér Kernel Nonnegativity (`fejerChebHom_nonneg`)**:
    For EVERY Pythagorean triple `(c, s, D)` with `c^2 + s^2 = D^2` and `0 ≤ D`,
    `0 ≤ fejerChebHom N c D` for all `N : Nat`! -/
theorem fejerChebHom_nonneg (N : Nat) (c s D : Int)
    (hD : 0 ≤ D) (hpyth : c ^ 2 + s ^ 2 = D ^ 2) :
    0 ≤ fejerChebHom N c D := by
  have hc_le : c ≤ D := by
    have hsq : c * c ≤ D * D := by
      simp only [int_sq_eq] at hpyth
      have hs : 0 ≤ s * s := int_mul_self_nonneg s
      omega
    exact int_le_of_sq_le_sq hD hsq
  cases heq : decide (c = D) with
  | true =>
      have hcd := of_decide_eq_true heq
      subst hcd
      rw [fejerChebHom_diag]
      exact Int.mul_nonneg (by rw [int_sq_eq]; exact int_mul_self_nonneg _) (Int.pow_nonneg hD)
  | false =>
      have hne := of_decide_eq_false heq
      have hpos : 0 < D - c := by omega
      have htel := fejerChebHom_telescoping N c D
      have hle := chebTHom_le_pow_of_pythagorean (N + 1) c s D hD hpyth
      have hmul_nonneg : 0 ≤ (D - c) * fejerChebHom N c D := by omega
      exact int_nonneg_of_mul_nonneg hpos hmul_nonneg

/-! ## Section 3: Exact Walsh–Hadamard Fourier Analysis on Binary Cubes `{0, 1}^d` (`R2`) -/

/-- Binary cube vector `{0, 1}^d` represented as `Fin d → Bool`. -/
abbrev Vec2 (d : Nat) : Type := Fin d → Bool

/-- Zero vector `0^d ∈ {0, 1}^d`. -/
def vecZero (d : Nat) : Vec2 d := fun _ => false

/-- Pointwise XOR on `{0, 1}^d`. -/
def vecXor (d : Nat) (x y : Vec2 d) : Vec2 d := fun i => xor (x i) (y i)

/-- Drop the last coordinate of `v : Vec2 (d + 1)`. -/
def vecInit {d : Nat} (v : Vec2 (d + 1)) : Vec2 d :=
  fun i => v i.castSucc

/-- Extract the last coordinate of `v : Vec2 (d + 1)`. -/
def vecLast {d : Nat} (v : Vec2 (d + 1)) : Bool :=
  v (Fin.last d)

/-- Append a single bit `b` as the last coordinate of `u : Vec2 d`. -/
def vecSnoc {d : Nat} (u : Vec2 d) (b : Bool) : Vec2 (d + 1) :=
  fun i => if h : i.val < d then u ⟨i.val, h⟩ else b

theorem vec2_zero_eq (u v : Vec2 0) : u = v := by
  funext i
  exact Fin.elim0 i

theorem vecInit_snoc {d : Nat} (u : Vec2 d) (b : Bool) :
    vecInit (vecSnoc u b) = u := by
  funext i
  unfold vecInit vecSnoc
  simp [Fin.castSucc, i.isLt]

theorem vecLast_snoc {d : Nat} (u : Vec2 d) (b : Bool) :
    vecLast (vecSnoc u b) = b := by
  unfold vecLast vecSnoc
  simp [Fin.last]

theorem vecSnoc_init_last {d : Nat} (v : Vec2 (d + 1)) :
    vecSnoc (vecInit v) (vecLast v) = v := by
  funext i
  unfold vecSnoc vecInit vecLast
  cases h : decide (i.val < d) with
  | true =>
      have hlt := of_decide_eq_true h
      rw [dif_pos hlt]
      congr 1
  | false =>
      have hnot := of_decide_eq_false h
      rw [dif_neg hnot]
      have heq : i = Fin.last d := by
        apply Fin.ext
        have hi := i.isLt
        simp [Fin.last]
        omega
      rw [heq]

theorem vecSnoc_eq_iff {d : Nat} (u1 u2 : Vec2 d) (b1 b2 : Bool) :
    vecSnoc u1 b1 = vecSnoc u2 b2 ↔ u1 = u2 ∧ b1 = b2 := by
  constructor
  · intro h
    constructor
    · have := congrArg vecInit h
      rwa [vecInit_snoc, vecInit_snoc] at this
    · have := congrArg vecLast h
      rwa [vecLast_snoc, vecLast_snoc] at this
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Computable Boolean equality test on `Vec2 d`. -/
def vecEq : (d : Nat) → Vec2 d → Vec2 d → Bool
  | 0, _, _     => true
  | d + 1, u, v => vecEq d (vecInit u) (vecInit v) && (vecLast u == vecLast v)

theorem vecEq_iff (d : Nat) (u v : Vec2 d) : vecEq d u v = true ↔ u = v := by
  induction d with
  | zero =>
      simp only [vecEq]
      exact ⟨fun _ => vec2_zero_eq u v, fun _ => trivial⟩
  | succ k ih =>
      simp only [vecEq, Bool.and_eq_true, beq_iff_eq, ih]
      constructor
      · rintro ⟨h1, h2⟩
        rw [← vecSnoc_init_last u, ← vecSnoc_init_last v, h1, h2]
      · intro h
        subst h
        exact ⟨rfl, rfl⟩

/-- Constructive decidable equality on `Vec2 d` (ZERO `Classical.choice`). -/
instance instDecidableEqVec2 (d : Nat) : DecidableEq (Vec2 d) :=
  fun u v =>
    match h : vecEq d u v with
    | true  => isTrue ((vecEq_iff d u v).mp h)
    | false => isFalse (fun heq => by
        have ht := (vecEq_iff d u v).mpr heq
        rw [h] at ht
        cases ht)

/-- Exact integer sum over the entire binary cube `{0, 1}^d`. -/
def sumCube : (d : Nat) → (Vec2 d → Int) → Int
  | 0, f     => f (vecZero 0)
  | d + 1, f => sumCube d (fun u => f (vecSnoc u false)) +
                sumCube d (fun u => f (vecSnoc u true))

theorem sumCube_zero (f : Vec2 0 → Int) : sumCube 0 f = f (vecZero 0) := rfl

theorem sumCube_succ (d : Nat) (f : Vec2 (d + 1) → Int) :
    sumCube (d + 1) f =
      sumCube d (fun u => f (vecSnoc u false)) + sumCube d (fun u => f (vecSnoc u true)) := rfl

theorem sumCube_congr {d : Nat} {f g : Vec2 d → Int} (h : ∀ x, f x = g x) :
    sumCube d f = sumCube d g := by
  induction d with
  | zero => exact h (vecZero 0)
  | succ k ih =>
      simp only [sumCube]
      rw [ih (fun u => h (vecSnoc u false)), ih (fun u => h (vecSnoc u true))]

theorem sumCube_add (d : Nat) (f g : Vec2 d → Int) :
    sumCube d (fun x => f x + g x) = sumCube d f + sumCube d g := by
  induction d with
  | zero => rfl
  | succ k ih =>
      simp only [sumCube, ih]
      omega

theorem sumCube_const (d : Nat) (c : Int) :
    sumCube d (fun _ => c) = (2 : Int) ^ d * c := by
  induction d with
  | zero => simp [sumCube]
  | succ k ih =>
      simp only [sumCube, ih, Int.pow_succ]
      rw [Int.mul_comm ((2 : Int) ^ k) 2, Int.mul_assoc]
      omega

theorem sumCube_mul_left (d : Nat) (c : Int) (f : Vec2 d → Int) :
    sumCube d (fun x => c * f x) = c * sumCube d f := by
  induction d with
  | zero => rfl
  | succ k ih =>
      simp only [sumCube, ih, Int.mul_add]

theorem sumCube_mul_right (d : Nat) (f : Vec2 d → Int) (c : Int) :
    sumCube d (fun x => f x * c) = sumCube d f * c := by
  induction d with
  | zero => rfl
  | succ k ih =>
      simp only [sumCube, ih, Int.add_mul]

theorem sumCube_nonneg {d : Nat} {f : Vec2 d → Int} (h : ∀ x, 0 ≤ f x) :
    0 ≤ sumCube d f := by
  induction d with
  | zero => exact h (vecZero 0)
  | succ k ih =>
      simp only [sumCube]
      have h0 := ih (fun u => h (vecSnoc u false))
      have h1 := ih (fun u => h (vecSnoc u true))
      omega

theorem sumCube_swap (d : Nat) (g : Vec2 d → Vec2 d → Int) :
    sumCube d (fun x => sumCube d (fun y => g x y)) =
    sumCube d (fun y => sumCube d (fun x => g x y)) := by
  -- Prove the general rectangular version `sumCube d1 (sumCube d2)` by induction on `d1`.
  suffices ∀ (d1 d2 : Nat) (h : Vec2 d1 → Vec2 d2 → Int),
      sumCube d1 (fun x => sumCube d2 (fun y => h x y)) =
      sumCube d2 (fun y => sumCube d1 (fun x => h x y)) from
    this d d g
  intro d1
  induction d1 with
  | zero =>
      intro d2 h
      rfl
  | succ k ih =>
      intro d2 h
      simp only [sumCube]
      rw [ih d2 (fun u y => h (vecSnoc u false) y),
          ih d2 (fun u y => h (vecSnoc u true) y),
          ← sumCube_add]

theorem sumCube_ite_eq (d : Nat) (z : Vec2 d) (f : Vec2 d → Int) :
    sumCube d (fun y => if y = z then f y else 0) = f z := by
  induction d with
  | zero =>
      simp only [sumCube]
      have heq : vecZero 0 = z := vec2_zero_eq _ _
      rw [if_pos heq, heq]
  | succ k ih =>
      simp only [sumCube]
      have hz : z = vecSnoc (vecInit z) (vecLast z) := (vecSnoc_init_last z).symm
      have hF : ∀ u : Vec2 k,
          (if vecSnoc u false = z then f (vecSnoc u false) else 0) =
          if vecLast z = false then (if u = vecInit z then f (vecSnoc u false) else 0) else 0 := by
        intro u
        cases hlast : vecLast z with
        | false =>
            rw [if_pos rfl]
            cases hu : decide (u = vecInit z) with
            | true =>
                have hu' := of_decide_eq_true hu
                have hfull : vecSnoc u false = z := by rw [hz, hu', hlast]
                rw [if_pos hfull, if_pos hu']
            | false =>
                have hu' := of_decide_eq_false hu
                have hnot : vecSnoc u false ≠ z := by
                  intro heq; rw [hz] at heq
                  exact hu' ((vecSnoc_eq_iff _ _ _ _).mp heq).1
                rw [if_neg hnot, if_neg hu']
        | true =>
            have htf : ¬ (true = false) := by decide
            have hnot : vecSnoc u false ≠ z := by
              intro heq; rw [hz, hlast] at heq
              have := ((vecSnoc_eq_iff _ _ _ _).mp heq).2
              cases this
            rw [if_neg hnot, if_neg htf]
      have hT : ∀ u : Vec2 k,
          (if vecSnoc u true = z then f (vecSnoc u true) else 0) =
          if vecLast z = true then (if u = vecInit z then f (vecSnoc u true) else 0) else 0 := by
        intro u
        cases hlast : vecLast z with
        | false =>
            have hft : ¬ (false = true) := by decide
            have hnot : vecSnoc u true ≠ z := by
              intro heq; rw [hz, hlast] at heq
              have := ((vecSnoc_eq_iff _ _ _ _).mp heq).2
              cases this
            rw [if_neg hnot, if_neg hft]
        | true =>
            rw [if_pos rfl]
            cases hu : decide (u = vecInit z) with
            | true =>
                have hu' := of_decide_eq_true hu
                have hfull : vecSnoc u true = z := by rw [hz, hu', hlast]
                rw [if_pos hfull, if_pos hu']
            | false =>
                have hu' := of_decide_eq_false hu
                have hnot : vecSnoc u true ≠ z := by
                  intro heq; rw [hz] at heq
                  exact hu' ((vecSnoc_eq_iff _ _ _ _).mp heq).1
                rw [if_neg hnot, if_neg hu']
      rw [sumCube_congr hF, sumCube_congr hT]
      cases hlast : vecLast z with
      | false =>
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [ih (vecInit z) (fun u => f (vecSnoc u false)), sumCube_const, Int.mul_zero, Int.add_zero]
          rw [← hlast, vecSnoc_init_last]
      | true =>
          simp only [↓reduceIte, Bool.true_eq_false]
          rw [sumCube_const, Int.mul_zero, Int.zero_add,
              ih (vecInit z) (fun u => f (vecSnoc u true))]
          rw [← hlast, vecSnoc_init_last]

/-- Exact XOR-translation invariance of cube summation. -/
theorem sumCube_xor_shift (d : Nat) (a : Vec2 d) (f : Vec2 d → Int) :
    sumCube d (fun x => f (vecXor d x a)) = sumCube d f := by
  induction d with
  | zero =>
      simp only [sumCube]
      congr 1
      exact vec2_zero_eq _ _
  | succ k ih =>
      simp only [sumCube]
      have hstep : ∀ (u : Vec2 k) (b : Bool),
          vecXor (k + 1) (vecSnoc u b) a = vecSnoc (vecXor k u (vecInit a)) (xor b (vecLast a)) := by
        intro u b
        funext i
        unfold vecXor vecSnoc vecInit vecLast
        cases h : decide (i.val < k) with
        | true =>
            have hlt := of_decide_eq_true h
            rw [dif_pos hlt, dif_pos hlt]
            rfl
        | false =>
            have hnot := of_decide_eq_false h
            rw [dif_neg hnot, dif_neg hnot]
            have heq : i = Fin.last k := by
              apply Fin.ext; have := i.isLt; simp [Fin.last]; omega
            rw [heq]
      have hF : sumCube k (fun u => f (vecXor (k + 1) (vecSnoc u false) a)) =
          sumCube k (fun u => f (vecSnoc (vecXor k u (vecInit a)) (xor false (vecLast a)))) :=
        sumCube_congr (fun u => by rw [hstep u false])
      have hT : sumCube k (fun u => f (vecXor (k + 1) (vecSnoc u true) a)) =
          sumCube k (fun u => f (vecSnoc (vecXor k u (vecInit a)) (xor true (vecLast a)))) :=
        sumCube_congr (fun u => by rw [hstep u true])
      rw [hF, hT]
      cases vecLast a with
      | false =>
          simp only [Bool.xor_false]
          rw [ih (vecInit a) (fun u => f (vecSnoc u false)),
              ih (vecInit a) (fun u => f (vecSnoc u true))]
      | true =>
          simp only [Bool.false_xor, Bool.true_xor, Bool.not_true]
          rw [ih (vecInit a) (fun u => f (vecSnoc u true)),
              ih (vecInit a) (fun u => f (vecSnoc u false)), Int.add_comm]

/-- Single-bit Walsh sign `(-1)^(b1 ∧ b2)`. -/
def bitSign (b1 b2 : Bool) : Int :=
  if b1 && b2 then -1 else 1

/-- Modulo-2 inner product `⟨x, y⟩ mod 2` on `{0, 1}^d`. -/
def dotMod2 : (d : Nat) → Vec2 d → Vec2 d → Bool
  | 0, _, _     => false
  | d + 1, x, y => xor (dotMod2 d (vecInit x) (vecInit y)) (vecLast x && vecLast y)

/-- Walsh–Hadamard character `χ_y(x) = (-1)^{⟨x, y⟩ mod 2}`. -/
def whtChi (d : Nat) (x y : Vec2 d) : Int :=
  if dotMod2 d x y then -1 else 1

/-- Exact integer Walsh–Hadamard transform `WHT(f)(y) = ∑_{x ∈ {0,1}^d} f(x) χ_y(x)`. -/
def wht (d : Nat) (f : Vec2 d → Int) (y : Vec2 d) : Int :=
  sumCube d (fun x => f x * whtChi d x y)

/-- Exact XOR convolution `(f ⋆ g)(z) = ∑_{x ∈ {0,1}^d} f(x) g(x ⊕ z)`. -/
def xorConv (d : Nat) (f g : Vec2 d → Int) (z : Vec2 d) : Int :=
  sumCube d (fun x => f x * g (vecXor d x z))

theorem whtChi_zero (x y : Vec2 0) : whtChi 0 x y = 1 := rfl

theorem whtChi_succ_snoc {d : Nat} (u v : Vec2 d) (bx by_ : Bool) :
    whtChi (d + 1) (vecSnoc u bx) (vecSnoc v by_) = whtChi d u v * bitSign bx by_ := by
  unfold whtChi bitSign
  conv => lhs; unfold dotMod2
  rw [vecInit_snoc, vecInit_snoc, vecLast_snoc, vecLast_snoc]
  cases dotMod2 d u v <;> cases bx <;> cases by_ <;> rfl

theorem whtChi_symm (d : Nat) (x y : Vec2 d) : whtChi d x y = whtChi d y x := by
  induction d with
  | zero => rfl
  | succ k ih =>
      rw [← vecSnoc_init_last x, ← vecSnoc_init_last y,
          whtChi_succ_snoc, whtChi_succ_snoc, ih]
      congr 1
      unfold bitSign
      cases vecLast x <;> cases vecLast y <;> rfl

theorem whtChi_sq (d : Nat) (x y : Vec2 d) : whtChi d x y * whtChi d x y = 1 := by
  unfold whtChi
  cases dotMod2 d x y <;> rfl

theorem whtChi_zero_right (d : Nat) (x : Vec2 d) : whtChi d x (vecZero d) = 1 := by
  induction d with
  | zero => rfl
  | succ k ih =>
      have hz : vecZero (k + 1) = vecSnoc (vecZero k) false := by
        funext i; unfold vecZero vecSnoc
        cases h : decide (i.val < k) with
        | true => rw [dif_pos (of_decide_eq_true h)]
        | false => rw [dif_neg (of_decide_eq_false h)]
      rw [← vecSnoc_init_last x, hz, whtChi_succ_snoc, ih]
      unfold bitSign; cases vecLast x <;> rfl

theorem whtChi_xor_right (d : Nat) (x y z : Vec2 d) :
    whtChi d x (vecXor d y z) = whtChi d x y * whtChi d x z := by
  induction d with
  | zero => rfl
  | succ k ih =>
      have hxor : vecXor (k + 1) y z =
          vecSnoc (vecXor k (vecInit y) (vecInit z)) (xor (vecLast y) (vecLast z)) := by
        funext i
        unfold vecXor vecSnoc vecInit vecLast
        cases h : decide (i.val < k) with
        | true =>
            have hlt := of_decide_eq_true h
            rw [dif_pos hlt]; rfl
        | false =>
            have hnot := of_decide_eq_false h
            rw [dif_neg hnot]
            have heq : i = Fin.last k := by
              apply Fin.ext; have := i.isLt; simp [Fin.last]; omega
            rw [heq]
      rw [hxor, ← vecSnoc_init_last x, ← vecSnoc_init_last y, ← vecSnoc_init_last z]
      rw [vecInit_snoc, vecInit_snoc, vecLast_snoc, vecLast_snoc]
      rw [whtChi_succ_snoc, whtChi_succ_snoc, whtChi_succ_snoc, ih]
      have hbit : bitSign (vecLast x) (xor (vecLast y) (vecLast z)) =
          bitSign (vecLast x) (vecLast y) * bitSign (vecLast x) (vecLast z) := by
        unfold bitSign
        cases vecLast x <;> cases vecLast y <;> cases vecLast z <;> rfl
      rw [hbit]
      rw [Int.mul_assoc, Int.mul_left_comm (whtChi k (vecInit x) (vecInit z))
          (bitSign (vecLast x) (vecLast y)) (bitSign (vecLast x) (vecLast z)),
          ← Int.mul_assoc]

/-- **Exact Walsh–Hadamard Character Orthogonality (`wht_orthogonality`)**:
    `∑_{x ∈ {0,1}^d} χ_y(x) * χ_z(x) = if y = z then 2^d else 0`. -/
theorem wht_orthogonality (d : Nat) (y z : Vec2 d) :
    sumCube d (fun x => whtChi d x y * whtChi d x z) =
    if y = z then (2 : Int) ^ d else 0 := by
  induction d with
  | zero =>
      simp only [sumCube, whtChi_zero, Int.mul_one, Int.pow_zero]
      rw [if_pos (vec2_zero_eq y z)]
  | succ k ih =>
      simp only [sumCube]
      have hF : ∀ u : Vec2 k,
          whtChi (k + 1) (vecSnoc u false) y * whtChi (k + 1) (vecSnoc u false) z =
          (whtChi k u (vecInit y) * whtChi k u (vecInit z)) *
          (bitSign false (vecLast y) * bitSign false (vecLast z)) := by
        intro u
        conv => lhs; rw [← vecSnoc_init_last y, ← vecSnoc_init_last z]
        rw [whtChi_succ_snoc, whtChi_succ_snoc]
        rw [Int.mul_assoc, Int.mul_left_comm (bitSign false (vecLast y))
            (whtChi k u (vecInit z)) (bitSign false (vecLast z)), ← Int.mul_assoc]
      have hT : ∀ u : Vec2 k,
          whtChi (k + 1) (vecSnoc u true) y * whtChi (k + 1) (vecSnoc u true) z =
          (whtChi k u (vecInit y) * whtChi k u (vecInit z)) *
          (bitSign true (vecLast y) * bitSign true (vecLast z)) := by
        intro u
        conv => lhs; rw [← vecSnoc_init_last y, ← vecSnoc_init_last z]
        rw [whtChi_succ_snoc, whtChi_succ_snoc]
        rw [Int.mul_assoc, Int.mul_left_comm (bitSign true (vecLast y))
            (whtChi k u (vecInit z)) (bitSign true (vecLast z)), ← Int.mul_assoc]
      rw [sumCube_congr hF, sumCube_congr hT,
          sumCube_mul_right, sumCube_mul_right, ← Int.mul_add, ih]
      have hbits : bitSign false (vecLast y) * bitSign false (vecLast z) +
          bitSign true (vecLast y) * bitSign true (vecLast z) =
          if vecLast y = vecLast z then 2 else 0 := by
        unfold bitSign
        cases vecLast y <;> cases vecLast z <;> rfl
      rw [hbits]
      cases hinit : decide (vecInit y = vecInit z) with
      | true =>
          have hi := of_decide_eq_true hinit
          rw [if_pos hi]
          cases hlast : decide (vecLast y = vecLast z) with
          | true =>
              have hl := of_decide_eq_true hlast
              have heq : y = z := by
                rw [← vecSnoc_init_last y, ← vecSnoc_init_last z, hi, hl]
              rw [if_pos hl, if_pos heq, Int.pow_succ]
          | false =>
              have hl := of_decide_eq_false hlast
              have hne : y ≠ z := fun heq => hl (congrArg vecLast heq)
              rw [if_neg hl, if_neg hne, Int.mul_zero]
      | false =>
          have hi := of_decide_eq_false hinit
          have hne : y ≠ z := fun heq => hi (congrArg vecInit heq)
          rw [if_neg hi, if_neg hne, Int.zero_mul]

/-- **Exact Walsh–Hadamard Zero-Mode Identity (`wht_zero_mode`)**:
    `WHT(f)(0^d) = ∑_{x ∈ {0,1}^d} f(x)`. -/
theorem wht_zero_mode (d : Nat) (f : Vec2 d → Int) :
    wht d f (vecZero d) = sumCube d f := by
  unfold wht
  apply sumCube_congr
  intro x
  rw [whtChi_zero_right, Int.mul_one]

/-- Exact linearity of the Walsh–Hadamard transform. -/
theorem wht_linear (d : Nat) (a b : Int) (f g : Vec2 d → Int) (y : Vec2 d) :
    wht d (fun x => a * f x + b * g x) y = a * wht d f y + b * wht d g y := by
  unfold wht
  have hpt : ∀ x : Vec2 d,
      (a * f x + b * g x) * whtChi d x y =
      a * (f x * whtChi d x y) + b * (g x * whtChi d x y) := by
    intro x
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  rw [sumCube_congr hpt, sumCube_add, sumCube_mul_left, sumCube_mul_left]

/-- **Exact Walsh–Hadamard Involution Theorem (`wht_involution`)**:
    `WHT(WHT(f))(x) = 2^d * f(x)` for every `f : Vec2 d → Int` and `x : Vec2 d`! -/
theorem wht_involution (d : Nat) (f : Vec2 d → Int) (x : Vec2 d) :
    wht d (wht d f) x = (2 : Int) ^ d * f x := by
  unfold wht
  have h1 : sumCube d (fun y => sumCube d (fun z => f z * whtChi d z y) * whtChi d y x) =
      sumCube d (fun y => sumCube d (fun z => f z * (whtChi d y z * whtChi d y x))) := by
    apply sumCube_congr; intro y
    rw [← sumCube_mul_right]
    apply sumCube_congr; intro z
    rw [Int.mul_assoc, whtChi_symm d z y]
  rw [h1, sumCube_swap]
  have h2 : ∀ z : Vec2 d,
      sumCube d (fun y => f z * (whtChi d y z * whtChi d y x)) =
      if z = x then (2 : Int) ^ d * f z else 0 := by
    intro z
    rw [sumCube_mul_left, wht_orthogonality]
    cases hz : decide (z = x) with
    | true =>
        have hzx := of_decide_eq_true hz
        rw [if_pos hzx, if_pos hzx, Int.mul_comm]
    | false =>
        have hzx := of_decide_eq_false hz
        rw [if_neg hzx, if_neg hzx, Int.mul_zero]
  rw [sumCube_congr h2, sumCube_ite_eq d x (fun z => (2 : Int) ^ d * f z)]

/-- **Exact Walsh–Hadamard Plancherel Identity (`wht_plancherel`)**:
    `∑_y WHT(f)(y) * WHT(g)(y) = 2^d * ∑_x f(x) * g(x)`. -/
theorem wht_plancherel (d : Nat) (f g : Vec2 d → Int) :
    sumCube d (fun y => wht d f y * wht d g y) =
    (2 : Int) ^ d * sumCube d (fun x => f x * g x) := by
  have h1 : sumCube d (fun y => wht d f y * wht d g y) =
      sumCube d (fun x => f x * wht d (wht d g) x) := by
    have hstep : ∀ y : Vec2 d,
        wht d f y * wht d g y = sumCube d (fun x => f x * (wht d g y * whtChi d x y)) := by
      intro y
      unfold wht
      rw [← sumCube_mul_right]
      apply sumCube_congr; intro x
      rw [Int.mul_assoc, Int.mul_comm (whtChi d x y) (sumCube d (fun z => g z * whtChi d z y))]
    rw [sumCube_congr hstep, sumCube_swap]
    apply sumCube_congr; intro x
    rw [sumCube_mul_left]
    congr 1
    unfold wht
    apply sumCube_congr; intro y
    rw [whtChi_symm d x y]
  rw [h1]
  have h2 : ∀ x : Vec2 d, f x * wht d (wht d g) x = (2 : Int) ^ d * (f x * g x) := by
    intro x
    rw [wht_involution, Int.mul_left_comm]
  rw [sumCube_congr h2, sumCube_mul_left]

/-- **Exact Walsh–Hadamard Parseval Identity (`wht_parseval`)**:
    `∑_y (WHT(f)(y))^2 = 2^d * ∑_x (f(x))^2`. -/
theorem wht_parseval (d : Nat) (f : Vec2 d → Int) :
    sumCube d (fun y => (wht d f y) ^ 2) =
    (2 : Int) ^ d * sumCube d (fun x => (f x) ^ 2) := by
  have hL : ∀ y : Vec2 d, (wht d f y) ^ 2 = wht d f y * wht d f y := fun y => int_sq_eq _
  have hR : ∀ x : Vec2 d, (f x) ^ 2 = f x * f x := fun x => int_sq_eq _
  rw [sumCube_congr hL, sumCube_congr hR]
  exact wht_plancherel d f f

/-- **Exact Walsh–Hadamard XOR-Convolution Theorem (`wht_xor_convolution`)**:
    `WHT(f ⋆ g)(y) = WHT(f)(y) * WHT(g)(y)`. -/
theorem wht_xor_convolution (d : Nat) (f g : Vec2 d → Int) (y : Vec2 d) :
    wht d (xorConv d f g) y = wht d f y * wht d g y := by
  unfold wht xorConv
  have h1 : sumCube d (fun z => sumCube d (fun x => f x * g (vecXor d x z)) * whtChi d z y) =
      sumCube d (fun z => sumCube d (fun x => (f x * whtChi d x y) * (g (vecXor d x z) * whtChi d (vecXor d x z) y))) := by
    apply sumCube_congr; intro z
    rw [← sumCube_mul_right]
    apply sumCube_congr; intro x
    have hchi : whtChi d x y * whtChi d (vecXor d x z) y = whtChi d z y := by
      rw [whtChi_symm d x y, whtChi_symm d (vecXor d x z) y, whtChi_symm d z y]
      rw [whtChi_xor_right, ← Int.mul_assoc, whtChi_sq, Int.one_mul]
    rw [Int.mul_assoc (f x) (g (vecXor d x z)) (whtChi d z y), ← hchi]
    rw [Int.mul_assoc (f x) (whtChi d x y),
        Int.mul_left_comm (whtChi d x y) (g (vecXor d x z)) (whtChi d (vecXor d x z) y),
        ← Int.mul_assoc (f x) (g (vecXor d x z)), Int.mul_assoc]
  rw [h1, sumCube_swap]
  have h2 : ∀ x : Vec2 d,
      sumCube d (fun z => (f x * whtChi d x y) * (g (vecXor d x z) * whtChi d (vecXor d x z) y)) =
      (f x * whtChi d x y) * sumCube d (fun u => g u * whtChi d u y) := by
    intro x
    rw [sumCube_mul_left]
    congr 1
    have hcomm : ∀ z : Vec2 d, vecXor d x z = vecXor d z x := by
      intro z; funext i; unfold vecXor; exact Bool.xor_comm _ _
    rw [sumCube_congr (fun z => by rw [hcomm z])]
    exact sumCube_xor_shift d x (fun u => g u * whtChi d u y)
  rw [sumCube_congr h2, sumCube_mul_right]

/-- **Single-Mode Spectral Energy Bound (`wht_single_mode_energy_le`)**:
    For every frequency `y ∈ {0, 1}^d`, `(WHT(f)(y))^2 ≤ 2^d * ∑_x (f(x))^2`. -/
theorem wht_single_mode_energy_le (d : Nat) (f : Vec2 d → Int) (y : Vec2 d) :
    (wht d f y) ^ 2 ≤ (2 : Int) ^ d * sumCube d (fun x => (f x) ^ 2) := by
  rw [← wht_parseval d f]
  have hdiff : sumCube d (fun z => (wht d f z) ^ 2) - (wht d f y) ^ 2 =
      sumCube d (fun z => if z = y then 0 else (wht d f z) ^ 2) := by
    have hsplit : ∀ z : Vec2 d,
        (wht d f z) ^ 2 =
        (if z = y then (wht d f z) ^ 2 else 0) + (if z = y then 0 else (wht d f z) ^ 2) := by
      intro z
      cases hz : decide (z = y) with
      | true => have h := of_decide_eq_true hz; rw [if_pos h, if_pos h, Int.add_zero]
      | false => have h := of_decide_eq_false hz; rw [if_neg h, if_neg h, Int.zero_add]
    have hsum := sumCube_congr hsplit
    rw [sumCube_add, sumCube_ite_eq d y (fun z => (wht d f z) ^ 2)] at hsum
    omega
  have hnonneg : 0 ≤ sumCube d (fun z => if z = y then 0 else (wht d f z) ^ 2) := by
    apply sumCube_nonneg; intro z
    cases hz : decide (z = y) with
    | true => rw [if_pos (of_decide_eq_true hz)]; exact Int.le_refl 0
    | false =>
        rw [if_neg (of_decide_eq_false hz), int_sq_eq]
        exact int_mul_self_nonneg _
  omega

/-- Concrete Pythagorean verification (`(3, 4, 5)` triple at `n = 2`: `T_3(3/5) = -117/125`,
    `sin(3θ) = 44/125`, `(-117)^2 + 44^2 = 15625 = 125^2`). -/
theorem chebHom_pythagorean_345_n2 :
    (chebTHom 3 3 5) ^ 2 + (4 * chebUHom 2 3 5) ^ 2 = (5 ^ 3) ^ 2 :=
  chebHom_pythagorean 2 3 4 5 (by decide)

end ProtocolC.ChebyshevAndWalshFourierArith
