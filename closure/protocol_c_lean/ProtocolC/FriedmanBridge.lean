/-
Copyright (c) 2026 Hadwiger-Nelson Protocol C Formalization Team (PC-5).
Pure Lean 4 (`Init` only — zero Mathlib, zero `sorry`, zero `native_decide`).

Formal proofs of:
1. All Section 3 & Section 8.2 arithmetic, startup, hierarchy, and padding inequalities:
   - `A_ack_3`, `tower_strict_mono`, `tower_mono`, exact small values `tower 0..4`
   - `pow2_dominates_1024_sq`: `∀ u ≥ 32, 1024 * u^2 < 2^u`
   - `tower_quad_init`: `L ≤ tower 1000 → 1024 * L^2 < tower 1001` (plus exact `z_init L < tower 1001`)
   - `sentinel_godel_bound`: `L ≤ tower 1000 → 2^(8*L + 1) < tower 1002 ∧ tower 1002 < tower 1006`
   - `pr_rank_control_bound`: `max 20 (276 + 9) = 285 ∧ 285 < tower 4 ∧ 285 ≤ 2^(2^1000)`
   - `initial_vertex_quad_bound`: Proposition 3.3(2) initial Gallier vertex bound `≤ 8L^2 + 32L + 29`
   - `tower_conversion_lemma_8_2`: Lemma 8.2 tower conversion bound `E_r(c*(N+1)^d) ≤ tower (h + r + 2)`
   - `hierarchy_comparison_lemma_3_10`: Lemma 3.10 exact Ackermann comparison `2 * H_d t ≤ A_{max 1 d}(2t)`
   - `startup_padding_le_B5`: `d ≤ 2^(2^1000) → x ≤ tower 1006 → B_pad d x ≤ B_iter 5 1`
   - `startup_padding_lt_n4`: existence of a 4-letter block-bad word `w` with `B_pad d x < w.length`
     and `B_pad d x ≤ 14 + 5 * (w.length / 2)` (from `friedman_2001_n4_lower_bound`)
   - `guarded_tree_size_budget`: Theorem 3.11(2) guarded-tree size inequality
     `d + 2 + u + W_weight d * u + (scale d - 1) ≤ scale d * u`
2. Top-level Protocol C Master Bridge Theorems:
   - `rw_proof_implies_valid_tree3_seq_witness`: deduces `∃ u, HasValidTreeSeq 3 (u + 1) ∧ I_sat_arith u`
     (uses ONLY `friedman_2001_n4_lower_bound` + standard axioms)
   - `rw_proof_implies_witness_lt_TREE3`: deduces `∃ u, u < TREE3 ∧ I_sat_arith u`
     (uses ONLY `kruskal_tree_theorem_1960` + `friedman_2001_n4_lower_bound` + standard axioms)
-/

import ProtocolC.Tree3Def
import ProtocolC.PublishedAssumptions

namespace ProtocolC.FriedmanBridge

open ProtocolC.Tree3Def
open ProtocolC.PublishedAssumptions

/-- Induction from a lower bound `m` (pure `Init`, zero Mathlib). -/
private theorem le_ind {m : Nat} {P : Nat → Prop}
    (hbase : P m) (hstep : ∀ k, m ≤ k → P k → P (k + 1)) :
    ∀ n, m ≤ n → P n := by
  intro n hmn
  induction hmn with
  | refl => exact hbase
  | @step k hk ih => exact hstep k hk ih

/-! ### Part 1: Base-2 Exponential Tower `tower` and Basic Properties -/

/-- Base-2 exponential tower: `e_0 = 1`, `e_{k+1} = 2^(e_k)`. -/
def tower : Nat → Nat
  | 0 => 1
  | k + 1 => 2 ^ tower k

theorem tower_0 : tower 0 = 1 := rfl
theorem tower_1 : tower 1 = 2 := rfl
theorem tower_2 : tower 2 = 4 := rfl
theorem tower_3 : tower 3 = 16 := rfl
theorem tower_4 : tower 4 = 65536 := rfl
theorem tower_succ (k : Nat) : tower (k + 1) = 2 ^ tower k := rfl

theorem two_pow_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ 2 n]
    omega

theorem lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ 2 n]
    have hpos := two_pow_pos n
    omega

theorem two_pow_strict_mono {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction h with
  | refl =>
    rw [Nat.pow_succ 2 a]
    have hpos := two_pow_pos a
    omega
  | @step m _ ih =>
    rw [Nat.pow_succ 2 m]
    have hpos := two_pow_pos m
    omega

theorem two_pow_mono {a b : Nat} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (two_pow_strict_mono hlt)

theorem tower_pos (k : Nat) : 0 < tower k := by
  cases k with
  | zero => simp [tower]
  | succ k => exact two_pow_pos _

theorem tower_lt_succ (k : Nat) : tower k < tower (k + 1) := by
  rw [tower_succ]
  exact lt_two_pow (tower k)

theorem tower_strict_mono {a b : Nat} (h : a < b) : tower a < tower b := by
  induction h with
  | refl => exact tower_lt_succ a
  | @step m _ ih => exact Nat.lt_trans ih (tower_lt_succ m)

theorem tower_mono {a b : Nat} (h : a ≤ b) : tower a ≤ tower b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (tower_strict_mono hlt)

/-! ### Part 2: Connecting `tower` to Friedman's Ackermann Hierarchy `A_ack` -/

theorem A_ack_1 (t : Nat) : A_ack 1 t = 2 * t := rfl

theorem A_ack_2 (t : Nat) : A_ack 2 t = 2 ^ t := by
  change iter (A_ack 1) t 1 = 2 ^ t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [iter, A_ack_1, ih, Nat.pow_succ]
    omega

theorem A_ack_3 (t : Nat) : A_ack 3 t = tower t := by
  change iter (A_ack 2) t 1 = tower t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [iter, A_ack_2, ih, tower]

theorem iter_succ (f : Nat → Nat) (n x : Nat) : iter f (n + 1) x = f (iter f n x) := rfl
theorem iter_zero (f : Nat → Nat) (x : Nat) : iter f 0 x = x := rfl
theorem B_iter_succ (m x : Nat) : B_iter (m + 1) x = B_diag (B_iter m x) := rfl
theorem B_diag_eq (t : Nat) : B_diag t = A_ack t t := rfl
theorem A_ack_step (k t : Nat) : A_ack (k + 2) t = iter (A_ack (k + 1)) t 1 := rfl

theorem B_iter_1 : B_iter 1 1 = 2 := rfl
theorem B_iter_2 : B_iter 2 1 = 4 := rfl

theorem B_iter_3 : B_iter 3 1 = tower 65536 := by
  rw [B_iter_succ 2 1, B_iter_2, B_diag_eq 4, A_ack_step 2 4]
  rw [iter_succ, iter_succ, iter_succ, iter_succ, iter_zero]
  have s1 : A_ack 3 1 = 2 := by rw [A_ack_3, tower_1]
  have s2 : A_ack 3 2 = 4 := by rw [A_ack_3, tower_2]
  have s3 : A_ack 3 4 = 65536 := by rw [A_ack_3, tower_4]
  have s4 : A_ack 3 65536 = tower 65536 := A_ack_3 65536
  rw [s1, s2, s3, s4]

/-! ### Part 3: Section 3 Arithmetic, Initializer, Sentinel Gödel, and PR-Rank Bounds -/

/-- For every `u ≥ 32`, `1024 * u^2 < 2^u` (strict domination of quadratic initializer). -/
theorem pow2_dominates_1024_sq (u : Nat) (hu : 32 ≤ u) : 1024 * u ^ 2 < 2 ^ u := by
  refine le_ind (P := fun n => 1024 * n ^ 2 < 2 ^ n) ?_ ?_ u hu
  · decide
  · intro m hm ih
    have hsq : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by
      have h1 : (m + 1) ^ 2 = m * m + 2 * m + 1 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      have h2 : m ^ 2 = m * m := by simp [Nat.pow_succ, Nat.pow_zero]
      have h3 : 3 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
      omega
    have hmul : 1024 * (m + 1) ^ 2 ≤ 2 * (1024 * m ^ 2) := by
      have := Nat.mul_le_mul_left 1024 hsq
      omega
    rw [Nat.pow_succ 2 m]
    omega

/-- Parametric quadratic initializer cap: for any `k ≥ 4` and `L ≤ tower k`, `1024 * L^2 < tower (k + 1)`. -/
theorem tower_quad_init_gen (k L : Nat) (hk : 4 ≤ k) (hL : L ≤ tower k) :
    1024 * L ^ 2 < tower (k + 1) := by
  have hE32 : 32 ≤ tower k := by
    have h4 : tower 4 ≤ tower k := tower_mono hk
    rw [tower_4] at h4
    omega
  have hsq : L ^ 2 ≤ (tower k) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul hL hL
  have h1 : 1024 * L ^ 2 ≤ 1024 * (tower k) ^ 2 := Nat.mul_le_mul_left 1024 hsq
  have h2 : 1024 * (tower k) ^ 2 < 2 ^ tower k := pow2_dominates_1024_sq (tower k) hE32
  rw [tower_succ k]
  exact Nat.lt_of_le_of_lt h1 h2

/-- Manuscript Theorem 3.8(2): quadratic initializer cap `1024 * L^2 < tower 1001`. -/
theorem tower_quad_init (L : Nat) (hL : L ≤ tower 1000) :
    1024 * L ^ 2 < tower 1001 :=
  tower_quad_init_gen 1000 L (by decide) hL

/-- Exact Section 3.4 quadratic initializer `z(L) = 64 * (L + 163783684840000 + 64)^2`. -/
def z_init (L : Nat) : Nat :=
  64 * (L + 163783684840000 + 64) ^ 2

/-- Parametric `z_init` bound for any `k ≥ 5`. -/
theorem z_init_lt_tower_succ_gen (k L : Nat) (hk : 5 ≤ k) (hL : L ≤ tower k) :
    z_init L ≤ 1024 * (tower k) ^ 2 ∧ z_init L < tower (k + 1) := by
  have hconst_lt : 163783684840000 + 64 < tower k := by
    have h48 : 163783684840000 + 64 < 2 ^ 48 := by decide
    have h5 : 2 ^ 48 < tower 5 := by
      have h4_eq : 48 < tower 4 := by rw [tower_4]; decide
      exact Nat.lt_of_lt_of_eq (two_pow_strict_mono h4_eq) (tower_succ 4).symm
    exact Nat.lt_of_lt_of_le (Nat.lt_trans h48 h5) (tower_mono hk)
  have hsum : L + 163783684840000 + 64 ≤ 4 * tower k := by omega
  have hsq : (L + 163783684840000 + 64) ^ 2 ≤ (4 * tower k) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul hsum hsum
  have hmul : z_init L ≤ 1024 * (tower k) ^ 2 := by
    unfold z_init
    have h4sq : (4 * tower k) ^ 2 = 16 * (tower k) ^ 2 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      rw [Nat.mul_assoc 4, Nat.mul_left_comm (tower k) 4, ← Nat.mul_assoc 4 4]
    rw [h4sq] at hsq
    have := Nat.mul_le_mul_left 64 hsq
    omega
  exact ⟨hmul, Nat.lt_of_le_of_lt hmul (tower_quad_init_gen k (tower k) (by omega) (Nat.le_refl _))⟩

/-- Manuscript Theorem 3.8(2): `z_init L ≤ 1024 * (tower 1000)^2` and `z_init L < tower 1001`. -/
theorem z_init_lt_tower_1001 (L : Nat) (hL : L ≤ tower 1000) :
    z_init L ≤ 1024 * (tower 1000) ^ 2 ∧ z_init L < tower 1001 :=
  z_init_lt_tower_succ_gen 1000 L (by decide) hL

/-- Parametric sentinel Gödel bound for any `k ≥ 4`. -/
theorem sentinel_godel_bound_gen (k L : Nat) (hk : 4 ≤ k) (hL : L ≤ tower k) :
    2 ^ (8 * L + 1) < tower (k + 2) := by
  have hE1 : 1 ≤ tower k := tower_pos k
  have hlin : 8 * L + 1 < tower (k + 1) := by
    have h1 : 8 * L + 1 ≤ 1024 * (tower k) ^ 2 := by
      have hsq : tower k ≤ (tower k) ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        exact Nat.le_mul_of_pos_left _ hE1
      omega
    exact Nat.lt_of_le_of_lt h1 (tower_quad_init_gen k (tower k) hk (Nat.le_refl _))
  rw [tower_succ (k + 1)]
  exact two_pow_strict_mono hlin

/-- Manuscript Theorem 1.3 & Theorem 8.3: sentinel Gödel code bound `2^(8*L+1) < tower 1002 < tower 1006`. -/
theorem sentinel_godel_bound (L : Nat) (hL : L ≤ tower 1000) :
    2 ^ (8 * L + 1) < tower 1002 ∧ tower 1002 < tower 1006 :=
  ⟨sentinel_godel_bound_gen 1000 L (by decide) hL, tower_strict_mono (by decide)⟩

private theorem rank_285_le_double_exp (n : Nat) (hn : 9 ≤ n) : 285 ≤ 2 ^ (2 ^ n) := by
  have h1 : 285 ≤ 2 ^ 9 := by decide
  have h3 : 9 ≤ 2 ^ n := Nat.le_trans hn (Nat.le_of_lt (lt_two_pow n))
  exact Nat.le_trans h1 (two_pow_mono h3)

/-- Manuscript Proposition 3.9 & Theorem 8.4: PR-rank control bound `max 20 (276 + 9) = 285 < tower 4`. -/
theorem pr_rank_control_bound :
    max 20 (276 + 9) = 285 ∧ 285 < tower 4 ∧ 285 ≤ 2 ^ (2 ^ 1000) :=
  ⟨rfl, by rw [tower_4]; decide, rank_285_le_double_exp 1000 (by decide)⟩

/-- Manuscript Proposition 3.3(2): exact initial Gallier tree vertex bound `≤ 8L^2 + 32L + 29`. -/
theorem initial_vertex_quad_bound (L b h d : Nat) (hb : b ≤ L) (hh : h ≤ L) (hd : d ≤ L) :
    2 * ((h + 2) * (4 * b + 6) - 1 + 2 * d + 4) - 1 ≤ 8 * L ^ 2 + 32 * L + 29 := by
  have hprod : (h + 2) * (4 * b + 6) ≤ (L + 2) * (4 * L + 6) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hexp : (L + 2) * (4 * L + 6) = 4 * L ^ 2 + 14 * L + 12 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have : L * (4 * L) = 4 * (L * L) := by rw [Nat.mul_left_comm]
    omega
  have hge1 : 1 ≤ (h + 2) * (4 * b + 6) := by
    have : 2 * 6 ≤ (h + 2) * (4 * b + 6) := Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

/-- Iterated base-2 exponential `E_0(x) = x`, `E_{r+1}(x) = 2^(E_r(x))`. -/
def E_iter (r x : Nat) : Nat := iter (fun y => 2 ^ y) r x

/-- Helper for Lemma 8.2: for all `x ≥ 16`, `x^(x + 1) ≤ 2^(2^x)`. -/
private theorem pow_self_succ_le_double_exp (x : Nat) (hx : 16 ≤ x) :
    x ^ (x + 1) ≤ 2 ^ (2 ^ x) := by
  have h1 : x ^ (x + 1) ≤ (2 ^ x) ^ (x + 1) :=
    Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow x)) (x + 1)
  have h2 : (2 ^ x) ^ (x + 1) = 2 ^ (x * (x + 1)) := (Nat.pow_mul 2 x (x + 1)).symm
  have h3 : x * (x + 1) ≤ 2 ^ x := by
    refine le_ind (P := fun n => n * (n + 1) ≤ 2 ^ n) ?_ ?_ x hx
    · decide
    · intro m hm ih
      have hstep : (m + 1) * (m + 1 + 1) ≤ 2 * (m * (m + 1)) := by
        have hle : m + 1 + 1 ≤ 2 * m := by omega
        have hmul := Nat.mul_le_mul_left (m + 1) hle
        have hc1 : (m + 1) * (2 * m) = 2 * (m * (m + 1)) := by
          rw [Nat.mul_left_comm (m + 1) 2 m, Nat.mul_comm (m + 1) m]
        omega
      rw [Nat.pow_succ 2 m]
      omega
  exact Nat.le_trans h1 (h2 ▸ two_pow_mono h3)

/-- Manuscript Lemma 8.2: Tower conversion bound `E_r(c * (N + 1)^d) ≤ tower (h + r + 2)`. -/
theorem tower_conversion_lemma_8_2 (h c N d r : Nat)
    (hh : 3 ≤ h) (hc : c < tower h) (hN : N < tower h) (hd : d < tower h) :
    E_iter r (c * (N + 1) ^ d) ≤ tower (h + r + 2) := by
  induction r with
  | zero =>
    simp only [E_iter, iter, Nat.add_zero]
    have heh : 16 ≤ tower h := by
      have := tower_mono hh
      rw [tower_3] at this
      exact this
    have hpow : (N + 1) ^ d ≤ (tower h) ^ (tower h) := by
      have h1 : (N + 1) ^ d ≤ (tower h) ^ d := Nat.pow_le_pow_left (by omega) d
      have h2 : (tower h) ^ d ≤ (tower h) ^ (tower h) :=
        Nat.pow_le_pow_right (tower_pos h) (Nat.le_of_lt hd)
      exact Nat.le_trans h1 h2
    have hprod : c * (N + 1) ^ d ≤ (tower h) ^ (tower h + 1) := by
      have h1 := Nat.mul_le_mul (Nat.le_of_lt hc) hpow
      have h2 : tower h * (tower h) ^ (tower h) = (tower h) ^ (tower h + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    rw [tower_succ (h + 1), tower_succ h]
    exact Nat.le_trans hprod (pow_self_succ_le_double_exp (tower h) heh)
  | succ r ih =>
    have hstep : E_iter (r + 1) (c * (N + 1) ^ d) = 2 ^ E_iter r (c * (N + 1) ^ d) := rfl
    rw [hstep]
    have heq : h + (r + 1) + 2 = (h + r + 2) + 1 := by omega
    rw [heq, tower_succ]
    exact two_pow_mono ih

/-- Manuscript Theorem 8.3(iii): conservative subtotal `tower 27 < tower 1000`. -/
theorem subtotal_lt_tower_1000 : tower (5 + 20 + 2) < tower 1000 :=
  tower_strict_mono (by decide)

/-! ### Part 4: Exact Proof of Lemma 3.10 (Ackermann / Iteration Hierarchy Comparison) -/

/-- Padding iteration hierarchy `H_0(t) = t + 1`, `H_{j+1}(t) = H_j^t(t)` (Section 3.5). -/
def H_iter : Nat → Nat → Nat
  | 0, t => t + 1
  | j + 1, t => iter (H_iter j) t t

theorem iter_mono {f : Nat → Nat} (hf : ∀ a b, a ≤ b → f a ≤ f b) :
    ∀ n {a b}, a ≤ b → iter f n a ≤ iter f n b := by
  intro n
  induction n with
  | zero => intro a b hab; exact hab
  | succ n ih => intro a b hab; exact hf _ _ (ih hab)

theorem iter_add (f : Nat → Nat) (m n x : Nat) :
    iter f (m + n) x = iter f m (iter f n x) := by
  induction m with
  | zero =>
    simp [iter]
  | succ m ih =>
    have heq : (m + 1) + n = (m + n) + 1 := by omega
    rw [heq, iter_succ, ih, iter_succ]

/-- Fundamental properties of `A_ack k` for every `k ≥ 1`:
    1. `2 * x ≤ A_ack k x` for `x ≥ 1`,
    2. `A_ack k` is monotone in its argument. -/
theorem A_ack_props (k : Nat) (hk : 1 ≤ k) :
    (∀ x, 1 ≤ x → 2 * x ≤ A_ack k x) ∧
    (∀ a b, a ≤ b → A_ack k a ≤ A_ack k b) := by
  refine le_ind
    (P := fun j => (∀ x, 1 ≤ x → 2 * x ≤ A_ack j x) ∧ (∀ a b, a ≤ b → A_ack j a ≤ A_ack j b))
    ?_ ?_ k hk
  · constructor
    · intro x _; simp [A_ack_1]
    · intro a b hab; simp only [A_ack_1]; omega
  · intro m hm ih
    rcases ih with ⟨hge, _⟩
    have hge_all : ∀ y, 1 ≤ y → y ≤ A_ack m y := fun y hy => by
      have := hge y hy; omega
    have hiter_pos : ∀ n, 1 ≤ iter (A_ack m) n 1 := by
      intro n
      induction n with
      | zero => exact Nat.le_refl 1
      | succ n ihn =>
        rw [iter_succ]
        exact Nat.le_trans ihn (hge_all _ ihn)
    have hiter_double : ∀ n, 2 ^ n ≤ iter (A_ack m) n 1 := by
      intro n
      induction n with
      | zero => exact Nat.le_refl 1
      | succ n ihn =>
        rw [iter_succ, Nat.pow_succ 2 n]
        have hpos := hiter_pos n
        have h1 := hge _ hpos
        omega
    have h_eq : ∀ t, A_ack (m + 1) t = iter (A_ack m) t 1 := by
      intro t
      cases m with
      | zero => omega
      | succ m' => rfl
    constructor
    · intro x hx
      rw [h_eq x]
      have h2x : 2 * x ≤ 2 ^ x := by
        cases x with
        | zero => omega
        | succ x' =>
          have hlt := lt_two_pow x'
          rw [Nat.pow_succ 2 x']
          omega
      exact Nat.le_trans h2x (hiter_double x)
    · intro a b hab
      rw [h_eq a, h_eq b]
      induction hab with
      | refl => exact Nat.le_refl _
      | @step b' _ ihb =>
        rw [iter_succ]
        exact Nat.le_trans ihb (hge_all _ (hiter_pos b'))

theorem A_ack_ge_double {k x : Nat} (hk : 1 ≤ k) (hx : 1 ≤ x) : 2 * x ≤ A_ack k x :=
  (A_ack_props k hk).1 x hx

theorem A_ack_mono_arg {k a b : Nat} (hk : 1 ≤ k) (hab : a ≤ b) : A_ack k a ≤ A_ack k b :=
  (A_ack_props k hk).2 a b hab

theorem A_ack_mono_rank_step {k x : Nat} (hk : 1 ≤ k) (hx : 1 ≤ x) :
    A_ack k x ≤ A_ack (k + 1) x := by
  have h_eq : ∀ t, A_ack (k + 1) t = iter (A_ack k) t 1 := by
    intro t
    cases k with
    | zero => omega
    | succ k' => rfl
  rw [h_eq x]
  cases x with
  | zero => omega
  | succ x' =>
    rw [iter_succ]
    apply A_ack_mono_arg hk
    have h_ind : ∀ n, n + 1 ≤ iter (A_ack k) n 1 := by
      intro n
      induction n with
      | zero => exact Nat.le_refl 1
      | succ n ihn =>
        rw [iter_succ]
        have hpos : 1 ≤ iter (A_ack k) n 1 := by omega
        have h2 := A_ack_ge_double hk hpos
        omega
    exact h_ind x'

theorem A_ack_mono_rank {k₁ k₂ x : Nat} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) (hx : 1 ≤ x) :
    A_ack k₁ x ≤ A_ack k₂ x := by
  induction hk with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    exact Nat.le_trans ih (A_ack_mono_rank_step (Nat.le_trans hk₁ hm) hx)

/-- Manuscript Lemma 3.10 (Part 1): exact comparison `2 * H_iter d t ≤ A_ack (max 1 d) (2 * t)`. -/
theorem hierarchy_comparison_lemma_3_10 (d : Nat) :
    ∀ t : Nat, 1 ≤ t → 2 * H_iter d t ≤ A_ack (max 1 d) (2 * t) := by
  induction d with
  | zero =>
    intro t _
    simp only [H_iter, Nat.max_eq_left (Nat.zero_le 1), A_ack_1]
    omega
  | succ d ih =>
    cases d with
    | zero =>
      intro t _
      have hH1 : ∀ n x, iter (H_iter 0) n x = x + n := by
        intro n
        induction n with
        | zero => intro x; simp [iter]
        | succ n ihn =>
          intro x
          rw [iter_succ, ihn]
          simp only [H_iter]
          omega
      have h1 : H_iter 1 t = 2 * t := by
        change iter (H_iter 0) t t = 2 * t
        rw [hH1]
        omega
      rw [h1]
      simp only [Nat.max_self, A_ack_1]
      omega
    | succ d' =>
      intro t ht
      let k := d' + 1
      have hk : 1 ≤ k := by omega
      have hmax_k : max 1 k = k := by omega
      have hmax_k1 : max 1 (k + 1) = k + 1 := by omega
      rw [hmax_k] at ih
      rw [hmax_k1]
      have hiter_cmp : ∀ j u, 1 ≤ u → 2 * iter (H_iter k) j u ≤ iter (A_ack k) j (2 * u) := by
        intro j
        induction j with
        | zero => intro u _; simp [iter]
        | succ j ihj =>
          intro u hu
          have hpos_j : 1 ≤ iter (H_iter k) j u := by
            have hH_ge : ∀ m v, v ≤ H_iter m v := by
              intro m
              induction m with
              | zero => intro v; simp [H_iter]
              | succ m ihm =>
                intro v
                change v ≤ iter (H_iter m) v v
                have hstep : ∀ n w, w ≤ iter (H_iter m) n w := by
                  intro n
                  induction n with
                  | zero => intro w; exact Nat.le_refl w
                  | succ n ihn => intro w; exact Nat.le_trans (ihn w) (ihm _)
                exact hstep v v
            have hstep : ∀ n w, w ≤ iter (H_iter k) n w := by
              intro n
              induction n with
              | zero => intro w; exact Nat.le_refl w
              | succ n ihn => intro w; exact Nat.le_trans (ihn w) (hH_ge k _)
            exact Nat.le_trans hu (hstep j u)
          rw [iter_succ, iter_succ]
          have h1 := ih (iter (H_iter k) j u) hpos_j
          have h2 := A_ack_mono_arg hk (ihj u hu)
          exact Nat.le_trans h1 h2
      have hstep1 : 2 * H_iter (k + 1) t ≤ iter (A_ack k) t (2 * t) := hiter_cmp t t ht
      have h2t : 2 * t ≤ iter (A_ack k) t 1 := by
        have h_eq : iter (A_ack k) t 1 = A_ack (k + 1) t := (A_ack_step d' t).symm
        rw [h_eq]
        exact A_ack_ge_double (by omega) ht
      have hstep2 : iter (A_ack k) t (2 * t) ≤ iter (A_ack k) t (iter (A_ack k) t 1) :=
        iter_mono (fun a b hab => A_ack_mono_arg hk hab) t h2t
      have hstep3 : iter (A_ack k) t (iter (A_ack k) t 1) = A_ack (k + 1) (2 * t) := by
        rw [← iter_add]
        have h2 : t + t = 2 * t := by omega
        rw [h2]
        exact (A_ack_step d' (2 * t)).symm
      exact Nat.le_trans hstep1 (hstep3 ▸ hstep2)

/-- Quadratic padding scale `scale(d) = 2*d^2 + 10*d + 24` (Manuscript Lemma 3.10 & Theorem 3.11). -/
def scale (d : Nat) : Nat := 2 * d ^ 2 + 10 * d + 24

/-- Guarded-tree weight `W(d) = d*(d+3)/2` (Manuscript Theorem 3.11). -/
def W_weight (d : Nat) : Nat := d * (d + 3) / 2

/-- Startup padding position `B_pad(d, x) = scale(d) * H_d(max(2, x))` (Manuscript Theorem 3.11). -/
def B_pad (d x : Nat) : Nat := scale d * H_iter d (max 2 x)

/-- Manuscript Theorem 3.11(2): Guarded-tree vertex budget inequality
    `d + 2 + u + W(d)*u + (scale(d) - 1) ≤ scale(d) * u` for all `d ≥ 1`, `u ≥ 2`. -/
theorem guarded_tree_size_budget (d u : Nat) (hd : 1 ≤ d) (hu : 2 ≤ u) :
    d + 2 + u + W_weight d * u + (scale d - 1) ≤ scale d * u := by
  have h2W : 2 * W_weight d ≤ d * (d + 3) := Nat.mul_div_le (d * (d + 3)) 2
  have hd_sq : d * (d + 3) = d ^ 2 + 3 * d := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add]
    omega
  have hW_bound : 2 * W_weight d + d + 3 ≤ scale d := by
    unfold scale
    omega
  have hdiff : W_weight d + 1 ≤ scale d := by omega
  have hmul_u : (scale d - (W_weight d + 1)) * 2 ≤ (scale d - (W_weight d + 1)) * u :=
    Nat.mul_le_mul_left _ hu
  have h_expand : (scale d - (W_weight d + 1)) * u + (W_weight d + 1) * u = scale d * u := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hdiff]
  have h_lhs : d + 2 + u + W_weight d * u + (scale d - 1) =
      d + 1 + scale d + (W_weight d + 1) * u := by
    have hsc_pos : 1 ≤ scale d := by unfold scale; omega
    have : (W_weight d + 1) * u = W_weight d * u + u := by rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [h_lhs]
  have h_core : d + 1 + scale d ≤ (scale d - (W_weight d + 1)) * 2 := by
    omega
  omega

/-- Parametric helper: for `k ≥ 1`, `2 * tower k ≤ tower (k + 1)`. -/
private theorem two_mul_tower_le_succ (k : Nat) (hk : 1 ≤ k) :
    2 * tower k ≤ tower (k + 1) := by
  have hge2 : 2 ≤ tower k := by
    have := tower_mono hk
    rw [tower_1] at this
    exact this
  rw [tower_succ k]
  have hlt := lt_two_pow (tower k - 1)
  have hpow : 2 ^ tower k = 2 * 2 ^ (tower k - 1) := by
    have heq : tower k = (tower k - 1) + 1 := by omega
    calc 2 ^ tower k = 2 ^ ((tower k - 1) + 1) := congrArg (2 ^ ·) heq
      _ = 2 ^ (tower k - 1) * 2 := Nat.pow_succ 2 (tower k - 1)
      _ = 2 * 2 ^ (tower k - 1) := Nat.mul_comm _ _
  omega

private theorem double_exp_lt_tower_6 (n d : Nat) (hn : n < tower 4) (hd : d ≤ 2 ^ (2 ^ n)) :
    d < tower 6 := by
  have h2_n : 2 ^ n < tower 5 :=
    Nat.lt_of_lt_of_eq (two_pow_strict_mono hn) (tower_succ 4).symm
  exact Nat.lt_of_le_of_lt hd (Nat.lt_of_lt_of_eq (two_pow_strict_mono h2_n) (tower_succ 5).symm)

/-- Helper: `2^(2^1000) < tower 6 < tower 65536` and `2 * max 2 x < tower 65536`. -/
theorem rank_and_seed_lt_M (d x : Nat) (hd : d ≤ 2 ^ (2 ^ 1000)) (hx : x ≤ tower 1006) :
    d < B_iter 3 1 ∧ 2 * max 2 x < B_iter 3 1 := by
  rw [B_iter_3]
  have hd_lt_M : d < tower 65536 :=
    Nat.lt_trans (double_exp_lt_tower_6 1000 d (by rw [tower_4]; decide) hd)
      (tower_strict_mono (by decide))
  have hx_lt_M : 2 * max 2 x < tower 65536 := by
    have hge2 : 2 ≤ tower 1006 := by
      have := tower_mono (a := 1) (b := 1006) (by decide)
      rw [tower_1] at this
      exact this
    have hmx : max 2 x ≤ tower 1006 := Nat.max_le.mpr ⟨hge2, hx⟩
    have h2mx : 2 * max 2 x ≤ tower 1007 :=
      Nat.le_trans (Nat.mul_le_mul_left 2 hmx) (two_mul_tower_le_succ 1006 (by decide))
    exact Nat.lt_of_le_of_lt h2mx (tower_strict_mono (by decide))
  exact ⟨hd_lt_M, hx_lt_M⟩

/-- Parametric helper for Lemma 3.10(2): given `d < M`, `2 * max 2 x < M`, `16 ≤ M`,
    `B_pad d x ≤ A_ack (A_ack M M) (A_ack M M)`. -/
private theorem B_pad_le_double_diag (d x M : Nat)
    (hM_ge16 : 16 ≤ M) (hd_lt_M : d < M) (hx_lt_M : 2 * max 2 x < M) :
    B_pad d x ≤ A_ack (A_ack M M) (A_ack M M) := by
  let Z := A_ack M M
  have hscale_le_Z : scale d ≤ Z := by
    have hdM : d ≤ M := Nat.le_of_lt hd_lt_M
    have hsc_le_4M2 : scale d ≤ 4 * M ^ 2 := by
      unfold scale
      have hsq : d ^ 2 ≤ M ^ 2 := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        exact Nat.mul_le_mul hdM hdM
      have hM2 : 10 * M + 24 ≤ 2 * M ^ 2 := by
        have h16M : 16 * M ≤ M * M := Nat.mul_le_mul_right M hM_ge16
        have hMsq : M ^ 2 = M * M := by simp [Nat.pow_succ, Nat.pow_zero]
        omega
      omega
    have h4M2_le_2M : 4 * M ^ 2 ≤ 2 ^ M := by
      refine le_ind (P := fun u => 4 * u ^ 2 ≤ 2 ^ u) ?_ ?_ M hM_ge16
      · decide
      · intro m hm ih
        have hsq : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by
          have h1 : (m + 1) ^ 2 = m * m + 2 * m + 1 := by
            simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
          have h2 : m ^ 2 = m * m := by simp [Nat.pow_succ, Nat.pow_zero]
          have h3 : 3 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
          omega
        have hmul : 4 * (m + 1) ^ 2 ≤ 2 * (4 * m ^ 2) := by
          have := Nat.mul_le_mul_left 4 hsq; omega
        rw [Nat.pow_succ 2 m]
        omega
    have h2M_le_Z : 2 ^ M ≤ Z := by
      change 2 ^ M ≤ A_ack M M
      rw [← A_ack_2 M]
      exact A_ack_mono_rank (by omega) (by omega) (by omega)
    exact Nat.le_trans hsc_le_4M2 (Nat.le_trans h4M2_le_2M h2M_le_Z)
  have hH_le_Z : H_iter d (max 2 x) ≤ Z := by
    have hcmp := hierarchy_comparison_lemma_3_10 d (max 2 x) (by omega)
    have hmax_le_M : max 1 d ≤ M := by omega
    have h1 : A_ack (max 1 d) (2 * max 2 x) ≤ A_ack M (2 * max 2 x) :=
      A_ack_mono_rank (by omega) hmax_le_M (by omega)
    have h2 : A_ack M (2 * max 2 x) ≤ A_ack M M :=
      A_ack_mono_arg (by omega) (Nat.le_of_lt hx_lt_M)
    have h3 : 2 * H_iter d (max 2 x) ≤ Z := Nat.le_trans hcmp (Nat.le_trans h1 h2)
    omega
  have hZ_ge16 : 16 ≤ Z := by
    have h1 : 2 * M ≤ A_ack M M := A_ack_ge_double (by omega) (by omega)
    change 16 ≤ A_ack M M
    omega
  have hprod : B_pad d x ≤ Z ^ 2 := by
    unfold B_pad
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul hscale_le_Z hH_le_Z
  have hZ2_le_2Z : Z ^ 2 ≤ 2 ^ Z := by
    refine le_ind (P := fun u => u ^ 2 ≤ 2 ^ u) ?_ ?_ Z hZ_ge16
    · decide
    · intro m hm ih
      have hsq : (m + 1) ^ 2 ≤ 2 * m ^ 2 := by
        have h1 : (m + 1) ^ 2 = m * m + 2 * m + 1 := by
          simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have h2 : m ^ 2 = m * m := by simp [Nat.pow_succ, Nat.pow_zero]
        have h3 : 3 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
        omega
      rw [Nat.pow_succ 2 m]
      omega
  have h2Z_le_AZ : 2 ^ Z ≤ A_ack Z Z := by
    rw [← A_ack_2 Z]
    exact A_ack_mono_rank (by omega) (by omega) (by omega)
  exact Nat.le_trans hprod (Nat.le_trans hZ2_le_2Z h2Z_le_AZ)

/-- Manuscript Lemma 3.10 (Part 2):
    For all `d ≤ 2^(2^1000)` and `x ≤ tower 1006`, `B_pad d x ≤ B_iter 5 1`. -/
theorem startup_padding_le_B5 (d x : Nat) (hd : d ≤ 2 ^ (2 ^ 1000)) (hx : x ≤ tower 1006) :
    B_pad d x ≤ B_iter 5 1 := by
  obtain ⟨hd_lt_M, hx_lt_M⟩ := rank_and_seed_lt_M d x hd hx
  have hM_ge16 : 16 ≤ B_iter 3 1 := by
    rw [B_iter_3]
    have := tower_mono (a := 3) (b := 65536) (by decide)
    rw [tower_3] at this
    exact this
  have hB5 : B_iter 5 1 = A_ack (A_ack (B_iter 3 1) (B_iter 3 1)) (A_ack (B_iter 3 1) (B_iter 3 1)) := by
    rw [B_iter_succ 4 1, B_diag_eq, B_iter_succ 3 1, B_diag_eq]
  rw [hB5]
  exact B_pad_le_double_diag d x (B_iter 3 1) hM_ge16 hd_lt_M hx_lt_M

private theorem lt_comb_prefix_len {k n : Nat} (h : k < n) : k ≤ 14 + 5 * (n / 2) := by
  have hdiv := Nat.div_add_mod n 2
  have hmod := Nat.mod_lt n (by decide : 0 < 2)
  omega

/-- Manuscript Lemma 3.10 + Theorem 3.11(1) via Published Theorem `friedman_2001_n4_lower_bound`:
    For every `d ≤ 2^(2^1000)` and `x ≤ tower 1006`, there exists a 4-letter block-bad word `w`
    with `B_pad d x < w.length` and `B_pad d x ≤ 14 + 5 * (w.length / 2)`. -/
theorem startup_padding_lt_n4 (d x : Nat) (hd : d ≤ 2 ^ (2 ^ 1000)) (hx : x ≤ tower 1006) :
    ∃ w : List (Fin 4), IsBlockBadWord 4 w ∧
      B_pad d x < w.length ∧ B_pad d x ≤ 14 + 5 * (w.length / 2) := by
  obtain ⟨w, hbad, hlen⟩ := friedman_2001_n4_lower_bound
  have hle : B_pad d x ≤ B_iter 5 1 := startup_padding_le_B5 d x hd hx
  have hlt : B_pad d x < w.length := Nat.lt_of_le_of_lt hle hlen
  exact ⟨w, hbad, hlt, lt_comb_prefix_len hlt⟩

/-! ### Part 5: Top-Level Protocol C Master Bridge Theorem -/

/--
Abstract target-calculus and endpoint interface matching Section 1 (`A1`) & Section 2 (`A2`).
Zero custom axioms — instantiated directly by the project's formal `RWProof` / `A1Decoder` modules.
-/
structure RWProofSystem where
  /-- Type of target-calculus (`tree3_rw_bar`) derivations. -/
  RWProof : Type
  /-- Type of target-calculus sentences. -/
  Sentence : Type
  /-- The pinned 12,934-character `Σ⁰₁` direct-witness sentence `∃ u I(u)`. -/
  exists_u_I : Sentence
  /-- Semantic arithmetic satisfaction predicate `ℕ ⊨ I(u)`. -/
  I_sat_arith : Nat → Prop
  /-- Closedness + `replay()` validity predicate. -/
  isClosed : RWProof → Prop
  /-- Natural-order `Π¹₂-BI` domain predicate `check_domain` (Definition 2.3). -/
  checkDomain : RWProof → Prop
  /-- Derivation conclusion predicate. -/
  proves : RWProof → Sentence → Prop
  /-- Canonical unshared ASCII stream length `|replay(p)|`. -/
  asciiLength : RWProof → Nat

/--
Abstract representation of a bad sequence of nonempty unlabelled rooted trees
(i.e. 1-labeled trees `LTree 1`) bounded in size by a PR majorant of rank `d` and seed `x`.
-/
structure PRBoundedBadTreeSeq (d x : Nat) where
  /-- Length `m` of the bad unlabelled tree sequence. -/
  len : Nat
  /-- Nonempty sequence (`m ≥ 1`). -/
  len_pos : 0 < len
  /-- The underlying sequence of unlabelled (`1`-labeled) rooted trees. -/
  trees : List (LTree 1)
  /-- Exact length match. -/
  trees_len : trees.length = len
  /-- Badness: no earlier tree embeds inf-preservingly into a later tree. -/
  is_bad : ∀ (i j : Nat) (hi : i < trees.length) (hj : j < trees.length),
    i < j → ¬ Embed (trees[i]'hi) (trees[j]'hj)
  /-- PR majorant growth bound on vertex counts at each step `i` (`|T_i| ≤ H_d(max(2, max x (i + 1)))`). -/
  size_bound : ∀ (i : Nat) (hi : i < trees.length),
    (trees[i]'hi).size ≤ H_iter d (max 2 (max x (i + 1)))

/--
Project Contract A (Sections 2 & 3.1–3.4: A2 Controlled Descent & Rank-28 Lifetime Control).
Given any closed `checkDomain` `RWProof` of `exists_u_I` of length `L ≤ tower 1000`,
the `H₀ → H₁ → H₂` Buchholz/Gallier extractor produces a true witness `u` satisfying `I_sat_arith u`
and a PR-bounded bad sequence of unlabelled Gallier ordinal trees of rank `d ≤ 2^(2^1000)`,
seed `x ≤ tower 1006` (specifically `x = z_init L < tower 1001 < tower 1006`), and length `m > u`.
-/
def A2ControlledDescentContract (sys : RWProofSystem) : Prop :=
  ∀ p : sys.RWProof,
    sys.isClosed p →
    sys.checkDomain p →
    sys.proves p sys.exists_u_I →
    sys.asciiLength p ≤ tower 1000 →
    ∃ (u d x : Nat) (seq : PRBoundedBadTreeSeq d x),
      sys.I_sat_arith u ∧
      d ≤ 2 ^ (2 ^ 1000) ∧
      x ≤ tower 1006 ∧
      u < seq.len

/--
Project Contract B (Section 3.5: 14-Starter + 5-Comb Startup & All-1 Guarded-Tree Padding).
Given any 4-letter block-bad word `w` whose comb-prefix length `14 + 5 * (w.length / 2)`
covers the startup threshold `B_pad d x`, and any PR-bounded bad sequence `seq` of unlabelled
trees of rank `d` and seed `x`, appending the all-1 guarded trees yields a valid 3-labeled
Kruskal sequence `ts : List (LTree 3)` of length at least `seq.len`.

*Protocol C Clause 3 Note:* Because the comb-startup sketch originated in FOM #272 (an unreviewed
mailing-list post, subsequently corrected in this project for FOM #272 Lemmas 1/3/4), it is
EXPLICITLY exposed here as a theorem hypothesis rather than declared as a published-theorem axiom.
-/
def CombStartupAndPaddingContract : Prop :=
  ∀ (d x : Nat) (w : List (Fin 4)) (seq : PRBoundedBadTreeSeq d x),
    IsBlockBadWord 4 w →
    B_pad d x ≤ 14 + 5 * (w.length / 2) →
    ∃ ts : List (LTree 3), IsValidTreeSeq 3 ts ∧ seq.len ≤ ts.length

/--
**Protocol C Master Bridge Theorem (Kruskal-Sequence Form — ZERO Kruskal Axiom).**
Given any closed `checkDomain` `RWProof` `p` of `exists_u_I` with `asciiLength p ≤ tower 1000`,
under the project contracts `A2ControlledDescentContract` and `CombStartupAndPaddingContract`
and the single peer-reviewed published theorem `friedman_2001_n4_lower_bound`, there exists
a witness `u : Nat` such that `I_sat_arith u` holds and there exists a valid 3-labeled Kruskal
tree sequence of length `u + 1` (i.e., `HasValidTreeSeq 3 (u + 1)`).
-/
theorem rw_proof_implies_valid_tree3_seq_witness
    (sys : RWProofSystem)
    (hA2 : A2ControlledDescentContract sys)
    (hPad : CombStartupAndPaddingContract)
    (p : sys.RWProof)
    (hClosed : sys.isClosed p)
    (hDom : sys.checkDomain p)
    (hProves : sys.proves p sys.exists_u_I)
    (hLen : sys.asciiLength p ≤ tower 1000) :
    ∃ u : Nat, HasValidTreeSeq 3 (u + 1) ∧ sys.I_sat_arith u := by
  obtain ⟨u, d, x, seq, hI, hd, hx, hu_lt⟩ := hA2 p hClosed hDom hProves hLen
  obtain ⟨w, hbad, _, hpad_le⟩ := startup_padding_lt_n4 d x hd hx
  obtain ⟨ts, hvalid, hts_len⟩ := hPad d x w seq hbad hpad_le
  have hhas : HasValidTreeSeq 3 ts.length := ⟨ts, hvalid, rfl⟩
  exact ⟨u, hhas.mono (Nat.le_trans (Nat.succ_le_of_lt hu_lt) hts_len), hI⟩

/--
**Protocol C Master Bridge Theorem (`u < TREE3` Form).**
Given any closed `checkDomain` `RWProof` `p` of `exists_u_I` with `asciiLength p ≤ tower 1000`,
under the project contracts `A2ControlledDescentContract` and `CombStartupAndPaddingContract`
and ONLY the two faithful peer-reviewed published theorems (`kruskal_tree_theorem_1960` and
`friedman_2001_n4_lower_bound`), there exists a true witness `u < TREE3` satisfying `I_sat_arith u`.
-/
theorem rw_proof_implies_witness_lt_TREE3
    (sys : RWProofSystem)
    (hA2 : A2ControlledDescentContract sys)
    (hPad : CombStartupAndPaddingContract)
    (p : sys.RWProof)
    (hClosed : sys.isClosed p)
    (hDom : sys.checkDomain p)
    (hProves : sys.proves p sys.exists_u_I)
    (hLen : sys.asciiLength p ≤ tower 1000) :
    ∃ u : Nat, u < TREE3 ∧ sys.I_sat_arith u := by
  obtain ⟨u, hseq, hI⟩ :=
    rw_proof_implies_valid_tree3_seq_witness sys hA2 hPad p hClosed hDom hProves hLen
  exact ⟨u, (lt_TREE_iff 3 u).mpr hseq, hI⟩

end ProtocolC.FriedmanBridge
