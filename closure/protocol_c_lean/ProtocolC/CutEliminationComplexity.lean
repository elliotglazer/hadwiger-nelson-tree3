import ProtocolC.CalculusConversion

/-!
# Protocol C — Cut-Elimination Complexity & Grzegorczyk–Ackermann Hierarchy

Pure constructive Lean 4 (`Init` + `ProtocolC.CalculusConversion` only — zero Mathlib,
zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms, zero `Classical.choice`)
formalization of:

1. **Complete `tower` & `iterExp` Absorption Algebra** (`Section 2` / `Lemma 8.2`):
   - `iterExp_zero`, `iterExp_succ`, `iterExp_add`, `iterExp_mono_right`, `iterExp_mono_left`,
     `iterExp_tower`
   - `tower_mono`, `tower_strictMono`, `add_le_pow2_max`, `mul_le_pow2_add`,
     `pow_le_tower_add_two`, `poly_le_tower_add_two`
2. **Gentzen–Tait Cut-Rank Reduction Complexity** (`Theorems 2.1–2.2`):
   - Abstract proof-complexity measure `ProofMeasure := (height, cutRank)` with single-step
     reduction `reduceRank (h, r + 1) = (2 ^ h, r)` and full cut-elimination `elimAllCuts h r`
   - `reduceRank_iter`, `elimAllCuts_eq_iterExp`, `elimAllCuts_mono`,
     `elimAllCuts_tower_bound`, and `hadwiger_cut_elim_headroom`
     (`h ≤ tower 5 → r ≤ 20 → elimAllCuts h r ≤ tower 25 ∧ tower 25 < tower 1000`)
3. **Grzegorczyk–Ackermann Fast-Growing Hierarchy (`ackA k n`)** matching Friedman (2001)
   and `ProtocolC.FriedmanBridge` / `ProtocolC.ThreeLetterCombBridge`:
   - Exact characterizations: `ackA 0 n = n + 1`, `ackA 1 n = 2 * n`, `ackA 2 n = 2 ^ n`,
     `ackA 3 n = tower n`
   - Monotonicity in both arguments (`ackA_strictMono_right`, `ackA_mono_right`,
     `ackA_mono_left`, `ackA_gt_arg`) and strict separation `ackA 3 n < ackA 4 n` (`n ≥ 3`)
   - `tower_le_ackA3` and `tower_1000_lt_A_7198_158386`
     (`tower 1000 < ackA 3 1002 < ackA 3 1005 < ackA 4 1005 ≤ ackA 7198 158386`).
-/

namespace ProtocolC.CutEliminationComplexity

open ProtocolC.CalculusConversion

/-! ## Section 1: Complete `tower` & `iterExp` Absorption Algebra -/

/-- Exact base step of iterated base-2 exponentiation. -/
theorem iterExp_zero (n : Nat) : iterExp 0 n = n := rfl

/-- Exact successor step of iterated base-2 exponentiation. -/
theorem iterExp_succ (r n : Nat) : iterExp (r + 1) n = 2 ^ iterExp r n := rfl

/-- Right-step identity: applying `2 ^ ·` first equals adding one outer layer. -/
theorem iterExp_succ_right (r n : Nat) : iterExp r (2 ^ n) = iterExp (r + 1) n := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [iterExp, ih]

/-- Composition law for iterated base-2 exponentiation:
    `iterExp a (iterExp b n) = iterExp (a + b) n`. -/
theorem iterExp_add (a b n : Nat) : iterExp a (iterExp b n) = iterExp (a + b) n := by
  induction a with
  | zero => simp [iterExp]
  | succ a ih =>
    simp only [iterExp, ih, Nat.succ_add]

/-- Single step strictly grows: `n < 2 ^ n` implies `iterExp r n < iterExp (r + 1) n`. -/
theorem iterExp_lt_succ (r n : Nat) : iterExp r n < iterExp (r + 1) n := by
  rw [iterExp_succ]
  exact lt_two_pow_self (iterExp r n)

/-- Strict monotonicity of `iterExp` in the iteration count `r`. -/
theorem iterExp_strictMono_left {r₁ r₂ : Nat} (n : Nat) (h : r₁ < r₂) :
    iterExp r₁ n < iterExp r₂ n := by
  induction h with
  | refl => exact iterExp_lt_succ r₁ n
  | step _ ih => exact Nat.lt_trans ih (iterExp_lt_succ _ n)

/-- Monotonicity of `iterExp` in the iteration count `r`. -/
theorem iterExp_mono_left {r₁ r₂ : Nat} (n : Nat) (h : r₁ ≤ r₂) :
    iterExp r₁ n ≤ iterExp r₂ n := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (iterExp_strictMono_left n hlt)

/-- Monotonicity of `iterExp` in both arguments simultaneously. -/
theorem iterExp_mono_both {r₁ r₂ a b : Nat} (hr : r₁ ≤ r₂) (hab : a ≤ b) :
    iterExp r₁ a ≤ iterExp r₂ b :=
  Nat.le_trans (iterExp_mono r₁ hab) (iterExp_mono_left b hr)

/-- Re-exported exact bridge: `iterExp r (tower k) = tower (k + r)`. -/
theorem iterExp_tower_eq (r k : Nat) : iterExp r (tower k) = tower (k + r) :=
  iterExp_tower r k

/-- Addition absorbed into base-2 exponentiation: `a + b ≤ 2 ^ (max a b + 1)`. -/
theorem add_le_pow2_max (a b : Nat) : a + b ≤ 2 ^ (max a b + 1) := by
  have hle : a + b ≤ 2 * max a b := by omega
  have hpow : max a b ≤ 2 ^ max a b := Nat.le_of_lt (lt_two_pow_self (max a b))
  have h2 : 2 * max a b ≤ 2 * 2 ^ max a b := Nat.mul_le_mul_left 2 hpow
  have hsucc : 2 ^ (max a b + 1) = 2 * 2 ^ max a b := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hsucc]
  exact Nat.le_trans hle h2

/-- Multiplication absorbed strictly into base-2 exponentiation: `a * b < 2 ^ (a + b)`. -/
theorem mul_lt_pow2_add (a b : Nat) : a * b < 2 ^ (a + b) := by
  have ha : a < 2 ^ a := lt_two_pow_self a
  have hb : b < 2 ^ b := lt_two_pow_self b
  have hprod : a * b < 2 ^ a * 2 ^ b := Nat.mul_lt_mul'' ha hb
  rw [← Nat.pow_add] at hprod
  exact hprod

/-- Multiplication absorbed into base-2 exponentiation: `a * b ≤ 2 ^ (a + b)`. -/
theorem mul_le_pow2_add (a b : Nat) : a * b ≤ 2 ^ (a + b) :=
  Nat.le_of_lt (mul_lt_pow2_add a b)

/-- Helper: `2 * x ≤ 2 ^ x` for all `x ≥ 2`. -/
theorem two_mul_le_pow2_of_ge_two {x : Nat} (hx : 2 ≤ x) : 2 * x ≤ 2 ^ x := by
  induction x with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 2
    · have hk1 : k = 1 := by omega
      subst hk1; decide
    · have hih := ih (by omega)
      have hpos : 2 ≤ 2 ^ k := by
        have h1 : 1 ≤ k := by omega
        exact Nat.pow_le_pow_right (by decide : 0 < 2) h1
      rw [Nat.pow_succ]
      omega

/-- **Tower Power Absorption (`pow_le_tower_add_two`)**:
    For all `k ≥ 2` and `p ≤ tower k`, `(tower k) ^ p ≤ tower (k + 2)`. -/
theorem pow_le_tower_add_two {k p : Nat} (hk : 2 ≤ k) (hp : p ≤ tower k) :
    (tower k) ^ p ≤ tower (k + 2) := by
  cases k with
  | zero => omega
  | succ m =>
    have hm : 1 ≤ m := by omega
    have htm_ge2 : 2 ≤ tower m := by
      have := tower_mono hm
      simpa [tower_one] using this
    have htk : tower (m + 1) = 2 ^ tower m := rfl
    have htk2 : tower (m + 1 + 2) = 2 ^ (2 ^ (2 ^ tower m)) := rfl
    rw [htk, htk2, ← Nat.pow_mul]
    rw [htk] at hp
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    have htm_le : tower m ≤ 2 ^ tower m := Nat.le_of_lt (lt_two_pow_self (tower m))
    have h1 : tower m * p ≤ 2 ^ tower m * 2 ^ tower m := Nat.mul_le_mul htm_le hp
    have h2 : 2 ^ tower m * 2 ^ tower m = 2 ^ (2 * tower m) := by
      rw [← Nat.pow_add, Nat.two_mul]
    have h3 : 2 * tower m ≤ 2 ^ tower m := two_mul_le_pow2_of_ge_two htm_ge2
    have h4 : 2 ^ (2 * tower m) ≤ 2 ^ (2 ^ tower m) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) h3
    omega

/-- **Polynomial Absorption into `tower (k + 2)` (`poly_le_tower_succ`)**:
    For all `k ≥ 2` and `a, b, d < tower k`, `a * (tower k) ^ d + b ≤ tower (k + 2)`. -/
theorem poly_le_tower_succ {k a b d : Nat} (hk : 2 ≤ k)
    (ha : a < tower k) (hb : b < tower k) (hd : d < tower k) :
    a * (tower k) ^ d + b ≤ tower (k + 2) := by
  have htk_ge4 : 4 ≤ tower k := by
    have := tower_mono hk
    simpa [tower_two] using this
  cases d with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one]
    have hsum : a + b ≤ tower k * tower k := by
      have h2t : 2 * tower k ≤ tower k * tower k := Nat.mul_le_mul_right (tower k) (by omega)
      omega
    have hsq : tower k * tower k = (tower k) ^ 2 := (Nat.pow_two (tower k)).symm
    have h2le : 2 ≤ tower k := by omega
    exact Nat.le_trans hsum (hsq ▸ pow_le_tower_add_two hk h2le)
  | succ d' =>
    have hpow_ge : tower k ≤ (tower k) ^ (d' + 1) := by
      have hpos : 1 ≤ (tower k) ^ d' := Nat.pow_pos (by omega)
      rw [Nat.pow_succ]
      calc tower k = 1 * tower k := (Nat.one_mul _).symm
        _ ≤ (tower k) ^ d' * tower k := Nat.mul_le_mul_right _ hpos
    have hle1 : a * (tower k) ^ (d' + 1) + b ≤ (a + 1) * (tower k) ^ (d' + 1) := by
      rw [Nat.add_one_mul]
      omega
    have ha1 : a + 1 ≤ tower k := ha
    have hle2 : (a + 1) * (tower k) ^ (d' + 1) ≤ tower k * (tower k) ^ (d' + 1) :=
      Nat.mul_le_mul_right _ ha1
    have hcomb : tower k * (tower k) ^ (d' + 1) = (tower k) ^ (d' + 2) := by
      rw [Nat.mul_comm, ← Nat.pow_succ]
    have hd2 : d' + 2 ≤ tower k := hd
    exact Nat.le_trans hle1 (Nat.le_trans hle2 (hcomb ▸ pow_le_tower_add_two hk hd2))

/-! ## Section 2: Gentzen–Tait Cut-Rank Reduction Complexity (`Theorems 2.1–2.2`) -/

/-- Abstract derivation complexity state `(height, cutRank)` under Gentzen–Tait reduction. -/
structure ProofMeasure where
  height  : Nat
  cutRank : Nat
  deriving DecidableEq

/-- Single-step Gentzen–Tait cut-rank reduction (`r + 1 → r` at exponential height cost `2 ^ h`). -/
def reduceRank : ProofMeasure → ProofMeasure
  | ⟨h, 0⟩     => ⟨h, 0⟩
  | ⟨h, r + 1⟩ => ⟨2 ^ h, r⟩

/-- Full cut-elimination height bound eliminating `r` cut-rank layers from initial height `h`. -/
def elimAllCuts : Nat → Nat → Nat
  | h, 0     => h
  | h, r + 1 => elimAllCuts (2 ^ h) r

/-- Generic `n`-fold function iteration (`iter f n x = f^n(x)`). -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0,     x => x
  | n + 1, x => f (iter f n x)

/-- Exact equivalence between tail-recursive `elimAllCuts h r` and `iterExp r h`. -/
theorem elimAllCuts_eq_iterExp (h r : Nat) : elimAllCuts h r = iterExp r h := by
  induction r generalizing h with
  | zero => rfl
  | succ r ih =>
    simp only [elimAllCuts, ih]
    exact iterExp_succ_right r h

/-- Helper: `iter f (n + 1) x = iter f n (f x)`. -/
theorem iter_succ_right {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = iter f n (f x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    calc
      iter f (n + 1 + 1) x = f (iter f (n + 1) x) := rfl
      _ = f (iter f n (f x)) := congrArg f ih
      _ = iter f (n + 1) (f x) := rfl

/-- Iterating single-step `reduceRank` exactly `r` times eliminates all `r` cut ranks
    and lands on exact height `elimAllCuts h r`. -/
theorem reduceRank_iter (h r : Nat) :
    iter reduceRank r ⟨h, r⟩ = ⟨elimAllCuts h r, 0⟩ := by
  induction r generalizing h with
  | zero => rfl
  | succ r ih =>
    rw [iter_succ_right]
    simp only [reduceRank, elimAllCuts]
    exact ih (2 ^ h)

/-- Full cut-elimination complexity is monotone in both initial height `h` and cut rank `r`. -/
theorem elimAllCuts_mono {h₁ h₂ r₁ r₂ : Nat} (hh : h₁ ≤ h₂) (hr : r₁ ≤ r₂) :
    elimAllCuts h₁ r₁ ≤ elimAllCuts h₂ r₂ := by
  rw [elimAllCuts_eq_iterExp, elimAllCuts_eq_iterExp]
  exact iterExp_mono_both hr hh

/-- **Tower Bound for Gentzen–Tait Cut Elimination (`elimAllCuts_tower_bound`)**:
    If `h ≤ tower k`, then eliminating `r` cut ranks yields height `≤ tower (k + r)`. -/
theorem elimAllCuts_tower_bound {h k : Nat} (r : Nat) (hh : h ≤ tower k) :
    elimAllCuts h r ≤ tower (k + r) := by
  rw [elimAllCuts_eq_iterExp, ← iterExp_tower]
  exact iterExp_mono r hh

/-- **Hadwiger–Nelson Cut-Elimination Headroom Theorem (`hadwiger_cut_elim_headroom`)**:
    For any derivation of initial height `h ≤ tower 5` and cut rank `r ≤ 20`,
    full cut-elimination satisfies `elimAllCuts h r ≤ tower 25 < tower 1000`
    (`975` tower levels of residual headroom). -/
theorem hadwiger_cut_elim_headroom {h r : Nat} (hh : h ≤ tower 5) (hr : r ≤ 20) :
    elimAllCuts h r ≤ tower 25 ∧ tower 25 < tower 1000 ∧ 1000 - 25 = 975 := by
  have h1 : elimAllCuts h r ≤ elimAllCuts (tower 5) 20 := elimAllCuts_mono hh hr
  have h2 : elimAllCuts (tower 5) 20 ≤ tower 25 := elimAllCuts_tower_bound 20 (Nat.le_refl _)
  exact ⟨Nat.le_trans h1 h2, tower_strictMono (by decide : 25 < 1000), rfl⟩

/-- **Combined Section 8.2 Polynomial-Base + 20-Layer Cut Elimination (`hadwiger_poly_cut_elim_tower27`)**:
    For any ordered total `N < 2 ^ 156`, the conversion base `h = 2 ^ 186 * (N + 1) ^ 5`
    satisfies `elimAllCuts h 20 ≤ tower 27 < tower 1000` (`973` tower levels headroom). -/
theorem hadwiger_poly_cut_elim_tower27 {N : Nat} (hN : N < 2 ^ 156) :
    elimAllCuts (2 ^ 186 * (N + 1) ^ 5) 20 ≤ tower 27 ∧ tower 27 < tower 1000 := by
  rw [elimAllCuts_eq_iterExp]
  have hbase := theorem_8_3_base_lt_tower5 hN
  have hlt5 : 2 ^ 186 * (N + 1) ^ 5 < tower 5 := Nat.lt_trans hbase.1 hbase.2
  have hle25 : iterExp 20 (2 ^ 186 * (N + 1) ^ 5) ≤ tower 25 := by
    rw [← iterExp_tower 20 5]
    exact iterExp_mono 20 (Nat.le_of_lt hlt5)
  exact ⟨Nat.le_trans hle25 (tower_mono (by decide : 25 ≤ 27)),
         tower_strictMono (by decide : 27 < 1000)⟩

/-! ## Section 3: Grzegorczyk–Ackermann Fast-Growing Hierarchy (`ackA`) -/

/--
Friedman–Grzegorczyk Ackermann hierarchy `ackA k n` (Friedman 2001, *JCT-A* 95:102–144;
aligned verbatim with `ProtocolC.PublishedAssumptions.A_ack` and `ProtocolC.FriedmanBridge`):
- `ackA 0 n = n + 1`
- `ackA 1 n = 2 * n`
- `ackA (k + 2) n = (ackA (k + 1))^n (1)`
-/
def ackA : Nat → Nat → Nat
  | 0,     n => n + 1
  | 1,     n => 2 * n
  | k + 2, n => iter (ackA (k + 1)) n 1

/-- Exact level-0 characterization: `ackA 0 n = n + 1`. -/
theorem ackA_zero (n : Nat) : ackA 0 n = n + 1 := rfl

/-- Exact level-1 characterization: `ackA 1 n = 2 * n`. -/
theorem ackA_one (n : Nat) : ackA 1 n = 2 * n := rfl

/-- Exact level-2 characterization: `ackA 2 n = 2 ^ n`. -/
theorem ackA_two (n : Nat) : ackA 2 n = 2 ^ n := by
  change iter (ackA 1) n 1 = 2 ^ n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iter, ackA_one, ih, Nat.pow_succ]
    omega

/-- Exact level-3 characterization: `ackA 3 n = tower n`. -/
theorem ackA_three (n : Nat) : ackA 3 n = tower n := by
  change iter (ackA 2) n 1 = tower n
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iter, ackA_two, ih, tower]

/-- Direct bridge: `tower n ≤ ackA 3 n` (in fact equality). -/
theorem tower_le_ackA3 (n : Nat) : tower n ≤ ackA 3 n :=
  Nat.le_of_eq (ackA_three n).symm

/-- Exact step unfolding for `k ≥ 2`: `ackA (k + 2) (n + 1) = ackA (k + 1) (ackA (k + 2) n)`. -/
theorem ackA_succ_succ (k n : Nat) :
    ackA (k + 2) (n + 1) = ackA (k + 1) (ackA (k + 2) n) := rfl

/-- Exact value at `n = 0` for `k ≥ 2`: `ackA (k + 2) 0 = 1`. -/
theorem ackA_at_zero (k : Nat) : ackA (k + 2) 0 = 1 := rfl

/-- Exact value at `n = 1` for all `k`: `ackA k 1 = 2`. -/
theorem ackA_at_one : ∀ k : Nat, ackA k 1 = 2
  | 0     => rfl
  | 1     => rfl
  | k + 2 => by
    change ackA (k + 1) 1 = 2
    exact ackA_at_one (k + 1)

/-- Exact value at `n = 2` for `k ≥ 1`: `ackA (k + 1) 2 = 4`. -/
theorem ackA_at_two : ∀ k : Nat, ackA (k + 1) 2 = 4
  | 0     => rfl
  | k + 1 => by
    change ackA (k + 1) (ackA (k + 1) 1) = 4
    rw [ackA_at_one (k + 1)]
    exact ackA_at_two k

/-- Core joint induction on `k`: for every `k ≥ 1`,
    1. `∀ x, 1 ≤ x → x < ackA k x` (strictly inflationary on `x ≥ 1`), and
    2. `∀ a b, a < b → ackA k a < ackA k b` (strictly monotone in the right argument). -/
private theorem ackA_infl_and_strictMono :
    ∀ k : Nat,
      (∀ x : Nat, 1 ≤ x → x < ackA (k + 1) x) ∧
      (∀ a b : Nat, a < b → ackA (k + 1) a < ackA (k + 1) b)
  | 0 =>
    ⟨fun x hx => by change x < 2 * x; omega,
     fun a b hab => by change 2 * a < 2 * b; omega⟩
  | k + 1 => by
    have ⟨hinf, hsm⟩ := ackA_infl_and_strictMono k
    have hge1 : ∀ n : Nat, 1 ≤ ackA (k + 2) n := by
      intro n
      induction n with
      | zero => exact Nat.le_refl 1
      | succ n ih =>
        rw [ackA_succ_succ]
        have hlt := hinf (ackA (k + 2) n) ih
        omega
    have hstep : ∀ n : Nat, ackA (k + 2) n < ackA (k + 2) (n + 1) := fun n => by
      rw [ackA_succ_succ]
      exact hinf (ackA (k + 2) n) (hge1 n)
    have hsm_next : ∀ a b : Nat, a < b → ackA (k + 2) a < ackA (k + 2) b := by
      intro a b hab
      induction hab with
      | refl => exact hstep a
      | step _ ih => exact Nat.lt_trans ih (hstep _)
    have hinf_all : ∀ x : Nat, x < ackA (k + 2) x := by
      intro x
      induction x with
      | zero => exact Nat.zero_lt_one
      | succ m ih =>
        have hm := hstep m
        omega
    exact ⟨fun x _ => hinf_all x, hsm_next⟩

/-- **Strict Monotonicity in Right Argument (`ackA_strictMono_right`)**:
    For every level `k` and `a < b`, `ackA k a < ackA k b`. -/
theorem ackA_strictMono_right (k : Nat) {a b : Nat} (h : a < b) :
    ackA k a < ackA k b := by
  cases k with
  | zero => simp only [ackA_zero]; omega
  | succ k' => exact (ackA_infl_and_strictMono k').2 a b h

/-- **Monotonicity in Right Argument (`ackA_mono_right`)**:
    For every level `k` and `a ≤ b`, `ackA k a ≤ ackA k b`. -/
theorem ackA_mono_right (k : Nat) {a b : Nat} (h : a ≤ b) :
    ackA k a ≤ ackA k b := by
  rcases Nat.eq_or_lt_of_le h with rfl | hlt
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (ackA_strictMono_right k hlt)

/-- **Strict Inflation Above Argument (`ackA_gt_arg`)**:
    For all `k ≥ 2` and all `n` (or `k = 0` and all `n`, or `k = 1` and `n ≥ 1`),
    `n < ackA k n`. -/
theorem ackA_gt_arg (k n : Nat) (h : k = 0 ∨ 2 ≤ k ∨ 1 ≤ n) : n < ackA k n := by
  cases k with
  | zero => simp only [ackA_zero]; omega
  | succ k' =>
    cases n with
    | zero =>
      cases k' with
      | zero => omega
      | succ k'' =>
        rw [ackA_at_zero]
        exact Nat.zero_lt_one
    | succ m =>
      exact (ackA_infl_and_strictMono k').1 (m + 1) (Nat.succ_pos m)

/-- **One-Step Level Monotonicity (`ackA_mono_left_succ`)**:
    For every level `k` and every `n ≥ 1`, `ackA k n ≤ ackA (k + 1) n`. -/
theorem ackA_mono_left_succ (k : Nat) : ∀ {n : Nat}, 1 ≤ n → ackA k n ≤ ackA (k + 1) n := by
  cases k with
  | zero =>
    intro n hn
    change n + 1 ≤ 2 * n
    omega
  | succ k' =>
    cases k' with
    | zero =>
      intro n hn
      change 2 * n ≤ ackA 2 n
      rw [ackA_two]
      induction n with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => decide
        | succ m' =>
          have hih := ih (Nat.succ_pos m')
          have h2 : 2 ≤ 2 ^ (m' + 1) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos m')
          rw [Nat.pow_succ]
          omega
    | succ k'' =>
      suffices hall : ∀ n : Nat, ackA (k'' + 2) n ≤ ackA (k'' + 3) n from fun {_} _ => hall _
      intro n
      induction n with
      | zero =>
        rw [ackA_at_zero, ackA_at_zero]
        exact Nat.le_refl 1
      | succ m ih =>
        rw [ackA_succ_succ (k'' + 1) m]
        have hstep1 : ackA (k'' + 2) (ackA (k'' + 2) m) ≤ ackA (k'' + 2) (ackA (k'' + 3) m) :=
          ackA_mono_right (k'' + 2) ih
        have hgt : m + 1 ≤ ackA (k'' + 2) m :=
          ackA_gt_arg (k'' + 2) m (Or.inr (Or.inl (by omega)))
        have hstep0 : ackA (k'' + 2) (m + 1) ≤ ackA (k'' + 2) (ackA (k'' + 2) m) :=
          ackA_mono_right (k'' + 2) hgt
        exact Nat.le_trans hstep0 hstep1

/-- **Monotonicity in Level (`ackA_mono_left`)**:
    For all `k₁ ≤ k₂` and `n ≥ 1`, `ackA k₁ n ≤ ackA k₂ n`. -/
theorem ackA_mono_left {k₁ k₂ n : Nat} (hk : k₁ ≤ k₂) (hn : 1 ≤ n) :
    ackA k₁ n ≤ ackA k₂ n := by
  induction hk with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (ackA_mono_left_succ _ hn)

/-- **Strict Separation Between Level 3 (`tower`) and Level 4 (`ackA 4`) for `n ≥ 3`**:
    At `n = 3`: `ackA 3 3 = tower 3 = 16 < 65536 = tower 4 = ackA 4 3`;
    by induction, `ackA 3 n < ackA 4 n` for every `n ≥ 3`. -/
theorem ackA_three_lt_four : ∀ {n : Nat}, 3 ≤ n → ackA 3 n < ackA 4 n := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < 3
    · have hm2 : m = 2 := by omega
      subst hm2
      change tower 3 < tower (ackA 4 2)
      rw [ackA_at_two 3, tower_three, tower_four]
      decide
    · have hih := ih (by omega)
      rw [ackA_succ_succ 2 m]
      have hgt : m + 1 < ackA 4 m :=
        Nat.lt_of_le_of_lt (ackA_gt_arg 3 m (Or.inr (Or.inl (by omega)))) hih
      exact ackA_strictMono_right 3 hgt

/-- **Master Fast-Growing Domination Theorem (`tower_1000_lt_A_7198_158386`)**:
    Quantifies the vast gap between the Hadwiger–Nelson proof-length target `tower 1000`
    and Friedman's peer-reviewed 2001 `n(3) > A_7198(158386)` lower bound:
    `tower 1000 < ackA 3 1002 < ackA 3 1005 < ackA 4 1005 ≤ ackA 7198 158386`. -/
theorem tower_1000_lt_A_7198_158386 :
    tower 1000 < ackA 3 1002 ∧
    ackA 3 1002 < ackA 3 1005 ∧
    ackA 3 1005 < ackA 4 1005 ∧
    ackA 4 1005 ≤ ackA 7198 158386 ∧
    tower 1000 < ackA 7198 158386 := by
  have h1 : tower 1000 < ackA 3 1002 := by
    rw [← ackA_three 1000]
    exact ackA_strictMono_right 3 (by decide : 1000 < 1002)
  have h2 : ackA 3 1002 < ackA 3 1005 :=
    ackA_strictMono_right 3 (by decide : 1002 < 1005)
  have h3 : ackA 3 1005 < ackA 4 1005 :=
    ackA_three_lt_four (by decide : 3 ≤ 1005)
  have h4a : ackA 4 1005 ≤ ackA 4 158386 :=
    ackA_mono_right 4 (by decide : 1005 ≤ 158386)
  have h4b : ackA 4 158386 ≤ ackA 7198 158386 :=
    ackA_mono_left (by decide : 4 ≤ 7198) (by decide : 1 ≤ 158386)
  have h4 : ackA 4 1005 ≤ ackA 7198 158386 := Nat.le_trans h4a h4b
  have h5 : tower 1000 < ackA 7198 158386 :=
    Nat.lt_of_lt_of_le (Nat.lt_trans h1 (Nat.lt_trans h2 h3)) h4
  exact ⟨h1, h2, h3, h4, h5⟩

end ProtocolC.CutEliminationComplexity
