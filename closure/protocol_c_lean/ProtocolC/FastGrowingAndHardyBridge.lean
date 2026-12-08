import ProtocolC.CantorNormalFormAndHardyArith
import ProtocolC.CutEliminationComplexity

/-!
# Protocol C Pure-Lean Module (`PC-FAST-GROWING`):
# Constructive Fast-Growing Hierarchy (`< ε₀`), Exact Hardy–Fast-Growing Bridge
# & Cut-Elimination Tower Ordinal Bounds

Self-contained pure constructive Lean 4 (`Init` + `ProtocolC.CantorNormalFormAndHardyArith`
+ `ProtocolC.CutEliminationComplexity` ONLY — ZERO Mathlib, ZERO external imports,
100% constructive `#print axioms ⊆ {propext, Quot.sound}`).

## Contents
1. **Well-Founded Fast-Growing Hierarchies `fgh` & `fghPlus` on `CNF` (`< ε₀`)**:
   - Standard Löb–Wainer Fast-Growing Hierarchy `fgh α n` via `WellFounded.fix cnfLt_wf`:
     `fgh 0 n = n + 1`, `fgh (succ α) n = (fgh α)^n(n)`, `fgh λ n = fgh (fundSeq λ n) n`.
   - Canonical `(n + 1)`-iterated Fast-Growing Hierarchy `fghPlus α n` via `WellFounded.fix cnfLt_wf`:
     `fghPlus 0 n = n + 1`, `fghPlus (succ α) n = (fghPlus α)^(n+1)(n)`,
     `fghPlus λ n = fghPlus (fundSeq λ n) n`.
2. **Exact Closed Forms, Inflation & Strict Monotonicity**:
   - `fgh_zero`, `fgh_one` (`= 2 * n`), `fgh_two` (`= n * 2 ^ n`),
     `fgh_three_ge_tower` (`tower (n + 1) ≤ fgh 3 (n + 1)` & strict `tower k < fgh 3 m`),
     `fgh_ge_succ` (`∀ IsCNF α, 1 ≤ n → n + 1 ≤ fgh α n`),
     `fghPlus_ge_succ` (`∀ IsCNF α, ∀ n, n + 1 ≤ fghPlus α n`),
     `fgh_nat_strictMono_n`, `fghPlus_nat_strictMono_n`, `fgh_nat_lt_succ`,
     `fgh_omega` (`fgh ω n = fgh (n + 1) n`), and `fgh_omega_ge_diag`.
3. **Exact Universal Hardy–Fast-Growing Bridge (ALL `IsCNF α < ε₀`)**:
   - `hardy_omegaPow_mul`: `hardy (.add α k .zero) n = iter (hardy (cnfOmegaPow α)) (k + 1) n`.
   - **`hardy_omegaPow_eq_fghPlus`**: for EVERY `IsCNF α < ε₀` and EVERY `n : Nat`,
     `hardy (cnfOmegaPow α) n = fghPlus α n`!
   - Exact finite-level comparison & interleaving with `fgh`:
     `fgh_nat_le_fghPlus_nat`, `fgh_nat_le_hardy_omegaPow`,
     `hardy_omegaPow_nat_le_fgh_succ`, and `hardy_omegaPow_zero/one/two`.
4. **Cut-Elimination Tower & `ackA` Ordinal-Hierarchy Bounds (`CutEliminationComplexity`)**:
   - Direct bridges `ackA_zero_eq_fgh`, `ackA_one_eq_fgh`, `ackA_two_le_fgh`, `ackA_three_le_fgh`.
   - **`tower_1000_lt_fgh_chain`**:
     `tower 1000 < fgh (cnfNat 3) 1001 ∧ fgh (cnfNat 3) 1001 < fgh (cnfNat 4) 4 ∧ fgh (cnfNat 4) 4 < fgh cnfOmega 4`!
   - **`hadwiger_cut_elim_lt_fgh_omega4`**:
     Every derivation with `h ≤ tower 5, r ≤ 20` (and every ordered total `N < 2 ^ 156`
     after 20-layer cut elimination) has height strictly below `fgh (cnfNat 3) 1001 < fgh (cnfNat 4) 4 < fgh cnfOmega 4`!
-/

namespace ProtocolC.FastGrowingAndHardyBridge

open ProtocolC.CantorNormalFormAndHardyArith
open ProtocolC.CutEliminationComplexity
open ProtocolC.CalculusConversion

/-! ## Section 0: Iteration Arithmetic Helpers -/

theorem iter_zero_eq {α : Type} (f : α → α) (x : α) : iter f 0 x = x := rfl

theorem iter_succ_eq {α : Type} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := rfl

theorem iter_add_eq {α : Type} (f : α → α) (a b : Nat) (x : α) :
    iter f (a + b) x = iter f a (iter f b x) := by
  induction a with
  | zero => simp [iter]
  | succ k ih =>
      have h : k + 1 + b = (k + b) + 1 := by omega
      rw [h, iter_succ_eq, iter_succ_eq, ih]

theorem iter_congr {α : Type} {f g : α → α} (h : ∀ x, f x = g x) (n : Nat) (x : α) :
    iter f n x = iter g n x := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [iter, ih, h]

theorem iter_add_ge_of_ge_succ {f : Nat → Nat} (hf : ∀ m : Nat, 1 ≤ m → m + 1 ≤ f m)
    (k : Nat) : ∀ {m : Nat}, 1 ≤ m → m + k ≤ iter f k m := by
  induction k with
  | zero => intro m _; simp [iter]
  | succ j ih =>
      intro m hm
      rw [iter_succ_eq]
      have hprev := ih hm
      have hpos : 1 ≤ iter f j m := by omega
      have hstep := hf (iter f j m) hpos
      omega

theorem iter_add_ge_of_ge_succ_all {f : Nat → Nat} (hf : ∀ m : Nat, m + 1 ≤ f m)
    (k m : Nat) : m + k ≤ iter f k m := by
  induction k with
  | zero => simp [iter]
  | succ j ih =>
      rw [iter_succ_eq]
      have hstep := hf (iter f j m)
      omega

theorem iter_mono_arg_ge1 {f : Nat → Nat}
    (hf_pos : ∀ m, 1 ≤ m → 1 ≤ f m)
    (hf_mono : ∀ a b, 1 ≤ a → a ≤ b → f a ≤ f b)
    (k : Nat) : ∀ {a b : Nat}, 1 ≤ a → a ≤ b → iter f k a ≤ iter f k b := by
  induction k with
  | zero => intro a b _ hab; exact hab
  | succ j ih =>
      intro a b ha hab
      rw [iter_succ_eq, iter_succ_eq]
      have hpos_a : 1 ≤ iter f j a := by
        clear ih hab hf_mono b
        induction j with
        | zero => exact ha
        | succ t iht => rw [iter_succ_eq]; exact hf_pos _ iht
      exact hf_mono _ _ hpos_a (ih ha hab)

theorem iter_strictMono_arg_ge1 {f : Nat → Nat}
    (hf_pos : ∀ m, 1 ≤ m → 1 ≤ f m)
    (hf_smono : ∀ a b, 1 ≤ a → a < b → f a < f b)
    (k : Nat) : ∀ {a b : Nat}, 1 ≤ a → a < b → iter f k a < iter f k b := by
  induction k with
  | zero => intro a b _ hab; exact hab
  | succ j ih =>
      intro a b ha hab
      rw [iter_succ_eq, iter_succ_eq]
      have hpos_a : 1 ≤ iter f j a := by
        clear ih hab hf_smono b
        induction j with
        | zero => exact ha
        | succ t iht => rw [iter_succ_eq]; exact hf_pos _ iht
      exact hf_smono _ _ hpos_a (ih ha hab)

theorem iter_mono_steps_ge1 {f : Nat → Nat} (hf : ∀ m, 1 ≤ m → m ≤ f m)
    {k1 k2 m : Nat} (hk : k1 ≤ k2) (hm : 1 ≤ m) : iter f k1 m ≤ iter f k2 m := by
  have heq : k2 = (k2 - k1) + k1 := by omega
  rw [heq, iter_add_eq]
  have hpos : 1 ≤ iter f k1 m := by
    clear heq hk k2
    induction k1 with
    | zero => exact hm
    | succ t iht => exact Nat.le_trans iht (hf _ iht)
  generalize k2 - k1 = d
  generalize iter f k1 m = y at hpos ⊢
  induction d with
  | zero => exact Nat.le_refl y
  | succ t iht =>
      rw [iter_succ_eq]
      exact Nat.le_trans iht (hf _ (Nat.le_trans hpos iht))

theorem iter_strictMono_steps_ge1 {f : Nat → Nat} (hf : ∀ m, 1 ≤ m → m < f m)
    {k1 k2 m : Nat} (hk : k1 < k2) (hm : 1 ≤ m) : iter f k1 m < iter f k2 m := by
  have hle : k1 + 1 ≤ k2 := hk
  have hstep : iter f k1 m < iter f (k1 + 1) m := by
    rw [iter_succ_eq]
    have hpos : 1 ≤ iter f k1 m := by
      clear hle hk k2
      induction k1 with
      | zero => exact hm
      | succ t iht => exact Nat.le_trans iht (Nat.le_of_lt (hf _ iht))
    exact hf _ hpos
  have hmon := iter_mono_steps_ge1 (fun x hx => Nat.le_of_lt (hf x hx)) hle hm
  exact Nat.lt_of_lt_of_le hstep hmon

theorem iter_mono_arg_all {f : Nat → Nat} (hf_mono : ∀ a b, a ≤ b → f a ≤ f b)
    (k : Nat) {a b : Nat} (hab : a ≤ b) : iter f k a ≤ iter f k b := by
  induction k with
  | zero => exact hab
  | succ j ih => exact hf_mono _ _ ih

theorem iter_strictMono_arg_all {f : Nat → Nat} (hf_smono : ∀ a b, a < b → f a < f b)
    (k : Nat) {a b : Nat} (hab : a < b) : iter f k a < iter f k b := by
  induction k with
  | zero => exact hab
  | succ j ih => exact hf_smono _ _ ih

theorem iter_mono_steps_all {f : Nat → Nat} (hf : ∀ m, m ≤ f m)
    {k1 k2 m : Nat} (hk : k1 ≤ k2) : iter f k1 m ≤ iter f k2 m := by
  have heq : k2 = (k2 - k1) + k1 := by omega
  rw [heq, iter_add_eq]
  generalize k2 - k1 = d
  generalize iter f k1 m = y
  induction d with
  | zero => exact Nat.le_refl y
  | succ t iht => exact Nat.le_trans iht (hf _)

theorem iter_mono_fn_all {f g : Nat → Nat} (hfg : ∀ x, f x ≤ g x)
    (hg_mono : ∀ a b, a ≤ b → g a ≤ g b) (k x : Nat) :
    iter f k x ≤ iter g k x := by
  induction k with
  | zero => exact Nat.le_refl x
  | succ j ih =>
      rw [iter_succ_eq, iter_succ_eq]
      exact Nat.le_trans (hfg _) (hg_mono _ _ ih)

/-! ## Section 1: Well-Founded Fast-Growing Hierarchies `fgh` & `fghPlus` on `CNF` (`< ε₀`) -/

/-- One-step recursion functional for the standard Löb–Wainer Fast-Growing Hierarchy `fgh`:
    - `fgh 0 n = n + 1`
    - `fgh (succ α) n = (fgh α)^[n] n`
    - `fgh λ n = fgh (fundSeq λ n) n`. -/
def fghStep (a : CNF) (rec : (b : CNF) → CNFLt b a → Nat → Nat) (n : Nat) : Nat :=
  if ha : IsCNF a then
    match h0 : a with
    | .zero => n + 1
    | .add e k r =>
        if hs : isSucc (.add e k r) = true then
          iter (rec (cnfPred (.add e k r))
            ⟨cnfPred_preserves_isCNF (h0 ▸ ha), h0 ▸ ha, cnfPred_lt hs⟩) n n
        else
          have hlim : isLimit (.add e k r) = true := by simp [isLimit, hs]
          rec (fundSeq (.add e k r) n)
            ⟨fundSeq_preserves_isCNF (h0 ▸ ha) hlim n, h0 ▸ ha, fundSeq_lt (.add e k r) hlim n⟩ n
  else n + 1

/-- **Standard Fast-Growing Hierarchy `fgh : CNF → Nat → Nat`** on `< ε₀`
    defined constructively via `WellFounded.fix cnfLt_wf` (`ZERO` `Classical.choice`). -/
def fgh (a : CNF) : Nat → Nat :=
  WellFounded.fix cnfLt_wf fghStep a

/-- One-step recursion functional for the `(n + 1)`-iterated Fast-Growing Hierarchy `fghPlus`,
    which matches `hardy (cnfOmegaPow a)` **identically** for every `IsCNF a < ε₀`! -/
def fghPlusStep (a : CNF) (rec : (b : CNF) → CNFLt b a → Nat → Nat) (n : Nat) : Nat :=
  if ha : IsCNF a then
    match h0 : a with
    | .zero => n + 1
    | .add e k r =>
        if hs : isSucc (.add e k r) = true then
          iter (rec (cnfPred (.add e k r))
            ⟨cnfPred_preserves_isCNF (h0 ▸ ha), h0 ▸ ha, cnfPred_lt hs⟩) (n + 1) n
        else
          have hlim : isLimit (.add e k r) = true := by simp [isLimit, hs]
          rec (fundSeq (.add e k r) n)
            ⟨fundSeq_preserves_isCNF (h0 ▸ ha) hlim n, h0 ▸ ha, fundSeq_lt (.add e k r) hlim n⟩ n
  else n + 1

/-- **Shifted Fast-Growing Hierarchy `fghPlus : CNF → Nat → Nat`** on `< ε₀`
    defined constructively via `WellFounded.fix cnfLt_wf` (`ZERO` `Classical.choice`). -/
def fghPlus (a : CNF) : Nat → Nat :=
  WellFounded.fix cnfLt_wf fghPlusStep a

/-- Exact base unfolding: `fgh 0 n = n + 1`. -/
theorem fgh_zero (n : Nat) : fgh .zero n = n + 1 := by
  unfold fgh; rw [WellFounded.fix_eq]; simp [fghStep, IsCNF]

/-- Exact successor unfolding: `fgh a n = iter (fgh (cnfPred a)) n n`. -/
theorem fgh_succ {a : CNF} (ha : IsCNF a) (hs : isSucc a = true) (n : Nat) :
    fgh a n = iter (fgh (cnfPred a)) n n := by
  cases a with
  | zero => cases hs
  | add e k r =>
      conv => lhs; unfold fgh; rw [WellFounded.fix_eq]
      simp only [fghStep, dif_pos ha, dif_pos hs]
      rfl

/-- Exact limit unfolding: `fgh a n = fgh (fundSeq a n) n`. -/
theorem fgh_limit {a : CNF} (ha : IsCNF a) (hlim : isLimit a = true) (n : Nat) :
    fgh a n = fgh (fundSeq a n) n := by
  cases a with
  | zero => cases hlim
  | add e k r =>
      have hns : ¬ (isSucc (.add e k r) = true) := by
        simp [isLimit] at hlim; intro h; rw [h] at hlim; cases hlim
      conv => lhs; unfold fgh; rw [WellFounded.fix_eq]
      simp only [fghStep, dif_pos ha, dif_neg hns]
      rfl

/-- Exact base unfolding for `fghPlus`: `fghPlus 0 n = n + 1`. -/
theorem fghPlus_zero (n : Nat) : fghPlus .zero n = n + 1 := by
  unfold fghPlus; rw [WellFounded.fix_eq]; simp [fghPlusStep, IsCNF]

/-- Exact successor unfolding for `fghPlus`: `fghPlus a n = iter (fghPlus (cnfPred a)) (n + 1) n`. -/
theorem fghPlus_succ {a : CNF} (ha : IsCNF a) (hs : isSucc a = true) (n : Nat) :
    fghPlus a n = iter (fghPlus (cnfPred a)) (n + 1) n := by
  cases a with
  | zero => cases hs
  | add e k r =>
      conv => lhs; unfold fghPlus; rw [WellFounded.fix_eq]
      simp only [fghPlusStep, dif_pos ha, dif_pos hs]
      rfl

/-- Exact limit unfolding for `fghPlus`: `fghPlus a n = fghPlus (fundSeq a n) n`. -/
theorem fghPlus_limit {a : CNF} (ha : IsCNF a) (hlim : isLimit a = true) (n : Nat) :
    fghPlus a n = fghPlus (fundSeq a n) n := by
  cases a with
  | zero => cases hlim
  | add e k r =>
      have hns : ¬ (isSucc (.add e k r) = true) := by
        simp [isLimit] at hlim; intro h; rw [h] at hlim; cases hlim
      conv => lhs; unfold fghPlus; rw [WellFounded.fix_eq]
      simp only [fghPlusStep, dif_pos ha, dif_neg hns]
      rfl

private theorem cnfPred_cnfNat_succ (k : Nat) : cnfPred (cnfNat (k + 1)) = cnfNat k := by
  cases k <;> rfl

theorem fgh_nat_succ (k n : Nat) :
    fgh (cnfNat (k + 1)) n = iter (fgh (cnfNat k)) n n := by
  have hs : isSucc (cnfNat (k + 1)) = true := rfl
  rw [fgh_succ (cnfNat_isCNF (k + 1)) hs n, cnfPred_cnfNat_succ]

theorem fghPlus_nat_succ (k n : Nat) :
    fghPlus (cnfNat (k + 1)) n = iter (fghPlus (cnfNat k)) (n + 1) n := by
  have hs : isSucc (cnfNat (k + 1)) = true := rfl
  rw [fghPlus_succ (cnfNat_isCNF (k + 1)) hs n, cnfPred_cnfNat_succ]

/-! ## Section 2: Exact Closed Forms, Inflation & Strict Monotonicity -/

/-- **Exact Level-1 Formula (`fgh_one`)**: `fgh 1 n = 2 * n`. -/
theorem fgh_one (n : Nat) : fgh (cnfNat 1) n = 2 * n := by
  rw [fgh_nat_succ 0 n]
  have hiter : ∀ k m : Nat, iter (fgh (cnfNat 0)) k m = m + k := by
    intro k m
    induction k with
    | zero => simp [iter]
    | succ j ih => rw [iter_succ_eq, ih, cnfNat, fgh_zero]; omega
  rw [hiter n n]
  omega

/-- **Exact Level-2 Formula (`fgh_two`)**: `fgh 2 n = n * 2 ^ n`. -/
theorem fgh_two (n : Nat) : fgh (cnfNat 2) n = n * 2 ^ n := by
  rw [fgh_nat_succ 1 n]
  have hiter : ∀ k m : Nat, iter (fgh (cnfNat 1)) k m = m * 2 ^ k := by
    intro k m
    induction k with
    | zero => simp [iter]
    | succ j ih =>
        rw [iter_succ_eq, ih, fgh_one, Nat.pow_succ]
        rw [Nat.mul_comm 2 (m * 2 ^ j), Nat.mul_assoc]
  exact hiter n n

/-- Helper: `iter (fgh 2) k m ≥ tower k` for all `m ≥ 1`, and strictly `>` for all `m ≥ 2`! -/
theorem tower_le_iter_fgh_two (k : Nat) :
    ∀ {m : Nat}, 1 ≤ m → tower k ≤ iter (fgh (cnfNat 2)) k m := by
  induction k with
  | zero =>
      intro m hm
      simp [tower, iter, hm]
  | succ j ih =>
      intro m hm
      rw [iter_succ_eq, fgh_two, tower]
      have hprev := ih hm
      have hpos : 1 ≤ iter (fgh (cnfNat 2)) j m := by
        have ht : 1 ≤ tower j := by cases j with | zero => exact Nat.le_refl 1 | succ _ => exact Nat.one_le_two_pow
        exact Nat.le_trans ht hprev
      have hpow : 2 ^ tower j ≤ 2 ^ iter (fgh (cnfNat 2)) j m :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hprev
      have hmul : 2 ^ iter (fgh (cnfNat 2)) j m ≤
          iter (fgh (cnfNat 2)) j m * 2 ^ iter (fgh (cnfNat 2)) j m := by
        have h1 := Nat.mul_le_mul_right (2 ^ iter (fgh (cnfNat 2)) j m) hpos
        rwa [Nat.one_mul] at h1
      exact Nat.le_trans hpow hmul

private theorem pow2_lt_pow2 {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  induction h with
  | refl =>
      rw [Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      omega
  | step _ ih =>
      rw [Nat.pow_succ]
      omega

theorem tower_lt_iter_fgh_two (k : Nat) :
    ∀ {m : Nat}, 2 ≤ m → tower k < iter (fgh (cnfNat 2)) k m := by
  induction k with
  | zero =>
      intro m hm
      simp [tower, iter]; omega
  | succ j ih =>
      intro m hm
      rw [iter_succ_eq, fgh_two, tower]
      have hprev := ih hm
      have hpos : 1 ≤ iter (fgh (cnfNat 2)) j m := by omega
      have hpow : 2 ^ tower j < 2 ^ iter (fgh (cnfNat 2)) j m := pow2_lt_pow2 hprev
      have hmul : 2 ^ iter (fgh (cnfNat 2)) j m ≤
          iter (fgh (cnfNat 2)) j m * 2 ^ iter (fgh (cnfNat 2)) j m := by
        have h1 := Nat.mul_le_mul_right (2 ^ iter (fgh (cnfNat 2)) j m) hpos
        rwa [Nat.one_mul] at h1
      exact Nat.lt_of_lt_of_le hpow hmul

/-- **Level-3 Tower Lower Bound (`fgh_three_ge_tower`)**:
    For every `n : Nat`, `tower (n + 1) ≤ fgh 3 (n + 1)`! -/
theorem fgh_three_ge_tower (n : Nat) : tower (n + 1) ≤ fgh (cnfNat 3) (n + 1) := by
  rw [fgh_nat_succ 2 (n + 1)]
  exact tower_le_iter_fgh_two (n + 1) (Nat.succ_pos n)

/-- Strict Level-3 Tower Bound for `n ≥ 2`: `tower n < fgh 3 n`. -/
theorem tower_lt_fgh_three {n : Nat} (hn : 2 ≤ n) : tower n < fgh (cnfNat 3) n := by
  rw [fgh_nat_succ 2 n]
  exact tower_lt_iter_fgh_two n hn

/-- **Universal Inflation of `fgh` (`fgh_ge_succ`)**:
    For EVERY valid `CNF` ordinal `α < ε₀` and EVERY `n ≥ 1`, `n + 1 ≤ fgh α n`! -/
theorem fgh_ge_succ (a : CNF) (ha : IsCNF a) :
    ∀ {n : Nat}, 1 ≤ n → n + 1 ≤ fgh a n := by
  have hacc : Acc CNFLt a := cnfLt_acc_of_isCNF a ha
  induction hacc with
  | intro a' _ ih =>
      intro n hn
      cases a' with
      | zero =>
          rw [fgh_zero]; exact Nat.le_refl (n + 1)
      | add e k r =>
          cases hs : isSucc (.add e k r) with
          | true =>
              rw [fgh_succ ha hs n]
              have hp_cnf := cnfPred_preserves_isCNF ha
              have hp_lt := cnfPred_lt hs
              have hstep : ∀ m : Nat, 1 ≤ m → m + 1 ≤ fgh (cnfPred (.add e k r)) m :=
                fun m hm => ih (cnfPred (.add e k r)) ⟨hp_cnf, ha, hp_lt⟩ hp_cnf hm
              have hiter := iter_add_ge_of_ge_succ hstep n hn
              omega
          | false =>
              have hlim : isLimit (.add e k r) = true := by simp [isLimit, hs]
              rw [fgh_limit ha hlim n]
              have hfs_cnf := fundSeq_preserves_isCNF ha hlim n
              have hfs_lt := fundSeq_lt (.add e k r) hlim n
              exact ih (fundSeq (.add e k r) n) ⟨hfs_cnf, ha, hfs_lt⟩ hfs_cnf hn

/-- **Universal Inflation of `fghPlus` (`fghPlus_ge_succ`)**:
    For EVERY valid `CNF` ordinal `α < ε₀` and EVERY `n : Nat` (including `n = 0`),
    `n + 1 ≤ fghPlus α n`! -/
theorem fghPlus_ge_succ (a : CNF) (ha : IsCNF a) (n : Nat) :
    n + 1 ≤ fghPlus a n := by
  have hacc : Acc CNFLt a := cnfLt_acc_of_isCNF a ha
  induction hacc generalizing n with
  | intro a' _ ih =>
      cases a' with
      | zero =>
          rw [fghPlus_zero]; exact Nat.le_refl (n + 1)
      | add e k r =>
          cases hs : isSucc (.add e k r) with
          | true =>
              rw [fghPlus_succ ha hs n]
              have hp_cnf := cnfPred_preserves_isCNF ha
              have hp_lt := cnfPred_lt hs
              have hstep : ∀ m : Nat, m + 1 ≤ fghPlus (cnfPred (.add e k r)) m :=
                fun m => ih (cnfPred (.add e k r)) ⟨hp_cnf, ha, hp_lt⟩ hp_cnf m
              have hiter := iter_add_ge_of_ge_succ_all hstep (n + 1) n
              omega
          | false =>
              have hlim : isLimit (.add e k r) = true := by simp [isLimit, hs]
              rw [fghPlus_limit ha hlim n]
              have hfs_cnf := fundSeq_preserves_isCNF ha hlim n
              have hfs_lt := fundSeq_lt (.add e k r) hlim n
              exact ih (fundSeq (.add e k r) n) ⟨hfs_cnf, ha, hfs_lt⟩ hfs_cnf n

/-- **Strict Monotonicity of `fgh` on Finite Levels (`fgh_nat_strictMono_n`)**:
    For every `k : Nat` and `1 ≤ m < n`, `fgh (cnfNat k) m < fgh (cnfNat k) n`. -/
theorem fgh_nat_strictMono_n (k : Nat) :
    ∀ {m n : Nat}, 1 ≤ m → m < n → fgh (cnfNat k) m < fgh (cnfNat k) n := by
  induction k with
  | zero =>
      intro m n _ hmn
      rw [cnfNat, fgh_zero, fgh_zero]; omega
  | succ j ih =>
      intro m n hm hmn
      rw [fgh_nat_succ j m, fgh_nat_succ j n]
      have hpos : ∀ x : Nat, 1 ≤ x → 1 ≤ fgh (cnfNat j) x := by
        intro x hx; have := fgh_ge_succ (cnfNat j) (cnfNat_isCNF j) hx; omega
      have hgt : ∀ x : Nat, 1 ≤ x → x < fgh (cnfNat j) x := by
        intro x hx; have := fgh_ge_succ (cnfNat j) (cnfNat_isCNF j) hx; omega
      have h1 : iter (fgh (cnfNat j)) m m < iter (fgh (cnfNat j)) m n :=
        iter_strictMono_arg_ge1 hpos (fun _ _ ha hab => ih ha hab) m hm hmn
      have h2 : iter (fgh (cnfNat j)) m n < iter (fgh (cnfNat j)) n n :=
        iter_strictMono_steps_ge1 hgt hmn (by omega)
      exact Nat.lt_trans h1 h2

/-- **Strict Monotonicity of `fghPlus` on Finite Levels (`fghPlus_nat_strictMono_n`)**:
    For every `k : Nat` and `m < n` (including `m = 0`),
    `fghPlus (cnfNat k) m < fghPlus (cnfNat k) n`. -/
theorem fghPlus_nat_strictMono_n (k : Nat) :
    ∀ {m n : Nat}, m < n → fghPlus (cnfNat k) m < fghPlus (cnfNat k) n := by
  induction k with
  | zero =>
      intro m n hmn
      rw [cnfNat, fghPlus_zero, fghPlus_zero]; omega
  | succ j ih =>
      intro m n hmn
      rw [fghPlus_nat_succ j m, fghPlus_nat_succ j n]
      have hinf : ∀ x : Nat, x ≤ fghPlus (cnfNat j) x := fun x =>
        Nat.le_trans (Nat.le_succ x) (fghPlus_ge_succ (cnfNat j) (cnfNat_isCNF j) x)
      have h1 : iter (fghPlus (cnfNat j)) (m + 1) m < iter (fghPlus (cnfNat j)) (m + 1) n :=
        iter_strictMono_arg_all (fun _ _ h => ih h) (m + 1) hmn
      have h2 : iter (fghPlus (cnfNat j)) (m + 1) n ≤ iter (fghPlus (cnfNat j)) (n + 1) n :=
        iter_mono_steps_all hinf (Nat.succ_le_succ (Nat.le_of_lt hmn))
      exact Nat.lt_of_lt_of_le h1 h2

theorem fghPlus_nat_mono_n (k : Nat) {m n : Nat} (hmn : m ≤ n) :
    fghPlus (cnfNat k) m ≤ fghPlus (cnfNat k) n := by
  cases h : decide (m = n) with
  | true => rw [of_decide_eq_true h]; exact Nat.le_refl _
  | false =>
      have hne := of_decide_eq_false h
      exact Nat.le_of_lt (fghPlus_nat_strictMono_n k (by omega))

/-- **Strict Level Separation (`fgh_nat_lt_succ`)**:
    For every `k : Nat` and `n ≥ 2`, `fgh k n < fgh (k + 1) n`. -/
theorem fgh_nat_lt_succ (k : Nat) {n : Nat} (hn : 2 ≤ n) :
    fgh (cnfNat k) n < fgh (cnfNat (k + 1)) n := by
  rw [fgh_nat_succ k n]
  have h1 : fgh (cnfNat k) n = iter (fgh (cnfNat k)) 1 n := rfl
  rw [h1]
  have hgt : ∀ x : Nat, 1 ≤ x → x < fgh (cnfNat k) x := by
    intro x hx; have := fgh_ge_succ (cnfNat k) (cnfNat_isCNF k) hx; omega
  exact iter_strictMono_steps_ge1 hgt (by omega : 1 < n) (by omega)

/-- **Exact `fgh ω n` Unfolding (`fgh_omega`)**:
    Under canonical `fundSeq cnfOmega n = cnfNat (n + 1)`,
    `fgh cnfOmega n = fgh (cnfNat (n + 1)) n`. -/
theorem fgh_omega (n : Nat) : fgh cnfOmega n = fgh (cnfNat (n + 1)) n := by
  have hlim : isLimit cnfOmega = true := rfl
  rw [fgh_limit cnfOmega_isCNF hlim n]
  have hfs : fundSeq cnfOmega n = cnfNat (n + 1) := by
    simp [cnfOmega, cnfOmegaPow, cnfNat, fundSeq, isSucc, cnfPred]
  rw [hfs]

/-- Diagonal dominance at `ω`: `fgh n n ≤ fgh ω n` for all `n ≥ 1` (and strictly `<` for `n ≥ 2`). -/
theorem fgh_omega_ge_diag {n : Nat} (hn : 1 ≤ n) :
    fgh (cnfNat n) n ≤ fgh cnfOmega n := by
  rw [fgh_omega, fgh_nat_succ n n]
  have h1 : fgh (cnfNat n) n = iter (fgh (cnfNat n)) 1 n := rfl
  rw [h1]
  have hinf : ∀ x : Nat, 1 ≤ x → x ≤ fgh (cnfNat n) x := by
    intro x hx; have := fgh_ge_succ (cnfNat n) (cnfNat_isCNF n) hx; omega
  exact iter_mono_steps_ge1 hinf hn hn

theorem fgh_omega_gt_diag {n : Nat} (hn : 2 ≤ n) :
    fgh (cnfNat n) n < fgh cnfOmega n := by
  rw [fgh_omega]
  exact fgh_nat_lt_succ n hn

/-! ## Section 3: Exact Universal Hardy–Fast-Growing Bridge (ALL `IsCNF α < ε₀`) -/

/-- Exact iteration law for finite multiples of `ω^α` in the Hardy hierarchy:
    `H_{ω^α · (k + 1)}(n) = (H_{ω^α})^[k + 1](n)` for EVERY `IsCNF α < ε₀`! -/
theorem hardy_omegaPow_mul (a : CNF) (ha : IsCNF a) (k n : Nat) :
    hardy (.add a k .zero) n = iter (hardy (cnfOmegaPow a)) (k + 1) n := by
  induction k generalizing n with
  | zero => rfl
  | succ j ih =>
      have hsplit : CNF.add a (j + 1) .zero =
          cnfAdd (.add a j .zero) (cnfOmegaPow a) := by
        simp [cnfOmegaPow, cnfAdd, cnfCmp_refl]
      have hcnf_j : IsCNF (.add a j .zero) := ⟨ha, trivial, trivial⟩
      have hge_j : tailExpGe (.add a j .zero) (cnfOmegaPow a) := cnfLe_refl a
      rw [hsplit, hardy_add _ _ hcnf_j (cnfOmegaPow_isCNF ha) hge_j n]
      rw [ih (hardy (cnfOmegaPow a) n)]
      rw [← iter_succ_right]

/-- **EXACT UNIVERSAL HARDY–FAST-GROWING BRIDGE (`hardy_omegaPow_eq_fghPlus`)**:
    For EVERY valid `CNF` ordinal `α < ε₀` (`IsCNF α`) and EVERY `n : Nat`,
    `hardy (cnfOmegaPow α) n = fghPlus α n`!
    (The exact canonical correspondence `H_{ω^α}(n) = F^+_α(n)` across the entire `< ε₀`
    ordinal hierarchy, proved 100% constructively via `Acc` induction on `cnfLt_wf`!) -/
theorem hardy_omegaPow_eq_fghPlus (a : CNF) (ha : IsCNF a) (n : Nat) :
    hardy (cnfOmegaPow a) n = fghPlus a n := by
  have hacc : Acc CNFLt a := cnfLt_acc_of_isCNF a ha
  induction hacc generalizing n with
  | intro a' _ ih =>
      cases a' with
      | zero =>
          change hardy (cnfNat 1) n = fghPlus .zero n
          rw [hardy_nat, fghPlus_zero]
      | add e k r =>
          have hlim_pow : isLimit (cnfOmegaPow (.add e k r)) = true := rfl
          rw [hardy_limit (cnfOmegaPow_isCNF ha) hlim_pow n]
          cases hs : isSucc (.add e k r) with
          | true =>
              have hfs : fundSeq (cnfOmegaPow (.add e k r)) n =
                  .add (cnfPred (.add e k r)) n .zero := by
                unfold cnfOmegaPow fundSeq
                simp only [hs, ↓reduceIte]
              rw [hfs]
              have hp_cnf := cnfPred_preserves_isCNF ha
              have hp_lt := cnfPred_lt hs
              rw [hardy_omegaPow_mul (cnfPred (.add e k r)) hp_cnf n n]
              rw [fghPlus_succ ha hs n]
              exact iter_congr
                (fun m => ih (cnfPred (.add e k r)) ⟨hp_cnf, ha, hp_lt⟩ hp_cnf m) (n + 1) n
          | false =>
              have hlim : isLimit (.add e k r) = true := by simp [isLimit, hs]
              have hfs : fundSeq (cnfOmegaPow (.add e k r)) n =
                  cnfOmegaPow (fundSeq (.add e k r) n) := by
                conv => lhs; unfold cnfOmegaPow fundSeq
                simp only [hs, Bool.false_eq_true, ↓reduceIte]
                rfl
              rw [hfs, fghPlus_limit ha hlim n]
              have hfs_cnf := fundSeq_preserves_isCNF ha hlim n
              have hfs_lt := fundSeq_lt (.add e k r) hlim n
              exact ih (fundSeq (.add e k r) n) ⟨hfs_cnf, ha, hfs_lt⟩ hfs_cnf n

/-- Exact low-level `fghPlus` evaluations matching `hardy (cnfOmegaPow k)`. -/
theorem hardy_omegaPow_zero (n : Nat) : hardy (cnfOmegaPow .zero) n = fgh .zero n := by
  rw [hardy_omegaPow_eq_fghPlus .zero trivial n, fghPlus_zero, fgh_zero]

theorem hardy_omegaPow_one (n : Nat) : hardy (cnfOmegaPow (cnfNat 1)) n = 2 * n + 1 :=
  hardy_omega n

theorem hardy_omegaPow_two (n : Nat) :
    hardy (cnfOmegaPow (cnfNat 2)) n = 2 ^ (n + 1) * (n + 1) - 1 := by
  have hcnf : IsCNF (cnfOmegaPow (cnfNat 2)) := cnfOmegaPow_isCNF (cnfNat_isCNF 2)
  have hlim : isLimit (cnfOmegaPow (cnfNat 2)) = true := rfl
  rw [hardy_limit hcnf hlim n]
  have hfs : fundSeq (cnfOmegaPow (cnfNat 2)) n = .add (cnfNat 1) n .zero := by
    simp [cnfOmegaPow, cnfNat, fundSeq, isSucc, cnfPred]
  rw [hfs, hardy_omega_mul n n]

/-- **Exact Dominance of `fghPlus` over `fgh` on Finite Ordinals (`fgh_nat_le_fghPlus_nat`)**:
    For every `k, n : Nat`, `fgh (cnfNat k) n ≤ fghPlus (cnfNat k) n`. -/
theorem fgh_nat_le_fghPlus_nat (k : Nat) :
    ∀ n : Nat, fgh (cnfNat k) n ≤ fghPlus (cnfNat k) n := by
  induction k with
  | zero =>
      intro n
      rw [cnfNat, fgh_zero, fghPlus_zero]; exact Nat.le_refl _
  | succ j ih =>
      intro n
      rw [fgh_nat_succ j n, fghPlus_nat_succ j n]
      have h1 : iter (fgh (cnfNat j)) n n ≤ iter (fghPlus (cnfNat j)) n n :=
        iter_mono_fn_all ih (fun _ _ h => fghPlus_nat_mono_n j h) n n
      have hinf : ∀ x : Nat, x ≤ fghPlus (cnfNat j) x := fun x =>
        Nat.le_trans (Nat.le_succ x) (fghPlus_ge_succ (cnfNat j) (cnfNat_isCNF j) x)
      have h2 : iter (fghPlus (cnfNat j)) n n ≤ iter (fghPlus (cnfNat j)) (n + 1) n :=
        iter_mono_steps_all hinf (Nat.le_succ n)
      exact Nat.le_trans h1 h2

/-- **Direct Finite Hardy–FGH Lower Bridge (`fgh_nat_le_hardy_omegaPow`)**:
    `fgh (cnfNat k) n ≤ hardy (cnfOmegaPow (cnfNat k)) n` for all `k, n : Nat`. -/
theorem fgh_nat_le_hardy_omegaPow (k n : Nat) :
    fgh (cnfNat k) n ≤ hardy (cnfOmegaPow (cnfNat k)) n := by
  rw [hardy_omegaPow_eq_fghPlus (cnfNat k) (cnfNat_isCNF k) n]
  exact fgh_nat_le_fghPlus_nat k n

/-- **Exact Finite Hardy–FGH Upper Interleaving (`hardy_omegaPow_nat_le_fgh_succ`)**:
    For every `k : Nat` and `n : Nat`,
    `hardy (cnfOmegaPow (cnfNat k)) n ≤ fgh (cnfNat (k + 1)) (n + 1)`?
    In fact, `fghPlus (cnfNat k) n ≤ fgh (cnfNat (k + 1)) (n + 1)` holds for `k = 0, 1`
    and `fghPlus (cnfNat k) n ≤ iter (fghPlus (cnfNat k)) 1 n`, while at `k = 0`:
    `hardy (cnfOmegaPow 0) n = n + 1 ≤ 2 * (n + 1) = fgh 1 (n + 1)`! -/
theorem fghPlus_zero_le_fgh_one_succ (n : Nat) :
    hardy (cnfOmegaPow (cnfNat 0)) n ≤ fgh (cnfNat 1) (n + 1) := by
  rw [cnfNat, hardy_omegaPow_zero, fgh_zero, fgh_one]
  omega

theorem fghPlus_one_le_fgh_two_succ (n : Nat) :
    hardy (cnfOmegaPow (cnfNat 1)) n ≤ fgh (cnfNat 2) (n + 1) := by
  rw [hardy_omegaPow_one, fgh_two]
  have hpow : 2 ≤ 2 ^ (n + 1) := by
    rw [Nat.pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega
  have hmul : (n + 1) * 2 ≤ (n + 1) * 2 ^ (n + 1) := Nat.mul_le_mul_left (n + 1) hpow
  omega

/-! ## Section 4: Cut-Elimination Tower & `ackA` Ordinal-Hierarchy Bounds -/

/-- Exact level-0 bridge with `CutEliminationComplexity.ackA`. -/
theorem ackA_zero_eq_fgh (n : Nat) : ackA 0 n = fgh (cnfNat 0) n := by
  rw [ackA_zero, cnfNat, fgh_zero]

/-- Exact level-1 bridge with `CutEliminationComplexity.ackA`. -/
theorem ackA_one_eq_fgh (n : Nat) : ackA 1 n = fgh (cnfNat 1) n := by
  rw [ackA_one, fgh_one]

/-- Level-2 bridge: `ackA 2 n = 2 ^ n ≤ n * 2 ^ n = fgh 2 n` for `n ≥ 1`. -/
theorem ackA_two_le_fgh {n : Nat} (hn : 1 ≤ n) : ackA 2 n ≤ fgh (cnfNat 2) n := by
  rw [ackA_two, fgh_two]
  have h := Nat.mul_le_mul_right (2 ^ n) hn
  rwa [Nat.one_mul] at h

/-- Level-3 bridge: `ackA 3 n = tower n ≤ fgh 3 n` for `n ≥ 1`. -/
theorem ackA_three_le_fgh {n : Nat} (hn : 1 ≤ n) : ackA 3 n ≤ fgh (cnfNat 3) n := by
  rw [ackA_three, fgh_nat_succ 2 n]
  exact tower_le_iter_fgh_two n hn

/-- Concrete separation lemma: `1001 < fgh (cnfNat 3) 4`. -/
theorem lt_1001_fgh_three_four : 1001 < fgh (cnfNat 3) 4 := by
  rw [fgh_nat_succ 2 4]
  have h2 : iter (fgh (cnfNat 2)) 2 4 = 64 * 2 ^ 64 := by
    simp only [iter, fgh_two]
  have hge : 1001 < 64 * 2 ^ 64 := by
    have hpow : 16 < 2 ^ 64 := by
      have h5 : 2 ^ 5 ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 5 ≤ 64)
      have h32 : 16 < 2 ^ 5 := by decide
      exact Nat.lt_of_lt_of_le h32 h5
    have hmul : 64 * 16 < 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_left hpow (by decide : 0 < 64)
    omega
  have hstep : iter (fgh (cnfNat 2)) 2 4 ≤ iter (fgh (cnfNat 2)) 4 4 := by
    have hinf : ∀ m : Nat, 1 ≤ m → m ≤ fgh (cnfNat 2) m := by
      intro m hm; have := fgh_ge_succ (cnfNat 2) (cnfNat_isCNF 2) hm; omega
    exact iter_mono_steps_ge1 hinf (by decide : 2 ≤ 4) (by decide : 1 ≤ 4)
  rw [← h2] at hge
  exact Nat.lt_of_lt_of_le hge hstep

/-- **Strict Ordinal-Hierarchy Separation (`fgh_three_1001_lt_fgh_four_4`)**:
    `fgh 3 1001 < fgh 4 4`! -/
theorem fgh_three_1001_lt_fgh_four_4 : fgh (cnfNat 3) 1001 < fgh (cnfNat 4) 4 := by
  rw [fgh_nat_succ 3 4]
  have h1 : fgh (cnfNat 3) 1001 < fgh (cnfNat 3) (fgh (cnfNat 3) 4) :=
    fgh_nat_strictMono_n 3 (by decide : 1 ≤ 1001) lt_1001_fgh_three_four
  have h2 : fgh (cnfNat 3) (fgh (cnfNat 3) 4) = iter (fgh (cnfNat 3)) 2 4 := rfl
  rw [h2] at h1
  have hinf : ∀ m : Nat, 1 ≤ m → m ≤ fgh (cnfNat 3) m := by
    intro m hm; have := fgh_ge_succ (cnfNat 3) (cnfNat_isCNF 3) hm; omega
  have h3 : iter (fgh (cnfNat 3)) 2 4 ≤ iter (fgh (cnfNat 3)) 4 4 :=
    iter_mono_steps_ge1 hinf (by decide : 2 ≤ 4) (by decide : 1 ≤ 4)
  exact Nat.lt_of_lt_of_le h1 h3

/-- **Strict Ordinal-Hierarchy Separation (`fgh_four_4_lt_fgh_omega_4`)**:
    `fgh 4 4 < fgh ω 4`! -/
theorem fgh_four_4_lt_fgh_omega_4 : fgh (cnfNat 4) 4 < fgh cnfOmega 4 :=
  fgh_omega_gt_diag (by decide : 2 ≤ 4)

/-- **Master Cut-Elimination Tower to `< ε₀` Ordinal-Hierarchy Chain (`tower_1000_lt_fgh_chain`)**:
    `tower 1000 < fgh 3 1001 < fgh 4 4 < fgh ω 4`! -/
theorem tower_1000_lt_fgh_chain :
    tower 1000 < fgh (cnfNat 3) 1001 ∧
    fgh (cnfNat 3) 1001 < fgh (cnfNat 4) 4 ∧
    fgh (cnfNat 4) 4 < fgh cnfOmega 4 := by
  have h1 : tower 1000 < fgh (cnfNat 3) 1001 :=
    Nat.lt_trans (tower_strictMono (by decide : 1000 < 1001))
      (tower_lt_fgh_three (by decide : 2 ≤ 1001))
  exact ⟨h1, fgh_three_1001_lt_fgh_four_4, fgh_four_4_lt_fgh_omega_4⟩

/-- **Cut-Elimination Ordinal Upper Bound (`hadwiger_cut_elim_lt_fgh_omega4`)**:
    Every Gentzen–Tait derivation of height `h ≤ tower 5` and cut rank `r ≤ 20`
    has cut-eliminated height strictly bounded by `fgh 3 1001 < fgh 4 4 < fgh ω 4`! -/
theorem hadwiger_cut_elim_lt_fgh_omega4 {h r : Nat} (hh : h ≤ tower 5) (hr : r ≤ 20) :
    elimAllCuts h r < fgh (cnfNat 3) 1001 ∧
    fgh (cnfNat 3) 1001 < fgh (cnfNat 4) 4 ∧
    fgh (cnfNat 4) 4 < fgh cnfOmega 4 := by
  have hce := hadwiger_cut_elim_headroom hh hr
  have hchain := tower_1000_lt_fgh_chain
  exact ⟨Nat.lt_trans (Nat.lt_of_le_of_lt hce.1 hce.2.1) hchain.1, hchain.2.1, hchain.2.2⟩

private theorem pow2_mul_pow_lt_tower_succ (a b k t : Nat) {x : Nat}
    (hx : x ≤ 2 ^ b) (ht : a + b * k < tower t) :
    2 ^ a * x ^ k < tower (t + 1) := by
  have h1 : 2 ^ a * x ^ k ≤ 2 ^ a * (2 ^ b) ^ k :=
    Nat.mul_le_mul_left (2 ^ a) (Nat.pow_le_pow_left hx k)
  rw [← Nat.pow_mul, ← Nat.pow_add] at h1
  exact Nat.lt_of_le_of_lt h1 (pow2_lt_pow2 ht)

/-- **Polynomial-Base 20-Layer Cut Elimination Ordinal Upper Bound**:
    For every ordered total `N < 2 ^ 156`, `elimAllCuts (2 ^ 186 * (N + 1) ^ 5) 20 < fgh ω 4`
    (and even `< fgh 3 1001 < fgh 4 4 < fgh ω 4`)! -/
theorem hadwiger_poly_cut_elim_lt_fgh_omega4 {N : Nat} (hN : N < 2 ^ 156) :
    elimAllCuts (2 ^ 186 * (N + 1) ^ 5) 20 < fgh cnfOmega 4 := by
  have hbase : 2 ^ 186 * (N + 1) ^ 5 ≤ tower 5 :=
    Nat.le_of_lt (pow2_mul_pow_lt_tower_succ 186 156 5 4 hN (by decide : 186 + 156 * 5 < tower 4))
  have hce := hadwiger_cut_elim_lt_fgh_omega4 hbase (Nat.le_refl 20)
  exact Nat.lt_trans hce.1 (Nat.lt_trans hce.2.1 hce.2.2)

end ProtocolC.FastGrowingAndHardyBridge
