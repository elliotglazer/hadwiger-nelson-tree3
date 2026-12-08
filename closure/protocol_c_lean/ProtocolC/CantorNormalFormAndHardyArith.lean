/-!
# Protocol C Pure-Lean Module (`PC-ORD-ARITH`):
# Constructive Cantor Normal Form (`< ε₀`) Ordinal Arithmetic, Well-Foundedness,
# Fundamental Sequences & the Hardy Fast-Growing Hierarchy

Self-contained pure `Init` Lean 4 (`v4.30.0-rc2`, ZERO Mathlib, ZERO external imports,
100% constructive `#print axioms ⊆ {propext, Quot.sound}`).

## Contents
1. **Cantor Normal Form Trees `CNF` (`< ε₀`), Strict Linear Order & Constructive Well-Foundedness**:
   - `CNF` (`zero`, `add e k rest` representing `ω^e · (k + 1) + rest`), `IsCNF`, computable
     `Decidable (IsCNF a)`, total comparator `cnfCmp`, `cnfLt`, `cnfLe`.
   - `cnfLt_irrefl`, `cnfLt_asymm`, `cnfLt_trans`, `cnfLt_trichotomy`.
   - **`cnfLt_wf`**: 100% constructive well-foundedness of `CNFLt a b := IsCNF a ∧ IsCNF b ∧ cnfLt a b`
     via Gentzen–Tait `Acc` tower-accessibility induction (ZERO `Classical.choice`).
2. **Exact `CNF` Addition, Hessenberg Natural Sum & `ω`-Exponentiation**:
   - `cnfNat`, `cnfOmegaPow`, `cnfOmega`, `cnfAdd`, `cnfNatSum`.
   - `cnfAdd_preserves_isCNF`, `cnfAdd_assoc`, `cnfAdd_lt_right`, `cnfNatSum_comm`,
     `cnfNatSum_preserves_isCNF`, `cnfNatSum_strict_mono_left`, `cnfNatSum_strict_mono_right`,
     `cnfOmegaPow_strict_mono`, `cnf_add_le_natSum`.
3. **Canonical Fundamental Sequences `fundSeq α n` & Strict Step Descent (`A2` Foundation)**:
   - `isSucc`, `isLimit`, `cnfPred`, `fundSeq`.
   - `cnfPred_preserves_isCNF`, `cnfPred_lt`, `fundSeq_preserves_isCNF`, `fundSeq_lt`,
     `fundSeq_mono_n`, `fundSeq_cnfAdd`.
4. **Well-Founded Hardy Hierarchy `hardy α n`**:
   - Defined directly by `WellFounded.fix cnfLt_wf` with exact unfolding equations
     `hardy_zero`, `hardy_succ`, `hardy_limit`.
   - `hardy_nat`, `hardy_add` (for additive-normal pairs `tailExpGe a b`), `hardy_add_nat`,
     `hardy_omega` (`2 * n + 1`), `hardy_omega_add` (`2 * (n + k) + 1`),
     `hardy_omega_mul` (`2 ^ (k + 1) * (n + 1) - 1`), `hardy_omega_sq_ge_pow2` (`2 ^ n ≤ H_{ω^2}(n)`),
     and `hardy_ge_self` (`n ≤ H_α(n)`).
-/

namespace ProtocolC.CantorNormalFormAndHardyArith

/-! ## Section 1: Cantor Normal Form Trees `CNF` (`< ε₀`), Linear Order & Well-Foundedness -/

/-- Cantor Normal Form tree below `ε₀`:
    - `zero` represents `0`.
    - `add e k rest` represents `ω^e · (k + 1) + rest`. -/
inductive CNF : Type where
  | zero : CNF
  | add (e : CNF) (k : Nat) (rest : CNF) : CNF
  deriving DecidableEq, Repr

/-- Structural size of a `CNF` tree (for termination of symmetric recursion). -/
def cnfSize : CNF → Nat
  | .zero        => 0
  | .add e _ r   => cnfSize e + cnfSize r + 1

/-- Exact total lexicographic comparator on `CNF` trees. -/
def cnfCmp : CNF → CNF → Ordering
  | .zero, .zero => .eq
  | .zero, .add _ _ _ => .lt
  | .add _ _ _, .zero => .gt
  | .add e1 k1 r1, .add e2 k2 r2 =>
      match cnfCmp e1 e2 with
      | .lt => .lt
      | .gt => .gt
      | .eq =>
          match compare k1 k2 with
          | .lt => .lt
          | .gt => .gt
          | .eq => cnfCmp r1 r2

/-- Strict order `α < β` on `CNF`. -/
def cnfLt (a b : CNF) : Prop := cnfCmp a b = .lt

/-- Non-strict order `α ≤ β` on `CNF`. -/
def cnfLe (a b : CNF) : Prop := cnfLt a b ∨ a = b

instance instDecidableCnfLt (a b : CNF) : Decidable (cnfLt a b) :=
  inferInstanceAs (Decidable (cnfCmp a b = .lt))

instance instDecidableCnfLe (a b : CNF) : Decidable (cnfLe a b) :=
  inferInstanceAs (Decidable (cnfLt a b ∨ a = b))

/-- Small helper lemmas for `Nat` `compare`. -/
private theorem nat_compare_lt_iff (a b : Nat) : compare a b = .lt ↔ a < b := by
  simp only [compare, compareOfLessAndEq]
  cases h : decide (a < b) with
  | true =>
      have hlt := of_decide_eq_true h
      rw [if_pos hlt]; exact ⟨fun _ => hlt, fun _ => rfl⟩
  | false =>
      have hnot := of_decide_eq_false h
      rw [if_neg hnot]
      cases heq : decide (a = b) with
      | true => rw [if_pos (of_decide_eq_true heq)]; exact ⟨fun h => (by cases h), fun h => False.elim (hnot h)⟩
      | false => rw [if_neg (of_decide_eq_false heq)]; exact ⟨fun h => (by cases h), fun h => False.elim (hnot h)⟩

private theorem nat_compare_eq_iff (a b : Nat) : compare a b = .eq ↔ a = b := by
  simp only [compare, compareOfLessAndEq]
  cases h : decide (a < b) with
  | true =>
      have hlt := of_decide_eq_true h
      rw [if_pos hlt]; exact ⟨fun h => (by cases h), fun heq => (by omega)⟩
  | false =>
      have hnot := of_decide_eq_false h
      rw [if_neg hnot]
      cases heq : decide (a = b) with
      | true =>
          have he := of_decide_eq_true heq
          rw [if_pos he]; exact ⟨fun _ => he, fun _ => rfl⟩
      | false =>
          have hne := of_decide_eq_false heq
          rw [if_neg hne]; exact ⟨fun h => (by cases h), fun he => False.elim (hne he)⟩

private theorem nat_compare_gt_iff (a b : Nat) : compare a b = .gt ↔ b < a := by
  simp only [compare, compareOfLessAndEq]
  cases h : decide (a < b) with
  | true =>
      have hlt := of_decide_eq_true h
      rw [if_pos hlt]; exact ⟨fun h => (by cases h), fun hgt => (by omega)⟩
  | false =>
      have hnot := of_decide_eq_false h
      rw [if_neg hnot]
      cases heq : decide (a = b) with
      | true =>
          have he := of_decide_eq_true heq
          rw [if_pos he]; exact ⟨fun h => (by cases h), fun hgt => (by omega)⟩
      | false =>
          have hne := of_decide_eq_false heq
          rw [if_neg hne]; exact ⟨fun _ => (by omega), fun _ => rfl⟩

private theorem nat_compare_refl (a : Nat) : compare a a = .eq :=
  (nat_compare_eq_iff a a).mpr rfl

private theorem nat_compare_swap (a b : Nat) : compare a b = (compare b a).swap := by
  cases h : compare b a with
  | lt =>
      have hlt := (nat_compare_lt_iff b a).mp h
      exact (nat_compare_gt_iff a b).mpr hlt
  | eq =>
      have heq := (nat_compare_eq_iff b a).mp h
      exact (nat_compare_eq_iff a b).mpr heq.symm
  | gt =>
      have hgt := (nat_compare_gt_iff b a).mp h
      exact (nat_compare_lt_iff a b).mpr hgt

theorem cnfCmp_refl (a : CNF) : cnfCmp a a = .eq := by
  induction a with
  | zero => rfl
  | add e k r ihe ihr =>
      simp only [cnfCmp, ihe, nat_compare_refl, ihr]

theorem cnfCmp_eq_iff (a b : CNF) : cnfCmp a b = .eq ↔ a = b := by
  constructor
  · intro h
    induction a generalizing b with
    | zero =>
        cases b with
        | zero => rfl
        | add _ _ _ => cases h
    | add e1 k1 r1 ihe ihr =>
        cases b with
        | zero => cases h
        | add e2 k2 r2 =>
            simp only [cnfCmp] at h
            cases he : cnfCmp e1 e2 with
            | lt => rw [he] at h; cases h
            | gt => rw [he] at h; cases h
            | eq =>
                rw [he] at h
                have heq : e1 = e2 := ihe e2 he
                cases hk : compare k1 k2 with
                | lt => rw [hk] at h; cases h
                | gt => rw [hk] at h; cases h
                | eq =>
                    rw [hk] at h
                    have hkeq : k1 = k2 := (nat_compare_eq_iff k1 k2).mp hk
                    have hreq : r1 = r2 := ihr r2 h
                    rw [heq, hkeq, hreq]
  · intro h; subst h; exact cnfCmp_refl a

theorem cnfCmp_swap (a b : CNF) : cnfCmp a b = (cnfCmp b a).swap := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | add _ _ _ => rfl
  | add e1 k1 r1 ihe ihr =>
      cases b with
      | zero => rfl
      | add e2 k2 r2 =>
          simp only [cnfCmp]
          rw [ihe e2, nat_compare_swap k1 k2, ihr r2]
          cases cnfCmp e2 e1 with
          | lt => rfl
          | gt => rfl
          | eq =>
              cases compare k2 k1 with
              | lt => rfl
              | gt => rfl
              | eq => rfl

theorem cnfCmp_gt_iff (a b : CNF) : cnfCmp a b = .gt ↔ cnfLt b a := by
  unfold cnfLt
  rw [cnfCmp_swap a b]
  cases cnfCmp b a <;> simp [Ordering.swap]

/-- **Irreflexivity (`cnfLt_irrefl`)**. -/
theorem cnfLt_irrefl (a : CNF) : ¬ cnfLt a a := by
  unfold cnfLt
  rw [cnfCmp_refl]
  intro h; cases h

/-- **Asymmetry (`cnfLt_asymm`)**. -/
theorem cnfLt_asymm {a b : CNF} (h : cnfLt a b) : ¬ cnfLt b a := by
  intro hba
  have hgt : cnfCmp a b = .gt := (cnfCmp_gt_iff a b).mpr hba
  unfold cnfLt at h
  rw [h] at hgt
  cases hgt

/-- **Transitivity (`cnfLt_trans`)**: holds unconditionally for all `CNF` trees. -/
theorem cnfLt_trans {a b c : CNF} (hab : cnfLt a b) (hbc : cnfLt b c) : cnfLt a c := by
  induction a generalizing b c with
  | zero =>
      cases c with
      | zero =>
          cases b with
          | zero => cases hab
          | add _ _ _ => cases hbc
      | add _ _ _ => rfl
  | add e1 k1 r1 ihe ihr =>
      cases b with
      | zero => cases hab
      | add e2 k2 r2 =>
          cases c with
          | zero => cases hbc
          | add e3 k3 r3 =>
              unfold cnfLt at hab hbc ⊢
              simp only [cnfCmp] at hab hbc ⊢
              cases he12 : cnfCmp e1 e2 with
              | gt => rw [he12] at hab; cases hab
              | lt =>
                  cases he23 : cnfCmp e2 e3 with
                  | gt => rw [he23] at hbc; cases hbc
                  | lt =>
                      have h13 : cnfCmp e1 e3 = .lt := ihe he12 he23
                      rw [h13]
                  | eq =>
                      have h23 : e2 = e3 := (cnfCmp_eq_iff e2 e3).mp he23
                      rw [← h23, he12]
              | eq =>
                  have h12 : e1 = e2 := (cnfCmp_eq_iff e1 e2).mp he12
                  rw [he12] at hab
                  cases he23 : cnfCmp e2 e3 with
                  | gt => rw [he23] at hbc; cases hbc
                  | lt =>
                      rw [h12, he23]
                  | eq =>
                      have h23 : e2 = e3 := (cnfCmp_eq_iff e2 e3).mp he23
                      rw [h12, he23]
                      rw [he23] at hbc
                      cases hk12 : compare k1 k2 with
                      | gt => rw [hk12] at hab; cases hab
                      | lt =>
                          have hlt12 := (nat_compare_lt_iff k1 k2).mp hk12
                          cases hk23 : compare k2 k3 with
                          | gt => rw [hk23] at hbc; cases hbc
                          | lt =>
                              have hlt23 := (nat_compare_lt_iff k2 k3).mp hk23
                              rw [(nat_compare_lt_iff k1 k3).mpr (by omega)]
                          | eq =>
                              have heq23 := (nat_compare_eq_iff k2 k3).mp hk23
                              rw [(nat_compare_lt_iff k1 k3).mpr (by omega)]
                      | eq =>
                          have heq12 := (nat_compare_eq_iff k1 k2).mp hk12
                          rw [hk12] at hab
                          cases hk23 : compare k2 k3 with
                          | gt => rw [hk23] at hbc; cases hbc
                          | lt =>
                              have hlt23 := (nat_compare_lt_iff k2 k3).mp hk23
                              rw [(nat_compare_lt_iff k1 k3).mpr (by omega)]
                          | eq =>
                              have heq23 := (nat_compare_eq_iff k2 k3).mp hk23
                              rw [hk23] at hbc
                              rw [(nat_compare_eq_iff k1 k3).mpr (by omega)]
                              exact ihr hab hbc

/-- **Strict Linear Trichotomy (`cnfLt_trichotomy`)**. -/
theorem cnfLt_trichotomy (a b : CNF) : cnfLt a b ∨ a = b ∨ cnfLt b a := by
  cases h : cnfCmp a b with
  | lt => exact Or.inl h
  | eq => exact Or.inr (Or.inl ((cnfCmp_eq_iff a b).mp h))
  | gt => exact Or.inr (Or.inr ((cnfCmp_gt_iff a b).mp h))

theorem cnfLe_refl (a : CNF) : cnfLe a a := Or.inr rfl

theorem cnfLe_of_lt {a b : CNF} (h : cnfLt a b) : cnfLe a b := Or.inl h

theorem cnfLe_trans {a b c : CNF} (hab : cnfLe a b) (hbc : cnfLe b c) : cnfLe a c := by
  rcases hab with h1 | rfl
  · rcases hbc with h2 | rfl
    · exact Or.inl (cnfLt_trans h1 h2)
    · exact Or.inl h1
  · exact hbc

theorem cnfLt_of_le_of_lt {a b c : CNF} (hab : cnfLe a b) (hbc : cnfLt b c) : cnfLt a c := by
  rcases hab with h1 | rfl
  · exact cnfLt_trans h1 hbc
  · exact hbc

theorem cnfLt_of_lt_of_le {a b c : CNF} (hab : cnfLt a b) (hbc : cnfLe b c) : cnfLt a c := by
  rcases hbc with h2 | rfl
  · exact cnfLt_trans hab h2
  · exact hab

theorem cnfLe_zero_left (a : CNF) : cnfLe .zero a := by
  cases a with
  | zero => exact Or.inr rfl
  | add _ _ _ => exact Or.inl rfl

theorem not_cnfLt_zero (a : CNF) : ¬ cnfLt a .zero := by
  cases a with
  | zero => intro h; cases h
  | add _ _ _ => intro h; cases h

/-- Leading exponent strictly bounded by `e`. -/
def leadExpLt (e : CNF) : CNF → Prop
  | .zero        => True
  | .add e' _ _  => cnfLt e' e

/-- Strict Cantor Normal Form validity predicate (exponents strictly descending). -/
def IsCNF : CNF → Prop
  | .zero        => True
  | .add e _ r   => IsCNF e ∧ IsCNF r ∧ leadExpLt e r

/-- Computable Boolean mirror of `IsCNF` (gives constructive `Decidable (IsCNF a)`). -/
def leadExpLtBool (e : CNF) : CNF → Bool
  | .zero        => true
  | .add e' _ _  => decide (cnfLt e' e)

def isCNFBool : CNF → Bool
  | .zero        => true
  | .add e _ r   => isCNFBool e && isCNFBool r && leadExpLtBool e r

theorem leadExpLtBool_iff (e a : CNF) : leadExpLtBool e a = true ↔ leadExpLt e a := by
  cases a with
  | zero => simp [leadExpLtBool, leadExpLt]
  | add e' _ _ =>
      simp only [leadExpLtBool, leadExpLt]
      exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem isCNFBool_iff (a : CNF) : isCNFBool a = true ↔ IsCNF a := by
  induction a with
  | zero => simp [isCNFBool, IsCNF]
  | add e k r ihe ihr =>
      simp only [isCNFBool, IsCNF, Bool.and_eq_true, ihe, ihr, leadExpLtBool_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Constructive `Decidable (IsCNF a)` instance (ZERO `Classical.choice`). -/
instance instDecidableIsCNF (a : CNF) : Decidable (IsCNF a) :=
  match h : isCNFBool a with
  | true  => isTrue ((isCNFBool_iff a).mp h)
  | false => isFalse (fun ha => by
      have ht := (isCNFBool_iff a).mpr ha
      rw [h] at ht; cases ht)

theorem leadExpLt_mono {e1 e2 a : CNF} (h : cnfLe e1 e2) (ha : leadExpLt e1 a) :
    leadExpLt e2 a := by
  cases a with
  | zero => trivial
  | add e' _ _ => exact cnfLt_of_lt_of_le ha h

/-- Restricted strict order on valid `CNF` ordinals (`< ε₀`). -/
def CNFLt (a b : CNF) : Prop := IsCNF a ∧ IsCNF b ∧ cnfLt a b

/-- **Tower-Accessibility Predicate** (Gentzen–Tait constructive `Acc` method):
    Every valid CNF strictly below `ω^e` is accessible under `CNFLt`. -/
private def TowerAcc (e : CNF) : Prop :=
  ∀ a : CNF, IsCNF a → leadExpLt e a → Acc CNFLt a

private theorem acc_zero : Acc CNFLt .zero :=
  Acc.intro .zero (fun b hb => False.elim (not_cnfLt_zero b hb.2.2))

/-- If every CNF `< ω^e` is accessible (`TowerAcc e`), then `ω^e · (k + 1) + r` is accessible
    for EVERY `k : Nat` and EVERY valid `r` with `leadExpLt e r`. -/
private theorem towerAcc_add {e : CNF} (he : IsCNF e) (ht : TowerAcc e) :
    ∀ (k : Nat) (r : CNF), IsCNF r → leadExpLt e r → Acc CNFLt (.add e k r) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
      intro r hr hler
      have hr_acc : Acc CNFLt r := ht r hr hler
      induction hr_acc with
      | intro r' _ ihr' =>
          apply Acc.intro
          intro b ⟨hb_cnf, _, hblt⟩
          cases b with
          | zero => exact acc_zero
          | add e' k' r'' =>
              unfold cnfLt at hblt
              simp only [cnfCmp] at hblt
              cases hcmp : cnfCmp e' e with
              | gt => rw [hcmp] at hblt; cases hblt
              | lt =>
                  exact ht (.add e' k' r'') hb_cnf hcmp
              | eq =>
                  have heq : e' = e := (cnfCmp_eq_iff e' e).mp hcmp
                  subst heq
                  rw [hcmp] at hblt
                  cases hk : compare k' k with
                  | gt => rw [hk] at hblt; cases hblt
                  | lt =>
                      have hlt_k : k' < k := (nat_compare_lt_iff k' k).mp hk
                      exact ihk k' hlt_k r'' hb_cnf.2.1 hb_cnf.2.2
                  | eq =>
                      have hkeq : k' = k := (nat_compare_eq_iff k' k).mp hk
                      subst hkeq
                      rw [hk] at hblt
                      exact ihr' r'' ⟨hb_cnf.2.1, hr, hblt⟩ hb_cnf.2.1 hb_cnf.2.2

/-- Accessibility of `e` implies `TowerAcc e` (proved constructively by `Acc.rec` on `e`). -/
private theorem towerAcc_of_acc {e : CNF} (hacc : Acc CNFLt e) : IsCNF e → TowerAcc e := by
  induction hacc with
  | intro e' _ ih =>
      intro he' a ha hlt
      cases a with
      | zero => exact acc_zero
      | add e1 k1 r1 =>
          have ht1 : TowerAcc e1 := ih e1 ⟨ha.1, he', hlt⟩ ha.1
          exact towerAcc_add ha.1 ht1 k1 r1 ha.2.1 ha.2.2

/-- Every valid `CNF` ordinal is accessible under `CNFLt` (structural induction on `CNF`). -/
theorem cnfLt_acc_of_isCNF (a : CNF) (ha : IsCNF a) : Acc CNFLt a := by
  induction a with
  | zero => exact acc_zero
  | add e k r ihe _ =>
      have he_acc : Acc CNFLt e := ihe ha.1
      have ht : TowerAcc e := towerAcc_of_acc he_acc ha.1
      exact towerAcc_add ha.1 ht k r ha.2.1 ha.2.2

/-- **Constructive Well-Foundedness of `< ε₀` (`cnfLt_wf`)**:
    100% constructive (`ZERO` `Classical.choice`)! -/
theorem cnfLt_wf : WellFounded (fun a b => IsCNF a ∧ IsCNF b ∧ cnfLt a b) :=
  WellFounded.intro (fun a => Acc.intro a (fun b hb => cnfLt_acc_of_isCNF b hb.1))

/-! ## Section 2: Exact `CNF` Addition, Hessenberg Natural Sum & `ω`-Exponentiation -/

/-- Embedding `Nat → CNF`: `0 ↦ zero`, `n + 1 ↦ ω^0 · (n + 1)`. -/
def cnfNat : Nat → CNF
  | 0     => .zero
  | n + 1 => .add .zero n .zero

/-- `ω`-exponentiation `e ↦ ω^e`. -/
def cnfOmegaPow (e : CNF) : CNF := .add e 0 .zero

/-- First infinite ordinal `ω = ω^1`. -/
def cnfOmega : CNF := cnfOmegaPow (cnfNat 1)

theorem cnfNat_isCNF (n : Nat) : IsCNF (cnfNat n) := by
  cases n with
  | zero => trivial
  | succ k => exact ⟨trivial, trivial, trivial⟩

theorem cnfOmegaPow_isCNF {e : CNF} (he : IsCNF e) : IsCNF (cnfOmegaPow e) :=
  ⟨he, trivial, trivial⟩

theorem cnfOmega_isCNF : IsCNF cnfOmega :=
  cnfOmegaPow_isCNF (cnfNat_isCNF 1)

/-- **`ω`-Exponentiation Strict Monotonicity (`cnfOmegaPow_strict_mono`)**:
    `e₁ < e₂ → ω^{e₁} < ω^{e₂}`. -/
theorem cnfOmegaPow_strict_mono {e1 e2 : CNF} (h : cnfLt e1 e2) :
    cnfLt (cnfOmegaPow e1) (cnfOmegaPow e2) := by
  unfold cnfLt at h ⊢
  unfold cnfOmegaPow
  simp only [cnfCmp, h]

theorem cnfNat_lt_iff (m n : Nat) : cnfLt (cnfNat m) (cnfNat n) ↔ m < n := by
  cases m with
  | zero =>
      cases n with
      | zero => simp [cnfNat, cnfLt, cnfCmp]
      | succ k => simp [cnfNat, cnfLt, cnfCmp]
  | succ j =>
      cases n with
      | zero => simp [cnfNat, cnfLt, cnfCmp]
      | succ k =>
          unfold cnfNat cnfLt
          simp only [cnfCmp]
          cases hc : compare j k with
          | lt =>
              have hlt := (nat_compare_lt_iff j k).mp hc
              exact ⟨fun _ => (by omega), fun _ => rfl⟩
          | eq =>
              have heq := (nat_compare_eq_iff j k).mp hc
              exact ⟨fun h => (by cases h), fun h => (by omega)⟩
          | gt =>
              have hgt := (nat_compare_gt_iff j k).mp hc
              exact ⟨fun h => (by cases h), fun h => (by omega)⟩

/-- Standard ordinal addition `cnfAdd` (absorbing smaller leading terms on the left). -/
def cnfAdd : CNF → CNF → CNF
  | .zero, b => b
  | a, .zero => a
  | .add e1 k1 r1, .add e2 k2 r2 =>
      match cnfCmp e1 e2 with
      | .lt => .add e2 k2 r2
      | .eq => .add e1 (k1 + k2 + 1) r2
      | .gt => .add e1 k1 (cnfAdd r1 (.add e2 k2 r2))

theorem cnfAdd_zero_left (a : CNF) : cnfAdd .zero a = a := rfl

theorem cnfAdd_zero_right (a : CNF) : cnfAdd a .zero = a := by
  cases a <;> rfl

theorem cnfAdd_nat (m n : Nat) : cnfAdd (cnfNat m) (cnfNat n) = cnfNat (m + n) := by
  cases m with
  | zero => simp [cnfNat, cnfAdd]
  | succ j =>
      cases n with
      | zero => simp [cnfNat, cnfAdd]
      | succ k =>
          have h : j + 1 + (k + 1) = (j + k + 1) + 1 := by omega
          rw [h]
          simp only [cnfNat, cnfAdd, cnfCmp]

theorem leadExpLt_cnfAdd {e a b : CNF} (ha : leadExpLt e a) (hb : leadExpLt e b) :
    leadExpLt e (cnfAdd a b) := by
  cases a with
  | zero => exact hb
  | add e1 k1 r1 =>
      cases b with
      | zero => exact ha
      | add e2 k2 r2 =>
          simp only [cnfAdd]
          cases cnfCmp e1 e2 with
          | lt => exact hb
          | eq => exact ha
          | gt => exact ha

/-- **Ordinal Addition Preserves `IsCNF` (`cnfAdd_preserves_isCNF`)**. -/
theorem cnfAdd_preserves_isCNF {a b : CNF} (ha : IsCNF a) (hb : IsCNF b) :
    IsCNF (cnfAdd a b) := by
  induction a with
  | zero => exact hb
  | add e1 k1 r1 _ ihr1 =>
      cases b with
      | zero => exact ha
      | add e2 k2 r2 =>
          simp only [cnfAdd]
          cases hcmp : cnfCmp e1 e2 with
          | lt => exact hb
          | eq =>
              have heq : e1 = e2 := (cnfCmp_eq_iff e1 e2).mp hcmp
              rw [heq]
              exact ⟨hb.1, hb.2.1, hb.2.2⟩
          | gt =>
              have hgt : cnfLt e2 e1 := (cnfCmp_gt_iff e1 e2).mp hcmp
              exact ⟨ha.1, ihr1 ha.2.1, leadExpLt_cnfAdd ha.2.2 hgt⟩

/-- **Associativity of Ordinal Addition (`cnfAdd_assoc`)**. -/
theorem cnfAdd_assoc (a b c : CNF) :
    cnfAdd (cnfAdd a b) c = cnfAdd a (cnfAdd b c) := by
  induction a with
  | zero => simp [cnfAdd_zero_left]
  | add e1 k1 r1 _ ihr1 =>
      cases b with
      | zero => simp [cnfAdd_zero_left, cnfAdd_zero_right]
      | add e2 k2 r2 =>
          cases c with
          | zero => simp [cnfAdd_zero_right]
          | add e3 k3 r3 =>
              simp only [cnfAdd]
              cases h12 : cnfCmp e1 e2 with
              | lt =>
                  cases h23 : cnfCmp e2 e3 with
                  | lt =>
                      have h13 : cnfCmp e1 e3 = .lt := cnfLt_trans h12 h23
                      simp only [cnfAdd, h13, h23]
                  | eq =>
                      have heq23 : e2 = e3 := (cnfCmp_eq_iff e2 e3).mp h23
                      rw [← heq23]
                      simp only [cnfAdd, h12, cnfCmp_refl]
                  | gt =>
                      simp only [cnfAdd, h12, h23]
              | eq =>
                  have heq12 : e1 = e2 := (cnfCmp_eq_iff e1 e2).mp h12
                  subst heq12
                  cases h13 : cnfCmp e1 e3 with
                  | lt => simp only [cnfAdd, h13]
                  | eq =>
                      simp only [cnfAdd, h13, cnfCmp_refl]
                      congr 1; omega
                  | gt => simp only [cnfAdd, h13, cnfCmp_refl]
              | gt =>
                  have hgt12 : cnfLt e2 e1 := (cnfCmp_gt_iff e1 e2).mp h12
                  cases h23 : cnfCmp e2 e3 with
                  | lt =>
                      simp only [cnfAdd]
                      cases h13 : cnfCmp e1 e3 with
                      | lt => rfl
                      | eq => rfl
                      | gt =>
                          dsimp only
                          congr 1
                          have h := ihr1
                          simp only [cnfAdd, h23] at h
                          exact h
                  | eq =>
                      have heq23 : e2 = e3 := (cnfCmp_eq_iff e2 e3).mp h23
                      rw [← heq23]
                      simp only [cnfAdd, h12]
                      congr 1
                      have h := ihr1
                      simp only [cnfAdd, ← heq23, cnfCmp_refl] at h
                      exact h
                  | gt =>
                      simp only [cnfAdd, h12]
                      have hgt23 : cnfLt e3 e2 := (cnfCmp_gt_iff e2 e3).mp h23
                      have hgt13 : cnfCmp e1 e3 = .gt :=
                        (cnfCmp_gt_iff e1 e3).mpr (cnfLt_trans hgt23 hgt12)
                      rw [hgt13]
                      dsimp only
                      congr 1
                      have h := ihr1
                      simp only [cnfAdd, h23] at h
                      exact h

/-- **Strict Right Monotonicity of Ordinal Addition (`cnfAdd_lt_right`)**:
    `b < c → a + b < a + c`. -/
theorem cnfAdd_lt_right (a : CNF) {b c : CNF} (hbc : cnfLt b c) :
    cnfLt (cnfAdd a b) (cnfAdd a c) := by
  induction a with
  | zero => exact hbc
  | add e1 k1 r1 _ ihr1 =>
      cases c with
      | zero => exact False.elim (not_cnfLt_zero b hbc)
      | add e3 k3 r3 =>
          cases b with
          | zero =>
              simp only [cnfAdd]
              cases h13 : cnfCmp e1 e3 with
              | lt =>
                  unfold cnfLt; simp only [cnfCmp, h13]
              | eq =>
                  have heq : e1 = e3 := (cnfCmp_eq_iff e1 e3).mp h13
                  subst heq
                  unfold cnfLt; simp only [cnfCmp, cnfCmp_refl]
                  rw [(nat_compare_lt_iff k1 (k1 + k3 + 1)).mpr (by omega)]
              | gt =>
                  unfold cnfLt; simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
                  rw [cnfAdd_zero_right] at ihr1
                  exact ihr1
          | add e2 k2 r2 =>
              simp only [cnfAdd]
              unfold cnfLt at hbc
              simp only [cnfCmp] at hbc
              cases h23 : cnfCmp e2 e3 with
              | gt => rw [h23] at hbc; cases hbc
              | lt =>
                  cases h12 : cnfCmp e1 e2 with
                  | lt =>
                      have h13 : cnfCmp e1 e3 = .lt := cnfLt_trans h12 h23
                      rw [h13]
                      unfold cnfLt; simp only [cnfCmp, h23]
                  | eq =>
                      have heq : e1 = e2 := (cnfCmp_eq_iff e1 e2).mp h12
                      subst heq
                      rw [h23]
                      unfold cnfLt; simp only [cnfCmp, h23]
                  | gt =>
                      cases h13 : cnfCmp e1 e3 with
                      | lt =>
                          unfold cnfLt; simp only [cnfCmp, h13]
                      | eq =>
                          have heq : e1 = e3 := (cnfCmp_eq_iff e1 e3).mp h13
                          subst heq
                          unfold cnfLt; simp only [cnfCmp, cnfCmp_refl]
                          rw [(nat_compare_lt_iff k1 (k1 + k3 + 1)).mpr (by omega)]
                      | gt =>
                          unfold cnfLt; simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
                          exact ihr1
              | eq =>
                  have heq23 : e2 = e3 := (cnfCmp_eq_iff e2 e3).mp h23
                  subst heq23
                  rw [h23] at hbc
                  cases h12 : cnfCmp e1 e2 with
                  | lt =>
                      unfold cnfLt; simp only [cnfCmp, cnfCmp_refl]
                      exact hbc
                  | eq =>
                      have heq12 : e1 = e2 := (cnfCmp_eq_iff e1 e2).mp h12
                      subst heq12
                      unfold cnfLt; simp only [cnfCmp, cnfCmp_refl]
                      cases hk : compare k2 k3 with
                      | gt => rw [hk] at hbc; cases hbc
                      | lt =>
                          have hlt := (nat_compare_lt_iff k2 k3).mp hk
                          rw [(nat_compare_lt_iff (k1 + k2 + 1) (k1 + k3 + 1)).mpr (by omega)]
                      | eq =>
                          have hkeq := (nat_compare_eq_iff k2 k3).mp hk
                          subst hkeq
                          rw [hk] at hbc
                          rw [nat_compare_refl]
                          exact hbc
                  | gt =>
                      unfold cnfLt; simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
                      exact ihr1

/-- Commutative Hessenberg Natural Sum `cnfNatSum` (`α ⊕ β`). -/
def cnfNatSum (a b : CNF) : CNF :=
  match a, b with
  | .zero, b => b
  | a, .zero => a
  | .add e1 k1 r1, .add e2 k2 r2 =>
      match cnfCmp e1 e2 with
      | .gt => .add e1 k1 (cnfNatSum r1 (.add e2 k2 r2))
      | .lt => .add e2 k2 (cnfNatSum (.add e1 k1 r1) r2)
      | .eq => .add e1 (k1 + k2 + 1) (cnfNatSum r1 r2)
termination_by cnfSize a + cnfSize b
decreasing_by
  all_goals simp only [cnfSize]; omega

theorem cnfNatSum_zero_left (a : CNF) : cnfNatSum .zero a = a := by
  unfold cnfNatSum; rfl

theorem cnfNatSum_zero_right (a : CNF) : cnfNatSum a .zero = a := by
  cases a <;> unfold cnfNatSum <;> rfl

/-- **Commutativity of Hessenberg Natural Sum (`cnfNatSum_comm`)**: `α ⊕ β = β ⊕ α`. -/
theorem cnfNatSum_comm (a b : CNF) : cnfNatSum a b = cnfNatSum b a := by
  suffices ∀ (n : Nat) (x y : CNF), cnfSize x + cnfSize y ≤ n →
      cnfNatSum x y = cnfNatSum y x from
    this (cnfSize a + cnfSize b) a b (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
      intro x y hsz
      cases x with
      | zero => rw [cnfNatSum_zero_left, cnfNatSum_zero_right]
      | add _ _ _ => simp [cnfSize] at hsz
  | succ m ih =>
      intro x y hsz
      cases x with
      | zero => rw [cnfNatSum_zero_left, cnfNatSum_zero_right]
      | add e1 k1 r1 =>
          cases y with
          | zero => rw [cnfNatSum_zero_left, cnfNatSum_zero_right]
          | add e2 k2 r2 =>
              conv => lhs; unfold cnfNatSum
              conv => rhs; unfold cnfNatSum
              rw [cnfCmp_swap e2 e1]
              cases h12 : cnfCmp e1 e2 with
              | lt =>
                  simp only [Ordering.swap]
                  congr 1
                  exact ih (.add e1 k1 r1) r2 (by simp [cnfSize] at hsz ⊢; omega)
              | gt =>
                  simp only [Ordering.swap]
                  congr 1
                  exact ih r1 (.add e2 k2 r2) (by simp [cnfSize] at hsz ⊢; omega)
              | eq =>
                  have heq : e1 = e2 := (cnfCmp_eq_iff e1 e2).mp h12
                  subst heq
                  simp only [Ordering.swap]
                  have hk : k1 + k2 + 1 = k2 + k1 + 1 := by omega
                  rw [hk, ih r1 r2 (by simp [cnfSize] at hsz ⊢; omega)]

theorem leadExpLt_cnfNatSum {e a b : CNF} (ha : leadExpLt e a) (hb : leadExpLt e b) :
    leadExpLt e (cnfNatSum a b) := by
  cases a with
  | zero => rw [cnfNatSum_zero_left]; exact hb
  | add e1 k1 r1 =>
      cases b with
      | zero => rw [cnfNatSum_zero_right]; exact ha
      | add e2 k2 r2 =>
          unfold cnfNatSum
          cases cnfCmp e1 e2 with
          | gt => exact ha
          | lt => exact hb
          | eq => exact ha

/-- **Hessenberg Natural Sum Preserves `IsCNF` (`cnfNatSum_preserves_isCNF`)**. -/
theorem cnfNatSum_preserves_isCNF {a b : CNF} (ha : IsCNF a) (hb : IsCNF b) :
    IsCNF (cnfNatSum a b) := by
  suffices ∀ (n : Nat) (x y : CNF), cnfSize x + cnfSize y ≤ n →
      IsCNF x → IsCNF y → IsCNF (cnfNatSum x y) from
    this (cnfSize a + cnfSize b) a b (Nat.le_refl _) ha hb
  intro n
  induction n with
  | zero =>
      intro x y hsz hx hy
      cases x with
      | zero => rw [cnfNatSum_zero_left]; exact hy
      | add _ _ _ => simp [cnfSize] at hsz
  | succ m ih =>
      intro x y hsz hx hy
      cases x with
      | zero => rw [cnfNatSum_zero_left]; exact hy
      | add e1 k1 r1 =>
          cases y with
          | zero => rw [cnfNatSum_zero_right]; exact hx
          | add e2 k2 r2 =>
              unfold cnfNatSum
              cases h12 : cnfCmp e1 e2 with
              | gt =>
                  have hgt : cnfLt e2 e1 := (cnfCmp_gt_iff e1 e2).mp h12
                  refine ⟨hx.1, ih r1 (.add e2 k2 r2) (by simp [cnfSize] at hsz ⊢; omega) hx.2.1 hy, ?_⟩
                  exact leadExpLt_cnfNatSum hx.2.2 hgt
              | lt =>
                  refine ⟨hy.1, ih (.add e1 k1 r1) r2 (by simp [cnfSize] at hsz ⊢; omega) hx hy.2.1, ?_⟩
                  exact leadExpLt_cnfNatSum h12 hy.2.2
              | eq =>
                  have heq : e1 = e2 := (cnfCmp_eq_iff e1 e2).mp h12
                  subst heq
                  refine ⟨hx.1, ih r1 r2 (by simp [cnfSize] at hsz ⊢; omega) hx.2.1 hy.2.1, ?_⟩
                  exact leadExpLt_cnfNatSum hx.2.2 hy.2.2

/-- **Strict Left Monotonicity of Hessenberg Natural Sum (`cnfNatSum_strict_mono_left`)**:
    `a₁ < a₂ → a₁ ⊕ b < a₂ ⊕ b` (unconditional on `CNF` trees!). -/
theorem cnfNatSum_strict_mono_left {a1 a2 : CNF} (b : CNF) (h : cnfLt a1 a2) :
    cnfLt (cnfNatSum a1 b) (cnfNatSum a2 b) := by
  suffices ∀ (n : Nat) (x1 x2 y : CNF), cnfSize x1 + cnfSize x2 + cnfSize y ≤ n →
      cnfLt x1 x2 → cnfLt (cnfNatSum x1 y) (cnfNatSum x2 y) from
    this (cnfSize a1 + cnfSize a2 + cnfSize b) a1 a2 b (Nat.le_refl _) h
  intro n
  induction n with
  | zero =>
      intro x1 x2 y hsz hlt
      cases x2 with
      | zero => exact False.elim (not_cnfLt_zero x1 hlt)
      | add _ _ _ => simp [cnfSize] at hsz
  | succ m ih =>
      intro x1 x2 y hsz hlt
      cases y with
      | zero => rw [cnfNatSum_zero_right, cnfNatSum_zero_right]; exact hlt
      | add ey ky ry =>
          cases x2 with
          | zero => exact False.elim (not_cnfLt_zero x1 hlt)
          | add e2 k2 r2 =>
              cases x1 with
              | zero =>
                  rw [cnfNatSum_zero_left]
                  conv => rhs; unfold cnfNatSum
                  cases h2y : cnfCmp e2 ey with
                  | gt =>
                      have hlt_ye2 : cnfCmp ey e2 = .lt := (cnfCmp_gt_iff e2 ey).mp h2y
                      unfold cnfLt; simp only [cnfCmp, hlt_ye2]
                  | eq =>
                      have heq : e2 = ey := (cnfCmp_eq_iff e2 ey).mp h2y
                      subst heq
                      unfold cnfLt; simp only [cnfCmp, cnfCmp_refl]
                      rw [(nat_compare_lt_iff ky (k2 + ky + 1)).mpr (by omega)]
                  | lt =>
                      unfold cnfLt; simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
                      have hsub := ih .zero (.add e2 k2 r2) ry (by simp [cnfSize] at hsz ⊢; omega) rfl
                      rw [cnfNatSum_zero_left] at hsub
                      exact hsub
              | add e1 k1 r1 =>
                  conv => lhs; unfold cnfNatSum
                  conv => rhs; unfold cnfNatSum
                  unfold cnfLt at hlt
                  simp only [cnfCmp] at hlt
                  cases h12 : cnfCmp e1 e2 with
                  | gt => rw [h12] at hlt; cases hlt
                  | lt =>
                      cases h2y : cnfCmp e2 ey with
                      | gt =>
                          cases h1y : cnfCmp e1 ey with
                          | gt =>
                              unfold cnfLt; simp only [cnfCmp, h12]
                          | eq =>
                              have heq : e1 = ey := (cnfCmp_eq_iff e1 ey).mp h1y
                              subst heq
                              unfold cnfLt; simp only [cnfCmp, h12]
                          | lt =>
                              have hlt_ye2 : cnfCmp ey e2 = .lt := (cnfCmp_gt_iff e2 ey).mp h2y
                              unfold cnfLt; simp only [cnfCmp, hlt_ye2]
                      | eq =>
                          have heq2y : e2 = ey := (cnfCmp_eq_iff e2 ey).mp h2y
                          subst heq2y
                          rw [h12]
                          unfold cnfLt; simp only [cnfCmp, cnfCmp_refl]
                          rw [(nat_compare_lt_iff ky (k2 + ky + 1)).mpr (by omega)]
                      | lt =>
                          have h1y : cnfCmp e1 ey = .lt := cnfLt_trans h12 h2y
                          rw [h1y]
                          unfold cnfLt; simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
                          exact ih (.add e1 k1 r1) (.add e2 k2 r2) ry
                            (by simp [cnfSize] at hsz ⊢; omega)
                            (by unfold cnfLt; simp only [cnfCmp, h12])
                  | eq =>
                      have heq12 : e1 = e2 := (cnfCmp_eq_iff e1 e2).mp h12
                      subst heq12
                      rw [h12] at hlt
                      cases h1y : cnfCmp e1 ey with
                      | gt =>
                          unfold cnfLt; simp only [cnfCmp, cnfCmp_refl]
                          cases hk : compare k1 k2 with
                          | gt => rw [hk] at hlt; cases hlt
                          | lt => rfl
                          | eq =>
                              have hkeq := (nat_compare_eq_iff k1 k2).mp hk
                              subst hkeq
                              rw [hk] at hlt
                              exact ih r1 r2 (.add ey ky ry) (by simp [cnfSize] at hsz ⊢; omega) hlt
                      | eq =>
                          unfold cnfLt; simp only [cnfCmp, cnfCmp_refl]
                          cases hk : compare k1 k2 with
                          | gt => rw [hk] at hlt; cases hlt
                          | lt =>
                              have hlt_k := (nat_compare_lt_iff k1 k2).mp hk
                              rw [(nat_compare_lt_iff (k1 + ky + 1) (k2 + ky + 1)).mpr (by omega)]
                          | eq =>
                              have hkeq := (nat_compare_eq_iff k1 k2).mp hk
                              subst hkeq
                              rw [hk] at hlt
                              rw [nat_compare_refl]
                              exact ih r1 r2 ry (by simp [cnfSize] at hsz ⊢; omega) hlt
                      | lt =>
                          unfold cnfLt; simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
                          exact ih (.add e1 k1 r1) (.add e1 k2 r2) ry
                            (by simp [cnfSize] at hsz ⊢; omega)
                            (by unfold cnfLt; simp only [cnfCmp, cnfCmp_refl]; exact hlt)

/-- Strict Right Monotonicity of Hessenberg Natural Sum (`cnfNatSum_strict_mono_right`). -/
theorem cnfNatSum_strict_mono_right (a : CNF) {b1 b2 : CNF} (h : cnfLt b1 b2) :
    cnfLt (cnfNatSum a b1) (cnfNatSum a b2) := by
  rw [cnfNatSum_comm a b1, cnfNatSum_comm a b2]
  exact cnfNatSum_strict_mono_left a h

/-- **Ordinal Sum Bounded by Natural Sum (`cnf_add_le_natSum`)**: `α + β ≤ α ⊕ β`! -/
theorem cnf_add_le_natSum (a b : CNF) : cnfLe (cnfAdd a b) (cnfNatSum a b) := by
  induction a generalizing b with
  | zero => rw [cnfAdd_zero_left, cnfNatSum_zero_left]; exact cnfLe_refl b
  | add e1 k1 r1 _ ihr1 =>
      cases b with
      | zero => rw [cnfAdd_zero_right, cnfNatSum_zero_right]; exact cnfLe_refl _
      | add e2 k2 r2 =>
          simp only [cnfAdd]
          conv => rhs; unfold cnfNatSum
          cases h12 : cnfCmp e1 e2 with
          | lt =>
              have hlt : cnfLt r2 (cnfNatSum (.add e1 k1 r1) r2) := by
                have hsub := cnfNatSum_strict_mono_left r2 (show cnfLt .zero (.add e1 k1 r1) from rfl)
                rwa [cnfNatSum_zero_left] at hsub
              left
              unfold cnfLt; simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
              exact hlt
          | eq =>
              have heq : e1 = e2 := (cnfCmp_eq_iff e1 e2).mp h12
              subst heq
              cases r1 with
              | zero =>
                  dsimp only
                  rw [cnfNatSum_zero_left]
                  exact cnfLe_refl _
              | add er1 kr1 rr1 =>
                  have hlt : cnfLt r2 (cnfNatSum (.add er1 kr1 rr1) r2) := by
                    have hsub := cnfNatSum_strict_mono_left r2
                      (show cnfLt .zero (.add er1 kr1 rr1) from rfl)
                    rwa [cnfNatSum_zero_left] at hsub
                  left
                  unfold cnfLt; simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
                  exact hlt
          | gt =>
              rcases ihr1 (.add e2 k2 r2) with hlt | heq
              · left
                unfold cnfLt; simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
                exact hlt
              · right; rw [heq]

/-! ## Section 3: Canonical Fundamental Sequences `fundSeq α n` & Strict Step Descent -/

/-- Decidable successor classification on `CNF`: trailing term has exponent `0`. -/
def isSucc : CNF → Bool
  | .zero                    => false
  | .add _ _ (.add er kr rr) => isSucc (.add er kr rr)
  | .add .zero _ .zero       => true
  | .add _ _ .zero           => false

/-- Decidable limit classification on `CNF`: nonzero and not a successor. -/
def isLimit : CNF → Bool
  | .zero => false
  | a     => !isSucc a

/-- Predecessor of a successor `CNF` ordinal (`(α + 1) - 1 = α`). -/
def cnfPred : CNF → CNF
  | .zero                    => .zero
  | .add e k (.add er kr rr) => .add e k (cnfPred (.add er kr rr))
  | .add .zero 0 .zero       => .zero
  | .add .zero (k + 1) .zero => .add .zero k .zero
  | .add e k .zero           => .add e k .zero

theorem leadExpLt_cnfPred {e a : CNF} (ha : leadExpLt e a) : leadExpLt e (cnfPred a) := by
  cases a with
  | zero => trivial
  | add e1 k1 r1 =>
      cases r1 with
      | add _ _ _ => exact ha
      | zero =>
          cases e1 with
          | zero =>
              cases k1 with
              | zero => trivial
              | succ _ => exact ha
          | add _ _ _ => exact ha

theorem cnfPred_preserves_isCNF {a : CNF} (ha : IsCNF a) : IsCNF (cnfPred a) := by
  induction a with
  | zero => trivial
  | add e k r _ ihr =>
      cases r with
      | zero =>
          cases e with
          | zero =>
              cases k with
              | zero => trivial
              | succ k' => exact ⟨ha.1, trivial, trivial⟩
          | add _ _ _ => exact ha
      | add er kr rr =>
          exact ⟨ha.1, ihr ha.2.1, leadExpLt_cnfPred ha.2.2⟩

theorem cnfPred_lt {a : CNF} (hs : isSucc a = true) : cnfLt (cnfPred a) a := by
  induction a with
  | zero => cases hs
  | add e k r _ ihr =>
      cases r with
      | zero =>
          cases e with
          | zero =>
              cases k with
              | zero => rfl
              | succ k' =>
                  unfold cnfPred cnfLt
                  simp only [cnfCmp]
                  rw [(nat_compare_lt_iff k' (k' + 1)).mpr (Nat.lt_succ_self k')]
          | add _ _ _ => cases hs
      | add er kr rr =>
          have hsr : isSucc (.add er kr rr) = true := hs
          have hlt := ihr hsr
          unfold cnfPred cnfLt
          simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
          exact hlt

theorem cnfAdd_pred_one {a : CNF} (ha : IsCNF a) (hs : isSucc a = true) :
    cnfAdd (cnfPred a) (cnfNat 1) = a := by
  induction a with
  | zero => cases hs
  | add e k r _ ihr =>
      cases r with
      | zero =>
          cases e with
          | zero =>
              cases k with
              | zero => rfl
              | succ k' =>
                  simp [cnfPred, cnfNat, cnfAdd, cnfCmp]
          | add _ _ _ => cases hs
      | add er kr rr =>
          have hsr : isSucc (.add er kr rr) = true := hs
          have hrec := ihr ha.2.1 hsr
          have hgt : cnfCmp e .zero = .gt := by
            cases e with
            | zero =>
                have := ha.2.2
                exact False.elim (not_cnfLt_zero er this)
            | add _ _ _ => rfl
          simp only [cnfPred, cnfNat, cnfAdd, hgt]
          congr 1

/-- Canonical fundamental sequence `fundSeq α n` for `CNF` ordinals (`< ε₀`):
    - `(α + ω^e · (k + 1))[n] = α + (ω^e · (k + 1))[n]`
    - `(ω^e · (k + 2))[n] = ω^e · (k + 1) + (ω^e)[n]`
    - `(ω^{e+1})[n] = ω^e · (n + 1)`
    - `(ω^λ)[n] = ω^{λ[n]}` for limit `λ`. -/
def fundSeq : CNF → Nat → CNF
  | .zero, _                    => .zero
  | .add e k (.add er kr rr), n => .add e k (fundSeq (.add er kr rr) n)
  | .add .zero _ .zero, _       => .zero
  | .add e 0 .zero, n           =>
      if isSucc e then .add (cnfPred e) n .zero
      else .add (fundSeq e n) 0 .zero
  | .add e (k + 1) .zero, n     =>
      .add e k (fundSeq (.add e 0 .zero) n)

/-- General monotonicity of leading-exponent upper bounds under `cnfLt`. -/
theorem leadExpLt_of_cnfLt {e a b : CNF} (hab : cnfLt a b) (hb : leadExpLt e b) :
    leadExpLt e a := by
  cases a with
  | zero => trivial
  | add ea ka ra =>
      cases b with
      | zero => exact False.elim (not_cnfLt_zero _ hab)
      | add eb kb rb =>
          simp only [leadExpLt] at hb ⊢
          unfold cnfLt at hab
          simp only [cnfCmp] at hab
          cases hcmp : cnfCmp ea eb with
          | lt => exact cnfLt_trans hcmp hb
          | eq =>
              have heq : ea = eb := (cnfCmp_eq_iff ea eb).mp hcmp
              rw [heq]; exact hb
          | gt => rw [hcmp] at hab; cases hab

/-- **Strict Step Descent for Fundamental Sequences (`fundSeq_lt`)**:
    For EVERY limit `CNF` ordinal `α` and EVERY `n : Nat`, `α[n] < α`! -/
theorem fundSeq_lt (a : CNF) (hlim : isLimit a = true) (n : Nat) :
    cnfLt (fundSeq a n) a := by
  induction a with
  | zero => cases hlim
  | add e k r ihe ihr =>
      cases r with
      | add er kr rr =>
          have hlim_r : isLimit (.add er kr rr) = true := hlim
          have hlt := ihr hlim_r
          unfold fundSeq cnfLt
          simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
          exact hlt
      | zero =>
          cases e with
          | zero => cases hlim
          | add ee ke re =>
              cases k with
              | zero =>
                  unfold fundSeq
                  cases hs : isSucc (.add ee ke re) with
                  | true =>
                      simp only [↓reduceIte]
                      have hp : cnfCmp (cnfPred (.add ee ke re)) (.add ee ke re) = .lt := cnfPred_lt hs
                      unfold cnfLt
                      simp only [cnfCmp, hp]
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hlim_e : isLimit (.add ee ke re) = true := by
                        simp [isLimit, hs]
                      have hlt_e : cnfCmp (fundSeq (.add ee ke re) n) (.add ee ke re) = .lt := ihe hlim_e
                      unfold cnfLt
                      simp only [cnfCmp, hlt_e]
              | succ k' =>
                  unfold fundSeq cnfLt
                  simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]
                  rw [(nat_compare_lt_iff k' (k' + 1)).mpr (Nat.lt_succ_self k')]

/-- Leading-exponent bound for `fundSeq (ω^e) n`: strictly `< e` whenever `e ≠ 0`. -/
theorem leadExpLt_fundSeq_omegaPow {e : CNF} (he : e ≠ .zero) (n : Nat) :
    leadExpLt e (fundSeq (.add e 0 .zero) n) := by
  cases e with
  | zero => exact False.elim (he rfl)
  | add ee ke re =>
      unfold fundSeq
      cases hs : isSucc (.add ee ke re) with
      | true =>
          simp only [↓reduceIte, leadExpLt]
          exact cnfPred_lt hs
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, leadExpLt]
          exact fundSeq_lt (.add ee ke re) (by simp [isLimit, hs]) n

/-- **Fundamental Sequences Preserve `IsCNF` (`fundSeq_preserves_isCNF`)**. -/
theorem fundSeq_preserves_isCNF {a : CNF} (ha : IsCNF a) (hlim : isLimit a = true) (n : Nat) :
    IsCNF (fundSeq a n) := by
  induction a with
  | zero => cases hlim
  | add e k r ihe ihr =>
      cases r with
      | add er kr rr =>
          have hlim_r : isLimit (.add er kr rr) = true := hlim
          unfold fundSeq
          refine ⟨ha.1, ihr ha.2.1 hlim_r, ?_⟩
          exact leadExpLt_of_cnfLt (fundSeq_lt (.add er kr rr) hlim_r n) ha.2.2
      | zero =>
          cases e with
          | zero => cases hlim
          | add ee ke re =>
              cases k with
              | zero =>
                  unfold fundSeq
                  cases hs : isSucc (.add ee ke re) with
                  | true =>
                      simp only [↓reduceIte]
                      exact ⟨cnfPred_preserves_isCNF ha.1, trivial, trivial⟩
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hlim_e : isLimit (.add ee ke re) = true := by simp [isLimit, hs]
                      exact ⟨ihe ha.1 hlim_e, trivial, trivial⟩
              | succ k' =>
                  unfold fundSeq
                  have hne : CNF.add ee ke re ≠ .zero := by intro h; cases h
                  have hlim_single : isLimit (.add (.add ee ke re) 0 .zero) = true := rfl
                  have hsingle_cnf : IsCNF (fundSeq (.add (.add ee ke re) 0 .zero) n) := by
                    unfold fundSeq
                    cases hs : isSucc (.add ee ke re) with
                    | true =>
                        simp only [↓reduceIte]
                        exact ⟨cnfPred_preserves_isCNF ha.1, trivial, trivial⟩
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        exact ⟨ihe ha.1 (by simp [isLimit, hs]), trivial, trivial⟩
                  exact ⟨ha.1, hsingle_cnf, leadExpLt_fundSeq_omegaPow hne n⟩

/-- **Monotonicity of Fundamental Sequences in `n` (`fundSeq_mono_n`)**:
    For every limit `a` and `m ≤ n`, `fundSeq a m ≤ fundSeq a n`. -/
theorem fundSeq_mono_n (a : CNF) (hlim : isLimit a = true) {m n : Nat} (hmn : m ≤ n) :
    cnfLe (fundSeq a m) (fundSeq a n) := by
  induction a with
  | zero => cases hlim
  | add e k r ihe ihr =>
      cases r with
      | add er kr rr =>
          have hlim_r : isLimit (.add er kr rr) = true := hlim
          unfold fundSeq
          rcases ihr hlim_r with hlt | heq
          · left; unfold cnfLt; simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]; exact hlt
          · right; rw [heq]
      | zero =>
          cases e with
          | zero => cases hlim
          | add ee ke re =>
              have hsingle : cnfLe (fundSeq (.add (.add ee ke re) 0 .zero) m)
                  (fundSeq (.add (.add ee ke re) 0 .zero) n) := by
                unfold fundSeq
                cases hs : isSucc (.add ee ke re) with
                | true =>
                    simp only [↓reduceIte]
                    cases hlt : decide (m < n) with
                    | true =>
                        left
                        unfold cnfLt; simp only [cnfCmp, cnfCmp_refl]
                        rw [(nat_compare_lt_iff m n).mpr (of_decide_eq_true hlt)]
                    | false =>
                        have heq : m = n := by have := of_decide_eq_false hlt; omega
                        right; rw [heq]
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    rcases ihe (by simp [isLimit, hs]) with hlt | heq
                    · left
                      unfold cnfLt at hlt ⊢
                      simp only [cnfCmp, hlt]
                    · right; rw [heq]
              cases k with
              | zero => exact hsingle
              | succ k' =>
                  unfold fundSeq
                  rcases hsingle with hlt | heq
                  · left; unfold cnfLt; simp only [cnfCmp, cnfCmp_refl, nat_compare_refl]; exact hlt
                  · right; rw [heq]

/-- Additive-normal predicate `tailExpGe a b`: the trailing exponent of `a` is `≥`
    the leading exponent of `b`, so `cnfAdd a b` performs zero absorption of terms in `a`. -/
def tailExpGe : CNF → CNF → Prop
  | .zero, _                     => True
  | _, .zero                     => True
  | .add e1 _ .zero, .add e2 _ _ => cnfLe e2 e1
  | .add _ _ r1, b               => tailExpGe r1 b

theorem tailExpGe_zero_left (b : CNF) : tailExpGe .zero b := trivial

theorem tailExpGe_zero_right (a : CNF) : tailExpGe a .zero := by
  cases a with
  | zero => trivial
  | add _ _ r =>
      cases r <;> trivial

theorem tailExpGe_of_cnfLt_right {a b1 b2 : CNF} (h : tailExpGe a b2) (hlt : cnfLt b1 b2) :
    tailExpGe a b1 := by
  induction a with
  | zero => trivial
  | add e1 k1 r1 _ ihr1 =>
      cases b1 with
      | zero => exact tailExpGe_zero_right _
      | add e1' k1' r1' =>
          cases b2 with
          | zero => exact False.elim (not_cnfLt_zero _ hlt)
          | add e2' k2' r2' =>
              have hle_exp : cnfLe e1' e2' := by
                unfold cnfLt at hlt; simp only [cnfCmp] at hlt
                cases hcmp : cnfCmp e1' e2' with
                | lt => exact Or.inl hcmp
                | eq => exact Or.inr ((cnfCmp_eq_iff e1' e2').mp hcmp)
                | gt => rw [hcmp] at hlt; cases hlt
              cases r1 with
              | zero => exact cnfLe_trans hle_exp h
              | add er kr rr => exact ihr1 h

theorem tailExpGe_nat_right (a : CNF) (k : Nat) : tailExpGe a (cnfNat k) := by
  induction a with
  | zero => trivial
  | add e1 k1 r1 _ ihr1 =>
      cases k with
      | zero => exact tailExpGe_zero_right _
      | succ k' =>
          cases r1 with
          | zero => exact cnfLe_zero_left e1
          | add er kr rr => exact ihr1

/-- If `IsCNF (.add e1 k1 r1)` and `r1 ≠ .zero` and `tailExpGe (.add e1 k1 r1) (.add e2 k2 r2)`,
    then `e2 < e1`. -/
private theorem tailExpGe_lt_head {e1 : CNF} {k1 : Nat} {r1 : CNF}
    {e2 : CNF} {k2 : Nat} {r2 : CNF}
    (ha : IsCNF (.add e1 k1 r1)) (hr1 : r1 ≠ .zero)
    (hge : tailExpGe (.add e1 k1 r1) (.add e2 k2 r2)) :
    cnfLt e2 e1 := by
  induction r1 generalizing e1 k1 with
  | zero => exact False.elim (hr1 rfl)
  | add er kr rr _ ihrr =>
      have hlt_er : cnfLt er e1 := ha.2.2
      cases rr with
      | zero =>
          have hle : cnfLe e2 er := hge
          exact cnfLt_of_le_of_lt hle hlt_er
      | add err krr rrr =>
          have hsub : cnfLt e2 er := ihrr ha.2.1 (by intro h; cases h) hge
          exact cnfLt_trans hsub hlt_er

theorem isSucc_cnfAdd {a b : CNF} (ha : IsCNF a) (hs : isSucc b = true) :
    isSucc (cnfAdd a b) = true := by
  induction a with
  | zero => exact hs
  | add e1 k1 r1 _ ihr1 =>
      cases b with
      | zero => cases hs
      | add e2 k2 r2 =>
          simp only [cnfAdd]
          cases hcmp : cnfCmp e1 e2 with
          | lt => exact hs
          | eq =>
              have heq : e1 = e2 := (cnfCmp_eq_iff e1 e2).mp hcmp
              subst heq
              dsimp only
              cases r2 with
              | zero =>
                  cases e1 with
                  | zero => rfl
                  | add _ _ _ => cases hs
              | add _ _ _ => exact hs
          | gt =>
              dsimp only
              have hne : cnfAdd r1 (.add e2 k2 r2) ≠ .zero := by
                cases r1 with
                | zero => intro h; cases h
                | add er kr rr =>
                    simp only [cnfAdd]
                    cases cnfCmp er e2 <;> intro h <;> cases h
              cases hres : cnfAdd r1 (.add e2 k2 r2) with
              | zero => exact False.elim (hne hres)
              | add ea ka ra =>
                  have ih := ihr1 ha.2.1
                  rw [hres] at ih
                  exact ih

theorem cnfPred_cnfAdd {a b : CNF} (ha : IsCNF a) (hb : IsCNF b) (hs : isSucc b = true)
    (hge : tailExpGe a b) :
    cnfPred (cnfAdd a b) = cnfAdd a (cnfPred b) := by
  induction a with
  | zero => rfl
  | add e1 k1 r1 _ ihr1 =>
      cases b with
      | zero => cases hs
      | add e2 k2 r2 =>
          cases r1 with
          | zero =>
              have hle : cnfLe e2 e1 := hge
              rcases hle with hlt | heq
              · have hgt : cnfCmp e1 e2 = .gt := (cnfCmp_gt_iff e1 e2).mpr hlt
                simp only [cnfAdd, hgt]
                cases hpred : cnfPred (.add e2 k2 r2) with
                | zero =>
                    simp only [cnfPred, cnfAdd_zero_right]
                    rw [hpred]
                | add ep kp rp =>
                    have hlt_p : cnfLt ep e1 := by
                      have hle_p := leadExpLt_of_cnfLt (cnfPred_lt hs) (show leadExpLt e1 (.add e2 k2 r2) from hlt)
                      rw [hpred] at hle_p
                      exact hle_p
                    have hgt_p : cnfCmp e1 ep = .gt := (cnfCmp_gt_iff e1 ep).mpr hlt_p
                    simp only [cnfPred, cnfAdd, hgt_p, hpred]
              · subst heq
                simp only [cnfAdd, cnfCmp_refl]
                cases r2 with
                | zero =>
                    cases e2 with
                    | zero =>
                        cases k2 with
                        | zero =>
                            simp [cnfPred, cnfAdd_zero_right]
                        | succ k2' =>
                            simp only [cnfPred, cnfAdd, cnfCmp_refl]
                            rw [Nat.add_assoc]
                    | add _ _ _ => cases hs
                | add er2 kr2 rr2 =>
                    simp only [cnfPred, cnfAdd, cnfCmp_refl]
          | add er1 kr1 rr1 =>
              have hlt : cnfLt e2 e1 := tailExpGe_lt_head ha (by intro h; cases h) hge
              have hgt : cnfCmp e1 e2 = .gt := (cnfCmp_gt_iff e1 e2).mpr hlt
              conv => lhs; arg 1; unfold cnfAdd; rw [hgt]
              dsimp only
              have hrec := ihr1 ha.2.1 hge
              have hne : cnfAdd (.add er1 kr1 rr1) (.add e2 k2 r2) ≠ .zero := by
                simp only [cnfAdd]
                cases cnfCmp er1 e2 <;> intro h <;> cases h
              cases hres : cnfAdd (.add er1 kr1 rr1) (.add e2 k2 r2) with
              | zero => exact False.elim (hne hres)
              | add ea ka ra =>
                  simp only [cnfPred]
                  rw [← hres, hrec]
                  cases hp : cnfPred (.add e2 k2 r2) with
                  | zero => rw [cnfAdd_zero_right, cnfAdd_zero_right]
                  | add ep kp rp =>
                      have hlt_p : cnfLt ep e1 := by
                        have h1 := leadExpLt_of_cnfLt (cnfPred_lt hs) (show leadExpLt e1 (.add e2 k2 r2) from hlt)
                        rw [hp] at h1; exact h1
                      have hgt_p : cnfCmp e1 ep = .gt := (cnfCmp_gt_iff e1 ep).mpr hlt_p
                      conv => rhs; unfold cnfAdd; rw [hgt_p]

theorem isLimit_cnfAdd {a b : CNF} (ha : IsCNF a) (hlim : isLimit b = true) :
    isLimit (cnfAdd a b) = true := by
  induction a with
  | zero => exact hlim
  | add e1 k1 r1 _ ihr1 =>
      cases b with
      | zero => cases hlim
      | add e2 k2 r2 =>
          simp only [cnfAdd]
          cases hcmp : cnfCmp e1 e2 with
          | lt => exact hlim
          | eq =>
              have heq : e1 = e2 := (cnfCmp_eq_iff e1 e2).mp hcmp
              subst heq
              dsimp only
              cases r2 with
              | zero =>
                  cases e1 with
                  | zero => cases hlim
                  | add _ _ _ => rfl
              | add _ _ _ => exact hlim
          | gt =>
              dsimp only
              have hne : cnfAdd r1 (.add e2 k2 r2) ≠ .zero := by
                cases r1 with
                | zero => intro h; cases h
                | add er kr rr =>
                    simp only [cnfAdd]
                    cases cnfCmp er e2 <;> intro h <;> cases h
              cases hres : cnfAdd r1 (.add e2 k2 r2) with
              | zero => exact False.elim (hne hres)
              | add ea ka ra =>
                  have ih := ihr1 ha.2.1
                  rw [hres] at ih
                  exact ih

/-- **Fundamental-Sequence Compatibility with Additive-Normal `cnfAdd` (`fundSeq_cnfAdd`)**:
    For valid `a, b` with `isLimit b = true` and `tailExpGe a b`,
    `(a + b)[n] = a + b[n]`! -/
theorem fundSeq_cnfAdd {a b : CNF} (ha : IsCNF a) (hb : IsCNF b)
    (hlim : isLimit b = true) (hge : tailExpGe a b) (n : Nat) :
    fundSeq (cnfAdd a b) n = cnfAdd a (fundSeq b n) := by
  induction a with
  | zero => rfl
  | add e1 k1 r1 _ ihr1 =>
      cases b with
      | zero => cases hlim
      | add e2 k2 r2 =>
          cases r1 with
          | zero =>
              have hle : cnfLe e2 e1 := hge
              rcases hle with hlt | heq
              · have hgt : cnfCmp e1 e2 = .gt := (cnfCmp_gt_iff e1 e2).mpr hlt
                conv => lhs; arg 1; unfold cnfAdd; rw [hgt]
                dsimp only
                rw [cnfAdd_zero_left]
                conv => lhs; unfold fundSeq
                cases hfs : fundSeq (.add e2 k2 r2) n with
                | zero => rw [cnfAdd_zero_right]
                | add ef kf rf =>
                    have hlt_f : cnfLt ef e1 := by
                      have h1 := leadExpLt_of_cnfLt (fundSeq_lt (.add e2 k2 r2) hlim n)
                        (show leadExpLt e1 (.add e2 k2 r2) from hlt)
                      rw [hfs] at h1; exact h1
                    have hgt_f : cnfCmp e1 ef = .gt := (cnfCmp_gt_iff e1 ef).mpr hlt_f
                    conv => rhs; unfold cnfAdd; rw [hgt_f]
                    rfl
              · subst heq
                simp only [cnfAdd, cnfCmp_refl]
                cases r2 with
                | add er2 kr2 rr2 =>
                    unfold fundSeq
                    simp only [cnfAdd, cnfCmp_refl]
                | zero =>
                    cases e2 with
                    | zero => cases hlim
                    | add ee ke re =>
                        cases k2 with
                        | zero =>
                            have hne : CNF.add ee ke re ≠ .zero := by intro h; cases h
                            have hlt_fs := leadExpLt_fundSeq_omegaPow hne n
                            have hadd_eq : k1 + 0 + 1 = k1 + 1 := by omega
                            rw [hadd_eq]
                            conv => lhs; unfold fundSeq
                            cases hfs : fundSeq (.add (.add ee ke re) 0 .zero) n with
                            | zero => simp [cnfAdd_zero_right]
                            | add ef kf rf =>
                                rw [hfs] at hlt_fs
                                have hgt_f : cnfCmp (.add ee ke re) ef = .gt :=
                                  (cnfCmp_gt_iff _ _).mpr hlt_fs
                                simp only [cnfAdd, hgt_f]
                        | succ k2' =>
                            have hadd_eq : k1 + (k2' + 1) + 1 = (k1 + k2' + 1) + 1 := by omega
                            rw [hadd_eq]
                            conv => lhs; unfold fundSeq
                            conv => rhs; arg 2; unfold fundSeq
                            simp only [cnfAdd, cnfCmp_refl]
          | add er1 kr1 rr1 =>
              have hlt : cnfLt e2 e1 := tailExpGe_lt_head ha (by intro h; cases h) hge
              have hgt : cnfCmp e1 e2 = .gt := (cnfCmp_gt_iff e1 e2).mpr hlt
              conv => lhs; arg 1; unfold cnfAdd; rw [hgt]
              dsimp only
              have hrec := ihr1 ha.2.1 hge
              have hne : cnfAdd (.add er1 kr1 rr1) (.add e2 k2 r2) ≠ .zero := by
                simp only [cnfAdd]
                cases cnfCmp er1 e2 <;> intro h <;> cases h
              cases hres : cnfAdd (.add er1 kr1 rr1) (.add e2 k2 r2) with
              | zero => exact False.elim (hne hres)
              | add ea ka ra =>
                  conv => lhs; unfold fundSeq
                  rw [← hres, hrec]
                  cases hfs : fundSeq (.add e2 k2 r2) n with
                  | zero => rw [cnfAdd_zero_right, cnfAdd_zero_right]
                  | add ef kf rf =>
                      have hlt_f : cnfLt ef e1 := by
                        have h1 := leadExpLt_of_cnfLt (fundSeq_lt (.add e2 k2 r2) hlim n)
                          (show leadExpLt e1 (.add e2 k2 r2) from hlt)
                        rw [hfs] at h1; exact h1
                      have hgt_f : cnfCmp e1 ef = .gt := (cnfCmp_gt_iff e1 ef).mpr hlt_f
                      conv => rhs; unfold cnfAdd; rw [hgt_f]

/-! ## Section 4: Well-Founded Hardy Hierarchy `hardy α n` (`H_0`, `H_{α+1}`, `H_λ`) -/

/-- One-step recursion functional for the well-founded Hardy hierarchy on `cnfLt_wf`. -/
def hardyStep (a : CNF) (rec : (b : CNF) → CNFLt b a → Nat → Nat) (n : Nat) : Nat :=
  if ha : IsCNF a then
    match h0 : a with
    | .zero => n
    | .add e k r =>
        if hs : isSucc (.add e k r) = true then
          rec (cnfPred (.add e k r))
            ⟨cnfPred_preserves_isCNF (h0 ▸ ha), h0 ▸ ha, cnfPred_lt hs⟩
            (n + 1)
        else
          have hlim : isLimit (.add e k r) = true := by
            simp [isLimit, hs]
          rec (fundSeq (.add e k r) n)
            ⟨fundSeq_preserves_isCNF (h0 ▸ ha) hlim n, h0 ▸ ha, fundSeq_lt (.add e k r) hlim n⟩
            n
  else n

/-- **Well-Founded Hardy Hierarchy `hardy : CNF → Nat → Nat`** defined by
    constructive well-founded recursion on `cnfLt_wf` (`ZERO` `Classical.choice`)! -/
def hardy (a : CNF) : Nat → Nat :=
  WellFounded.fix cnfLt_wf hardyStep a

/-- **Base Equation (`hardy_zero`)**: `H_0(n) = n`. -/
theorem hardy_zero (n : Nat) : hardy .zero n = n := by
  unfold hardy
  rw [WellFounded.fix_eq]
  simp [hardyStep, IsCNF]

/-- **Successor Equation (`hardy_succ`)**: for valid successor `a`, `H_a(n) = H_{cnfPred a}(n + 1)`. -/
theorem hardy_succ {a : CNF} (ha : IsCNF a) (hs : isSucc a = true) (n : Nat) :
    hardy a n = hardy (cnfPred a) (n + 1) := by
  cases a with
  | zero => cases hs
  | add e k r =>
      conv => lhs; unfold hardy; rw [WellFounded.fix_eq]
      simp only [hardyStep, dif_pos ha, dif_pos hs]
      rfl

/-- **Limit Equation (`hardy_limit`)**: for valid limit `a`, `H_a(n) = H_{a[n]}(n)`. -/
theorem hardy_limit {a : CNF} (ha : IsCNF a) (hlim : isLimit a = true) (n : Nat) :
    hardy a n = hardy (fundSeq a n) n := by
  cases a with
  | zero => cases hlim
  | add e k r =>
      have hns : ¬ (isSucc (.add e k r) = true) := by
        simp [isLimit] at hlim; intro h; rw [h] at hlim; cases hlim
      conv => lhs; unfold hardy; rw [WellFounded.fix_eq]
      simp only [hardyStep, dif_pos ha, dif_neg hns]
      rfl

/-- **Finite Ordinal Hardy Evaluation (`hardy_nat`)**: `H_k(n) = n + k`. -/
theorem hardy_nat (k n : Nat) : hardy (cnfNat k) n = n + k := by
  induction k generalizing n with
  | zero =>
      rw [cnfNat, hardy_zero, Nat.add_zero]
  | succ j ih =>
      have hs : isSucc (cnfNat (j + 1)) = true := rfl
      rw [hardy_succ (cnfNat_isCNF (j + 1)) hs n]
      have hp : cnfPred (cnfNat (j + 1)) = cnfNat j := by
        cases j <;> rfl
      rw [hp, ih (n + 1)]
      omega

/-- **First Infinite Ordinal Hardy Evaluation (`hardy_omega`)**: `H_ω(n) = 2 * n + 1`. -/
theorem hardy_omega (n : Nat) : hardy cnfOmega n = 2 * n + 1 := by
  have hlim : isLimit cnfOmega = true := rfl
  rw [hardy_limit cnfOmega_isCNF hlim n]
  have hfs : fundSeq cnfOmega n = cnfNat (n + 1) := by
    simp [cnfOmega, cnfOmegaPow, cnfNat, fundSeq, isSucc, cnfPred]
  rw [hfs, hardy_nat]
  omega

/-- **Additive Composition Theorem (`hardy_add`)**:
    For every valid additive-normal pair `(a, b)` (`tailExpGe a b`),
    `H_{a + b}(n) = H_a(H_b(n))`! -/
theorem hardy_add (a b : CNF) (ha : IsCNF a) (hb : IsCNF b) (hge : tailExpGe a b) (n : Nat) :
    hardy (cnfAdd a b) n = hardy a (hardy b n) := by
  have hacc : Acc CNFLt b := cnfLt_acc_of_isCNF b hb
  induction hacc generalizing n with
  | intro b' _ ih =>
      cases b' with
      | zero =>
          rw [cnfAdd_zero_right, hardy_zero]
      | add e2 k2 r2 =>
          cases hs : isSucc (.add e2 k2 r2) with
          | true =>
              have hs_ab := isSucc_cnfAdd ha hs
              have hab_cnf := cnfAdd_preserves_isCNF ha hb
              rw [hardy_succ hab_cnf hs_ab n, hardy_succ hb hs n]
              rw [cnfPred_cnfAdd ha hb hs hge]
              have hp_cnf := cnfPred_preserves_isCNF hb
              have hp_lt := cnfPred_lt hs
              have hp_ge := tailExpGe_of_cnfLt_right hge hp_lt
              exact ih (cnfPred (.add e2 k2 r2)) ⟨hp_cnf, hb, hp_lt⟩ hp_cnf hp_ge (n + 1)
          | false =>
              have hlim : isLimit (.add e2 k2 r2) = true := by simp [isLimit, hs]
              have hlim_ab := isLimit_cnfAdd ha hlim
              have hab_cnf := cnfAdd_preserves_isCNF ha hb
              rw [hardy_limit hab_cnf hlim_ab n, hardy_limit hb hlim n]
              rw [fundSeq_cnfAdd ha hb hlim hge n]
              have hfs_cnf := fundSeq_preserves_isCNF hb hlim n
              have hfs_lt := fundSeq_lt (.add e2 k2 r2) hlim n
              have hfs_ge := tailExpGe_of_cnfLt_right hge hfs_lt
              exact ih (fundSeq (.add e2 k2 r2) n) ⟨hfs_cnf, hb, hfs_lt⟩ hfs_cnf hfs_ge n

/-- Corollary (`hardy_add_nat`): for EVERY valid `a`, `H_{a + k}(n) = H_a(n + k)`. -/
theorem hardy_add_nat (a : CNF) (ha : IsCNF a) (k n : Nat) :
    hardy (cnfAdd a (cnfNat k)) n = hardy a (n + k) := by
  rw [hardy_add a (cnfNat k) ha (cnfNat_isCNF k) (tailExpGe_nat_right a k) n, hardy_nat]

/-- **Exact `H_{ω + k}(n)` Evaluation (`hardy_omega_add`)**:
    `H_{ω + k}(n) = 2 * (n + k) + 1 ≥ 2 * (n + k)`. -/
theorem hardy_omega_add (k n : Nat) :
    hardy (cnfAdd cnfOmega (cnfNat k)) n = 2 * (n + k) + 1 := by
  rw [hardy_add_nat cnfOmega cnfOmega_isCNF k n, hardy_omega]

/-- **Exact `H_{ω · (k + 1)}(n)` Exponential Formula (`hardy_omega_mul`)**:
    `H_{ω · (k + 1)}(n) = 2 ^ (k + 1) * (n + 1) - 1`. -/
theorem hardy_omega_mul (k n : Nat) :
    hardy (.add (cnfNat 1) k .zero) n = 2 ^ (k + 1) * (n + 1) - 1 := by
  induction k generalizing n with
  | zero =>
      change hardy cnfOmega n = 2 ^ 1 * (n + 1) - 1
      rw [hardy_omega]
      simp [Nat.pow_succ, Nat.pow_zero]
      omega
  | succ j ih =>
      have hsplit : CNF.add (cnfNat 1) (j + 1) .zero =
          cnfAdd (.add (cnfNat 1) j .zero) cnfOmega := by
        simp [cnfOmega, cnfOmegaPow, cnfAdd, cnfCmp_refl]
      have hcnf_j : IsCNF (.add (cnfNat 1) j .zero) := ⟨cnfNat_isCNF 1, trivial, trivial⟩
      have hge_j : tailExpGe (.add (cnfNat 1) j .zero) cnfOmega := cnfLe_refl (cnfNat 1)
      rw [hsplit, hardy_add _ _ hcnf_j cnfOmega_isCNF hge_j n, hardy_omega, ih (2 * n + 1)]
      have hpow : 2 ^ (j + 1 + 1) * (n + 1) = 2 ^ (j + 1) * (2 * n + 1 + 1) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
        congr 1
      rw [hpow]

/-- **Exponential Growth at `ω^2` (`hardy_omega_sq_ge_pow2`)**:
    For EVERY `n : Nat`, `2 ^ n ≤ H_{ω^2}(n)`! -/
theorem hardy_omega_sq_ge_pow2 (n : Nat) :
    2 ^ n ≤ hardy (cnfOmegaPow (cnfNat 2)) n := by
  have hcnf : IsCNF (cnfOmegaPow (cnfNat 2)) := cnfOmegaPow_isCNF (cnfNat_isCNF 2)
  have hlim : isLimit (cnfOmegaPow (cnfNat 2)) = true := rfl
  rw [hardy_limit hcnf hlim n]
  have hfs : fundSeq (cnfOmegaPow (cnfNat 2)) n = .add (cnfNat 1) n .zero := by
    simp [cnfOmegaPow, cnfNat, fundSeq, isSucc, cnfPred]
  rw [hfs, hardy_omega_mul n n]
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hmul : 2 ^ n * 2 ≤ 2 ^ (n + 1) * (n + 1) := by
    rw [Nat.pow_succ]
    have h1 := Nat.mul_le_mul_left (2 ^ n * 2) (Nat.succ_pos n)
    rwa [Nat.mul_one] at h1
  omega

/-- **Inflationary Property (`hardy_ge_self`)**: for EVERY valid `a` and `n`, `n ≤ H_a(n)`. -/
theorem hardy_ge_self (a : CNF) (ha : IsCNF a) (n : Nat) : n ≤ hardy a n := by
  have hacc : Acc CNFLt a := cnfLt_acc_of_isCNF a ha
  induction hacc generalizing n with
  | intro a' _ ih =>
      cases a' with
      | zero =>
          rw [hardy_zero]; exact Nat.le_refl n
      | add e k r =>
          cases hs : isSucc (.add e k r) with
          | true =>
              rw [hardy_succ ha hs n]
              have hp_cnf := cnfPred_preserves_isCNF ha
              have hp_lt := cnfPred_lt hs
              have hsub := ih (cnfPred (.add e k r)) ⟨hp_cnf, ha, hp_lt⟩ hp_cnf (n + 1)
              omega
          | false =>
              have hlim : isLimit (.add e k r) = true := by simp [isLimit, hs]
              rw [hardy_limit ha hlim n]
              have hfs_cnf := fundSeq_preserves_isCNF ha hlim n
              have hfs_lt := fundSeq_lt (.add e k r) hlim n
              exact ih (fundSeq (.add e k r) n) ⟨hfs_cnf, ha, hfs_lt⟩ hfs_cnf n

end ProtocolC.CantorNormalFormAndHardyArith
