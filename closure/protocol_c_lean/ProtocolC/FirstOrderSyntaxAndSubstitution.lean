/-
  Protocol C — First-Order Syntax, Occurrence Counts, Linear-Width Substitution & NNF Linearity
  =============================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.TargetCalculus` ONLY — ZERO Mathlib,
  ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom axioms).

  Directly builds on `ProtocolC.TargetCalculus.{Term, Form, NNFForm, Polarity, substTerm,
  substForm, substNNF, dualNNF, nnf, termLen, asciiLen, nnfLen, evalTerm, holdsNNF, holdsSequent}`
  to formally establish:
    1. **Exact Length, AST Size, Occurrence-Count, & Free-Variable Predicates**:
       - `formLen` (`:= asciiLen`), `termSize`, `formSize`, `nnfSize`, `occTerm`, `occForm`,
         `occNNF`, `hasFreeVarTerm`, `hasFreeVarForm`, `hasFreeVarNNF`, `posAtomsNNF`, `negAtomsNNF`.
       - `termLen_pos`, `formLen_pos`, `nnfLen_pos`, `occTerm_le_termLen`, `two_mul_occTerm_le_termLen`,
         `occForm_le_formLen`, `occNNF_le_nnfLen`, `two_mul_occNNF_le_nnfLen`.
       - Exact equivalence between `occ = 0`, `hasFreeVar = false`, and `x ∉ termVars / freeVarsNNF`.
    2. **Exact Linear-Width Substitution Bounds & Unused-Variable Invariance**:
       - `termLen_substTerm_exact`, `termLen_substTerm_le`, `termLen_substTerm_le_sub`.
       - `nnfLen_substNNF_exact`, `nnfLen_substNNF_le`, `nnfLen_substNNF_le_sub`.
       - `formLen_substForm_exact`, `formLen_substForm_le`.
       - `substTerm_unused`, `substForm_unused`, `substNNF_unused`, `substTerm_self`, `substNNF_self`.
    3. **NNF Linearity, Dual Involution, & Substitution Commutation**:
       - `dualNNF_involutive_eq`, `nnfSize_dualNNF_eq`, `nnfLen_dualNNF_exact`,
         `nnfLen_dualNNF_le_four_thirds`, `nnfLen_dualNNF_le_add_atoms`.
       - `nnf_neg_eq_dual`, `nnfSize_nnf_le`, `nnfLen_nnf_le_linear` (`≤ 2 * formLen` & `3 * ≤ 4 *`).
       - `occNNF_dualNNF_eq`, `occNNF_nnf_eq`, `substNNF_dualNNF`, `substSetNNF_dualNNF`,
         `nnf_substForm`, `nnf_substSetForm`.
    4. **Semantic Coincidence, Capture-Avoiding Substitution, & Sequent Linear-Width Bounds**:
       - `evalTerm_coincide_free`, `holdsNNF_coincide_free`, `holdsNNF_substNNF_unused`,
         `holdsNNF_substNNF_capture_avoiding`.
       - `sequentLen`, `totalOcc`, `substSequent`, `sequent_width_exact_under_subst`,
         `sequent_width_linear_under_subst`, `sequent_totalOcc_le_len`,
         `sequent_width_mul_bound_under_subst`, `sequent_subst_unused`,
         `sequent_dualNNF_subst`, `holdsSequent_substSequent_unused`, `holdsSequent_substSequent`.
-/

import ProtocolC.TargetCalculus

namespace ProtocolC.FirstOrderSyntaxAndSubstitution

open ProtocolC.TargetCalculus

/-! ## Section 1: Exact Length, AST Size, Occurrence Counts, & Free-Variable Predicates -/

/-- Alias for canonical formula ASCII length (`TargetCalculus.asciiLen`). -/
abbrev formLen (φ : Form) : Nat := asciiLen φ

/-- AST node count of a term. -/
def termSize : Term → Nat
  | .zero      => 1
  | .var _     => 1
  | .succ t    => 1 + termSize t
  | .add t1 t2 => 1 + termSize t1 + termSize t2
  | .mul t1 t2 => 1 + termSize t1 + termSize t2

/-- AST node count of a `Form`. -/
def formSize : Form → Nat
  | .eq t1 t2   => 1 + termSize t1 + termSize t2
  | .mem t _    => 1 + termSize t
  | .neg f      => 1 + formSize f
  | .and f1 f2  => 1 + formSize f1 + formSize f2
  | .or f1 f2   => 1 + formSize f1 + formSize f2
  | .imp f1 f2  => 1 + formSize f1 + formSize f2
  | .all _ f    => 1 + formSize f
  | .ex _ f     => 1 + formSize f
  | .allSet _ f => 1 + formSize f
  | .exSet _ f  => 1 + formSize f

/-- AST node count of an `NNFForm` (invariant under `dualNNF`!). -/
def nnfSize : NNFForm → Nat
  | .eq t1 t2   => 1 + termSize t1 + termSize t2
  | .neq t1 t2  => 1 + termSize t1 + termSize t2
  | .mem t _    => 1 + termSize t
  | .nmem t _   => 1 + termSize t
  | .and f1 f2  => 1 + nnfSize f1 + nnfSize f2
  | .or f1 f2   => 1 + nnfSize f1 + nnfSize f2
  | .all _ f    => 1 + nnfSize f
  | .ex _ f     => 1 + nnfSize f
  | .allSet _ f => 1 + nnfSize f
  | .exSet _ f  => 1 + nnfSize f

/-- Count of positive atomic literals (`eq`, `mem`) in an `NNFForm`. -/
def posAtomsNNF : NNFForm → Nat
  | .eq _ _     => 1
  | .neq _ _    => 0
  | .mem _ _    => 1
  | .nmem _ _   => 0
  | .and f1 f2  => posAtomsNNF f1 + posAtomsNNF f2
  | .or f1 f2   => posAtomsNNF f1 + posAtomsNNF f2
  | .all _ f    => posAtomsNNF f
  | .ex _ f     => posAtomsNNF f
  | .allSet _ f => posAtomsNNF f
  | .exSet _ f  => posAtomsNNF f

/-- Count of negative atomic literals (`neq`, `nmem`) in an `NNFForm`. -/
def negAtomsNNF : NNFForm → Nat
  | .eq _ _     => 0
  | .neq _ _    => 1
  | .mem _ _    => 0
  | .nmem _ _   => 1
  | .and f1 f2  => negAtomsNNF f1 + negAtomsNNF f2
  | .or f1 f2   => negAtomsNNF f1 + negAtomsNNF f2
  | .all _ f    => negAtomsNNF f
  | .ex _ f     => negAtomsNNF f
  | .allSet _ f => negAtomsNNF f
  | .exSet _ f  => negAtomsNNF f

/-- Exact free-occurrence count of number variable `x` in a `Term`. -/
def occTerm (x : Nat) : Term → Nat
  | .zero      => 0
  | .var y     => if y == x then 1 else 0
  | .succ t    => occTerm x t
  | .add t1 t2 => occTerm x t1 + occTerm x t2
  | .mul t1 t2 => occTerm x t1 + occTerm x t2

/-- Exact free-occurrence count of number variable `x` in a `Form`. -/
def occForm (x : Nat) : Form → Nat
  | .eq t1 t2   => occTerm x t1 + occTerm x t2
  | .mem t _    => occTerm x t
  | .neg f      => occForm x f
  | .and f1 f2  => occForm x f1 + occForm x f2
  | .or f1 f2   => occForm x f1 + occForm x f2
  | .imp f1 f2  => occForm x f1 + occForm x f2
  | .all y f    => if y == x then 0 else occForm x f
  | .ex y f     => if y == x then 0 else occForm x f
  | .allSet _ f => occForm x f
  | .exSet _ f  => occForm x f

/-- Exact free-occurrence count of number variable `x` in an `NNFForm`. -/
def occNNF (x : Nat) : NNFForm → Nat
  | .eq t1 t2   => occTerm x t1 + occTerm x t2
  | .neq t1 t2  => occTerm x t1 + occTerm x t2
  | .mem t _    => occTerm x t
  | .nmem t _   => occTerm x t
  | .and f1 f2  => occNNF x f1 + occNNF x f2
  | .or f1 f2   => occNNF x f1 + occNNF x f2
  | .all y f    => if y == x then 0 else occNNF x f
  | .ex y f     => if y == x then 0 else occNNF x f
  | .allSet _ f => occNNF x f
  | .exSet _ f  => occNNF x f

/-- Boolean free-variable check in a `Term`. -/
def hasFreeVarTerm (x : Nat) : Term → Bool
  | .zero      => false
  | .var y     => y == x
  | .succ t    => hasFreeVarTerm x t
  | .add t1 t2 => hasFreeVarTerm x t1 || hasFreeVarTerm x t2
  | .mul t1 t2 => hasFreeVarTerm x t1 || hasFreeVarTerm x t2

/-- Boolean free-variable check in a `Form`. -/
def hasFreeVarForm (x : Nat) : Form → Bool
  | .eq t1 t2   => hasFreeVarTerm x t1 || hasFreeVarTerm x t2
  | .mem t _    => hasFreeVarTerm x t
  | .neg f      => hasFreeVarForm x f
  | .and f1 f2  => hasFreeVarForm x f1 || hasFreeVarForm x f2
  | .or f1 f2   => hasFreeVarForm x f1 || hasFreeVarForm x f2
  | .imp f1 f2  => hasFreeVarForm x f1 || hasFreeVarForm x f2
  | .all y f    => if y == x then false else hasFreeVarForm x f
  | .ex y f     => if y == x then false else hasFreeVarForm x f
  | .allSet _ f => hasFreeVarForm x f
  | .exSet _ f  => hasFreeVarForm x f

/-- Boolean free-variable check in an `NNFForm`. -/
def hasFreeVarNNF (x : Nat) : NNFForm → Bool
  | .eq t1 t2   => hasFreeVarTerm x t1 || hasFreeVarTerm x t2
  | .neq t1 t2  => hasFreeVarTerm x t1 || hasFreeVarTerm x t2
  | .mem t _    => hasFreeVarTerm x t
  | .nmem t _   => hasFreeVarTerm x t
  | .and f1 f2  => hasFreeVarNNF x f1 || hasFreeVarNNF x f2
  | .or f1 f2   => hasFreeVarNNF x f1 || hasFreeVarNNF x f2
  | .all y f    => if y == x then false else hasFreeVarNNF x f
  | .ex y f     => if y == x then false else hasFreeVarNNF x f
  | .allSet _ f => hasFreeVarNNF x f
  | .exSet _ f  => hasFreeVarNNF x f

/-! ### Positivity & Exact Occurrence-vs-Length Bounds -/

theorem termLen_pos_gt_zero (t : Term) : 1 ≤ termLen t :=
  TargetCalculus.termLen_pos t

theorem formLen_pos (φ : Form) : 1 ≤ formLen φ := by
  cases φ <;> simp [formLen, asciiLen] <;> omega

theorem nnfLen_pos (φ : NNFForm) : 1 ≤ nnfLen φ := by
  cases φ <;> simp [nnfLen] <;> omega

theorem nnfLen_ge_three (φ : NNFForm) : 3 ≤ nnfLen φ := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
      have h1 := termLen_pos t1; have h2 := termLen_pos t2
      simp [nnfLen]; omega
  | mem t X | nmem t X =>
      have h1 := termLen_pos t
      simp [nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp [nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
      simp [nnfLen]; omega

theorem two_mul_occTerm_le_termLen (x : Nat) (t : Term) :
    2 * occTerm x t ≤ termLen t := by
  induction t with
  | zero => simp [occTerm, termLen]
  | var y =>
      simp only [occTerm, termLen]
      split <;> omega
  | succ t ih => simp [occTerm, termLen]; omega
  | add t1 t2 ih1 ih2 => simp [occTerm, termLen]; omega
  | mul t1 t2 ih1 ih2 => simp [occTerm, termLen]; omega

theorem occTerm_le_termLen (x : Nat) (t : Term) :
    occTerm x t ≤ termLen t := by
  have := two_mul_occTerm_le_termLen x t
  omega

theorem two_mul_occForm_le_formLen (x : Nat) (φ : Form) :
    2 * occForm x φ ≤ formLen φ := by
  induction φ with
  | eq t1 t2 =>
      have h1 := two_mul_occTerm_le_termLen x t1
      have h2 := two_mul_occTerm_le_termLen x t2
      simp [occForm, formLen, asciiLen]; omega
  | mem t X =>
      have h1 := two_mul_occTerm_le_termLen x t
      simp [occForm, formLen, asciiLen]; omega
  | neg _ ih => simp [occForm, formLen, asciiLen] at ih ⊢; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp [occForm, formLen, asciiLen] at ih1 ih2 ⊢; omega
  | all y f ih | ex y f ih =>
      simp only [occForm, formLen, asciiLen] at ih ⊢
      split <;> omega
  | allSet _ _ ih | exSet _ _ ih =>
      simp [occForm, formLen, asciiLen] at ih ⊢; omega

theorem occForm_le_formLen (x : Nat) (φ : Form) :
    occForm x φ ≤ formLen φ := by
  have := two_mul_occForm_le_formLen x φ
  omega

theorem two_mul_occNNF_le_nnfLen (x : Nat) (φ : NNFForm) :
    2 * occNNF x φ ≤ nnfLen φ := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
      have h1 := two_mul_occTerm_le_termLen x t1
      have h2 := two_mul_occTerm_le_termLen x t2
      simp [occNNF, nnfLen]; omega
  | mem t X | nmem t X =>
      have h1 := two_mul_occTerm_le_termLen x t
      simp [occNNF, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp [occNNF, nnfLen]; omega
  | all y f ih | ex y f ih =>
      simp only [occNNF, nnfLen]
      split <;> omega
  | allSet _ _ ih | exSet _ _ ih =>
      simp [occNNF, nnfLen]; omega

theorem occNNF_le_nnfLen (x : Nat) (φ : NNFForm) :
    occNNF x φ ≤ nnfLen φ := by
  have := two_mul_occNNF_le_nnfLen x φ
  omega

/-! ### Exact Free-Variable Characterizations (`occ = 0 ↔ hasFreeVar = false ↔ x ∉ vars`) -/

theorem hasFreeVarTerm_true_iff_mem (x : Nat) (t : Term) :
    hasFreeVarTerm x t = true ↔ x ∈ termVars t := by
  induction t with
  | zero => simp [hasFreeVarTerm, termVars]
  | var y =>
      simp only [hasFreeVarTerm, termVars, List.mem_singleton, beq_iff_eq]
      exact ⟨Eq.symm, Eq.symm⟩
  | succ _ ih => exact ih
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
      simp [hasFreeVarTerm, termVars, ih1, ih2]

theorem occTerm_eq_zero_iff (x : Nat) (t : Term) :
    occTerm x t = 0 ↔ hasFreeVarTerm x t = false := by
  induction t with
  | zero => simp [occTerm, hasFreeVarTerm]
  | var y =>
      cases h : (y == x) <;> simp [occTerm, hasFreeVarTerm, h]
  | succ _ ih => exact ih
  | add t1 t2 ih1 ih2 | mul t1 t2 ih1 ih2 =>
      simp only [occTerm, hasFreeVarTerm, Bool.or_eq_false_iff, Nat.add_eq_zero_iff]
      exact and_congr ih1 ih2

theorem hasFreeVarNNF_true_iff_mem (x : Nat) (φ : NNFForm) :
    hasFreeVarNNF x φ = true ↔ x ∈ freeVarsNNF φ := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
      simp [hasFreeVarNNF, freeVarsNNF, hasFreeVarTerm_true_iff_mem]
  | mem t _ | nmem t _ =>
      exact hasFreeVarTerm_true_iff_mem x t
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp [hasFreeVarNNF, freeVarsNNF, ih1, ih2]
  | all y f ih | ex y f ih =>
      simp only [hasFreeVarNNF, freeVarsNNF, List.mem_filter, bne_iff_ne]
      cases hyx : (y == x) with
      | true =>
          have heq : y = x := beq_iff_eq.mp hyx
          subst heq
          simp only [↓reduceIte, Bool.false_eq_true, false_iff]
          intro ⟨_, hne⟩
          exact hne rfl
      | false =>
          have hne : x ≠ y := fun h => by subst h; simp at hyx
          simp only [Bool.false_eq_true, ↓reduceIte]
          constructor
          · intro h; exact ⟨ih.mp h, hne⟩
          · intro ⟨h, _⟩; exact ih.mpr h
  | allSet _ _ ih | exSet _ _ ih => exact ih

theorem occNNF_eq_zero_iff (x : Nat) (φ : NNFForm) :
    occNNF x φ = 0 ↔ hasFreeVarNNF x φ = false := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
      simp only [occNNF, hasFreeVarNNF, Bool.or_eq_false_iff, Nat.add_eq_zero_iff]
      exact and_congr (occTerm_eq_zero_iff x t1) (occTerm_eq_zero_iff x t2)
  | mem t _ | nmem t _ =>
      exact occTerm_eq_zero_iff x t
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [occNNF, hasFreeVarNNF, Bool.or_eq_false_iff, Nat.add_eq_zero_iff]
      exact and_congr ih1 ih2
  | all y f ih | ex y f ih =>
      cases hyx : (y == x) <;> simp [occNNF, hasFreeVarNNF, hyx, ih]
  | allSet _ _ ih | exSet _ _ ih => exact ih

theorem occForm_eq_zero_iff (x : Nat) (φ : Form) :
    occForm x φ = 0 ↔ hasFreeVarForm x φ = false := by
  induction φ with
  | eq t1 t2 =>
      simp only [occForm, hasFreeVarForm, Bool.or_eq_false_iff, Nat.add_eq_zero_iff]
      exact and_congr (occTerm_eq_zero_iff x t1) (occTerm_eq_zero_iff x t2)
  | mem t _ => exact occTerm_eq_zero_iff x t
  | neg _ ih => exact ih
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp only [occForm, hasFreeVarForm, Bool.or_eq_false_iff, Nat.add_eq_zero_iff]
      exact and_congr ih1 ih2
  | all y f ih | ex y f ih =>
      cases hyx : (y == x) <;> simp [occForm, hasFreeVarForm, hyx, ih]
  | allSet _ _ ih | exSet _ _ ih => exact ih

/-! ## Section 2: Exact Linear-Width Substitution Bounds & Unused-Variable Invariance -/

/-- **Exact Term-Substitution Length Conservation (`termLen_substTerm_exact`)**:
    `termLen (substTerm x s t) + occTerm x t * (x + 2) = termLen t + occTerm x t * termLen s`. -/
theorem termLen_substTerm_exact (x : Nat) (s t : Term) :
    termLen (substTerm x s t) + occTerm x t * (x + 2) =
    termLen t + occTerm x t * termLen s := by
  induction t with
  | zero =>
      simp [substTerm, occTerm, termLen]
  | var y =>
      cases hyx : (y == x) with
      | true =>
          have heq : y = x := beq_iff_eq.mp hyx
          subst heq
          simp only [substTerm, occTerm, termLen, beq_self_eq_true, ↓reduceIte, Nat.one_mul]
          exact Nat.add_comm _ _
      | false =>
          simp only [substTerm, occTerm, termLen, hyx, Bool.false_eq_true, ↓reduceIte,
            Nat.zero_mul, Nat.add_zero]
  | succ t ih =>
      simp only [substTerm, occTerm, termLen]
      omega
  | add t1 t2 ih1 ih2 | mul t1 t2 ih1 ih2 =>
      simp only [substTerm, occTerm, termLen, Nat.add_mul]
      omega

/-- **Exact Linear-Width Term Substitution Bound (`termLen_substTerm_le`)**:
    `termLen (substTerm x s t) ≤ termLen t + occTerm x t * termLen s`. -/
theorem termLen_substTerm_le (x : Nat) (s t : Term) :
    termLen (substTerm x s t) ≤ termLen t + occTerm x t * termLen s := by
  have := termLen_substTerm_exact x s t
  omega

/-- Tighter linear-width bound accounting for the `≥ 2` chars removed at each occurrence of `x`. -/
theorem termLen_substTerm_le_sub (x : Nat) (s t : Term) :
    termLen (substTerm x s t) + 2 * occTerm x t ≤ termLen t + occTerm x t * termLen s := by
  have hex := termLen_substTerm_exact x s t
  have hle : 2 * occTerm x t ≤ occTerm x t * (x + 2) := by
    rw [Nat.mul_comm 2 (occTerm x t)]
    exact Nat.mul_le_mul_left (occTerm x t) (by omega)
  omega

/-- **Exact NNF-Substitution Length Conservation (`nnfLen_substNNF_exact`)**:
    `nnfLen (substNNF x s φ) + occNNF x φ * (x + 2) = nnfLen φ + occNNF x φ * termLen s`. -/
theorem nnfLen_substNNF_exact (x : Nat) (s : Term) (φ : NNFForm) :
    nnfLen (substNNF x s φ) + occNNF x φ * (x + 2) =
    nnfLen φ + occNNF x φ * termLen s := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
      have h1 := termLen_substTerm_exact x s t1
      have h2 := termLen_substTerm_exact x s t2
      simp only [substNNF, occNNF, nnfLen, Nat.add_mul]
      omega
  | mem t X | nmem t X =>
      have h1 := termLen_substTerm_exact x s t
      simp only [substNNF, occNNF, nnfLen]
      omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [substNNF, occNNF, nnfLen, Nat.add_mul]
      omega
  | all y f ih | ex y f ih =>
      cases hyx : (y == x) with
      | true =>
          simp [substNNF, occNNF, hyx]
      | false =>
          simp only [substNNF, occNNF, nnfLen, hyx, Bool.false_eq_true, ↓reduceIte]
          omega
  | allSet _ _ ih | exSet _ _ ih =>
      simp only [substNNF, occNNF, nnfLen]
      omega

/-- **Exact Linear-Width NNF Substitution Bound (`nnfLen_substNNF_le`)**:
    `nnfLen (substNNF x s φ) ≤ nnfLen φ + occNNF x φ * termLen s`. -/
theorem nnfLen_substNNF_le (x : Nat) (s : Term) (φ : NNFForm) :
    nnfLen (substNNF x s φ) ≤ nnfLen φ + occNNF x φ * termLen s := by
  have := nnfLen_substNNF_exact x s φ
  omega

/-- Tighter linear-width NNF bound accounting for the `≥ 2` chars removed per substituted occurrence. -/
theorem nnfLen_substNNF_le_sub (x : Nat) (s : Term) (φ : NNFForm) :
    nnfLen (substNNF x s φ) + 2 * occNNF x φ ≤ nnfLen φ + occNNF x φ * termLen s := by
  have hex := nnfLen_substNNF_exact x s φ
  have hle : 2 * occNNF x φ ≤ occNNF x φ * (x + 2) := by
    rw [Nat.mul_comm 2 (occNNF x φ)]
    exact Nat.mul_le_mul_left (occNNF x φ) (by omega)
  omega

/-- **Exact Formula-Substitution Length Conservation (`formLen_substForm_exact`)**. -/
theorem formLen_substForm_exact (x : Nat) (s : Term) (φ : Form) :
    formLen (substForm x s φ) + occForm x φ * (x + 2) =
    formLen φ + occForm x φ * termLen s := by
  induction φ with
  | eq t1 t2 =>
      have h1 := termLen_substTerm_exact x s t1
      have h2 := termLen_substTerm_exact x s t2
      simp only [substForm, occForm, formLen, asciiLen, Nat.add_mul]
      omega
  | mem t X =>
      have h1 := termLen_substTerm_exact x s t
      simp only [substForm, occForm, formLen, asciiLen]
      omega
  | neg _ ih =>
      simp only [substForm, occForm, formLen, asciiLen] at ih ⊢
      omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      simp only [substForm, occForm, formLen, asciiLen, Nat.add_mul] at ih1 ih2 ⊢
      omega
  | all y f ih | ex y f ih =>
      cases hyx : (y == x) with
      | true =>
          simp [substForm, occForm, hyx]
      | false =>
          simp only [substForm, occForm, formLen, asciiLen, hyx, Bool.false_eq_true, ↓reduceIte] at ih ⊢
          omega
  | allSet _ _ ih | exSet _ _ ih =>
      simp only [substForm, occForm, formLen, asciiLen] at ih ⊢
      omega

theorem formLen_substForm_le (x : Nat) (s : Term) (φ : Form) :
    formLen (substForm x s φ) ≤ formLen φ + occForm x φ * termLen s := by
  have := formLen_substForm_exact x s φ
  omega

/-- **Unused-Variable Term Substitution Invariance (`substTerm_unused`)**. -/
theorem substTerm_unused {x : Nat} {s t : Term} (h : hasFreeVarTerm x t = false) :
    substTerm x s t = t := by
  induction t with
  | zero => rfl
  | var y =>
      simp [hasFreeVarTerm] at h
      have hne : (y == x) = false := beq_false_of_ne h
      simp [substTerm, hne]
  | succ t ih => exact congrArg Term.succ (ih h)
  | add t1 t2 ih1 ih2 =>
      simp only [hasFreeVarTerm, Bool.or_eq_false_iff] at h
      simp [substTerm, ih1 h.1, ih2 h.2]
  | mul t1 t2 ih1 ih2 =>
      simp only [hasFreeVarTerm, Bool.or_eq_false_iff] at h
      simp [substTerm, ih1 h.1, ih2 h.2]

/-- **Unused-Variable Formula Substitution Invariance (`substForm_unused`)**. -/
theorem substForm_unused {x : Nat} {s : Term} {φ : Form} (h : hasFreeVarForm x φ = false) :
    substForm x s φ = φ := by
  induction φ with
  | eq t1 t2 =>
      simp only [hasFreeVarForm, Bool.or_eq_false_iff] at h
      simp [substForm, substTerm_unused h.1, substTerm_unused h.2]
  | mem t X =>
      simp [substForm, substTerm_unused h]
  | neg _ ih => exact congrArg Form.neg (ih h)
  | and _ _ ih1 ih2 =>
      simp only [hasFreeVarForm, Bool.or_eq_false_iff] at h
      simp [substForm, ih1 h.1, ih2 h.2]
  | or _ _ ih1 ih2 =>
      simp only [hasFreeVarForm, Bool.or_eq_false_iff] at h
      simp [substForm, ih1 h.1, ih2 h.2]
  | imp _ _ ih1 ih2 =>
      simp only [hasFreeVarForm, Bool.or_eq_false_iff] at h
      simp [substForm, ih1 h.1, ih2 h.2]
  | all y f ih =>
      cases hyx : (y == x) with
      | true => simp [substForm, hyx]
      | false =>
          simp only [hasFreeVarForm, hyx, Bool.false_eq_true, ↓reduceIte] at h
          simp [substForm, hyx, ih h]
  | ex y f ih =>
      cases hyx : (y == x) with
      | true => simp [substForm, hyx]
      | false =>
          simp only [hasFreeVarForm, hyx, Bool.false_eq_true, ↓reduceIte] at h
          simp [substForm, hyx, ih h]
  | allSet X _ ih => exact congrArg (Form.allSet X) (ih h)
  | exSet X _ ih => exact congrArg (Form.exSet X) (ih h)

/-- **Unused-Variable NNF Substitution Invariance (`substNNF_unused`)**. -/
theorem substNNF_unused {x : Nat} {s : Term} {φ : NNFForm} (h : hasFreeVarNNF x φ = false) :
    substNNF x s φ = φ := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
      simp only [hasFreeVarNNF, Bool.or_eq_false_iff] at h
      simp [substNNF, substTerm_unused h.1, substTerm_unused h.2]
  | mem t X | nmem t X =>
      simp [substNNF, substTerm_unused h]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [hasFreeVarNNF, Bool.or_eq_false_iff] at h
      simp [substNNF, ih1 h.1, ih2 h.2]
  | all y f ih | ex y f ih =>
      cases hyx : (y == x) with
      | true => simp [substNNF, hyx]
      | false =>
          simp only [hasFreeVarNNF, hyx, Bool.false_eq_true, ↓reduceIte] at h
          simp [substNNF, hyx, ih h]
  | allSet X _ ih => exact congrArg (NNFForm.allSet X) (ih h)
  | exSet X _ ih => exact congrArg (NNFForm.exSet X) (ih h)

/-- Identity substitution `substTerm x (.var x) t = t`. -/
theorem substTerm_self (x : Nat) (t : Term) : substTerm x (.var x) t = t := by
  induction t with
  | zero => rfl
  | var y =>
      cases hyx : (y == x) with
      | true =>
          have heq : y = x := beq_iff_eq.mp hyx
          subst heq
          simp only [substTerm, beq_self_eq_true, ↓reduceIte]
      | false =>
          simp only [substTerm, hyx, Bool.false_eq_true, ↓reduceIte]
  | succ _ ih => exact congrArg Term.succ ih
  | add _ _ ih1 ih2 => simp [substTerm, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [substTerm, ih1, ih2]

/-- Identity substitution `substNNF x (.var x) φ = φ`. -/
theorem substNNF_self (x : Nat) (φ : NNFForm) : substNNF x (.var x) φ = φ := by
  induction φ with
  | eq _ _ | neq _ _ => simp [substNNF, substTerm_self]
  | mem _ _ | nmem _ _ => simp [substNNF, substTerm_self]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      cases hyx : (y == x) <;> simp [substNNF, hyx, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, ih]

/-! ## Section 3: NNF Linearity, Dual Involution, & Substitution Commutation -/

/-- Re-export of exact involution `dualNNF (dualNNF φ) = φ`. -/
theorem dualNNF_involutive_eq (φ : NNFForm) : dualNNF (dualNNF φ) = φ :=
  TargetCalculus.dualNNF_involutive φ

/-- Exact AST node-count preservation under `dualNNF`: `nnfSize (dualNNF φ) = nnfSize φ`. -/
theorem nnfSize_dualNNF_eq (φ : NNFForm) : nnfSize (dualNNF φ) = nnfSize φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, nnfSize, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, nnfSize, ih]

/-- Exact ASCII-length conservation under `dualNNF` (each positive atom gains `'!'`, each negative atom loses `'!'`). -/
theorem nnfLen_dualNNF_exact (φ : NNFForm) :
    nnfLen (dualNNF φ) + negAtomsNNF φ = nnfLen φ + posAtomsNNF φ := by
  induction φ with
  | eq t1 t2 | neq t1 t2 =>
      simp [dualNNF, nnfLen, posAtomsNNF, negAtomsNNF]; omega
  | mem t X | nmem t X =>
      simp [dualNNF, nnfLen, posAtomsNNF, negAtomsNNF]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [dualNNF, nnfLen, posAtomsNNF, negAtomsNNF]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
      simp only [dualNNF, nnfLen, posAtomsNNF, negAtomsNNF]; omega

/-- Sharp `4/3` ASCII-length bound under `dualNNF`: `3 * nnfLen (dualNNF φ) ≤ 4 * nnfLen φ`. -/
theorem nnfLen_dualNNF_le_four_thirds (φ : NNFForm) :
    3 * nnfLen (dualNNF φ) ≤ 4 * nnfLen φ := by
  induction φ with
  | eq t1 t2 =>
      have h1 := termLen_pos t1; have h2 := termLen_pos t2
      simp [dualNNF, nnfLen]; omega
  | neq t1 t2 =>
      simp [dualNNF, nnfLen]; omega
  | mem t X =>
      have h1 := termLen_pos t
      simp [dualNNF, nnfLen]; omega
  | nmem t X =>
      simp [dualNNF, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp [dualNNF, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
      simp [dualNNF, nnfLen]; omega

theorem nnfLen_dualNNF_le_add_posAtoms (φ : NNFForm) :
    nnfLen (dualNNF φ) ≤ nnfLen φ + posAtomsNNF φ := by
  have := nnfLen_dualNNF_exact φ
  omega

/-- Exact negative-polarity identity: `nnf φ .neg = dualNNF (nnf φ .pos)`. -/
theorem nnf_neg_eq_dual (φ : Form) : nnf φ .neg = dualNNF (nnf φ .pos) :=
  (TargetCalculus.dualNNF_nnf φ .pos).symm

/-- Exact 1-to-1 AST node-count bound under `nnf`: `nnfSize (nnf φ p) ≤ formSize φ`. -/
theorem nnfSize_nnf_le (φ : Form) (p : Polarity) :
    nnfSize (nnf φ p) ≤ formSize φ := by
  induction φ generalizing p with
  | eq _ _ => cases p <;> simp [nnf, nnfSize, formSize]
  | mem _ _ => cases p <;> simp [nnf, nnfSize, formSize]
  | neg _ ih =>
      have h := ih p.flip
      simp [nnf, formSize]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      cases p with
      | pos => have h1 := ih1 .pos; have h2 := ih2 .pos; simp [nnf, nnfSize, formSize]; omega
      | neg => have h1 := ih1 .neg; have h2 := ih2 .neg; simp [nnf, nnfSize, formSize]; omega
  | imp _ _ ih1 ih2 =>
      cases p with
      | pos => have h1 := ih1 .neg; have h2 := ih2 .pos; simp [nnf, nnfSize, formSize]; omega
      | neg => have h1 := ih1 .pos; have h2 := ih2 .neg; simp [nnf, nnfSize, formSize]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
      cases p with
      | pos => have h := ih .pos; simp [nnf, nnfSize, formSize]; omega
      | neg => have h := ih .neg; simp [nnf, nnfSize, formSize]; omega

/-- **Linear ASCII-Length Bound under NNF Translation (`nnfLen_nnf_le_linear`)**:
    `nnfLen (nnf φ p) ≤ 2 * formLen φ` (strengthened from the sharp `3 * nnfLen ≤ 4 * formLen`). -/
theorem nnfLen_nnf_le_linear (φ : Form) (p : Polarity) :
    nnfLen (nnf φ p) ≤ 2 * formLen φ := by
  have h := TargetCalculus.nnfLen_le_four_thirds φ p
  unfold formLen
  omega

/-- Exact occurrence-count invariance under `dualNNF`. -/
theorem occNNF_dualNNF_eq (x : Nat) (φ : NNFForm) :
    occNNF x (dualNNF φ) = occNNF x φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, occNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      cases hyx : (y == x) <;> simp [dualNNF, occNNF, hyx, ih]
  | allSet _ _ ih | exSet _ _ ih => exact ih

/-- Exact occurrence-count invariance under `nnf`. -/
theorem occNNF_nnf_eq (x : Nat) (φ : Form) (p : Polarity) :
    occNNF x (nnf φ p) = occForm x φ := by
  induction φ generalizing p with
  | eq _ _ => cases p <;> rfl
  | mem _ _ => cases p <;> rfl
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      cases p <;> simp [nnf, occNNF, occForm, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      cases p <;> cases hyx : (y == x) <;> simp [nnf, occNNF, occForm, hyx, ih]
  | allSet _ _ ih | exSet _ _ ih =>
      cases p <;> exact ih _

/-- **Commutation of Term Substitution with `dualNNF` (`substNNF_dualNNF`)**:
    `substNNF x s (dualNNF φ) = dualNNF (substNNF x s φ)`. -/
theorem substNNF_dualNNF (x : Nat) (s : Term) (φ : NNFForm) :
    substNNF x s (dualNNF φ) = dualNNF (substNNF x s φ) := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, substNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      cases hyx : (y == x) <;> simp [dualNNF, substNNF, hyx, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, substNNF, ih]

/-- **Commutation of Set-Variable Substitution with `dualNNF` (`substSetNNF_dualNNF`)**. -/
theorem substSetNNF_dualNNF (X Y : Nat) (φ : NNFForm) :
    substSetNNF X Y (dualNNF φ) = dualNNF (substSetNNF X Y φ) := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, substSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [dualNNF, substSetNNF, ih]
  | allSet Z _ ih | exSet Z _ ih =>
      cases hZX : (Z == X) <;> simp [dualNNF, substSetNNF, hZX, ih]

/-- **Commutation of `nnf` with First-Order Term Substitution (`nnf_substForm`)**. -/
theorem nnf_substForm (x : Nat) (s : Term) (φ : Form) (p : Polarity) :
    nnf (substForm x s φ) p = substNNF x s (nnf φ p) := by
  induction φ generalizing p with
  | eq _ _ => cases p <;> rfl
  | mem _ _ => cases p <;> rfl
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      cases p <;> simp [substForm, nnf, substNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
      cases p <;> cases hyx : (y == x) <;> simp [substForm, nnf, substNNF, hyx, ih]
  | allSet _ _ ih | exSet _ _ ih =>
      cases p <;> simp [substForm, nnf, substNNF, ih]

/-- **Commutation of `nnf` with Set-Variable Substitution (`nnf_substSetForm`)**. -/
theorem nnf_substSetForm (X Y : Nat) (φ : Form) (p : Polarity) :
    nnf (substSetForm X Y φ) p = substSetNNF X Y (nnf φ p) := by
  induction φ generalizing p with
  | eq _ _ => cases p <;> rfl
  | mem _ _ => cases p <;> rfl
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
      cases p <;> simp [substSetForm, nnf, substSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih =>
      cases p <;> simp [substSetForm, nnf, substSetNNF, ih]
  | allSet Z _ ih | exSet Z _ ih =>
      cases p <;> cases hZX : (Z == X) <;> simp [substSetForm, nnf, substSetNNF, hZX, ih]

/-! ## Section 4: Semantic Coincidence, Substitution Lemma, & Sequent Linear-Width Bounds -/

/-- **Term Coincidence Lemma (`evalTerm_coincide_free`)**:
    If `ρ1` and `ρ2` agree on all variables occurring in `t`, then `evalTerm ρ1 t = evalTerm ρ2 t`. -/
theorem evalTerm_coincide_free {ρ1 ρ2 : Nat → Nat} {t : Term}
    (h : ∀ x : Nat, hasFreeVarTerm x t = true → ρ1 x = ρ2 x) :
    evalTerm ρ1 t = evalTerm ρ2 t :=
  TargetCalculus.evalTerm_coincide (fun x hx => h x ((hasFreeVarTerm_true_iff_mem x t).mpr hx))

/-- **NNF Semantic Coincidence Lemma (`holdsNNF_coincide_free`)** (constructive, `0` `Classical.choice`). -/
theorem holdsNNF_coincide_free {env1 env2 : Env} {φ : NNFForm}
    (hn : ∀ x : Nat, hasFreeVarNNF x φ = true → env1.1 x = env2.1 x)
    (hs : ∀ X ∈ freeSetVarsNNF φ, ∀ n, env1.2 X n ↔ env2.2 X n) :
    holdsNNF env1 φ ↔ holdsNNF env2 φ :=
  TargetCalculus.holdsNNF_coincide
    (fun x hx => hn x ((hasFreeVarNNF_true_iff_mem x φ).mpr hx)) hs

/-- **Unused-Variable Semantic Substitution Invariance (`holdsNNF_substNNF_unused`)**:
    Substituting for a non-free variable preserves `holdsNNF` identically. -/
theorem holdsNNF_substNNF_unused {env : Env} {x : Nat} {s : Term} {φ : NNFForm}
    (h : hasFreeVarNNF x φ = false) :
    holdsNNF env (substNNF x s φ) ↔ holdsNNF env φ := by
  rw [substNNF_unused h]

/-- **Capture-Avoiding NNF Substitution Lemma (`holdsNNF_substNNF_capture_avoiding`)**:
    Whenever `freeForTermNNF x s φ = true`, `holdsNNF env (substNNF x s φ)` holds iff
    `holdsNNF (envUpdateNum env x (evalTerm env.1 s)) φ`! (100% constructive, `0` `Classical.choice`.) -/
theorem holdsNNF_substNNF_capture_avoiding {env : Env} {x : Nat} {s : Term} {φ : NNFForm}
    (hfree : freeForTermNNF x s φ = true) :
    holdsNNF env (substNNF x s φ) ↔ holdsNNF (envUpdateNum env x (evalTerm env.1 s)) φ := by
  induction φ generalizing env with
  | eq t1 t2 =>
      simp [substNNF, holdsNNF, envUpdateNum, evalTerm_substTerm]
  | neq t1 t2 =>
      simp [substNNF, holdsNNF, envUpdateNum, evalTerm_substTerm]
  | mem t X =>
      simp [substNNF, holdsNNF, envUpdateNum, evalTerm_substTerm]
  | nmem t X =>
      simp [substNNF, holdsNNF, envUpdateNum, evalTerm_substTerm]
  | and _ _ ih1 ih2 =>
      simp only [freeForTermNNF, Bool.and_eq_true] at hfree
      exact and_congr (ih1 hfree.1) (ih2 hfree.2)
  | or _ _ ih1 ih2 =>
      simp only [freeForTermNNF, Bool.and_eq_true] at hfree
      exact or_congr (ih1 hfree.1) (ih2 hfree.2)
  | all y f ih =>
      cases hyx : (y == x) with
      | true =>
          have heq : y = x := beq_iff_eq.mp hyx
          subst heq
          simp only [substNNF, beq_self_eq_true, ↓reduceIte, holdsNNF, envUpdateNum, updateNum_same]
      | false =>
          have hne : y ≠ x := fun h => by subst h; simp at hyx
          cases hxf : hasFreeVarNNF x f with
          | true =>
              have hmem : x ∈ freeVarsNNF f := (hasFreeVarNNF_true_iff_mem x f).mp hxf
              simp only [freeForTermNNF, hyx, Bool.false_or, hmem,
                not_true_eq_false, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not] at hfree
              simp only [substNNF, hyx, Bool.false_eq_true, ↓reduceIte, holdsNNF]
              apply forall_congr'
              intro n
              rw [ih hfree.2]
              simp only [envUpdateNum]
              rw [evalTerm_updateNum_not_mem hfree.1, updateNum_comm _ hne]
          | false =>
              have hnf : hasFreeVarNNF x (.all y f) = false := by
                simp [hasFreeVarNNF, hyx, hxf]
              have hnotmem : x ∉ freeVarsNNF (.all y f) := fun hm => by
                have := (hasFreeVarNNF_true_iff_mem x (.all y f)).mpr hm
                rw [hnf] at this; cases this
              rw [substNNF_unused hnf, holdsNNF_updateNum_not_mem hnotmem]
  | ex y f ih =>
      cases hyx : (y == x) with
      | true =>
          have heq : y = x := beq_iff_eq.mp hyx
          subst heq
          simp only [substNNF, beq_self_eq_true, ↓reduceIte, holdsNNF, envUpdateNum, updateNum_same]
      | false =>
          have hne : y ≠ x := fun h => by subst h; simp at hyx
          cases hxf : hasFreeVarNNF x f with
          | true =>
              have hmem : x ∈ freeVarsNNF f := (hasFreeVarNNF_true_iff_mem x f).mp hxf
              simp only [freeForTermNNF, hyx, Bool.false_or, hmem,
                not_true_eq_false, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not] at hfree
              simp only [substNNF, hyx, Bool.false_eq_true, ↓reduceIte, holdsNNF]
              apply exists_congr
              intro n
              rw [ih hfree.2]
              simp only [envUpdateNum]
              rw [evalTerm_updateNum_not_mem hfree.1, updateNum_comm _ hne]
          | false =>
              have hnf : hasFreeVarNNF x (.ex y f) = false := by
                simp [hasFreeVarNNF, hyx, hxf]
              have hnotmem : x ∉ freeVarsNNF (.ex y f) := fun hm => by
                have := (hasFreeVarNNF_true_iff_mem x (.ex y f)).mpr hm
                rw [hnf] at this; cases this
              rw [substNNF_unused hnf, holdsNNF_updateNum_not_mem hnotmem]
  | allSet X f ih =>
      simp only [substNNF, holdsNNF]
      apply forall_congr'
      intro S
      exact ih hfree
  | exSet X f ih =>
      simp only [substNNF, holdsNNF]
      apply exists_congr
      intro S
      exact ih hfree

/-! ### Uniform Sequent Substitution & Linear-Width Sequent Bounds -/

/-- Total canonical ASCII length of a one-sided NNF sequent `Γ : List NNFForm`. -/
def sequentLen : List NNFForm → Nat
  | []      => 0
  | φ :: Δ  => nnfLen φ + sequentLen Δ

/-- Total free occurrences of number variable `x` across all formulas in a sequent `Γ`. -/
def totalOcc (x : Nat) : List NNFForm → Nat
  | []      => 0
  | φ :: Δ  => occNNF x φ + totalOcc x Δ

/-- Uniform term substitution across every formula in a one-sided sequent `Γ`. -/
def substSequent (x : Nat) (s : Term) (Γ : List NNFForm) : List NNFForm :=
  Γ.map (substNNF x s)

theorem sequentLen_append (Γ Δ : List NNFForm) :
    sequentLen (Γ ++ Δ) = sequentLen Γ + sequentLen Δ := by
  induction Γ with
  | nil => simp [sequentLen]
  | cons φ Γ ih => simp [sequentLen, ih]; omega

theorem totalOcc_append (x : Nat) (Γ Δ : List NNFForm) :
    totalOcc x (Γ ++ Δ) = totalOcc x Γ + totalOcc x Δ := by
  induction Γ with
  | nil => simp [totalOcc]
  | cons φ Γ ih => simp [totalOcc, ih]; omega

theorem two_mul_totalOcc_le_sequentLen (x : Nat) (Γ : List NNFForm) :
    2 * totalOcc x Γ ≤ sequentLen Γ := by
  induction Γ with
  | nil => simp [totalOcc, sequentLen]
  | cons φ Δ ih =>
      have hφ := two_mul_occNNF_le_nnfLen x φ
      simp [totalOcc, sequentLen]; omega

theorem sequent_totalOcc_le_len (x : Nat) (Γ : List NNFForm) :
    totalOcc x Γ ≤ sequentLen Γ := by
  have := two_mul_totalOcc_le_sequentLen x Γ
  omega

/-- **Exact Sequent-Width Conservation Under Uniform Substitution (`sequent_width_exact_under_subst`)**. -/
theorem sequent_width_exact_under_subst (x : Nat) (s : Term) (Γ : List NNFForm) :
    sequentLen (substSequent x s Γ) + totalOcc x Γ * (x + 2) =
    sequentLen Γ + totalOcc x Γ * termLen s := by
  induction Γ with
  | nil => simp [substSequent, sequentLen, totalOcc]
  | cons φ Δ ih =>
      have hφ := nnfLen_substNNF_exact x s φ
      simp only [substSequent, List.map_cons, sequentLen, totalOcc, Nat.add_mul] at ih ⊢
      omega

/-- **Linear-Width Sequent Substitution Theorem (`sequent_width_linear_under_subst`)**:
    Applying term substitution `s` uniformly across a sequent `Γ` increases total sequent length
    by at most `(totalOcc x Γ) * termLen s`! -/
theorem sequent_width_linear_under_subst (x : Nat) (s : Term) (Γ : List NNFForm) :
    sequentLen (substSequent x s Γ) ≤ sequentLen Γ + totalOcc x Γ * termLen s := by
  have := sequent_width_exact_under_subst x s Γ
  omega

/-- Multiplicative corollary: `sequentLen (substSequent x s Γ) ≤ sequentLen Γ * (1 + termLen s)`. -/
theorem sequent_width_mul_bound_under_subst (x : Nat) (s : Term) (Γ : List NNFForm) :
    sequentLen (substSequent x s Γ) ≤ sequentLen Γ * (1 + termLen s) := by
  have hlin := sequent_width_linear_under_subst x s Γ
  have hocc := sequent_totalOcc_le_len x Γ
  have hmul : totalOcc x Γ * termLen s ≤ sequentLen Γ * termLen s :=
    Nat.mul_le_mul_right (termLen s) hocc
  rw [Nat.mul_add, Nat.mul_one]
  omega

theorem sequent_subst_unused {x : Nat} {s : Term} {Γ : List NNFForm}
    (h : ∀ φ ∈ Γ, hasFreeVarNNF x φ = false) :
    substSequent x s Γ = Γ := by
  induction Γ with
  | nil => rfl
  | cons φ Δ ih =>
      simp only [substSequent, List.map_cons] at ih ⊢
      have hφ : hasFreeVarNNF x φ = false := h φ (List.Mem.head Δ)
      have hΔ : ∀ ψ ∈ Δ, hasFreeVarNNF x ψ = false := fun ψ hψ => h ψ (List.Mem.tail φ hψ)
      rw [substNNF_unused hφ, ih hΔ]

theorem sequent_dualNNF_subst (x : Nat) (s : Term) (Γ : List NNFForm) :
    (substSequent x s Γ).map dualNNF = substSequent x s (Γ.map dualNNF) := by
  induction Γ with
  | nil => rfl
  | cons φ Δ ih =>
      simp only [substSequent, List.map_cons] at ih ⊢
      rw [substNNF_dualNNF, ih]

theorem holdsSequent_substSequent_unused {env : Env} {x : Nat} {s : Term} {Γ : List NNFForm}
    (h : ∀ φ ∈ Γ, hasFreeVarNNF x φ = false) :
    holdsSequent env (substSequent x s Γ) ↔ holdsSequent env Γ := by
  rw [sequent_subst_unused h]

theorem holdsSequent_substSequent {env : Env} {x : Nat} {s : Term} {Γ : List NNFForm}
    (hfree : ∀ φ ∈ Γ, freeForTermNNF x s φ = true) :
    holdsSequent env (substSequent x s Γ) ↔
    holdsSequent (envUpdateNum env x (evalTerm env.1 s)) Γ := by
  unfold holdsSequent substSequent
  constructor
  · intro ⟨ψ, hmem, hholds⟩
    rcases List.mem_map.mp hmem with ⟨φ, hφ, rfl⟩
    exact ⟨φ, hφ, (holdsNNF_substNNF_capture_avoiding (hfree φ hφ)).mp hholds⟩
  · intro ⟨φ, hφ, hholds⟩
    exact ⟨substNNF x s φ, List.mem_map.mpr ⟨φ, hφ, rfl⟩,
      (holdsNNF_substNNF_capture_avoiding (hfree φ hφ)).mpr hholds⟩

end ProtocolC.FirstOrderSyntaxAndSubstitution
