/-
  Protocol C — Agent PC-2: Verified Lean 4 Kernel & Standard-Model Soundness
  for the Native Deduction Calculus (`tree3_recurrence_proof.py`) and the
  One-Sided Rathjen–Weiermann Tait Calculus (`tree3_rw_bar.py`).

  Pure Lean 4 (`Init` only — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`).
-/

namespace ProtocolC.TargetCalculus

/-! ## 1. Classical Helpers (Pure `Init`, standard axioms only) -/

private theorem not_forall_iff {α : Type} {P : α → Prop} :
    (¬ ∀ x, P x) ↔ ∃ x, ¬ P x := by
  constructor
  · intro h
    cases Classical.em (∃ x, ¬ P x) with
    | inl hex => exact hex
    | inr hnex =>
      exfalso
      apply h
      intro x
      cases Classical.em (P x) with
      | inl hp => exact hp
      | inr hnp => exact False.elim (hnex ⟨x, hnp⟩)
  · intro ⟨x, hnp⟩ hall
    exact hnp (hall x)

private theorem not_exists_iff {α : Type} {P : α → Prop} :
    (¬ ∃ x, P x) ↔ ∀ x, ¬ P x := by
  constructor
  · intro h x hp
    exact h ⟨x, hp⟩
  · intro h ⟨x, hp⟩
    exact h x hp

private theorem not_and_iff {P Q : Prop} :
    (¬ (P ∧ Q)) ↔ (¬ P ∨ ¬ Q) := by
  constructor
  · intro h
    cases Classical.em P with
    | inl hp => exact Or.inr (fun hq => h ⟨hp, hq⟩)
    | inr hnp => exact Or.inl hnp
  · intro h ⟨hp, hq⟩
    cases h with
    | inl hnp => exact hnp hp
    | inr hnq => exact hnq hq

private theorem not_or_iff {P Q : Prop} :
    (¬ (P ∨ Q)) ↔ (¬ P ∧ ¬ Q) := by
  constructor
  · intro h
    exact ⟨fun hp => h (Or.inl hp), fun hq => h (Or.inr hq)⟩
  · intro ⟨hnp, hnq⟩ h
    cases h with
    | inl hp => exact hnp hp
    | inr hq => exact hnq hq

private theorem not_imp_iff {P Q : Prop} :
    (¬ (P → Q)) ↔ (P ∧ ¬ Q) := by
  constructor
  · intro h
    cases Classical.em P with
    | inl hp => exact ⟨hp, fun hq => h (fun _ => hq)⟩
    | inr hnp => exact False.elim (h (fun hp => False.elim (hnp hp)))
  · intro ⟨hp, hnq⟩ hpq
    exact hnq (hpq hp)

private theorem imp_iff_not_or {P Q : Prop} :
    (P → Q) ↔ (¬ P ∨ Q) := by
  constructor
  · intro h
    cases Classical.em P with
    | inl hp => exact Or.inr (h hp)
    | inr hnp => exact Or.inl hnp
  · intro h hp
    cases h with
    | inl hnp => exact False.elim (hnp hp)
    | inr hq => exact hq

private theorem not_not_iff {P : Prop} : (¬ ¬ P) ↔ P := by
  constructor
  · intro h
    cases Classical.em P with
    | inl hp => exact hp
    | inr hnp => exact False.elim (h hnp)
  · intro hp hnp
    exact hnp hp

/-! ## 2. Exact Two-Sorted AST & Canonical Prefix ASCII Serializer -/

inductive Term : Type where
  | zero : Term
  | var  : Nat → Term
  | succ : Term → Term
  | add  : Term → Term → Term
  | mul  : Term → Term → Term
  deriving DecidableEq, Repr

/-- Exact formula AST of `tree3_recurrence_proof.py` (`check_type`):
    atoms `=`, `m`; connectives `!`, `&`, `|`, `>`; first-order quantifiers
    `all`, `ex` (number variables `v(i)`); second-order quantifiers
    `allSet`, `exSet` (set variables `V(i)`). -/
inductive Form : Type where
  | eq     : Term → Term → Form
  | mem    : Term → Nat → Form
  | neg    : Form → Form
  | and    : Form → Form → Form
  | or     : Form → Form → Form
  | imp    : Form → Form → Form
  | all    : Nat → Form → Form
  | ex     : Nat → Form → Form
  | allSet : Nat → Form → Form
  | exSet  : Nat → Form → Form
  deriving DecidableEq, Repr

/-- Exact NNF formula AST of `tree3_rw_bar.py` (`nnf`). -/
inductive NNFForm : Type where
  | eq     : Term → Term → NNFForm
  | neq    : Term → Term → NNFForm
  | mem    : Term → Nat → NNFForm
  | nmem   : Term → Nat → NNFForm
  | and    : NNFForm → NNFForm → NNFForm
  | or     : NNFForm → NNFForm → NNFForm
  | all    : Nat → NNFForm → NNFForm
  | ex     : Nat → NNFForm → NNFForm
  | allSet : Nat → NNFForm → NNFForm
  | exSet  : Nat → NNFForm → NNFForm
  deriving DecidableEq, Repr

inductive Polarity : Type where
  | pos : Polarity
  | neg : Polarity
  deriving DecidableEq, Repr

def Polarity.flip : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

/-- Build unary `'i'` repetition of length `k`. -/
def repeatI : Nat → String
  | 0 => ""
  | k + 1 => "i" ++ repeatI k

/-- Canonical variable encodings matching `tree3_recurrence_proof.encode`. -/
def encodeVar (k : Nat) : String := "v" ++ repeatI k ++ "."
def encodeSetVar (k : Nat) : String := "V" ++ repeatI k ++ "."

/-- Canonical prefix ASCII encoding of terms (`tree3_recurrence_proof.encode`). -/
def encodeTerm : Term → String
  | .zero => "0"
  | .var k => encodeVar k
  | .succ t => "s" ++ encodeTerm t
  | .add t1 t2 => "+" ++ encodeTerm t1 ++ encodeTerm t2
  | .mul t1 t2 => "*" ++ encodeTerm t1 ++ encodeTerm t2

/-- Canonical prefix ASCII encoding of formulas (`tree3_recurrence_proof.encode`). -/
def encodeForm : Form → String
  | .eq t1 t2 => "=" ++ encodeTerm t1 ++ encodeTerm t2
  | .mem t X => "m" ++ encodeTerm t ++ encodeSetVar X
  | .neg f => "!" ++ encodeForm f
  | .and f1 f2 => "&" ++ encodeForm f1 ++ encodeForm f2
  | .or f1 f2 => "|" ++ encodeForm f1 ++ encodeForm f2
  | .imp f1 f2 => ">" ++ encodeForm f1 ++ encodeForm f2
  | .all x f => "A" ++ encodeVar x ++ encodeForm f
  | .ex x f => "E" ++ encodeVar x ++ encodeForm f
  | .allSet X f => "A" ++ encodeSetVar X ++ encodeForm f
  | .exSet X f => "E" ++ encodeSetVar X ++ encodeForm f

/-- Canonical prefix ASCII encoding of NNF formulas (`tree3_rw_bar.py`). -/
def encodeNNF : NNFForm → String
  | .eq t1 t2 => "=" ++ encodeTerm t1 ++ encodeTerm t2
  | .neq t1 t2 => "!=" ++ encodeTerm t1 ++ encodeTerm t2
  | .mem t X => "m" ++ encodeTerm t ++ encodeSetVar X
  | .nmem t X => "!m" ++ encodeTerm t ++ encodeSetVar X
  | .and f1 f2 => "&" ++ encodeNNF f1 ++ encodeNNF f2
  | .or f1 f2 => "|" ++ encodeNNF f1 ++ encodeNNF f2
  | .all x f => "A" ++ encodeVar x ++ encodeNNF f
  | .ex x f => "E" ++ encodeVar x ++ encodeNNF f
  | .allSet X f => "A" ++ encodeSetVar X ++ encodeNNF f
  | .exSet X f => "E" ++ encodeSetVar X ++ encodeNNF f

/-- Exact canonical ASCII length of terms (`tree3_rw_bar.counted_replay.width`). -/
def termLen : Term → Nat
  | .zero => 1
  | .var k => k + 2
  | .succ t => 1 + termLen t
  | .add t1 t2 => 1 + termLen t1 + termLen t2
  | .mul t1 t2 => 1 + termLen t1 + termLen t2

/-- Exact canonical ASCII length of formulas. -/
def asciiLen : Form → Nat
  | .eq t1 t2 => 1 + termLen t1 + termLen t2
  | .mem t X => 1 + termLen t + (X + 2)
  | .neg f => 1 + asciiLen f
  | .and f1 f2 => 1 + asciiLen f1 + asciiLen f2
  | .or f1 f2 => 1 + asciiLen f1 + asciiLen f2
  | .imp f1 f2 => 1 + asciiLen f1 + asciiLen f2
  | .all x f => 1 + (x + 2) + asciiLen f
  | .ex x f => 1 + (x + 2) + asciiLen f
  | .allSet X f => 1 + (X + 2) + asciiLen f
  | .exSet X f => 1 + (X + 2) + asciiLen f

/-- Exact canonical ASCII length of NNF formulas. -/
def nnfLen : NNFForm → Nat
  | .eq t1 t2 => 1 + termLen t1 + termLen t2
  | .neq t1 t2 => 2 + termLen t1 + termLen t2
  | .mem t X => 1 + termLen t + (X + 2)
  | .nmem t X => 2 + termLen t + (X + 2)
  | .and f1 f2 => 1 + nnfLen f1 + nnfLen f2
  | .or f1 f2 => 1 + nnfLen f1 + nnfLen f2
  | .all x f => 1 + (x + 2) + nnfLen f
  | .ex x f => 1 + (x + 2) + nnfLen f
  | .allSet X f => 1 + (X + 2) + nnfLen f
  | .exSet X f => 1 + (X + 2) + nnfLen f

theorem termLen_pos (t : Term) : 1 ≤ termLen t := by
  cases t <;> simp [termLen] <;> omega

private theorem strLen_i : "i".length = 1 := rfl
private theorem strLen_v : "v".length = 1 := rfl
private theorem strLen_V : "V".length = 1 := rfl
private theorem strLen_dot : ".".length = 1 := rfl
private theorem strLen_s : "s".length = 1 := rfl
private theorem strLen_add : "+".length = 1 := rfl
private theorem strLen_mul : "*".length = 1 := rfl
private theorem strLen_eq : "=".length = 1 := rfl
private theorem strLen_mem : "m".length = 1 := rfl
private theorem strLen_neg : "!".length = 1 := rfl
private theorem strLen_and : "&".length = 1 := rfl
private theorem strLen_or : "|".length = 1 := rfl
private theorem strLen_imp : ">".length = 1 := rfl
private theorem strLen_all : "A".length = 1 := rfl
private theorem strLen_ex : "E".length = 1 := rfl
private theorem strLen_neq : "!=".length = 2 := rfl
private theorem strLen_nmem : "!m".length = 2 := rfl

theorem repeatI_length (k : Nat) : (repeatI k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [repeatI, String.length_append, strLen_i, ih]
    omega

theorem encodeVar_length (k : Nat) : (encodeVar k).length = k + 2 := by
  simp [encodeVar, String.length_append, strLen_v, strLen_dot, repeatI_length]
  omega

theorem encodeSetVar_length (k : Nat) : (encodeSetVar k).length = k + 2 := by
  simp [encodeSetVar, String.length_append, strLen_V, strLen_dot, repeatI_length]
  omega

theorem encodeTerm_length (t : Term) : (encodeTerm t).length = termLen t := by
  induction t with
  | zero => rfl
  | var k => exact encodeVar_length k
  | succ t ih => simp [encodeTerm, termLen, String.length_append, strLen_s, ih]
  | add t1 t2 ih1 ih2 => simp [encodeTerm, termLen, String.length_append, strLen_add, ih1, ih2]
  | mul t1 t2 ih1 ih2 => simp [encodeTerm, termLen, String.length_append, strLen_mul, ih1, ih2]

theorem encodeForm_length (f : Form) : (encodeForm f).length = asciiLen f := by
  induction f with
  | eq t1 t2 => simp [encodeForm, asciiLen, String.length_append, strLen_eq, encodeTerm_length]
  | mem t X => simp [encodeForm, asciiLen, String.length_append, strLen_mem, encodeTerm_length, encodeSetVar_length]
  | neg f ih => simp [encodeForm, asciiLen, String.length_append, strLen_neg, ih]
  | and f1 f2 ih1 ih2 => simp [encodeForm, asciiLen, String.length_append, strLen_and, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp [encodeForm, asciiLen, String.length_append, strLen_or, ih1, ih2]
  | imp f1 f2 ih1 ih2 => simp [encodeForm, asciiLen, String.length_append, strLen_imp, ih1, ih2]
  | all x f ih => simp [encodeForm, asciiLen, String.length_append, strLen_all, encodeVar_length, ih]
  | ex x f ih => simp [encodeForm, asciiLen, String.length_append, strLen_ex, encodeVar_length, ih]
  | allSet X f ih => simp [encodeForm, asciiLen, String.length_append, strLen_all, encodeSetVar_length, ih]
  | exSet X f ih => simp [encodeForm, asciiLen, String.length_append, strLen_ex, encodeSetVar_length, ih]

theorem encodeNNF_length (f : NNFForm) : (encodeNNF f).length = nnfLen f := by
  induction f with
  | eq t1 t2 => simp [encodeNNF, nnfLen, String.length_append, strLen_eq, encodeTerm_length]
  | neq t1 t2 => simp [encodeNNF, nnfLen, String.length_append, strLen_neq, encodeTerm_length]
  | mem t X => simp [encodeNNF, nnfLen, String.length_append, strLen_mem, encodeTerm_length, encodeSetVar_length]
  | nmem t X => simp [encodeNNF, nnfLen, String.length_append, strLen_nmem, encodeTerm_length, encodeSetVar_length]
  | and f1 f2 ih1 ih2 => simp [encodeNNF, nnfLen, String.length_append, strLen_and, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp [encodeNNF, nnfLen, String.length_append, strLen_or, ih1, ih2]
  | all x f ih => simp [encodeNNF, nnfLen, String.length_append, strLen_all, encodeVar_length, ih]
  | ex x f ih => simp [encodeNNF, nnfLen, String.length_append, strLen_ex, encodeVar_length, ih]
  | allSet X f ih => simp [encodeNNF, nnfLen, String.length_append, strLen_all, encodeSetVar_length, ih]
  | exSet X f ih => simp [encodeNNF, nnfLen, String.length_append, strLen_ex, encodeSetVar_length, ih]

/-- Exact NNF translation matching `tree3_rw_bar.nnf` bit-for-bit. -/
def nnf : Form → Polarity → NNFForm
  | .eq t1 t2, .pos => .eq t1 t2
  | .eq t1 t2, .neg => .neq t1 t2
  | .mem t X, .pos => .mem t X
  | .mem t X, .neg => .nmem t X
  | .neg f, p => nnf f p.flip
  | .and f1 f2, .pos => .and (nnf f1 .pos) (nnf f2 .pos)
  | .and f1 f2, .neg => .or (nnf f1 .neg) (nnf f2 .neg)
  | .or f1 f2, .pos => .or (nnf f1 .pos) (nnf f2 .pos)
  | .or f1 f2, .neg => .and (nnf f1 .neg) (nnf f2 .neg)
  | .imp f1 f2, .pos => .or (nnf f1 .neg) (nnf f2 .pos)
  | .imp f1 f2, .neg => .and (nnf f1 .pos) (nnf f2 .neg)
  | .all x f, .pos => .all x (nnf f .pos)
  | .all x f, .neg => .ex x (nnf f .neg)
  | .ex x f, .pos => .ex x (nnf f .pos)
  | .ex x f, .neg => .all x (nnf f .neg)
  | .allSet X f, .pos => .allSet X (nnf f .pos)
  | .allSet X f, .neg => .exSet X (nnf f .neg)
  | .exSet X f, .pos => .exSet X (nnf f .pos)
  | .exSet X f, .neg => .allSet X (nnf f .neg)

/-- Exact NNF negation (`tree3_rw_bar.neg`). -/
def dualNNF : NNFForm → NNFForm
  | .eq t1 t2 => .neq t1 t2
  | .neq t1 t2 => .eq t1 t2
  | .mem t X => .nmem t X
  | .nmem t X => .mem t X
  | .and f1 f2 => .or (dualNNF f1) (dualNNF f2)
  | .or f1 f2 => .and (dualNNF f1) (dualNNF f2)
  | .all x f => .ex x (dualNNF f)
  | .ex x f => .all x (dualNNF f)
  | .allSet X f => .exSet X (dualNNF f)
  | .exSet X f => .allSet X (dualNNF f)

def nnfToForm : NNFForm → Form
  | .eq t1 t2 => .eq t1 t2
  | .neq t1 t2 => .neg (.eq t1 t2)
  | .mem t X => .mem t X
  | .nmem t X => .neg (.mem t X)
  | .and f1 f2 => .and (nnfToForm f1) (nnfToForm f2)
  | .or f1 f2 => .or (nnfToForm f1) (nnfToForm f2)
  | .all x f => .all x (nnfToForm f)
  | .ex x f => .ex x (nnfToForm f)
  | .allSet X f => .allSet X (nnfToForm f)
  | .exSet X f => .exSet X (nnfToForm f)

theorem dualNNF_involutive (f : NNFForm) : dualNNF (dualNNF f) = f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 => simp [dualNNF, ih1, ih2]
  | or _ _ ih1 ih2 => simp [dualNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, ih]

theorem dualNNF_nnf (f : Form) (p : Polarity) : dualNNF (nnf f p) = nnf f p.flip := by
  induction f generalizing p with
  | eq _ _ => cases p <;> rfl
  | mem _ _ => cases p <;> rfl
  | neg f ih => cases p <;> simp [nnf, Polarity.flip, ih]
  | and _ _ ih1 ih2 => cases p <;> simp [nnf, dualNNF, Polarity.flip, ih1, ih2]
  | or _ _ ih1 ih2 => cases p <;> simp [nnf, dualNNF, Polarity.flip, ih1, ih2]
  | imp _ _ ih1 ih2 => cases p <;> simp [nnf, dualNNF, Polarity.flip, ih1, ih2]
  | all _ _ ih => cases p <;> simp [nnf, dualNNF, Polarity.flip, ih]
  | ex _ _ ih => cases p <;> simp [nnf, dualNNF, Polarity.flip, ih]
  | allSet _ _ ih => cases p <;> simp [nnf, dualNNF, Polarity.flip, ih]
  | exSet _ _ ih => cases p <;> simp [nnf, dualNNF, Polarity.flip, ih]

theorem nnf_nnfToForm_pos (f : NNFForm) : nnf (nnfToForm f) .pos = f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 => simp [nnfToForm, nnf, ih1, ih2]
  | or _ _ ih1 ih2 => simp [nnfToForm, nnf, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [nnfToForm, nnf, ih]

/-- Lemma 1.4 (`A3`): `|nnf(f, ±)| ≤ (4/3)|f|` in exact integer arithmetic. -/
theorem nnfLen_le_four_thirds (f : Form) (p : Polarity) :
    3 * nnfLen (nnf f p) ≤ 4 * asciiLen f := by
  induction f generalizing p with
  | eq t1 t2 =>
    have h1 := termLen_pos t1
    have h2 := termLen_pos t2
    cases p <;> simp [nnf, nnfLen, asciiLen] <;> omega
  | mem t X =>
    have h1 := termLen_pos t
    cases p <;> simp [nnf, nnfLen, asciiLen] <;> omega
  | neg f ih =>
    have h := ih p.flip
    simp [nnf, asciiLen]
    omega
  | and f1 f2 ih1 ih2 =>
    cases p with
    | pos => have h1 := ih1 .pos; have h2 := ih2 .pos; simp [nnf, nnfLen, asciiLen]; omega
    | neg => have h1 := ih1 .neg; have h2 := ih2 .neg; simp [nnf, nnfLen, asciiLen]; omega
  | or f1 f2 ih1 ih2 =>
    cases p with
    | pos => have h1 := ih1 .pos; have h2 := ih2 .pos; simp [nnf, nnfLen, asciiLen]; omega
    | neg => have h1 := ih1 .neg; have h2 := ih2 .neg; simp [nnf, nnfLen, asciiLen]; omega
  | imp f1 f2 ih1 ih2 =>
    cases p with
    | pos => have h1 := ih1 .neg; have h2 := ih2 .pos; simp [nnf, nnfLen, asciiLen]; omega
    | neg => have h1 := ih1 .pos; have h2 := ih2 .neg; simp [nnf, nnfLen, asciiLen]; omega
  | all x f ih =>
    cases p with
    | pos => have h := ih .pos; simp [nnf, nnfLen, asciiLen]; omega
    | neg => have h := ih .neg; simp [nnf, nnfLen, asciiLen]; omega
  | ex x f ih =>
    cases p with
    | pos => have h := ih .pos; simp [nnf, nnfLen, asciiLen]; omega
    | neg => have h := ih .neg; simp [nnf, nnfLen, asciiLen]; omega
  | allSet X f ih =>
    cases p with
    | pos => have h := ih .pos; simp [nnf, nnfLen, asciiLen]; omega
    | neg => have h := ih .neg; simp [nnf, nnfLen, asciiLen]; omega
  | exSet X f ih =>
    cases p with
    | pos => have h := ih .pos; simp [nnf, nnfLen, asciiLen]; omega
    | neg => have h := ih .neg; simp [nnf, nnfLen, asciiLen]; omega

/-! ## 3. Free Variables, All Variables, Arithmeticity & Substitution -/

def termVars : Term → List Nat
  | .zero => []
  | .var x => [x]
  | .succ t => termVars t
  | .add t1 t2 => termVars t1 ++ termVars t2
  | .mul t1 t2 => termVars t1 ++ termVars t2

def freeVars : Form → List Nat
  | .eq t1 t2 => termVars t1 ++ termVars t2
  | .mem t _ => termVars t
  | .neg f => freeVars f
  | .and f1 f2 => freeVars f1 ++ freeVars f2
  | .or f1 f2 => freeVars f1 ++ freeVars f2
  | .imp f1 f2 => freeVars f1 ++ freeVars f2
  | .all x f => (freeVars f).filter (· != x)
  | .ex x f => (freeVars f).filter (· != x)
  | .allSet _ f => freeVars f
  | .exSet _ f => freeVars f

def freeSetVars : Form → List Nat
  | .eq _ _ => []
  | .mem _ X => [X]
  | .neg f => freeSetVars f
  | .and f1 f2 => freeSetVars f1 ++ freeSetVars f2
  | .or f1 f2 => freeSetVars f1 ++ freeSetVars f2
  | .imp f1 f2 => freeSetVars f1 ++ freeSetVars f2
  | .all _ f => freeSetVars f
  | .ex _ f => freeSetVars f
  | .allSet X f => (freeSetVars f).filter (· != X)
  | .exSet X f => (freeSetVars f).filter (· != X)

def allVars : Form → List Nat
  | .eq t1 t2 => termVars t1 ++ termVars t2
  | .mem t _ => termVars t
  | .neg f => allVars f
  | .and f1 f2 => allVars f1 ++ allVars f2
  | .or f1 f2 => allVars f1 ++ allVars f2
  | .imp f1 f2 => allVars f1 ++ allVars f2
  | .all x f => x :: allVars f
  | .ex x f => x :: allVars f
  | .allSet _ f => allVars f
  | .exSet _ f => allVars f

def allSetVars : Form → List Nat
  | .eq _ _ => []
  | .mem _ X => [X]
  | .neg f => allSetVars f
  | .and f1 f2 => allSetVars f1 ++ allSetVars f2
  | .or f1 f2 => allSetVars f1 ++ allSetVars f2
  | .imp f1 f2 => allSetVars f1 ++ allSetVars f2
  | .all _ f => allSetVars f
  | .ex _ f => allSetVars f
  | .allSet X f => X :: allSetVars f
  | .exSet X f => X :: allSetVars f

def freeVarsNNF : NNFForm → List Nat
  | .eq t1 t2 => termVars t1 ++ termVars t2
  | .neq t1 t2 => termVars t1 ++ termVars t2
  | .mem t _ => termVars t
  | .nmem t _ => termVars t
  | .and f1 f2 => freeVarsNNF f1 ++ freeVarsNNF f2
  | .or f1 f2 => freeVarsNNF f1 ++ freeVarsNNF f2
  | .all x f => (freeVarsNNF f).filter (· != x)
  | .ex x f => (freeVarsNNF f).filter (· != x)
  | .allSet _ f => freeVarsNNF f
  | .exSet _ f => freeVarsNNF f

def freeSetVarsNNF : NNFForm → List Nat
  | .eq _ _ => []
  | .neq _ _ => []
  | .mem _ X => [X]
  | .nmem _ X => [X]
  | .and f1 f2 => freeSetVarsNNF f1 ++ freeSetVarsNNF f2
  | .or f1 f2 => freeSetVarsNNF f1 ++ freeSetVarsNNF f2
  | .all _ f => freeSetVarsNNF f
  | .ex _ f => freeSetVarsNNF f
  | .allSet X f => (freeSetVarsNNF f).filter (· != X)
  | .exSet X f => (freeSetVarsNNF f).filter (· != X)

/-- Arithmeticity predicate matching `tree3_sequent_translation.is_arithmetic`. -/
def isArithmetic : Form → Bool
  | .eq _ _ => true
  | .mem _ _ => true
  | .neg f => isArithmetic f
  | .and f1 f2 => isArithmetic f1 && isArithmetic f2
  | .or f1 f2 => isArithmetic f1 && isArithmetic f2
  | .imp f1 f2 => isArithmetic f1 && isArithmetic f2
  | .all _ f => isArithmetic f
  | .ex _ f => isArithmetic f
  | .allSet _ _ => false
  | .exSet _ _ => false

def isArithmeticNNF : NNFForm → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .mem _ _ => true
  | .nmem _ _ => true
  | .and f1 f2 => isArithmeticNNF f1 && isArithmeticNNF f2
  | .or f1 f2 => isArithmeticNNF f1 && isArithmeticNNF f2
  | .all _ f => isArithmeticNNF f
  | .ex _ f => isArithmeticNNF f
  | .allSet _ _ => false
  | .exSet _ _ => false

theorem freeVars_subset_allVars {x : Nat} {f : Form} (h : x ∈ freeVars f) :
    x ∈ allVars f := by
  induction f with
  | eq _ _ | mem _ _ => exact h
  | neg _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    simp [freeVars, allVars] at h ⊢
    cases h with
    | inl h1 => exact Or.inl (ih1 h1)
    | inr h2 => exact Or.inr (ih2 h2)
  | all _ _ ih | ex _ _ ih =>
    simp [freeVars, allVars] at h ⊢
    exact Or.inr (ih h.1)
  | allSet _ _ ih | exSet _ _ ih =>
    exact ih h

theorem freeSetVars_subset_allSetVars {X : Nat} {f : Form} (h : X ∈ freeSetVars f) :
    X ∈ allSetVars f := by
  induction f with
  | eq _ _ | mem _ _ => exact h
  | neg _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    simp [freeSetVars, allSetVars] at h ⊢
    cases h with
    | inl h1 => exact Or.inl (ih1 h1)
    | inr h2 => exact Or.inr (ih2 h2)
  | all _ _ ih | ex _ _ ih =>
    exact ih h
  | allSet _ _ ih | exSet _ _ ih =>
    simp [freeSetVars, allSetVars] at h ⊢
    exact Or.inr (ih h.1)

theorem mem_freeVarsNNF_nnf (x : Nat) (f : Form) (p : Polarity) :
    x ∈ freeVarsNNF (nnf f p) ↔ x ∈ freeVars f := by
  induction f generalizing p with
  | eq _ _ => cases p <;> simp [nnf, freeVarsNNF, freeVars]
  | mem _ _ => cases p <;> simp [nnf, freeVarsNNF, freeVars]
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    cases p <;> simp [nnf, freeVarsNNF, freeVars, ih1, ih2]
  | all _ _ ih | ex _ _ ih =>
    cases p <;> simp [nnf, freeVarsNNF, freeVars, ih]
  | allSet _ _ ih | exSet _ _ ih =>
    cases p <;> simp [nnf, freeVarsNNF, freeVars, ih]

theorem mem_freeSetVarsNNF_nnf (X : Nat) (f : Form) (p : Polarity) :
    X ∈ freeSetVarsNNF (nnf f p) ↔ X ∈ freeSetVars f := by
  induction f generalizing p with
  | eq _ _ => cases p <;> simp [nnf, freeSetVarsNNF, freeSetVars]
  | mem _ _ => cases p <;> simp [nnf, freeSetVarsNNF, freeSetVars]
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    cases p <;> simp [nnf, freeSetVarsNNF, freeSetVars, ih1, ih2]
  | all _ _ ih | ex _ _ ih =>
    cases p <;> simp [nnf, freeSetVarsNNF, freeSetVars, ih]
  | allSet _ _ ih | exSet _ _ ih =>
    cases p <;> simp [nnf, freeSetVarsNNF, freeSetVars, ih]

theorem mem_freeVarsNNF_dual (x : Nat) (f : NNFForm) :
    x ∈ freeVarsNNF (dualNNF f) ↔ x ∈ freeVarsNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [dualNNF, freeVarsNNF]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, freeVarsNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [dualNNF, freeVarsNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, freeVarsNNF, ih]

theorem mem_freeSetVarsNNF_dual (X : Nat) (f : NNFForm) :
    X ∈ freeSetVarsNNF (dualNNF f) ↔ X ∈ freeSetVarsNNF f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [dualNNF, freeSetVarsNNF]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, freeSetVarsNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [dualNNF, freeSetVarsNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, freeSetVarsNNF, ih]

/-- Structural substitution in terms (`tree3_recurrence_proof.sub`). -/
def substTerm (x : Nat) (s : Term) : Term → Term
  | .zero => .zero
  | .var y => if y == x then s else .var y
  | .succ t => .succ (substTerm x s t)
  | .add t1 t2 => .add (substTerm x s t1) (substTerm x s t2)
  | .mul t1 t2 => .mul (substTerm x s t1) (substTerm x s t2)

/-- Capture-avoidance check matching `tree3_recurrence_proof.sub`. -/
def freeForTerm (x : Nat) (s : Term) : Form → Bool
  | .eq _ _ => true
  | .mem _ _ => true
  | .neg f => freeForTerm x s f
  | .and f1 f2 => freeForTerm x s f1 && freeForTerm x s f2
  | .or f1 f2 => freeForTerm x s f1 && freeForTerm x s f2
  | .imp f1 f2 => freeForTerm x s f1 && freeForTerm x s f2
  | .all y f =>
      if y == x || !(x ∈ freeVars f) then true
      else !(y ∈ termVars s) && freeForTerm x s f
  | .ex y f =>
      if y == x || !(x ∈ freeVars f) then true
      else !(y ∈ termVars s) && freeForTerm x s f
  | .allSet _ f => freeForTerm x s f
  | .exSet _ f => freeForTerm x s f

def freeForSet (X : Nat) (Y : Nat) : Form → Bool
  | .eq _ _ => true
  | .mem _ _ => true
  | .neg f => freeForSet X Y f
  | .and f1 f2 => freeForSet X Y f1 && freeForSet X Y f2
  | .or f1 f2 => freeForSet X Y f1 && freeForSet X Y f2
  | .imp f1 f2 => freeForSet X Y f1 && freeForSet X Y f2
  | .all _ f => freeForSet X Y f
  | .ex _ f => freeForSet X Y f
  | .allSet Z f =>
      if Z == X || !(X ∈ freeSetVars f) then true
      else (Z != Y) && freeForSet X Y f
  | .exSet Z f =>
      if Z == X || !(X ∈ freeSetVars f) then true
      else (Z != Y) && freeForSet X Y f

def substForm (x : Nat) (s : Term) : Form → Form
  | .eq t1 t2 => .eq (substTerm x s t1) (substTerm x s t2)
  | .mem t X => .mem (substTerm x s t) X
  | .neg f => .neg (substForm x s f)
  | .and f1 f2 => .and (substForm x s f1) (substForm x s f2)
  | .or f1 f2 => .or (substForm x s f1) (substForm x s f2)
  | .imp f1 f2 => .imp (substForm x s f1) (substForm x s f2)
  | .all y f => if y == x then .all y f else .all y (substForm x s f)
  | .ex y f => if y == x then .ex y f else .ex y (substForm x s f)
  | .allSet X f => .allSet X (substForm x s f)
  | .exSet X f => .exSet X (substForm x s f)

def substSetForm (X : Nat) (Y : Nat) : Form → Form
  | .eq t1 t2 => .eq t1 t2
  | .mem t Z => .mem t (if Z == X then Y else Z)
  | .neg f => .neg (substSetForm X Y f)
  | .and f1 f2 => .and (substSetForm X Y f1) (substSetForm X Y f2)
  | .or f1 f2 => .or (substSetForm X Y f1) (substSetForm X Y f2)
  | .imp f1 f2 => .imp (substSetForm X Y f1) (substSetForm X Y f2)
  | .all x f => .all x (substSetForm X Y f)
  | .ex x f => .ex x (substSetForm X Y f)
  | .allSet Z f => if Z == X then .allSet Z f else .allSet Z (substSetForm X Y f)
  | .exSet Z f => if Z == X then .exSet Z f else .exSet Z (substSetForm X Y f)

def freeForTermNNF (x : Nat) (s : Term) : NNFForm → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .mem _ _ => true
  | .nmem _ _ => true
  | .and f1 f2 => freeForTermNNF x s f1 && freeForTermNNF x s f2
  | .or f1 f2 => freeForTermNNF x s f1 && freeForTermNNF x s f2
  | .all y f =>
      if y == x || !(x ∈ freeVarsNNF f) then true
      else !(y ∈ termVars s) && freeForTermNNF x s f
  | .ex y f =>
      if y == x || !(x ∈ freeVarsNNF f) then true
      else !(y ∈ termVars s) && freeForTermNNF x s f
  | .allSet _ f => freeForTermNNF x s f
  | .exSet _ f => freeForTermNNF x s f

def freeForSetNNF (X : Nat) (Y : Nat) : NNFForm → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .mem _ _ => true
  | .nmem _ _ => true
  | .and f1 f2 => freeForSetNNF X Y f1 && freeForSetNNF X Y f2
  | .or f1 f2 => freeForSetNNF X Y f1 && freeForSetNNF X Y f2
  | .all _ f => freeForSetNNF X Y f
  | .ex _ f => freeForSetNNF X Y f
  | .allSet Z f =>
      if Z == X || !(X ∈ freeSetVarsNNF f) then true
      else (Z != Y) && freeForSetNNF X Y f
  | .exSet Z f =>
      if Z == X || !(X ∈ freeSetVarsNNF f) then true
      else (Z != Y) && freeForSetNNF X Y f

def substNNF (x : Nat) (s : Term) : NNFForm → NNFForm
  | .eq t1 t2 => .eq (substTerm x s t1) (substTerm x s t2)
  | .neq t1 t2 => .neq (substTerm x s t1) (substTerm x s t2)
  | .mem t X => .mem (substTerm x s t) X
  | .nmem t X => .nmem (substTerm x s t) X
  | .and f1 f2 => .and (substNNF x s f1) (substNNF x s f2)
  | .or f1 f2 => .or (substNNF x s f1) (substNNF x s f2)
  | .all y f => if y == x then .all y f else .all y (substNNF x s f)
  | .ex y f => if y == x then .ex y f else .ex y (substNNF x s f)
  | .allSet X f => .allSet X (substNNF x s f)
  | .exSet X f => .exSet X (substNNF x s f)

def substSetNNF (X : Nat) (Y : Nat) : NNFForm → NNFForm
  | .eq t1 t2 => .eq t1 t2
  | .neq t1 t2 => .neq t1 t2
  | .mem t Z => .mem t (if Z == X then Y else Z)
  | .nmem t Z => .nmem t (if Z == X then Y else Z)
  | .and f1 f2 => .and (substSetNNF X Y f1) (substSetNNF X Y f2)
  | .or f1 f2 => .or (substSetNNF X Y f1) (substSetNNF X Y f2)
  | .all x f => .all x (substSetNNF X Y f)
  | .ex x f => .ex x (substSetNNF X Y f)
  | .allSet Z f => if Z == X then .allSet Z f else .allSet Z (substSetNNF X Y f)
  | .exSet Z f => if Z == X then .exSet Z f else .exSet Z (substSetNNF X Y f)

theorem substTerm_of_not_mem {x : Nat} {s t : Term} (h : x ∉ termVars t) :
    substTerm x s t = t := by
  induction t with
  | zero => rfl
  | var y =>
    simp [termVars] at h
    have hne : (y == x) = false := beq_false_of_ne (fun heq => h heq.symm)
    simp [substTerm, hne]
  | succ t ih => simp [termVars] at h; simp [substTerm, ih h]
  | add t1 t2 ih1 ih2 =>
    simp [termVars] at h; simp [substTerm, ih1 h.1, ih2 h.2]
  | mul t1 t2 ih1 ih2 =>
    simp [termVars] at h; simp [substTerm, ih1 h.1, ih2 h.2]

theorem substForm_of_not_mem {x : Nat} {s : Term} {f : Form} (h : x ∉ freeVars f) :
    substForm x s f = f := by
  induction f with
  | eq t1 t2 =>
    simp [freeVars] at h
    simp [substForm, substTerm_of_not_mem h.1, substTerm_of_not_mem h.2]
  | mem t X =>
    simp [freeVars] at h
    simp [substForm, substTerm_of_not_mem h]
  | neg f ih => exact congrArg Form.neg (ih h)
  | and f1 f2 ih1 ih2 =>
    simp [freeVars] at h; simp [substForm, ih1 h.1, ih2 h.2]
  | or f1 f2 ih1 ih2 =>
    simp [freeVars] at h; simp [substForm, ih1 h.1, ih2 h.2]
  | imp f1 f2 ih1 ih2 =>
    simp [freeVars] at h; simp [substForm, ih1 h.1, ih2 h.2]
  | all y f ih =>
    by_cases hy : y = x
    · subst hy; simp [substForm]
    · have hne : (y == x) = false := beq_false_of_ne hy
      have hx : x ∉ freeVars f := by
        intro hmem
        apply h
        simp [freeVars]
        exact ⟨hmem, fun heq => hy heq.symm⟩
      simp [substForm, hne, ih hx]
  | ex y f ih =>
    by_cases hy : y = x
    · subst hy; simp [substForm]
    · have hne : (y == x) = false := beq_false_of_ne hy
      have hx : x ∉ freeVars f := by
        intro hmem
        apply h
        simp [freeVars]
        exact ⟨hmem, fun heq => hy heq.symm⟩
      simp [substForm, hne, ih hx]
  | allSet X f ih => exact congrArg (Form.allSet X) (ih h)
  | exSet X f ih => exact congrArg (Form.exSet X) (ih h)

theorem substSetForm_of_not_mem {X Y : Nat} {f : Form} (h : X ∉ freeSetVars f) :
    substSetForm X Y f = f := by
  induction f with
  | eq _ _ => rfl
  | mem t Z =>
    simp [freeSetVars] at h
    have hne : (Z == X) = false := beq_false_of_ne (fun heq => h heq.symm)
    simp [substSetForm, hne]
  | neg f ih => exact congrArg Form.neg (ih h)
  | and f1 f2 ih1 ih2 =>
    simp [freeSetVars] at h; simp [substSetForm, ih1 h.1, ih2 h.2]
  | or f1 f2 ih1 ih2 =>
    simp [freeSetVars] at h; simp [substSetForm, ih1 h.1, ih2 h.2]
  | imp f1 f2 ih1 ih2 =>
    simp [freeSetVars] at h; simp [substSetForm, ih1 h.1, ih2 h.2]
  | all x f ih => exact congrArg (Form.all x) (ih h)
  | ex x f ih => exact congrArg (Form.ex x) (ih h)
  | allSet Z f ih =>
    by_cases hZ : Z = X
    · subst hZ; simp [substSetForm]
    · have hne : (Z == X) = false := beq_false_of_ne hZ
      have hX : X ∉ freeSetVars f := by
        intro hmem
        apply h
        simp [freeSetVars]
        exact ⟨hmem, fun heq => hZ heq.symm⟩
      simp [substSetForm, hne, ih hX]
  | exSet Z f ih =>
    by_cases hZ : Z = X
    · subst hZ; simp [substSetForm]
    · have hne : (Z == X) = false := beq_false_of_ne hZ
      have hX : X ∉ freeSetVars f := by
        intro hmem
        apply h
        simp [freeSetVars]
        exact ⟨hmem, fun heq => hZ heq.symm⟩
      simp [substSetForm, hne, ih hX]

theorem substNNF_of_not_mem {x : Nat} {s : Term} {f : NNFForm} (h : x ∉ freeVarsNNF f) :
    substNNF x s f = f := by
  induction f with
  | eq t1 t2 | neq t1 t2 =>
    simp [freeVarsNNF] at h
    simp [substNNF, substTerm_of_not_mem h.1, substTerm_of_not_mem h.2]
  | mem t X | nmem t X =>
    simp [freeVarsNNF] at h
    simp [substNNF, substTerm_of_not_mem h]
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp [freeVarsNNF] at h; simp [substNNF, ih1 h.1, ih2 h.2]
  | all y f ih | ex y f ih =>
    by_cases hy : y = x
    · subst hy; simp [substNNF]
    · have hne : (y == x) = false := beq_false_of_ne hy
      have hx : x ∉ freeVarsNNF f := by
        intro hmem
        apply h
        simp [freeVarsNNF]
        exact ⟨hmem, fun heq => hy heq.symm⟩
      simp [substNNF, hne, ih hx]
  | allSet X f ih => exact congrArg (NNFForm.allSet X) (ih h)
  | exSet X f ih => exact congrArg (NNFForm.exSet X) (ih h)

theorem substSetNNF_of_not_mem {X Y : Nat} {f : NNFForm} (h : X ∉ freeSetVarsNNF f) :
    substSetNNF X Y f = f := by
  induction f with
  | eq _ _ | neq _ _ => rfl
  | mem t Z | nmem t Z =>
    simp [freeSetVarsNNF] at h
    have hne : (Z == X) = false := beq_false_of_ne (fun heq => h heq.symm)
    simp [substSetNNF, hne]
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp [freeSetVarsNNF] at h; simp [substSetNNF, ih1 h.1, ih2 h.2]
  | all x f ih => exact congrArg (NNFForm.all x) (ih h)
  | ex x f ih => exact congrArg (NNFForm.ex x) (ih h)
  | allSet Z f ih | exSet Z f ih =>
    by_cases hZ : Z = X
    · subst hZ; simp [substSetNNF]
    · have hne : (Z == X) = false := beq_false_of_ne hZ
      have hX : X ∉ freeSetVarsNNF f := by
        intro hmem
        apply h
        simp [freeSetVarsNNF]
        exact ⟨hmem, fun heq => hZ heq.symm⟩
      simp [substSetNNF, hne, ih hX]

theorem freeForTerm_var_of_not_allVars {x y : Nat} {f : Form} (h : y ∉ allVars f) :
    freeForTerm x (.var y) f = true := by
  induction f with
  | eq _ _ | mem _ _ => rfl
  | neg _ ih => exact ih h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    simp [allVars] at h
    simp [freeForTerm, ih1 h.1, ih2 h.2]
  | all z f ih | ex z f ih =>
    simp [allVars] at h
    have hzy : z ≠ y := fun heq => h.1 heq.symm
    simp only [freeForTerm]
    split
    · rfl
    · simp [termVars, hzy, ih h.2]
  | allSet _ _ ih | exSet _ _ ih => exact ih h

/-! ## 4. Standard Second-Order Model `(ℕ, 𝒫(ℕ))` Semantics -/

abbrev Env := (Nat → Nat) × (Nat → Nat → Prop)

def updateNum (ρ : Nat → Nat) (x : Nat) (v : Nat) : Nat → Nat :=
  fun y => if y = x then v else ρ y

def updateSet (σ : Nat → Nat → Prop) (X : Nat) (S : Nat → Prop) : Nat → Nat → Prop :=
  fun Y => if Y = X then S else σ Y

def envUpdateNum (env : Env) (x : Nat) (v : Nat) : Env :=
  (updateNum env.1 x v, env.2)

def envUpdateSet (env : Env) (X : Nat) (S : Nat → Prop) : Env :=
  (env.1, updateSet env.2 X S)

theorem updateNum_same (ρ : Nat → Nat) (x v1 v2 : Nat) :
    updateNum (updateNum ρ x v1) x v2 = updateNum ρ x v2 := by
  funext y
  by_cases h : y = x <;> simp [updateNum, h]

theorem updateNum_comm (ρ : Nat → Nat) {x y : Nat} (hne : x ≠ y) (vx vy : Nat) :
    updateNum (updateNum ρ x vx) y vy = updateNum (updateNum ρ y vy) x vx := by
  funext z
  by_cases h1 : z = y
  · subst h1; simp [updateNum, Ne.symm hne]
  · by_cases h2 : z = x
    · subst h2; simp [updateNum, hne]
    · simp [updateNum, h1, h2]

theorem updateSet_same (σ : Nat → Nat → Prop) (X : Nat) (S1 S2 : Nat → Prop) :
    updateSet (updateSet σ X S1) X S2 = updateSet σ X S2 := by
  funext Y
  by_cases h : Y = X <;> simp [updateSet, h]

theorem updateSet_comm (σ : Nat → Nat → Prop) {X Y : Nat} (hne : X ≠ Y) (SX SY : Nat → Prop) :
    updateSet (updateSet σ X SX) Y SY = updateSet (updateSet σ Y SY) X SX := by
  funext Z
  by_cases h1 : Z = Y
  · subst h1; simp [updateSet, Ne.symm hne]
  · by_cases h2 : Z = X
    · subst h2; simp [updateSet, hne]
    · simp [updateSet, h1, h2]

def evalTerm (ρ : Nat → Nat) : Term → Nat
  | .zero => 0
  | .var x => ρ x
  | .succ t => evalTerm ρ t + 1
  | .add t1 t2 => evalTerm ρ t1 + evalTerm ρ t2
  | .mul t1 t2 => evalTerm ρ t1 * evalTerm ρ t2

def holds (env : Env) : Form → Prop
  | .eq t1 t2 => evalTerm env.1 t1 = evalTerm env.1 t2
  | .mem t X => env.2 X (evalTerm env.1 t)
  | .neg f => ¬ holds env f
  | .and f1 f2 => holds env f1 ∧ holds env f2
  | .or f1 f2 => holds env f1 ∨ holds env f2
  | .imp f1 f2 => holds env f1 → holds env f2
  | .all x f => ∀ n : Nat, holds (envUpdateNum env x n) f
  | .ex x f => ∃ n : Nat, holds (envUpdateNum env x n) f
  | .allSet X f => ∀ S : Nat → Prop, holds (envUpdateSet env X S) f
  | .exSet X f => ∃ S : Nat → Prop, holds (envUpdateSet env X S) f

def holdsNNF (env : Env) : NNFForm → Prop
  | .eq t1 t2 => evalTerm env.1 t1 = evalTerm env.1 t2
  | .neq t1 t2 => evalTerm env.1 t1 ≠ evalTerm env.1 t2
  | .mem t X => env.2 X (evalTerm env.1 t)
  | .nmem t X => ¬ env.2 X (evalTerm env.1 t)
  | .and f1 f2 => holdsNNF env f1 ∧ holdsNNF env f2
  | .or f1 f2 => holdsNNF env f1 ∨ holdsNNF env f2
  | .all x f => ∀ n : Nat, holdsNNF (envUpdateNum env x n) f
  | .ex x f => ∃ n : Nat, holdsNNF (envUpdateNum env x n) f
  | .allSet X f => ∀ S : Nat → Prop, holdsNNF (envUpdateSet env X S) f
  | .exSet X f => ∃ S : Nat → Prop, holdsNNF (envUpdateSet env X S) f

/-- One-sided sequent semantics: disjunction of all NNF formulas in `Γ`. -/
def holdsSequent (env : Env) (Γ : List NNFForm) : Prop :=
  ∃ f ∈ Γ, holdsNNF env f

/-! ### Polarity & NNF Semantic Equivalence -/

theorem holdsNNF_nnf_both (env : Env) (f : Form) :
    (holdsNNF env (nnf f .pos) ↔ holds env f) ∧
    (holdsNNF env (nnf f .neg) ↔ ¬ holds env f) := by
  induction f generalizing env with
  | eq t1 t2 =>
    exact ⟨Iff.rfl, Iff.rfl⟩
  | mem t X =>
    exact ⟨Iff.rfl, Iff.rfl⟩
  | neg f ih =>
    have ⟨hp, hn⟩ := ih env
    exact ⟨hn, hp.trans not_not_iff.symm⟩
  | and f1 f2 ih1 ih2 =>
    have ⟨hp1, hn1⟩ := ih1 env
    have ⟨hp2, hn2⟩ := ih2 env
    constructor
    · simp only [nnf, holdsNNF, holds]; exact and_congr hp1 hp2
    · simp only [nnf, holdsNNF, holds]
      exact (or_congr hn1 hn2).trans not_and_iff.symm
  | or f1 f2 ih1 ih2 =>
    have ⟨hp1, hn1⟩ := ih1 env
    have ⟨hp2, hn2⟩ := ih2 env
    constructor
    · simp only [nnf, holdsNNF, holds]; exact or_congr hp1 hp2
    · simp only [nnf, holdsNNF, holds]
      exact (and_congr hn1 hn2).trans not_or_iff.symm
  | imp f1 f2 ih1 ih2 =>
    have ⟨hp1, hn1⟩ := ih1 env
    have ⟨hp2, hn2⟩ := ih2 env
    constructor
    · simp only [nnf, holdsNNF, holds]
      exact (or_congr hn1 hp2).trans imp_iff_not_or.symm
    · simp only [nnf, holdsNNF, holds]
      exact (and_congr hp1 hn2).trans not_imp_iff.symm
  | all x f ih =>
    constructor
    · simp only [nnf, holdsNNF, holds]
      exact forall_congr' (fun n => (ih (envUpdateNum env x n)).1)
    · simp only [nnf, holdsNNF, holds]
      exact (exists_congr (fun n => (ih (envUpdateNum env x n)).2)).trans not_forall_iff.symm
  | ex x f ih =>
    constructor
    · simp only [nnf, holdsNNF, holds]
      exact exists_congr (fun n => (ih (envUpdateNum env x n)).1)
    · simp only [nnf, holdsNNF, holds]
      exact (forall_congr' (fun n => (ih (envUpdateNum env x n)).2)).trans not_exists_iff.symm
  | allSet X f ih =>
    constructor
    · simp only [nnf, holdsNNF, holds]
      exact forall_congr' (fun S => (ih (envUpdateSet env X S)).1)
    · simp only [nnf, holdsNNF, holds]
      exact (exists_congr (fun S => (ih (envUpdateSet env X S)).2)).trans not_forall_iff.symm
  | exSet X f ih =>
    constructor
    · simp only [nnf, holdsNNF, holds]
      exact exists_congr (fun S => (ih (envUpdateSet env X S)).1)
    · simp only [nnf, holdsNNF, holds]
      exact (forall_congr' (fun S => (ih (envUpdateSet env X S)).2)).trans not_exists_iff.symm

theorem holdsNNF_nnf_iff (env : Env) (f : Form) :
    holdsNNF env (nnf f .pos) ↔ holds env f :=
  (holdsNNF_nnf_both env f).1

theorem holdsNNF_nnf_neg_iff (env : Env) (f : Form) :
    holdsNNF env (nnf f .neg) ↔ ¬ holds env f :=
  (holdsNNF_nnf_both env f).2

theorem holdsNNF_dual_iff (env : Env) (f : NNFForm) :
    holdsNNF env (dualNNF f) ↔ ¬ holdsNNF env f := by
  induction f generalizing env with
  | eq _ _ => exact Iff.rfl
  | neq _ _ => exact not_not_iff.symm
  | mem _ _ => exact Iff.rfl
  | nmem _ _ => exact not_not_iff.symm
  | and _ _ ih1 ih2 =>
    simp only [dualNNF, holdsNNF]
    exact (or_congr (ih1 env) (ih2 env)).trans not_and_iff.symm
  | or _ _ ih1 ih2 =>
    simp only [dualNNF, holdsNNF]
    exact (and_congr (ih1 env) (ih2 env)).trans not_or_iff.symm
  | all x _ ih =>
    simp only [dualNNF, holdsNNF]
    exact (exists_congr (fun n => ih (envUpdateNum env x n))).trans not_forall_iff.symm
  | ex x _ ih =>
    simp only [dualNNF, holdsNNF]
    exact (forall_congr' (fun n => ih (envUpdateNum env x n))).trans not_exists_iff.symm
  | allSet X _ ih =>
    simp only [dualNNF, holdsNNF]
    exact (exists_congr (fun S => ih (envUpdateSet env X S))).trans not_forall_iff.symm
  | exSet X _ ih =>
    simp only [dualNNF, holdsNNF]
    exact (forall_congr' (fun S => ih (envUpdateSet env X S))).trans not_exists_iff.symm

/-! ### Coincidence & Substitution Lemmas -/

theorem evalTerm_coincide {ρ1 ρ2 : Nat → Nat} {t : Term}
    (h : ∀ x ∈ termVars t, ρ1 x = ρ2 x) : evalTerm ρ1 t = evalTerm ρ2 t := by
  induction t with
  | zero => rfl
  | var x => exact h x (by simp [termVars])
  | succ t ih => simp [evalTerm, ih h]
  | add t1 t2 ih1 ih2 =>
    simp [evalTerm,
      ih1 (fun x hx => h x (by simp [termVars, hx])),
      ih2 (fun x hx => h x (by simp [termVars, hx]))]
  | mul t1 t2 ih1 ih2 =>
    simp [evalTerm,
      ih1 (fun x hx => h x (by simp [termVars, hx])),
      ih2 (fun x hx => h x (by simp [termVars, hx]))]

theorem evalTerm_updateNum_not_mem {ρ : Nat → Nat} {x v : Nat} {t : Term}
    (h : x ∉ termVars t) : evalTerm (updateNum ρ x v) t = evalTerm ρ t := by
  apply evalTerm_coincide
  intro y hy
  have hne : y ≠ x := fun heq => h (heq ▸ hy)
  simp [updateNum, hne]

theorem evalTerm_substTerm (ρ : Nat → Nat) (x : Nat) (s t : Term) :
    evalTerm ρ (substTerm x s t) = evalTerm (updateNum ρ x (evalTerm ρ s)) t := by
  induction t with
  | zero => rfl
  | var y =>
    by_cases h : y = x
    · subst h; simp [substTerm, evalTerm, updateNum]
    · have hne : (y == x) = false := beq_false_of_ne h
      simp [substTerm, hne, evalTerm, updateNum, h]
  | succ t ih => simp [substTerm, evalTerm, ih]
  | add t1 t2 ih1 ih2 => simp [substTerm, evalTerm, ih1, ih2]
  | mul t1 t2 ih1 ih2 => simp [substTerm, evalTerm, ih1, ih2]

theorem holds_coincide {env1 env2 : Env} {f : Form}
    (hn : ∀ x ∈ freeVars f, env1.1 x = env2.1 x)
    (hs : ∀ X ∈ freeSetVars f, ∀ n, env1.2 X n ↔ env2.2 X n) :
    holds env1 f ↔ holds env2 f := by
  induction f generalizing env1 env2 with
  | eq t1 t2 =>
    have h1 := evalTerm_coincide (ρ1 := env1.1) (ρ2 := env2.1) (t := t1)
      (fun x hx => hn x (by simp [freeVars, hx]))
    have h2 := evalTerm_coincide (ρ1 := env1.1) (ρ2 := env2.1) (t := t2)
      (fun x hx => hn x (by simp [freeVars, hx]))
    simp [holds, h1, h2]
  | mem t X =>
    have ht := evalTerm_coincide (ρ1 := env1.1) (ρ2 := env2.1) (t := t)
      (fun x hx => hn x (by simp [freeVars, hx]))
    simp only [holds, ht]
    exact hs X (by simp [freeSetVars]) (evalTerm env2.1 t)
  | neg f ih =>
    exact not_congr (ih hn hs)
  | and f1 f2 ih1 ih2 =>
    exact and_congr
      (ih1 (fun x hx => hn x (by simp [freeVars, hx])) (fun X hX => hs X (by simp [freeSetVars, hX])))
      (ih2 (fun x hx => hn x (by simp [freeVars, hx])) (fun X hX => hs X (by simp [freeSetVars, hX])))
  | or f1 f2 ih1 ih2 =>
    exact or_congr
      (ih1 (fun x hx => hn x (by simp [freeVars, hx])) (fun X hX => hs X (by simp [freeSetVars, hX])))
      (ih2 (fun x hx => hn x (by simp [freeVars, hx])) (fun X hX => hs X (by simp [freeSetVars, hX])))
  | imp f1 f2 ih1 ih2 =>
    exact imp_congr
      (ih1 (fun x hx => hn x (by simp [freeVars, hx])) (fun X hX => hs X (by simp [freeSetVars, hX])))
      (ih2 (fun x hx => hn x (by simp [freeVars, hx])) (fun X hX => hs X (by simp [freeSetVars, hX])))
  | all x f ih =>
    apply forall_congr'
    intro n
    apply ih
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [envUpdateNum, updateNum]
      · simp [envUpdateNum, updateNum, hyx]
        exact hn y (by simp [freeVars, hy, hyx])
    · intro X hX; exact hs X hX
  | ex x f ih =>
    apply exists_congr
    intro n
    apply ih
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [envUpdateNum, updateNum]
      · simp [envUpdateNum, updateNum, hyx]
        exact hn y (by simp [freeVars, hy, hyx])
    · intro X hX; exact hs X hX
  | allSet X f ih =>
    apply forall_congr'
    intro S
    apply ih
    · intro y hy; exact hn y hy
    · intro Y hY n
      by_cases hYX : Y = X
      · subst hYX; simp [envUpdateSet, updateSet]
      · simp [envUpdateSet, updateSet, hYX]
        exact hs Y (by simp [freeSetVars, hY, hYX]) n
  | exSet X f ih =>
    apply exists_congr
    intro S
    apply ih
    · intro y hy; exact hn y hy
    · intro Y hY n
      by_cases hYX : Y = X
      · subst hYX; simp [envUpdateSet, updateSet]
      · simp [envUpdateSet, updateSet, hYX]
        exact hs Y (by simp [freeSetVars, hY, hYX]) n

theorem holds_updateNum_not_mem {env : Env} {x v : Nat} {f : Form} (h : x ∉ freeVars f) :
    holds (envUpdateNum env x v) f ↔ holds env f := by
  apply holds_coincide
  · intro y hy
    have hne : y ≠ x := fun heq => h (heq ▸ hy)
    simp [envUpdateNum, updateNum, hne]
  · intro _ _ _; exact Iff.rfl

theorem holds_updateSet_not_mem {env : Env} {X : Nat} {S : Nat → Prop} {f : Form}
    (h : X ∉ freeSetVars f) :
    holds (envUpdateSet env X S) f ↔ holds env f := by
  apply holds_coincide
  · intro _ _; rfl
  · intro Y hY n
    have hne : Y ≠ X := fun heq => h (heq ▸ hY)
    simp [envUpdateSet, updateSet, hne]

theorem holdsNNF_coincide {env1 env2 : Env} {f : NNFForm}
    (hn : ∀ x ∈ freeVarsNNF f, env1.1 x = env2.1 x)
    (hs : ∀ X ∈ freeSetVarsNNF f, ∀ n, env1.2 X n ↔ env2.2 X n) :
    holdsNNF env1 f ↔ holdsNNF env2 f := by
  induction f generalizing env1 env2 with
  | eq t1 t2 =>
    have h1 := evalTerm_coincide (ρ1 := env1.1) (ρ2 := env2.1) (t := t1)
      (fun x hx => hn x (by simp [freeVarsNNF, hx]))
    have h2 := evalTerm_coincide (ρ1 := env1.1) (ρ2 := env2.1) (t := t2)
      (fun x hx => hn x (by simp [freeVarsNNF, hx]))
    simp [holdsNNF, h1, h2]
  | neq t1 t2 =>
    have h1 := evalTerm_coincide (ρ1 := env1.1) (ρ2 := env2.1) (t := t1)
      (fun x hx => hn x (by simp [freeVarsNNF, hx]))
    have h2 := evalTerm_coincide (ρ1 := env1.1) (ρ2 := env2.1) (t := t2)
      (fun x hx => hn x (by simp [freeVarsNNF, hx]))
    simp [holdsNNF, h1, h2]
  | mem t X =>
    have ht := evalTerm_coincide (ρ1 := env1.1) (ρ2 := env2.1) (t := t)
      (fun x hx => hn x (by simp [freeVarsNNF, hx]))
    simp only [holdsNNF, ht]
    exact hs X (by simp [freeSetVarsNNF]) (evalTerm env2.1 t)
  | nmem t X =>
    have ht := evalTerm_coincide (ρ1 := env1.1) (ρ2 := env2.1) (t := t)
      (fun x hx => hn x (by simp [freeVarsNNF, hx]))
    simp only [holdsNNF, ht]
    exact not_congr (hs X (by simp [freeSetVarsNNF]) (evalTerm env2.1 t))
  | and f1 f2 ih1 ih2 =>
    exact and_congr
      (ih1 (fun x hx => hn x (by simp [freeVarsNNF, hx])) (fun X hX => hs X (by simp [freeSetVarsNNF, hX])))
      (ih2 (fun x hx => hn x (by simp [freeVarsNNF, hx])) (fun X hX => hs X (by simp [freeSetVarsNNF, hX])))
  | or f1 f2 ih1 ih2 =>
    exact or_congr
      (ih1 (fun x hx => hn x (by simp [freeVarsNNF, hx])) (fun X hX => hs X (by simp [freeSetVarsNNF, hX])))
      (ih2 (fun x hx => hn x (by simp [freeVarsNNF, hx])) (fun X hX => hs X (by simp [freeSetVarsNNF, hX])))
  | all x f ih =>
    apply forall_congr'
    intro n
    apply ih
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [envUpdateNum, updateNum]
      · simp [envUpdateNum, updateNum, hyx]
        exact hn y (by simp [freeVarsNNF, hy, hyx])
    · intro X hX; exact hs X hX
  | ex x f ih =>
    apply exists_congr
    intro n
    apply ih
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [envUpdateNum, updateNum]
      · simp [envUpdateNum, updateNum, hyx]
        exact hn y (by simp [freeVarsNNF, hy, hyx])
    · intro X hX; exact hs X hX
  | allSet X f ih =>
    apply forall_congr'
    intro S
    apply ih
    · intro y hy; exact hn y hy
    · intro Y hY n
      by_cases hYX : Y = X
      · subst hYX; simp [envUpdateSet, updateSet]
      · simp [envUpdateSet, updateSet, hYX]
        exact hs Y (by simp [freeSetVarsNNF, hY, hYX]) n
  | exSet X f ih =>
    apply exists_congr
    intro S
    apply ih
    · intro y hy; exact hn y hy
    · intro Y hY n
      by_cases hYX : Y = X
      · subst hYX; simp [envUpdateSet, updateSet]
      · simp [envUpdateSet, updateSet, hYX]
        exact hs Y (by simp [freeSetVarsNNF, hY, hYX]) n

theorem holdsNNF_updateNum_not_mem {env : Env} {x v : Nat} {f : NNFForm} (h : x ∉ freeVarsNNF f) :
    holdsNNF (envUpdateNum env x v) f ↔ holdsNNF env f := by
  apply holdsNNF_coincide
  · intro y hy
    have hne : y ≠ x := fun heq => h (heq ▸ hy)
    simp [envUpdateNum, updateNum, hne]
  · intro _ _ _; exact Iff.rfl

theorem holdsNNF_updateSet_not_mem {env : Env} {X : Nat} {S : Nat → Prop} {f : NNFForm}
    (h : X ∉ freeSetVarsNNF f) :
    holdsNNF (envUpdateSet env X S) f ↔ holdsNNF env f := by
  apply holdsNNF_coincide
  · intro _ _; rfl
  · intro Y hY n
    have hne : Y ≠ X := fun heq => h (heq ▸ hY)
    simp [envUpdateSet, updateSet, hne]

theorem holds_substForm {env : Env} {x : Nat} {s : Term} {f : Form}
    (hfree : freeForTerm x s f = true) :
    holds env (substForm x s f) ↔ holds (envUpdateNum env x (evalTerm env.1 s)) f := by
  induction f generalizing env with
  | eq t1 t2 =>
    simp [substForm, holds, envUpdateNum, evalTerm_substTerm]
  | mem t X =>
    simp [substForm, holds, envUpdateNum, evalTerm_substTerm]
  | neg f ih => exact not_congr (ih hfree)
  | and f1 f2 ih1 ih2 =>
    simp [freeForTerm] at hfree
    exact and_congr (ih1 hfree.1) (ih2 hfree.2)
  | or f1 f2 ih1 ih2 =>
    simp [freeForTerm] at hfree
    exact or_congr (ih1 hfree.1) (ih2 hfree.2)
  | imp f1 f2 ih1 ih2 =>
    simp [freeForTerm] at hfree
    exact imp_congr (ih1 hfree.1) (ih2 hfree.2)
  | all y f ih =>
    by_cases hyx : y = x
    · subst hyx
      simp only [substForm, beq_self_eq_true, ↓reduceIte, holds, envUpdateNum, updateNum_same]
    · have hne : (y == x) = false := beq_false_of_ne hyx
      by_cases hxf : x ∈ freeVars f
      · simp [freeForTerm, hne, hxf] at hfree
        simp only [substForm, hne, holds]
        apply forall_congr'
        intro n
        rw [ih hfree.2]
        simp only [envUpdateNum]
        rw [evalTerm_updateNum_not_mem hfree.1, updateNum_comm _ hyx]
      · have hxall : x ∉ freeVars (.all y f) := by simp [freeVars, hxf]
        rw [substForm_of_not_mem hxall, holds_updateNum_not_mem hxall]
  | ex y f ih =>
    by_cases hyx : y = x
    · subst hyx
      simp only [substForm, beq_self_eq_true, ↓reduceIte, holds, envUpdateNum, updateNum_same]
    · have hne : (y == x) = false := beq_false_of_ne hyx
      by_cases hxf : x ∈ freeVars f
      · simp [freeForTerm, hne, hxf] at hfree
        simp only [substForm, hne, holds]
        apply exists_congr
        intro n
        rw [ih hfree.2]
        simp only [envUpdateNum]
        rw [evalTerm_updateNum_not_mem hfree.1, updateNum_comm _ hyx]
      · have hxex : x ∉ freeVars (.ex y f) := by simp [freeVars, hxf]
        rw [substForm_of_not_mem hxex, holds_updateNum_not_mem hxex]
  | allSet X f ih =>
    simp only [substForm, holds]
    apply forall_congr'
    intro S
    exact ih hfree
  | exSet X f ih =>
    simp only [substForm, holds]
    apply exists_congr
    intro S
    exact ih hfree

theorem holds_substSetForm {env : Env} {X Y : Nat} {f : Form}
    (hfree : freeForSet X Y f = true) :
    holds env (substSetForm X Y f) ↔ holds (envUpdateSet env X (env.2 Y)) f := by
  induction f generalizing env with
  | eq t1 t2 => rfl
  | mem t Z =>
    by_cases hZX : Z = X
    · subst hZX; simp [substSetForm, holds, envUpdateSet, updateSet]
    · have hne : (Z == X) = false := beq_false_of_ne hZX
      simp [substSetForm, hne, holds, envUpdateSet, updateSet, hZX]
  | neg f ih => exact not_congr (ih hfree)
  | and f1 f2 ih1 ih2 =>
    simp [freeForSet] at hfree
    exact and_congr (ih1 hfree.1) (ih2 hfree.2)
  | or f1 f2 ih1 ih2 =>
    simp [freeForSet] at hfree
    exact or_congr (ih1 hfree.1) (ih2 hfree.2)
  | imp f1 f2 ih1 ih2 =>
    simp [freeForSet] at hfree
    exact imp_congr (ih1 hfree.1) (ih2 hfree.2)
  | all x f ih =>
    simp only [substSetForm, holds]
    apply forall_congr'
    intro n
    exact ih hfree
  | ex x f ih =>
    simp only [substSetForm, holds]
    apply exists_congr
    intro n
    exact ih hfree
  | allSet Z f ih =>
    by_cases hZX : Z = X
    · subst hZX
      simp only [substSetForm, beq_self_eq_true, ↓reduceIte, holds, envUpdateSet, updateSet_same]
    · have hne : (Z == X) = false := beq_false_of_ne hZX
      by_cases hXf : X ∈ freeSetVars f
      · simp [freeForSet, hne, hXf] at hfree
        simp only [substSetForm, hne, holds]
        apply forall_congr'
        intro S
        rw [ih hfree.2]
        simp only [envUpdateSet, updateSet, Ne.symm hfree.1, ↓reduceIte]
        rw [updateSet_comm _ hZX]
      · have hXall : X ∉ freeSetVars (.allSet Z f) := by simp [freeSetVars, hXf]
        rw [substSetForm_of_not_mem hXall, holds_updateSet_not_mem hXall]
  | exSet Z f ih =>
    by_cases hZX : Z = X
    · subst hZX
      simp only [substSetForm, beq_self_eq_true, ↓reduceIte, holds, envUpdateSet, updateSet_same]
    · have hne : (Z == X) = false := beq_false_of_ne hZX
      by_cases hXf : X ∈ freeSetVars f
      · simp [freeForSet, hne, hXf] at hfree
        simp only [substSetForm, hne, holds]
        apply exists_congr
        intro S
        rw [ih hfree.2]
        simp only [envUpdateSet, updateSet, Ne.symm hfree.1, ↓reduceIte]
        rw [updateSet_comm _ hZX]
      · have hXex : X ∉ freeSetVars (.exSet Z f) := by simp [freeSetVars, hXf]
        rw [substSetForm_of_not_mem hXex, holds_updateSet_not_mem hXex]

theorem holdsNNF_substNNF {env : Env} {x : Nat} {s : Term} {f : NNFForm}
    (hfree : freeForTermNNF x s f = true) :
    holdsNNF env (substNNF x s f) ↔ holdsNNF (envUpdateNum env x (evalTerm env.1 s)) f := by
  induction f generalizing env with
  | eq t1 t2 => simp [substNNF, holdsNNF, envUpdateNum, evalTerm_substTerm]
  | neq t1 t2 => simp [substNNF, holdsNNF, envUpdateNum, evalTerm_substTerm]
  | mem t X => simp [substNNF, holdsNNF, envUpdateNum, evalTerm_substTerm]
  | nmem t X => simp [substNNF, holdsNNF, envUpdateNum, evalTerm_substTerm]
  | and f1 f2 ih1 ih2 =>
    simp [freeForTermNNF] at hfree
    exact and_congr (ih1 hfree.1) (ih2 hfree.2)
  | or f1 f2 ih1 ih2 =>
    simp [freeForTermNNF] at hfree
    exact or_congr (ih1 hfree.1) (ih2 hfree.2)
  | all y f ih =>
    by_cases hyx : y = x
    · subst hyx
      simp only [substNNF, beq_self_eq_true, ↓reduceIte, holdsNNF, envUpdateNum, updateNum_same]
    · have hne : (y == x) = false := beq_false_of_ne hyx
      by_cases hxf : x ∈ freeVarsNNF f
      · simp [freeForTermNNF, hne, hxf] at hfree
        simp only [substNNF, hne, holdsNNF]
        apply forall_congr'
        intro n
        rw [ih hfree.2]
        simp only [envUpdateNum]
        rw [evalTerm_updateNum_not_mem hfree.1, updateNum_comm _ hyx]
      · have hxall : x ∉ freeVarsNNF (.all y f) := by simp [freeVarsNNF, hxf]
        rw [substNNF_of_not_mem hxall, holdsNNF_updateNum_not_mem hxall]
  | ex y f ih =>
    by_cases hyx : y = x
    · subst hyx
      simp only [substNNF, beq_self_eq_true, ↓reduceIte, holdsNNF, envUpdateNum, updateNum_same]
    · have hne : (y == x) = false := beq_false_of_ne hyx
      by_cases hxf : x ∈ freeVarsNNF f
      · simp [freeForTermNNF, hne, hxf] at hfree
        simp only [substNNF, hne, holdsNNF]
        apply exists_congr
        intro n
        rw [ih hfree.2]
        simp only [envUpdateNum]
        rw [evalTerm_updateNum_not_mem hfree.1, updateNum_comm _ hyx]
      · have hxex : x ∉ freeVarsNNF (.ex y f) := by simp [freeVarsNNF, hxf]
        rw [substNNF_of_not_mem hxex, holdsNNF_updateNum_not_mem hxex]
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

theorem holdsNNF_substSetNNF {env : Env} {X Y : Nat} {f : NNFForm}
    (hfree : freeForSetNNF X Y f = true) :
    holdsNNF env (substSetNNF X Y f) ↔ holdsNNF (envUpdateSet env X (env.2 Y)) f := by
  induction f generalizing env with
  | eq _ _ | neq _ _ => rfl
  | mem t Z | nmem t Z =>
    by_cases hZX : Z = X
    · subst hZX; simp [substSetNNF, holdsNNF, envUpdateSet, updateSet]
    · have hne : (Z == X) = false := beq_false_of_ne hZX
      simp [substSetNNF, hne, holdsNNF, envUpdateSet, updateSet, hZX]
  | and f1 f2 ih1 ih2 =>
    simp [freeForSetNNF] at hfree
    exact and_congr (ih1 hfree.1) (ih2 hfree.2)
  | or f1 f2 ih1 ih2 =>
    simp [freeForSetNNF] at hfree
    exact or_congr (ih1 hfree.1) (ih2 hfree.2)
  | all x f ih =>
    simp only [substSetNNF, holdsNNF]
    apply forall_congr'
    intro n
    exact ih hfree
  | ex x f ih =>
    simp only [substSetNNF, holdsNNF]
    apply exists_congr
    intro n
    exact ih hfree
  | allSet Z f ih =>
    by_cases hZX : Z = X
    · subst hZX
      simp only [substSetNNF, beq_self_eq_true, ↓reduceIte, holdsNNF, envUpdateSet, updateSet_same]
    · have hne : (Z == X) = false := beq_false_of_ne hZX
      by_cases hXf : X ∈ freeSetVarsNNF f
      · simp [freeForSetNNF, hne, hXf] at hfree
        simp only [substSetNNF, hne, holdsNNF]
        apply forall_congr'
        intro S
        rw [ih hfree.2]
        simp only [envUpdateSet, updateSet, Ne.symm hfree.1, ↓reduceIte]
        rw [updateSet_comm _ hZX]
      · have hXall : X ∉ freeSetVarsNNF (.allSet Z f) := by simp [freeSetVarsNNF, hXf]
        rw [substSetNNF_of_not_mem hXall, holdsNNF_updateSet_not_mem hXall]
  | exSet Z f ih =>
    by_cases hZX : Z = X
    · subst hZX
      simp only [substSetNNF, beq_self_eq_true, ↓reduceIte, holdsNNF, envUpdateSet, updateSet_same]
    · have hne : (Z == X) = false := beq_false_of_ne hZX
      by_cases hXf : X ∈ freeSetVarsNNF f
      · simp [freeForSetNNF, hne, hXf] at hfree
        simp only [substSetNNF, hne, holdsNNF]
        apply exists_congr
        intro S
        rw [ih hfree.2]
        simp only [envUpdateSet, updateSet, Ne.symm hfree.1, ↓reduceIte]
        rw [updateSet_comm _ hZX]
      · have hXex : X ∉ freeSetVarsNNF (.exSet Z f) := by simp [freeSetVarsNNF, hXf]
        rw [substSetNNF_of_not_mem hXex, holdsNNF_updateSet_not_mem hXex]

/-! ## 5. Shared Axiom Formula Builders (`tree3_recurrence_proof.py` & `tree3_rw_bar.py`) -/

/-- Exact PA axiom formulas (`tree3_recurrence_proof.py` lines 127–144, using `v(20), v(21)`). -/
def paAddZero : Form :=
  .all 20 (.eq (.add (.var 20) .zero) (.var 20))

def paAddSucc : Form :=
  .all 20 (.all 21 (.eq (.add (.var 20) (.succ (.var 21))) (.succ (.add (.var 20) (.var 21)))))

def paMulZero : Form :=
  .all 20 (.eq (.mul (.var 20) .zero) .zero)

def paMulSucc : Form :=
  .all 20 (.all 21 (.eq (.mul (.var 20) (.succ (.var 21))) (.add (.mul (.var 20) (.var 21)) (.var 20))))

def paSuccInj : Form :=
  .all 20 (.all 21 (.imp (.eq (.succ (.var 20)) (.succ (.var 21))) (.eq (.var 20) (.var 21))))

def paSuccNonZero : Form :=
  .all 20 (.neg (.eq (.succ (.var 20)) .zero))

/-- Exact ACA0 comprehension formula (`tree3_recurrence_proof.py` lines 120–126). -/
def compForm (x : Nat) (matrix : Form) (U : Nat) : Form :=
  let atom := Form.mem (.var x) U
  .exSet U (.all x (.and (.imp matrix atom) (.imp atom matrix)))

/-- Exact natural-order Π¹₁ bar-induction axiom schema
    (`tree3_sequent_translation.natural_bar_instance`). -/
def naturalBarInstance (x : Nat) (matrix : Form) (y slack U : Nat) : Form :=
  let less := Form.ex slack (.eq (.succ (.add (.var y) (.var slack))) (.var x))
  let transfinite (f : Form) : Form :=
    let previous := Form.all y (.imp less (substForm x (.var y) f))
    .imp (.all x (.imp previous f)) (.all x f)
  let wellFounded := Form.allSet U (transfinite (.mem (.var x) U))
  .imp wellFounded (transfinite matrix)

/-- Exact second-order set-induction axiom (`tree3_rw_bar.induction_form`). -/
def inductionForm (x U : Nat) : NNFForm :=
  let atom := Form.mem (.var x) U
  let base := Form.mem .zero U
  let step := Form.all x (.imp atom (.mem (.succ (.var x)) U))
  nnf (.allSet U (.imp (.and base step) (.all x atom))) .pos

/-- Natural strict order predicate matching `tree3_a2_natural_domain.natural_relation`. -/
def naturalRelation (rel : Form) (y x : Nat) : Bool :=
  if x == y then false
  else match rel with
    | .ex g (.eq lhs (.var x')) =>
      if x' != x || g == x || g == y then false
      else
        let b1 := Term.succ (.add (.var y) (.var g))
        let b2 := Term.succ (.add (.var g) (.var y))
        let b3 := Term.add (.var y) (.succ (.var g))
        let b4 := Term.add (.succ (.var g)) (.var y)
        lhs == b1 || lhs == b2 || lhs == b3 || lhs == b4
    | _ => false

theorem naturalRelation_sound {rel : Form} {y x : Nat} (h : naturalRelation rel y x = true)
    (env : Env) :
    holds env rel ↔ env.1 y < env.1 x := by
  unfold naturalRelation at h
  by_cases hxy : x = y
  · subst hxy; simp at h
  · have hxyb : (x == y) = false := beq_false_of_ne hxy
    simp only [hxyb, Bool.false_eq_true, ↓reduceIte] at h
    cases rel with
    | ex g body =>
      cases body with
      | eq lhs rhs =>
        cases rhs with
        | var x' =>
          by_cases hbad : (x' != x || g == x || g == y) = true
          · simp [hbad] at h
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
            simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or] at hbad
            have hx' : x' = x := by
              cases Classical.em (x' = x) with
              | inl heq => exact heq
              | inr hne => exact False.elim (hbad.1.1 hne)
            have hgx : g ≠ x := hbad.1.2
            have hgy : g ≠ y := hbad.2
            cases hx'
            simp only [Bool.or_eq_true, beq_iff_eq] at h
            simp only [holds, evalTerm, envUpdateNum, updateNum, hgx.symm, ↓reduceIte]
            rcases h with ((h1 | h2) | h3) | h4
            · subst h1
              simp only [evalTerm, updateNum, hgy.symm, ↓reduceIte]
              constructor
              · intro ⟨gval, heq⟩; omega
              · intro hlt; exact ⟨env.1 x - env.1 y - 1, by omega⟩
            · subst h2
              simp only [evalTerm, updateNum, hgy.symm, ↓reduceIte]
              constructor
              · intro ⟨gval, heq⟩; omega
              · intro hlt; exact ⟨env.1 x - env.1 y - 1, by omega⟩
            · subst h3
              simp only [evalTerm, updateNum, hgy.symm, ↓reduceIte]
              constructor
              · intro ⟨gval, heq⟩; omega
              · intro hlt; exact ⟨env.1 x - env.1 y - 1, by omega⟩
            · subst h4
              simp only [evalTerm, updateNum, hgy.symm, ↓reduceIte]
              constructor
              · intro ⟨gval, heq⟩; omega
              · intro hlt; exact ⟨env.1 x - env.1 y - 1, by omega⟩
        | _ => simp at h
      | _ => simp at h
    | _ => simp at h

/-! ## 6. Native Deduction Calculus (`NatDed`, Exact Mirror of `tree3_recurrence_proof.py`) -/

inductive NatDed : List Form → Form → Type where
  | hyp (f : Form) :
      NatDed [f] f
  | reflex (t : Term) :
      NatDed [] (.eq t t)
  | barNatPi11 (x Y : Nat) (body : Form) (y slack U : Nat)
      (hxy : x ≠ y) (hxs : x ≠ slack) (hys : y ≠ slack)
      (harith : isArithmetic body = true)
      (hy_fresh : y ∉ allVars (.allSet Y body))
      (hslack_fresh : slack ∉ freeVars (.allSet Y body))
      (hU_fresh : U ∉ allSetVars (.allSet Y body)) :
      NatDed [] (naturalBarInstance x (.allSet Y body) y slack U)
  | comp (x : Nat) (matrix : Form) (U : Nat)
      (harith : isArithmetic matrix = true)
      (hU_fresh : U ∉ allSetVars matrix) :
      NatDed [] (compForm x matrix U)
  | addzero : NatDed [] paAddZero
  | addsucc : NatDed [] paAddSucc
  | mulzero : NatDed [] paMulZero
  | mulsucc : NatDed [] paMulSucc
  | succinj : NatDed [] paSuccInj
  | succnonzero : NatDed [] paSuccNonZero
  | specNum {Γ : List Form} {x : Nat} {body : Form} (t : Term)
      (hfree : freeForTerm x t body = true) :
      NatDed Γ (.all x body) → NatDed Γ (substForm x t body)
  | specSet {Γ : List Form} {X : Nat} {body : Form} (Y : Nat)
      (hfree : freeForSet X Y body = true) :
      NatDed Γ (.allSet X body) → NatDed Γ (substSetForm X Y body)
  | genNum {Γ : List Form} {f : Form} (x : Nat)
      (hfresh : ∀ g ∈ Γ, x ∉ freeVars g) :
      NatDed Γ f → NatDed Γ (.all x f)
  | genSet {Γ : List Form} {f : Form} (X : Nat)
      (hfresh : ∀ g ∈ Γ, X ∉ freeSetVars g) :
      NatDed Γ f → NatDed Γ (.allSet X f)
  | intro {Γ : List Form} (h : Form) {f : Form} :
      NatDed Γ f → NatDed (Γ.filter (· != h)) (.imp h f)
  | both {Γ1 Γ2 : List Form} {a b : Form} :
      NatDed Γ1 a → NatDed Γ2 b → NatDed (Γ1 ++ Γ2) (.and a b)
  | left {Γ : List Form} {a b : Form} :
      NatDed Γ (.and a b) → NatDed Γ a
  | right {Γ : List Form} {a b : Form} :
      NatDed Γ (.and a b) → NatDed Γ b
  | apply {Γ1 Γ2 : List Form} {a b : Form} :
      NatDed Γ1 (.imp a b) → NatDed Γ2 a → NatDed (Γ1 ++ Γ2) b
  | em (f : Form) :
      NatDed [] (.or f (.neg f))
  | orleft {Γ : List Form} {a : Form} (b : Form) :
      NatDed Γ a → NatDed Γ (.or a b)
  | orright {Γ : List Form} (a : Form) {b : Form} :
      NatDed Γ b → NatDed Γ (.or a b)
  | cases {Γ0 Γ1 Γ2 : List Form} {a b c : Form} :
      NatDed Γ0 (.or a b) → NatDed Γ1 c → NatDed Γ2 c →
      NatDed (Γ0 ++ Γ1.filter (· != a) ++ Γ2.filter (· != b)) c
  | notintro {Γ1 Γ2 : List Form} (h : Form) {p : Form} :
      NatDed Γ1 p → NatDed Γ2 (.neg p) →
      NatDed ((Γ1 ++ Γ2).filter (· != h)) (.neg h)
  | explode {Γ1 Γ2 : List Form} {p : Form} (f : Form) :
      NatDed Γ1 p → NatDed Γ2 (.neg p) → NatDed (Γ1 ++ Γ2) f
  | sym {Γ : List Form} {s t : Term} :
      NatDed Γ (.eq s t) → NatDed Γ (.eq t s)
  | trans {Γ1 Γ2 : List Form} {r s t : Term} :
      NatDed Γ1 (.eq r s) → NatDed Γ2 (.eq s t) → NatDed (Γ1 ++ Γ2) (.eq r t)
  | cong {Γ : List Form} {s t : Term} (x : Nat) (tmpl : Term) :
      NatDed Γ (.eq s t) → NatDed Γ (.eq (substTerm x s tmpl) (substTerm x t tmpl))
  | subst {Γ1 Γ2 : List Form} {s t : Term} (x : Nat) (tmpl : Form)
      (hfree1 : freeForTerm x s tmpl = true)
      (hfree2 : freeForTerm x t tmpl = true) :
      NatDed Γ1 (.eq s t) → NatDed Γ2 (substForm x s tmpl) →
      NatDed (Γ1 ++ Γ2) (substForm x t tmpl)
  | ind {Γ1 Γ2 : List Form} (x : Nat) (matrix : Form)
      (hfree0 : freeForTerm x .zero matrix = true)
      (hfrees : freeForTerm x (.succ (.var x)) matrix = true)
      (hfresh : ∀ g ∈ Γ1 ++ Γ2, x ∉ freeVars g) :
      NatDed Γ1 (substForm x .zero matrix) →
      NatDed Γ2 (.all x (.imp matrix (substForm x (.succ (.var x)) matrix))) →
      NatDed (Γ1 ++ Γ2) (.all x matrix)
  | witnessNum {Γ : List Form} (x : Nat) (matrix : Form) (t : Term)
      (hfree : freeForTerm x t matrix = true) :
      NatDed Γ (substForm x t matrix) → NatDed Γ (.ex x matrix)
  | witnessSet {Γ : List Form} (X : Nat) (matrix : Form) (Y : Nat)
      (hfree : freeForSet X Y matrix = true) :
      NatDed Γ (substSetForm X Y matrix) → NatDed Γ (.exSet X matrix)
  | openNum {Γ1 Γ2 : List Form} {x : Nat} {body concl : Form} (eigen : Nat)
      (hfree : freeForTerm x (.var eigen) body = true)
      (he_ex : eigen ∉ freeVars (.ex x body))
      (he_concl : eigen ∉ freeVars concl)
      (he_ctx : ∀ g ∈ Γ1 ++ Γ2.filter (· != substForm x (.var eigen) body), eigen ∉ freeVars g) :
      NatDed Γ1 (.ex x body) → NatDed Γ2 concl →
      NatDed (Γ1 ++ Γ2.filter (· != substForm x (.var eigen) body)) concl
  | openSet {Γ1 Γ2 : List Form} {X : Nat} {body concl : Form} (eigen : Nat)
      (hfree : freeForSet X eigen body = true)
      (he_ex : eigen ∉ freeSetVars (.exSet X body))
      (he_concl : eigen ∉ freeSetVars concl)
      (he_ctx : ∀ g ∈ Γ1 ++ Γ2.filter (· != substSetForm X eigen body), eigen ∉ freeSetVars g) :
      NatDed Γ1 (.exSet X body) → NatDed Γ2 concl →
      NatDed (Γ1 ++ Γ2.filter (· != substSetForm X eigen body)) concl

/-- Standard-model soundness of `NatDed` (`tree3_recurrence_proof.py`) in `(ℕ, 𝒫(ℕ))`. -/
theorem natDed_sound {Γ : List Form} {f : Form} (d : NatDed Γ f) :
    ∀ env : Env, (∀ h ∈ Γ, holds env h) → holds env f := by
  induction d with
  | hyp f =>
    intro env hΓ
    exact hΓ f (by simp)
  | reflex t =>
    intro env _
    rfl
  | barNatPi11 x Y body y slack U hxy hxs hys harith hy_fresh hslack_fresh hU_fresh =>
    intro env _ _ hprog n
    -- Prove `∀ n, holds (envUpdateNum env x n) (.allSet Y body)` by strong induction on `n`.
    refine Nat.strongRecOn (motive := fun n => holds (envUpdateNum env x n) (.allSet Y body)) n ?_
    intro k ih
    apply hprog k
    intro m hless
    have hlt : m < k := by
      rcases hless with ⟨s, hs⟩
      simp only [holds, evalTerm, envUpdateNum, updateNum, hxs, hys, hxy, ↓reduceIte] at hs
      omega
    have hfree : freeForTerm x (.var y) (.allSet Y body) = true :=
      freeForTerm_var_of_not_allVars hy_fresh
    rw [holds_substForm hfree]
    simp only [envUpdateNum, evalTerm, updateNum, ↓reduceIte]
    have hcoinc : holds (updateNum (updateNum (updateNum env.1 x k) y m) x m, env.2) (.allSet Y body) ↔
                  holds (updateNum env.1 x m, env.2) (.allSet Y body) := by
      apply holds_coincide
      · intro z hz
        by_cases hzx : z = x
        · subst hzx; simp [updateNum]
        · have hzy : z ≠ y := fun heq => hy_fresh (heq ▸ freeVars_subset_allVars hz)
          simp [updateNum, hzx, hzy]
      · intro _ _ _; exact Iff.rfl
    exact hcoinc.mpr (ih m hlt)
  | comp x matrix U harith hU_fresh =>
    intro env _
    refine ⟨fun n => holds (envUpdateNum env x n) matrix, ?_⟩
    intro n
    have hU_not_free : U ∉ freeSetVars matrix :=
      fun hmem => hU_fresh (freeSetVars_subset_allSetVars hmem)
    have hiff : holds (envUpdateNum (envUpdateSet env U (fun n => holds (envUpdateNum env x n) matrix)) x n) matrix ↔
                holds (envUpdateNum env x n) matrix := by
      exact holds_updateSet_not_mem (env := envUpdateNum env x n) hU_not_free
    simp only [holds, evalTerm, envUpdateNum, envUpdateSet, updateNum, updateSet, ↓reduceIte]
    exact ⟨fun hm => hiff.mp hm, fun hm => hiff.mpr hm⟩
  | addzero =>
    intro env _ n
    simp [holds, evalTerm, envUpdateNum, updateNum]
  | addsucc =>
    intro env _ n m
    simp [holds, evalTerm, envUpdateNum, updateNum]
    omega
  | mulzero =>
    intro env _ n
    simp [holds, evalTerm, envUpdateNum, updateNum]
  | mulsucc =>
    intro env _ n m
    simp [holds, evalTerm, envUpdateNum, updateNum, Nat.mul_succ]
  | succinj =>
    intro env _ n m heq
    simp [holds, evalTerm, envUpdateNum, updateNum] at heq ⊢
    omega
  | succnonzero =>
    intro env _ n heq
    simp [holds, evalTerm, envUpdateNum, updateNum] at heq
  | specNum t hfree _ ih =>
    intro env hΓ
    rw [holds_substForm hfree]
    exact ih env hΓ (evalTerm env.1 t)
  | specSet Y hfree _ ih =>
    intro env hΓ
    rw [holds_substSetForm hfree]
    exact ih env hΓ (env.2 Y)
  | genNum x hfresh _ ih =>
    intro env hΓ n
    apply ih (envUpdateNum env x n)
    intro g hg
    exact (holds_updateNum_not_mem (hfresh g hg)).mpr (hΓ g hg)
  | genSet X hfresh _ ih =>
    intro env hΓ S
    apply ih (envUpdateSet env X S)
    intro g hg
    exact (holds_updateSet_not_mem (hfresh g hg)).mpr (hΓ g hg)
  | intro h _ ih =>
    intro env hΓ hh
    apply ih env
    intro g hg
    by_cases hgh : g = h
    · subst hgh; exact hh
    · apply hΓ g
      simp [List.mem_filter, hg, hgh]
  | both _ _ ih1 ih2 =>
    intro env hΓ
    exact ⟨ih1 env (fun g hg => hΓ g (by simp [hg])),
           ih2 env (fun g hg => hΓ g (by simp [hg]))⟩
  | left _ ih =>
    intro env hΓ
    exact (ih env hΓ).1
  | right _ ih =>
    intro env hΓ
    exact (ih env hΓ).2
  | apply _ _ ih1 ih2 =>
    intro env hΓ
    exact ih1 env (fun g hg => hΓ g (by simp [hg]))
              (ih2 env (fun g hg => hΓ g (by simp [hg])))
  | em f =>
    intro env _
    exact Classical.em (holds env f)
  | orleft b _ ih =>
    intro env hΓ
    exact Or.inl (ih env hΓ)
  | orright a _ ih =>
    intro env hΓ
    exact Or.inr (ih env hΓ)
  | @cases Γ0 Γ1 Γ2 a b c _ _ _ ih0 ih1 ih2 =>
    intro env hΓ
    cases ih0 env (fun g hg => hΓ g (by simp [hg])) with
    | inl ha =>
      apply ih1 env
      intro g hg
      by_cases hga : g = a
      · subst hga; exact ha
      · apply hΓ g; simp [List.mem_filter, hg, hga]
    | inr hb =>
      apply ih2 env
      intro g hg
      by_cases hgb : g = b
      · subst hgb; exact hb
      · apply hΓ g; simp [List.mem_filter, hg, hgb]
  | @notintro Γ1 Γ2 h _ _ _ ih1 ih2 =>
    intro env hΓ hh
    have hΓ' : ∀ g ∈ Γ1 ++ Γ2, holds env g := by
      intro g hg
      by_cases hgh : g = h
      · subst hgh; exact hh
      · apply hΓ g; simp [List.mem_filter, List.mem_append.mp hg, hgh]
    exact ih2 env (fun g hg => hΓ' g (by simp [hg]))
              (ih1 env (fun g hg => hΓ' g (by simp [hg])))
  | explode f _ _ ih1 ih2 =>
    intro env hΓ
    exact False.elim (ih2 env (fun g hg => hΓ g (by simp [hg]))
                          (ih1 env (fun g hg => hΓ g (by simp [hg]))))
  | sym _ ih =>
    intro env hΓ
    exact (ih env hΓ).symm
  | trans _ _ ih1 ih2 =>
    intro env hΓ
    exact (ih1 env (fun g hg => hΓ g (by simp [hg]))).trans
          (ih2 env (fun g hg => hΓ g (by simp [hg])))
  | cong x tmpl _ ih =>
    intro env hΓ
    simp only [holds, evalTerm_substTerm]
    have heq : evalTerm env.1 _ = evalTerm env.1 _ := ih env hΓ
    rw [heq]
  | subst x tmpl hfree1 hfree2 _ _ ih1 ih2 =>
    intro env hΓ
    have heq : evalTerm env.1 _ = evalTerm env.1 _ :=
      ih1 env (fun g hg => hΓ g (by simp [hg]))
    have h1 := ih2 env (fun g hg => hΓ g (by simp [hg]))
    rw [holds_substForm hfree1] at h1
    rw [holds_substForm hfree2, ← heq]
    exact h1
  | ind x matrix hfree0 hfrees hfresh _ _ ih0 ihs =>
    intro env hΓ n
    induction n with
    | zero =>
      have h0 := ih0 env (fun g hg => hΓ g (by simp [hg]))
      rw [holds_substForm hfree0] at h0
      exact h0
    | succ k ihk =>
      have hs := ihs env (fun g hg => hΓ g (by simp [hg])) k
      have hk' := hs ihk
      rw [holds_substForm hfrees] at hk'
      simp only [envUpdateNum, evalTerm, updateNum, ↓reduceIte, updateNum_same] at hk'
      exact hk'
  | witnessNum x matrix t hfree _ ih =>
    intro env hΓ
    refine ⟨evalTerm env.1 t, ?_⟩
    exact (holds_substForm hfree).mp (ih env hΓ)
  | witnessSet X matrix Y hfree _ ih =>
    intro env hΓ
    refine ⟨env.2 Y, ?_⟩
    exact (holds_substSetForm hfree).mp (ih env hΓ)
  | @openNum Γ1 Γ2 x body concl eigen hfree he_ex he_concl he_ctx _ _ ih1 ih2 =>
    intro env hΓ
    rcases ih1 env (fun g hg => hΓ g (by simp [hg])) with ⟨n, hn⟩
    let env' := envUpdateNum env eigen n
    have hconcl' : holds env' concl := by
      apply ih2 env'
      intro g hg
      by_cases hga : g = substForm x (.var eigen) body
      · subst hga
        rw [holds_substForm hfree]
        simp only [env', envUpdateNum, evalTerm, updateNum, ↓reduceIte]
        by_cases hex : eigen = x
        · subst hex
          rw [updateNum_same]
          exact hn
        · have he_body : eigen ∉ freeVars body := by
            intro hmem
            apply he_ex
            simp [freeVars]
            exact ⟨hmem, hex⟩
          rw [updateNum_comm _ hex]
          exact (holds_updateNum_not_mem (env := envUpdateNum env x n) he_body).mpr hn
      · have hg_in : g ∈ Γ1 ++ Γ2.filter (· != substForm x (.var eigen) body) := by
          simp [List.mem_filter, hg, hga]
        exact (holds_updateNum_not_mem (he_ctx g hg_in)).mpr (hΓ g hg_in)
    exact (holds_updateNum_not_mem he_concl).mp hconcl'
  | @openSet Γ1 Γ2 X body concl eigen hfree he_ex he_concl he_ctx _ _ ih1 ih2 =>
    intro env hΓ
    rcases ih1 env (fun g hg => hΓ g (by simp [hg])) with ⟨S, hS⟩
    let env' := envUpdateSet env eigen S
    have hconcl' : holds env' concl := by
      apply ih2 env'
      intro g hg
      by_cases hga : g = substSetForm X eigen body
      · subst hga
        rw [holds_substSetForm hfree]
        simp only [env', envUpdateSet, updateSet, ↓reduceIte]
        by_cases heX : eigen = X
        · subst heX
          rw [updateSet_same]
          exact hS
        · have he_body : eigen ∉ freeSetVars body := by
            intro hmem
            apply he_ex
            simp [freeSetVars]
            exact ⟨hmem, heX⟩
          rw [updateSet_comm _ heX]
          exact (holds_updateSet_not_mem (env := envUpdateSet env X S) he_body).mpr hS
      · have hg_in : g ∈ Γ1 ++ Γ2.filter (· != substSetForm X eigen body) := by
          simp [List.mem_filter, hg, hga]
        exact (holds_updateSet_not_mem (he_ctx g hg_in)).mpr (hΓ g hg_in)
    exact (holds_updateSet_not_mem he_concl).mp hconcl'

theorem natDed_sound_closed {f : Form} (d : NatDed [] f) :
    ∀ env : Env, holds env f :=
  fun env => natDed_sound d env (fun _ h => by cases h)

/-! ## 7. One-Sided Tait / Rathjen–Weiermann Calculus (`RWProof`, Exact Mirror of `tree3_rw_bar.py`) -/

/-- Atomic / signed-literal predicate for `Ax1` and `Ax2Subst`. -/
def isAtomNNF : NNFForm → Bool
  | .eq _ _ => true
  | .mem _ _ => true
  | _ => false

def isLiteralNNF : NNFForm → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .mem _ _ => true
  | .nmem _ _ => true
  | _ => false

/-- Exact BI formula constructors matching `tree3_rw_bar.py` lines 118–126. -/
def biWF (x y wfSet : Nat) (relation : Form) : NNFForm :=
  let atom := Form.mem (.var x) wfSet
  let progress := Form.all x (.imp (.all y (.imp relation (.mem (.var y) wfSet))) atom)
  nnf (.allSet wfSet (.imp progress (.all x atom))) .pos

def biCounter (x Y Z y a : Nat) (relation : Form) (B : NNFForm) : NNFForm :=
  let atA := nnf (substForm x (.var a) relation) .pos
  .ex y (.exSet Y (.allSet Z (.and atA (dualNNF (substNNF x (.var y) B)))))

def biValue (x Y Z n S : Nat) (B : NNFForm) : NNFForm :=
  .exSet Z (substSetNNF Y S (substNNF x (.var n) B))

/-- Exact one-sided Tait / Rathjen–Weiermann calculus (`tree3_rw_bar.py`).
    Structural weakening/exchange/contraction `wk` mirrors Python's `frozenset` sequents. -/
inductive RWProof : List NNFForm → Type where
  | ax1 (side : List NNFForm) (atom : NNFForm)
      (hatom : isAtomNNF atom = true) :
      RWProof (atom :: dualNNF atom :: side)
  | ax2Subst (side : List NNFForm) (x : Nat) (lit : NNFForm) (s t : Term)
      (hlit : isLiteralNNF lit = true) :
      RWProof (.neq s t :: dualNNF (substNNF x s lit) :: substNNF x t lit :: side)
  | ia (side : List NNFForm) (x U : Nat) :
      RWProof (inductionForm x U :: side)
  | ca (side : List NNFForm) (x : Nat) (matrix : Form) (U : Nat)
      (harith : isArithmetic matrix = true)
      (hU_fresh : U ∉ allSetVars matrix) :
      RWProof (nnf (compForm x matrix U) .pos :: side)
  | reflex (side : List NNFForm) (t : Term) :
      RWProof (.eq t t :: side)
  | addzero (side : List NNFForm) (x : Nat) :
      RWProof (.eq (.add (.var x) .zero) (.var x) :: side)
  | addsucc (side : List NNFForm) (x y : Nat) :
      RWProof (.eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y))) :: side)
  | mulzero (side : List NNFForm) (x : Nat) :
      RWProof (.eq (.mul (.var x) .zero) .zero :: side)
  | mulsucc (side : List NNFForm) (x y : Nat) :
      RWProof (.eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x)) :: side)
  | succinj (side : List NNFForm) (x y : Nat) :
      RWProof (.neq (.succ (.var x)) (.succ (.var y)) :: .eq (.var x) (.var y) :: side)
  | succnonzero (side : List NNFForm) (x : Nat) :
      RWProof (.neq (.succ (.var x)) .zero :: side)
  | or0 (side : List NNFForm) (a b : NNFForm) :
      RWProof (a :: side) → RWProof (.or a b :: side)
  | or1 (side : List NNFForm) (a b : NNFForm) :
      RWProof (b :: side) → RWProof (.or a b :: side)
  | and (side : List NNFForm) (a b : NNFForm) :
      RWProof (a :: side) → RWProof (b :: side) → RWProof (.and a b :: side)
  | allNum (side : List NNFForm) (x : Nat) (body : NNFForm) (eigen : Nat)
      (hfree : freeForTermNNF x (.var eigen) body = true)
      (he_side : ∀ q ∈ side, eigen ∉ freeVarsNNF q)
      (he_f : eigen ∉ freeVarsNNF (.all x body)) :
      RWProof (substNNF x (.var eigen) body :: side) →
      RWProof (.all x body :: side)
  | allSet (side : List NNFForm) (X : Nat) (body : NNFForm) (eigen : Nat)
      (hfree : freeForSetNNF X eigen body = true)
      (he_side : ∀ q ∈ side, eigen ∉ freeSetVarsNNF q)
      (he_f : eigen ∉ freeSetVarsNNF (.allSet X body)) :
      RWProof (substSetNNF X eigen body :: side) →
      RWProof (.allSet X body :: side)
  | exNum (side : List NNFForm) (x : Nat) (body : NNFForm) (t : Term)
      (hfree : freeForTermNNF x t body = true) :
      RWProof (substNNF x t body :: side) →
      RWProof (.ex x body :: side)
  | exSet (side : List NNFForm) (X : Nat) (body : NNFForm) (Y : Nat)
      (hfree : freeForSetNNF X Y body = true) :
      RWProof (substSetNNF X Y body :: side) →
      RWProof (.exSet X body :: side)
  | cut (side : List NNFForm) (f : NNFForm) :
      RWProof (f :: side) → RWProof (dualNNF f :: side) → RWProof side
  | wk {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) :
      RWProof Γ → RWProof Δ
  | bi (side : List NNFForm)
      (x Y Z y : Nat) (relation : Form) (B : NNFForm) (a U b V wfSet : Nat)
      -- Distinctness of the 4 number variables (x, y, a, b)
      (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b)
      (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
      -- Distinctness of the 5 set variables (Y, Z, U, V, wfSet)
      (hYZ : Y ≠ Z) (hYU : Y ≠ U) (hYV : Y ≠ V) (hYW : Y ≠ wfSet)
      (hZU : Z ≠ U) (hZV : Z ≠ V) (hZW : Z ≠ wfSet)
      (hUV : U ≠ V) (hUW : U ≠ wfSet) (hVW : V ≠ wfSet)
      -- Arithmeticity
      (hrel_arith : isArithmetic relation = true)
      (hB_arith : isArithmeticNNF B = true)
      -- Predecessor non-capture & eigenvariable freshness
      (hy_B : y ∉ freeVarsNNF B)
      (ha_side : ∀ q ∈ side, a ∉ freeVarsNNF q)
      (hU_side : ∀ q ∈ side, U ∉ freeSetVarsNNF q)
      (ha_B : a ∉ freeVarsNNF B)
      (hU_B : U ∉ freeSetVarsNNF B)
      -- Relation parameter non-interference
      (ha_rel : a ∉ freeVars relation)
      (hY_rel : Y ∉ freeSetVars relation)
      (hZ_rel : Z ∉ freeSetVars relation)
      (hU_rel : U ∉ freeSetVars relation)
      (hW_rel : wfSet ∉ freeSetVars relation)
      -- Capture-avoidance of the BI substitutions
      (hfree_rel_a : freeForTerm x (.var a) relation = true)
      (hfree_B_y : freeForTermNNF x (.var y) B = true)
      (hfree_B_a : freeForTermNNF x (.var a) B = true)
      (hfree_B_b : freeForTermNNF x (.var b) B = true)
      (hfree_B_aU : freeForSetNNF Y U (substNNF x (.var a) B) = true)
      (hfree_B_bV : freeForSetNNF Y V (substNNF x (.var b) B) = true) :
      RWProof (biWF x y wfSet relation :: side) →
      RWProof (biCounter x Y Z y a relation B :: biValue x Y Z a U B :: side) →
      RWProof (biValue x Y Z b V B :: side)

/-! ### Exact `rwLen` and `checkDomain` (`tree3_rw_bar.py` & `tree3_a2_natural_domain.py`) -/

def groupWidth (ws : List Nat) : Nat :=
  2 + (ws.length - 1) + ws.foldl (· + ·) 0

def seqWidth (Γ : List NNFForm) : Nat :=
  groupWidth (Γ.map nnfLen)

/-- Exact unshared ASCII length matching `tree3_rw_bar.Proof.counted_replay`. -/
def rwLen : {Γ : List NNFForm} → RWProof Γ → Nat
  | _, .ax1 side atom _ =>
      let res := atom :: dualNNF atom :: side
      "Ax1".length + seqWidth side + groupWidth [nnfLen atom] + seqWidth res + 2
  | _, .ax2Subst side x lit s t _ =>
      let res := .neq s t :: dualNNF (substNNF x s lit) :: substNNF x t lit :: side
      "Ax2Subst".length + seqWidth side
        + groupWidth [x + 2, nnfLen lit, termLen s, termLen t] + seqWidth res + 2
  | _, .ia side x U =>
      let res := inductionForm x U :: side
      "IA".length + seqWidth side + groupWidth [x + 2, U + 2] + seqWidth res + 2
  | _, .ca side x m U _ _ =>
      let res := nnf (compForm x m U) .pos :: side
      "CA".length + seqWidth side + groupWidth [x + 2, asciiLen m, U + 2] + seqWidth res + 2
  | _, .reflex side t =>
      let res := NNFForm.eq t t :: side
      "Reflex".length + seqWidth side + groupWidth [termLen t] + seqWidth res + 2
  | _, .addzero side x =>
      let res := NNFForm.eq (.add (.var x) .zero) (.var x) :: side
      "addzero".length + seqWidth side + groupWidth [x + 2] + seqWidth res + 2
  | _, .addsucc side x y =>
      let res := NNFForm.eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y))) :: side
      "addsucc".length + seqWidth side + groupWidth [x + 2, y + 2] + seqWidth res + 2
  | _, .mulzero side x =>
      let res := NNFForm.eq (.mul (.var x) .zero) .zero :: side
      "mulzero".length + seqWidth side + groupWidth [x + 2] + seqWidth res + 2
  | _, .mulsucc side x y =>
      let res := NNFForm.eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x)) :: side
      "mulsucc".length + seqWidth side + groupWidth [x + 2, y + 2] + seqWidth res + 2
  | _, .succinj side x y =>
      let res := NNFForm.neq (.succ (.var x)) (.succ (.var y)) :: NNFForm.eq (.var x) (.var y) :: side
      "succinj".length + seqWidth side + groupWidth [x + 2, y + 2] + seqWidth res + 2
  | _, .succnonzero side x =>
      let res := NNFForm.neq (.succ (.var x)) .zero :: side
      "succnonzero".length + seqWidth side + groupWidth [x + 2] + seqWidth res + 2
  | _, .or0 side a b p =>
      let res := NNFForm.or a b :: side
      "Or0".length + seqWidth side + groupWidth [nnfLen (.or a b)] + seqWidth res + 2 + rwLen p
  | _, .or1 side a b p =>
      let res := NNFForm.or a b :: side
      "Or1".length + seqWidth side + groupWidth [nnfLen (.or a b)] + seqWidth res + 2 + rwLen p
  | _, .and side a b p1 p2 =>
      let res := NNFForm.and a b :: side
      "And".length + seqWidth side + groupWidth [nnfLen (.and a b)] + seqWidth res + 3 + rwLen p1 + rwLen p2
  | _, .allNum side x body e _ _ _ p =>
      let res := NNFForm.all x body :: side
      "All".length + seqWidth side + groupWidth [nnfLen (.all x body), e + 2] + seqWidth res + 2 + rwLen p
  | _, .allSet side X body E _ _ _ p =>
      let res := NNFForm.allSet X body :: side
      "All".length + seqWidth side + groupWidth [nnfLen (.allSet X body), E + 2] + seqWidth res + 2 + rwLen p
  | _, .exNum side x body t _ p =>
      let res := NNFForm.ex x body :: side
      "Exists".length + seqWidth side + groupWidth [nnfLen (.ex x body), termLen t] + seqWidth res + 2 + rwLen p
  | _, .exSet side X body Y _ p =>
      let res := NNFForm.exSet X body :: side
      "Exists".length + seqWidth side + groupWidth [nnfLen (.exSet X body), Y + 2] + seqWidth res + 2 + rwLen p
  | _, .cut side f p1 p2 =>
      "Cut".length + seqWidth side + groupWidth [nnfLen f] + seqWidth side + 3 + rwLen p1 + rwLen p2
  | _, .wk _ p =>
      rwLen p
  | _, .bi side x Y Z y rel B a U b V wfSet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 =>
      let res := biValue x Y Z b V B :: side
      let dataW := groupWidth [x + 2, Y + 2, Z + 2, y + 2, asciiLen rel, nnfLen B, a + 2, U + 2, b + 2, V + 2, wfSet + 2]
      "BI".length + seqWidth side + dataW + seqWidth res + 3 + rwLen p1 + rwLen p2

/-- No-binder-shadowing check (`check_closed` discipline on NNF formulas). -/
def noShadowingNNF (numScope setScope : List Nat) : NNFForm → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .mem _ _ => true
  | .nmem _ _ => true
  | .and f1 f2 => noShadowingNNF numScope setScope f1 && noShadowingNNF numScope setScope f2
  | .or f1 f2 => noShadowingNNF numScope setScope f1 && noShadowingNNF numScope setScope f2
  | .all x f => !(x ∈ numScope) && noShadowingNNF (x :: numScope) setScope f
  | .ex x f => !(x ∈ numScope) && noShadowingNNF (x :: numScope) setScope f
  | .allSet X f => !(X ∈ setScope) && noShadowingNNF numScope (X :: setScope) f
  | .exSet X f => !(X ∈ setScope) && noShadowingNNF numScope (X :: setScope) f

def noShadowSeq (Γ : List NNFForm) : Prop :=
  ∀ f ∈ Γ, noShadowingNNF [] [] f = true

/-- Exact natural-order BI domain predicate (`tree3_a2_natural_domain.check_domain`)
    plus binder-shadowing discipline across every sequent in the proof. -/
def checkDomain : {Γ : List NNFForm} → RWProof Γ → Prop
  | _, .ax1 side atom _ => noShadowSeq (atom :: dualNNF atom :: side)
  | _, .ax2Subst side x lit s t _ =>
      noShadowSeq (.neq s t :: dualNNF (substNNF x s lit) :: substNNF x t lit :: side)
  | _, .ia side x U => noShadowSeq (inductionForm x U :: side)
  | _, .ca side x m U _ _ => noShadowSeq (nnf (compForm x m U) .pos :: side)
  | _, .reflex side t => noShadowSeq (.eq t t :: side)
  | _, .addzero side x => noShadowSeq (.eq (.add (.var x) .zero) (.var x) :: side)
  | _, .addsucc side x y =>
      noShadowSeq (.eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y))) :: side)
  | _, .mulzero side x => noShadowSeq (.eq (.mul (.var x) .zero) .zero :: side)
  | _, .mulsucc side x y =>
      noShadowSeq (.eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x)) :: side)
  | _, .succinj side x y =>
      noShadowSeq (.neq (.succ (.var x)) (.succ (.var y)) :: .eq (.var x) (.var y) :: side)
  | _, .succnonzero side x => noShadowSeq (.neq (.succ (.var x)) .zero :: side)
  | _, .or0 side a b p => noShadowSeq (.or a b :: side) ∧ checkDomain p
  | _, .or1 side a b p => noShadowSeq (.or a b :: side) ∧ checkDomain p
  | _, .and side a b p1 p2 => noShadowSeq (.and a b :: side) ∧ checkDomain p1 ∧ checkDomain p2
  | _, .allNum side x body _ _ _ _ p => noShadowSeq (.all x body :: side) ∧ checkDomain p
  | _, .allSet side X body _ _ _ _ p => noShadowSeq (.allSet X body :: side) ∧ checkDomain p
  | _, .exNum side x body _ _ p => noShadowSeq (.ex x body :: side) ∧ checkDomain p
  | _, .exSet side X body _ _ p => noShadowSeq (.exSet X body :: side) ∧ checkDomain p
  | _, .cut side _ p1 p2 => noShadowSeq side ∧ checkDomain p1 ∧ checkDomain p2
  | _, .wk (Δ := Δ) _ p => noShadowSeq Δ ∧ checkDomain p
  | _, .bi side x Y Z y rel B _ _ b V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p1 p2 =>
      noShadowSeq (biValue x Y Z b V B :: side) ∧
      naturalRelation rel y x = true ∧
      y ∉ freeVarsNNF B ∧
      checkDomain p1 ∧ checkDomain p2

/-! ### Standard-Model Soundness of `RWProof` in `(ℕ, 𝒫(ℕ))` -/

theorem rwProof_sound_sequent {Γ : List NNFForm} (p : RWProof Γ) :
    ∀ env : Env, holdsSequent env Γ := by
  induction p with
  | ax1 side atom _ =>
    intro env
    cases Classical.em (holdsNNF env atom) with
    | inl h => exact ⟨atom, by simp, h⟩
    | inr h => exact ⟨dualNNF atom, by simp, (holdsNNF_dual_iff env atom).mpr h⟩
  | ax2Subst side x lit s t hlit =>
    intro env
    cases Classical.em (evalTerm env.1 s = evalTerm env.1 t) with
    | inr hne =>
      exact ⟨.neq s t, by simp, hne⟩
    | inl heq =>
      have hfree_s : freeForTermNNF x s lit = true := by
        cases lit <;> simp [isLiteralNNF] at hlit <;> rfl
      have hfree_t : freeForTermNNF x t lit = true := by
        cases lit <;> simp [isLiteralNNF] at hlit <;> rfl
      cases Classical.em (holdsNNF env (substNNF x s lit)) with
      | inr hns =>
        exact ⟨dualNNF (substNNF x s lit), by simp, (holdsNNF_dual_iff env _).mpr hns⟩
      | inl hs =>
        refine ⟨substNNF x t lit, by simp, ?_⟩
        rw [holdsNNF_substNNF hfree_s] at hs
        rw [holdsNNF_substNNF hfree_t, ← heq]
        exact hs
  | ia side x U =>
    intro env
    refine ⟨inductionForm x U, by simp, ?_⟩
    rw [inductionForm, holdsNNF_nnf_iff]
    intro S ⟨hbase, hstep⟩ n
    simp only [holds, evalTerm, envUpdateSet, envUpdateNum, updateSet, updateNum, ↓reduceIte] at hbase hstep ⊢
    induction n with
    | zero => exact hbase
    | succ k ih => exact hstep k ih
  | ca side x matrix U harith hU_fresh =>
    intro env
    refine ⟨nnf (compForm x matrix U) .pos, by simp, ?_⟩
    rw [holdsNNF_nnf_iff]
    refine ⟨fun n => holds (envUpdateNum env x n) matrix, ?_⟩
    intro n
    have hU_not_free : U ∉ freeSetVars matrix :=
      fun hmem => hU_fresh (freeSetVars_subset_allSetVars hmem)
    have hiff : holds (envUpdateNum (envUpdateSet env U (fun n => holds (envUpdateNum env x n) matrix)) x n) matrix ↔
                holds (envUpdateNum env x n) matrix :=
      holds_updateSet_not_mem (env := envUpdateNum env x n) hU_not_free
    simp only [holds, evalTerm, envUpdateNum, envUpdateSet, updateNum, updateSet, ↓reduceIte]
    exact ⟨fun hm => hiff.mp hm, fun hm => hiff.mpr hm⟩
  | reflex side t =>
    intro env
    exact ⟨.eq t t, by simp, rfl⟩
  | addzero side x =>
    intro env
    exact ⟨.eq (.add (.var x) .zero) (.var x), by simp, by simp [holdsNNF, evalTerm]⟩
  | addsucc side x y =>
    intro env
    exact ⟨.eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y))), by simp,
      by simp [holdsNNF, evalTerm]; omega⟩
  | mulzero side x =>
    intro env
    exact ⟨.eq (.mul (.var x) .zero) .zero, by simp, by simp [holdsNNF, evalTerm]⟩
  | mulsucc side x y =>
    intro env
    exact ⟨.eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x)), by simp,
      by simp [holdsNNF, evalTerm, Nat.mul_succ]⟩
  | succinj side x y =>
    intro env
    cases Classical.em (env.1 x = env.1 y) with
    | inl h => exact ⟨.eq (.var x) (.var y), by simp, h⟩
    | inr h =>
      refine ⟨.neq (.succ (.var x)) (.succ (.var y)), by simp, ?_⟩
      simp [holdsNNF, evalTerm]
      omega
  | succnonzero side x =>
    intro env
    refine ⟨.neq (.succ (.var x)) .zero, by simp, ?_⟩
    simp [holdsNNF, evalTerm]
  | or0 side a b _ ih =>
    intro env
    rcases ih env with ⟨g, hg, hhold⟩
    simp only [List.mem_cons] at hg
    cases hg with
    | inl hga => rw [hga] at hhold; exact ⟨.or a b, by simp, Or.inl hhold⟩
    | inr hgs => exact ⟨g, by simp [hgs], hhold⟩
  | or1 side a b _ ih =>
    intro env
    rcases ih env with ⟨g, hg, hhold⟩
    simp only [List.mem_cons] at hg
    cases hg with
    | inl hgb => rw [hgb] at hhold; exact ⟨.or a b, by simp, Or.inr hhold⟩
    | inr hgs => exact ⟨g, by simp [hgs], hhold⟩
  | and side a b _ _ ih1 ih2 =>
    intro env
    rcases ih1 env with ⟨g1, hg1, h1⟩
    simp only [List.mem_cons] at hg1
    cases hg1 with
    | inr hgs => exact ⟨g1, by simp [hgs], h1⟩
    | inl hg1a =>
      rw [hg1a] at h1
      rcases ih2 env with ⟨g2, hg2, h2⟩
      simp only [List.mem_cons] at hg2
      cases hg2 with
      | inr hgs => exact ⟨g2, by simp [hgs], h2⟩
      | inl hg2b =>
        rw [hg2b] at h2
        exact ⟨.and a b, by simp, ⟨h1, h2⟩⟩
  | allNum side x body eigen hfree he_side he_f _ ih =>
    intro env
    cases Classical.em (holdsSequent env side) with
    | inl hside =>
      rcases hside with ⟨g, hg, hhold⟩
      exact ⟨g, by simp [hg], hhold⟩
    | inr hnside =>
      refine ⟨.all x body, by simp, ?_⟩
      intro n
      rcases ih (envUpdateNum env eigen n) with ⟨g, hg, hhold⟩
      simp only [List.mem_cons] at hg
      cases hg with
      | inr hgs =>
        exfalso
        apply hnside
        exact ⟨g, hgs, (holdsNNF_updateNum_not_mem (he_side g hgs)).mp hhold⟩
      | inl hgsub =>
        subst hgsub
        rw [holdsNNF_substNNF hfree] at hhold
        simp only [envUpdateNum, evalTerm, updateNum, ↓reduceIte] at hhold
        by_cases hex : eigen = x
        · subst hex
          rw [updateNum_same] at hhold
          exact hhold
        · have he_body : eigen ∉ freeVarsNNF body := by
            intro hmem
            apply he_f
            simp [freeVarsNNF]
            exact ⟨hmem, hex⟩
          rw [updateNum_comm _ hex] at hhold
          exact (holdsNNF_updateNum_not_mem (env := envUpdateNum env x n) he_body).mp hhold
  | allSet side X body eigen hfree he_side he_f _ ih =>
    intro env
    cases Classical.em (holdsSequent env side) with
    | inl hside =>
      rcases hside with ⟨g, hg, hhold⟩
      exact ⟨g, by simp [hg], hhold⟩
    | inr hnside =>
      refine ⟨.allSet X body, by simp, ?_⟩
      intro S
      rcases ih (envUpdateSet env eigen S) with ⟨g, hg, hhold⟩
      simp only [List.mem_cons] at hg
      cases hg with
      | inr hgs =>
        exfalso
        apply hnside
        exact ⟨g, hgs, (holdsNNF_updateSet_not_mem (he_side g hgs)).mp hhold⟩
      | inl hgsub =>
        subst hgsub
        rw [holdsNNF_substSetNNF hfree] at hhold
        simp only [envUpdateSet, updateSet, ↓reduceIte] at hhold
        by_cases heX : eigen = X
        · subst heX
          rw [updateSet_same] at hhold
          exact hhold
        · have he_body : eigen ∉ freeSetVarsNNF body := by
            intro hmem
            apply he_f
            simp [freeSetVarsNNF]
            exact ⟨hmem, heX⟩
          rw [updateSet_comm _ heX] at hhold
          exact (holdsNNF_updateSet_not_mem (env := envUpdateSet env X S) he_body).mp hhold
  | exNum side x body t hfree _ ih =>
    intro env
    rcases ih env with ⟨g, hg, hhold⟩
    simp only [List.mem_cons] at hg
    cases hg with
    | inr hgs => exact ⟨g, by simp [hgs], hhold⟩
    | inl hgsub =>
      subst hgsub
      exact ⟨.ex x body, by simp, ⟨evalTerm env.1 t, (holdsNNF_substNNF hfree).mp hhold⟩⟩
  | exSet side X body Y hfree _ ih =>
    intro env
    rcases ih env with ⟨g, hg, hhold⟩
    simp only [List.mem_cons] at hg
    cases hg with
    | inr hgs => exact ⟨g, by simp [hgs], hhold⟩
    | inl hgsub =>
      subst hgsub
      exact ⟨.exSet X body, by simp, ⟨env.2 Y, (holdsNNF_substSetNNF hfree).mp hhold⟩⟩
  | cut side f _ _ ih1 ih2 =>
    intro env
    rcases ih1 env with ⟨g1, hg1, h1⟩
    simp only [List.mem_cons] at hg1
    cases hg1 with
    | inr hgs => exact ⟨g1, hgs, h1⟩
    | inl hg1f =>
      rw [hg1f] at h1
      rcases ih2 env with ⟨g2, hg2, h2⟩
      simp only [List.mem_cons] at hg2
      cases hg2 with
      | inr hgs => exact ⟨g2, hgs, h2⟩
      | inl hg2nf =>
        rw [hg2nf] at h2
        exact False.elim ((holdsNNF_dual_iff env f).mp h2 h1)
  | wk hsub _ ih =>
    intro env
    rcases ih env with ⟨g, hg, hhold⟩
    exact ⟨g, hsub g hg, hhold⟩
  | bi side x Y Z y relation B a U b V wfSet
      hxy hxa hxb hya hyb hab hYZ hYU hYV hYW hZU hZV hZW hUV hUW hVW
      _ _ hy_B ha_side hU_side ha_B hU_B ha_rel hY_rel hZ_rel hU_rel hW_rel
      hfree_rel_a hfree_B_y hfree_B_a hfree_B_b hfree_B_aU hfree_B_bV _ _ ih_wf ih_step =>
    intro env
    cases Classical.em (holdsSequent env side) with
    | inl hside =>
      rcases hside with ⟨g, hg, hhold⟩
      exact ⟨g, by simp [hg], hhold⟩
    | inr hnside =>
      -- Premise 1 yields semantic well-foundedness of `relation` in `env`.
      have hwf : holdsNNF env (biWF x y wfSet relation) := by
        rcases ih_wf env with ⟨g, hg, hhold⟩
        simp only [List.mem_cons] at hg
        cases hg with
        | inl h => subst h; exact hhold
        | inr hgs => exact False.elim (hnside ⟨g, hgs, hhold⟩)
      rw [biWF, holdsNNF_nnf_iff] at hwf
      -- Define the target Π¹₂ property W(n) := ∀ S, ∃ T, B(n, S, T).
      let W : Nat → Prop :=
        fun n => ∀ S : Nat → Prop, ∃ T : Nat → Prop,
          holdsNNF (envUpdateSet (envUpdateSet (envUpdateNum env x n) Y S) Z T) B
      -- Establish progress of W along `relation`.
      have hW_prog :
          ∀ n : Nat,
            (∀ m : Nat,
              holds (envUpdateNum (envUpdateNum (envUpdateSet env wfSet W) x n) y m) relation →
              W m) →
            W n := by
        intro n ih_m S
        let env' := envUpdateSet (envUpdateNum env a n) U S
        have hnside' : ¬ holdsSequent env' side := by
          intro ⟨g, hg, hhold⟩
          apply hnside
          refine ⟨g, hg, ?_⟩
          have h1 := (holdsNNF_updateSet_not_mem (hU_side g hg)).mp hhold
          exact (holdsNNF_updateNum_not_mem (ha_side g hg)).mp h1
        rcases ih_step env' with ⟨g, hg, hhold⟩
        simp only [List.mem_cons] at hg
        cases hg with
        | inl hg_cnt =>
          subst hg_cnt
          exfalso
          rcases hhold with ⟨m, S', hforall⟩
          -- Relate `atA` to `relation` at `(x := n, y := m)`.
          have hrel_mn : holds (envUpdateNum (envUpdateNum (envUpdateSet env wfSet W) x n) y m) relation := by
            have h0 := (hforall (env.2 Z)).1
            rw [holdsNNF_nnf_iff, holds_substForm hfree_rel_a] at h0
            refine (holds_coincide ?_ ?_).mp h0
            · intro z hz
              have hza : z ≠ a := fun heq => ha_rel (heq ▸ hz)
              by_cases hzy : z = y
              · subst hzy
                simp [env', envUpdateSet, envUpdateNum, evalTerm, updateNum, hxy.symm, hya.symm]
              · by_cases hzx : z = x
                · subst hzx
                  simp [env', envUpdateSet, envUpdateNum, evalTerm, updateNum, hxy, hya.symm]
                · simp [env', envUpdateSet, envUpdateNum, evalTerm, updateNum, hzx, hzy, hza]
            · intro Q hQ k
              have hQY : Q ≠ Y := fun heq => hY_rel (heq ▸ hQ)
              have hQZ : Q ≠ Z := fun heq => hZ_rel (heq ▸ hQ)
              have hQU : Q ≠ U := fun heq => hU_rel (heq ▸ hQ)
              have hQW : Q ≠ wfSet := fun heq => hW_rel (heq ▸ hQ)
              simp [env', envUpdateSet, envUpdateNum, updateSet, hQY, hQZ, hQU, hQW]
          -- By IH on `m`, `W m` supplies `T'` satisfying `B(m, S', T')`.
          rcases ih_m m hrel_mn S' with ⟨T', hB_m⟩
          have hnotB := (holdsNNF_dual_iff _ _).mp (hforall T').2
          apply hnotB
          rw [holdsNNF_substNNF hfree_B_y]
          refine (holdsNNF_coincide ?_ ?_).mp hB_m
          · intro z hz
            have hza : z ≠ a := fun heq => ha_B (heq ▸ hz)
            have hzy : z ≠ y := fun heq => hy_B (heq ▸ hz)
            by_cases hzx : z = x
            · subst hzx
              simp [env', envUpdateSet, envUpdateNum, evalTerm, updateNum]
            · simp [env', envUpdateSet, envUpdateNum, evalTerm, updateNum, hzx, hzy, hza]
          · intro Q hQ k
            have hQU : Q ≠ U := fun heq => hU_B (heq ▸ hQ)
            by_cases hQZ : Q = Z
            · subst hQZ; simp [env', envUpdateSet, envUpdateNum, updateSet]
            · by_cases hQY : Q = Y
              · subst hQY; simp [env', envUpdateSet, envUpdateNum, updateSet, hQZ]
              · simp [env', envUpdateSet, envUpdateNum, updateSet, hQZ, hQY, hQU]
        | inr hg2 =>
          cases hg2 with
          | inr hgs => exact False.elim (hnside' ⟨g, hgs, hhold⟩)
          | inl hg_val =>
            subst hg_val
            rcases hhold with ⟨T, hBT⟩
            refine ⟨T, ?_⟩
            rw [holdsNNF_substSetNNF hfree_B_aU, holdsNNF_substNNF hfree_B_a] at hBT
            refine (holdsNNF_coincide ?_ ?_).mp hBT
            · intro z hz
              have hza : z ≠ a := fun heq => ha_B (heq ▸ hz)
              by_cases hzx : z = x
              · subst hzx
                simp [env', envUpdateSet, envUpdateNum, evalTerm, updateNum]
              · simp [env', envUpdateSet, envUpdateNum, evalTerm, updateNum, hzx, hza]
            · intro Q hQ k
              have hQU : Q ≠ U := fun heq => hU_B (heq ▸ hQ)
              by_cases hQZ : Q = Z
              · subst hQZ
                simp [env', envUpdateSet, envUpdateNum, updateSet, hYZ.symm]
              · by_cases hQY : Q = Y
                · subst hQY
                  simp [env', envUpdateSet, envUpdateNum, updateSet, hYZ, hZU.symm]
                · simp [env', envUpdateSet, envUpdateNum, updateSet, hQZ, hQY, hQU]
      -- Apply well-foundedness `hwf` to `W`!
      have hallW : ∀ n : Nat, W n := by
        have hres := hwf W (by
          intro n hprev
          simp only [holds, evalTerm, envUpdateSet, envUpdateNum, updateSet, updateNum, ↓reduceIte] at hprev ⊢
          exact hW_prog n hprev)
        intro n
        have hn := hres n
        simp only [holds, evalTerm, envUpdateSet, envUpdateNum, updateSet, updateNum, ↓reduceIte] at hn
        exact hn
      -- Instantiate at `n := env.1 b`, `S := env.2 V` to obtain `biValue x Y Z b V B`.
      rcases hallW (env.1 b) (env.2 V) with ⟨T, hBT⟩
      refine ⟨biValue x Y Z b V B, by simp, ⟨T, ?_⟩⟩
      rw [holdsNNF_substSetNNF hfree_B_bV, holdsNNF_substNNF hfree_B_b]
      refine (holdsNNF_coincide ?_ ?_).mp hBT
      · intro z _
        by_cases hzx : z = x
        · subst hzx
          simp [envUpdateSet, envUpdateNum, evalTerm, updateNum]
        · simp [envUpdateSet, envUpdateNum, evalTerm, updateNum, hzx]
      · intro Q _ k
        by_cases hQZ : Q = Z
        · subst hQZ
          simp [envUpdateSet, envUpdateNum, updateSet, hYZ.symm]
        · by_cases hQY : Q = Y
          · subst hQY
            simp [envUpdateSet, envUpdateNum, updateSet, hYZ, hZV.symm]
          · simp [envUpdateSet, envUpdateNum, updateSet, hQZ, hQY]

/-- Main standard-model soundness theorem for closed `RWProof` derivations of `[nnf f .pos]`. -/
theorem rwProof_sound {f : Form} (p : RWProof [nnf f .pos]) :
    ∀ env : Env, holds env f := by
  intro env
  rcases rwProof_sound_sequent p env with ⟨g, hg, hhold⟩
  simp only [List.mem_singleton] at hg
  subst hg
  exact (holdsNNF_nnf_iff env f).mp hhold

end ProtocolC.TargetCalculus
