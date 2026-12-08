/-
  Protocol C — Agent PC-3c: Verified End-to-End Compilation from
  `ProtocolC.TargetCalculus.RWProof` (`PC-2`) into `ProtocolC.A2ControlledDescent.ClosedH0`
  and Buchholz Controlled-Descent Witness Extraction (`H0 → H1 → H2`).

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.TargetCalculus` +
  `ProtocolC.TargetIFormula` + `ProtocolC.A2ControlledDescent` ONLY —
  ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms).
-/
import ProtocolC.TargetCalculus
import ProtocolC.TargetIFormula
import ProtocolC.A2ControlledDescent

namespace ProtocolC.RWToClosedH0

open ProtocolC.A2ControlledDescent

abbrev TC_Term     := ProtocolC.TargetCalculus.Term
abbrev TC_Form     := ProtocolC.TargetCalculus.Form
abbrev TC_NNFForm  := ProtocolC.TargetCalculus.NNFForm
abbrev TC_Polarity := ProtocolC.TargetCalculus.Polarity
abbrev TC_Env      := ProtocolC.TargetCalculus.Env
abbrev TC_RWProof  := ProtocolC.TargetCalculus.RWProof

/-! ## Section 1: Term-Evaluation Equivalence (`TermEquiv`) & `ClosedH0` Lifting -/

/-- Evaluate a `CTerm` under an arbitrary number-variable assignment `ρ`. -/
def evalCTerm (ρ : Nat → Nat) : CTerm → Nat
  | .num n   => n
  | .var x   => ρ x
  | .succ t  => evalCTerm ρ t + 1
  | .add a b => evalCTerm ρ a + evalCTerm ρ b
  | .mul a b => evalCTerm ρ a * evalCTerm ρ b

theorem evalCTerm_zero_eq (t : CTerm) : evalCTerm (fun _ => 0) t = evalTerm t := by
  induction t with
  | num _ => rfl
  | var _ => rfl
  | succ _ ih => simp [evalCTerm, evalTerm, ih]
  | add _ _ ih1 ih2 => simp [evalCTerm, evalTerm, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [evalCTerm, evalTerm, ih1, ih2]

theorem evalCTerm_substTerm (ρ : Nat → Nat) (x k : Nat) (t : CTerm) :
    evalCTerm ρ (substTerm x k t) = evalCTerm (fun y => if y = x then k else ρ y) t := by
  induction t with
  | num _ => rfl
  | var y =>
    by_cases h : y = x
    · subst h; simp [substTerm, evalCTerm]
    · have hne : (y == x) = false := beq_false_of_ne h
      simp [substTerm, hne, evalCTerm, h]
  | succ _ ih => simp [substTerm, evalCTerm, ih]
  | add _ _ ih1 ih2 => simp [substTerm, evalCTerm, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [substTerm, evalCTerm, ih1, ih2]

/-- Two `CTerm`s are evaluation-equivalent if they evaluate identically under every assignment `ρ`. -/
def CTermEquiv (s t : CTerm) : Prop :=
  ∀ ρ : Nat → Nat, evalCTerm ρ s = evalCTerm ρ t

theorem ctermEquiv_refl (s : CTerm) : CTermEquiv s s := fun _ => rfl
theorem ctermEquiv_symm {s t : CTerm} (h : CTermEquiv s t) : CTermEquiv t s := fun ρ => (h ρ).symm
theorem ctermEquiv_trans {r s t : CTerm} (h1 : CTermEquiv r s) (h2 : CTermEquiv s t) :
    CTermEquiv r t := fun ρ => (h1 ρ).trans (h2 ρ)

theorem ctermEquiv_evalTerm {s t : CTerm} (h : CTermEquiv s t) : evalTerm s = evalTerm t := by
  rw [← evalCTerm_zero_eq, ← evalCTerm_zero_eq]; exact h (fun _ => 0)

theorem ctermEquiv_substTerm (x k : Nat) {s t : CTerm} (h : CTermEquiv s t) :
    CTermEquiv (substTerm x k s) (substTerm x k t) := by
  intro ρ
  rw [evalCTerm_substTerm, evalCTerm_substTerm]
  exact h _

/- Structural formula equivalence modulo `CTermEquiv` at atomic term positions. -/
mutual
  def SetRefEquiv : SetRef → SetRef → Prop
    | .var X,    .var Y    => X = Y
    | .pred x φ, .pred y ψ => x = y ∧ TermEquiv φ ψ
    | _,         _         => False

  def TermEquiv : CForm → CForm → Prop
    | .eq s1 t1,    .eq s2 t2    => CTermEquiv s1 s2 ∧ CTermEquiv t1 t2
    | .neq s1 t1,   .neq s2 t2   => CTermEquiv s1 s2 ∧ CTermEquiv t1 t2
    | .mem t1 r1,   .mem t2 r2   => CTermEquiv t1 t2 ∧ SetRefEquiv r1 r2
    | .nmem t1 r1,  .nmem t2 r2  => CTermEquiv t1 t2 ∧ SetRefEquiv r1 r2
    | .conj a1 b1,  .conj a2 b2  => TermEquiv a1 a2 ∧ TermEquiv b1 b2
    | .disj a1 b1,  .disj a2 b2  => TermEquiv a1 a2 ∧ TermEquiv b1 b2
    | .allNum x f1, .allNum y f2 => x = y ∧ TermEquiv f1 f2
    | .exNum x f1,  .exNum y f2  => x = y ∧ TermEquiv f1 f2
    | .allSet X f1, .allSet Y f2 => X = Y ∧ TermEquiv f1 f2
    | .exSet X f1,  .exSet Y f2  => X = Y ∧ TermEquiv f1 f2
    | _,            _            => False
end

mutual
  theorem setRefEquiv_refl : ∀ r : SetRef, SetRefEquiv r r
    | .var _    => rfl
    | .pred _ φ => ⟨rfl, termEquiv_refl φ⟩

  theorem termEquiv_refl : ∀ f : CForm, TermEquiv f f
    | .eq s t     => ⟨ctermEquiv_refl s, ctermEquiv_refl t⟩
    | .neq s t    => ⟨ctermEquiv_refl s, ctermEquiv_refl t⟩
    | .mem t r    => ⟨ctermEquiv_refl t, setRefEquiv_refl r⟩
    | .nmem t r   => ⟨ctermEquiv_refl t, setRefEquiv_refl r⟩
    | .conj a b   => ⟨termEquiv_refl a, termEquiv_refl b⟩
    | .disj a b   => ⟨termEquiv_refl a, termEquiv_refl b⟩
    | .allNum _ f => ⟨rfl, termEquiv_refl f⟩
    | .exNum _ f  => ⟨rfl, termEquiv_refl f⟩
    | .allSet _ f => ⟨rfl, termEquiv_refl f⟩
    | .exSet _ f  => ⟨rfl, termEquiv_refl f⟩
end

mutual
  theorem setRefEquiv_symm : ∀ {r1 r2 : SetRef}, SetRefEquiv r1 r2 → SetRefEquiv r2 r1
    | .var _, .var _, h => h.symm
    | .pred _ _, .pred _ _, ⟨hx, hf⟩ => ⟨hx.symm, termEquiv_symm hf⟩
    | .var _, .pred _ _, h => False.elim h
    | .pred _ _, .var _, h => False.elim h

  theorem termEquiv_symm : ∀ {f1 f2 : CForm}, TermEquiv f1 f2 → TermEquiv f2 f1
    | .eq _ _, .eq _ _, ⟨h1, h2⟩ => ⟨ctermEquiv_symm h1, ctermEquiv_symm h2⟩
    | .neq _ _, .neq _ _, ⟨h1, h2⟩ => ⟨ctermEquiv_symm h1, ctermEquiv_symm h2⟩
    | .mem _ _, .mem _ _, ⟨h1, h2⟩ => ⟨ctermEquiv_symm h1, setRefEquiv_symm h2⟩
    | .nmem _ _, .nmem _ _, ⟨h1, h2⟩ => ⟨ctermEquiv_symm h1, setRefEquiv_symm h2⟩
    | .conj _ _, .conj _ _, ⟨h1, h2⟩ => ⟨termEquiv_symm h1, termEquiv_symm h2⟩
    | .disj _ _, .disj _ _, ⟨h1, h2⟩ => ⟨termEquiv_symm h1, termEquiv_symm h2⟩
    | .allNum _ _, .allNum _ _, ⟨h1, h2⟩ => ⟨h1.symm, termEquiv_symm h2⟩
    | .exNum _ _, .exNum _ _, ⟨h1, h2⟩ => ⟨h1.symm, termEquiv_symm h2⟩
    | .allSet _ _, .allSet _ _, ⟨h1, h2⟩ => ⟨h1.symm, termEquiv_symm h2⟩
    | .exSet _ _, .exSet _ _, ⟨h1, h2⟩ => ⟨h1.symm, termEquiv_symm h2⟩
    | .eq _ _, .neq _ _, h | .eq _ _, .mem _ _, h | .eq _ _, .nmem _ _, h
    | .eq _ _, .conj _ _, h | .eq _ _, .disj _ _, h | .eq _ _, .allNum _ _, h
    | .eq _ _, .exNum _ _, h | .eq _ _, .allSet _ _, h | .eq _ _, .exSet _ _, h
    | .neq _ _, .eq _ _, h | .neq _ _, .mem _ _, h | .neq _ _, .nmem _ _, h
    | .neq _ _, .conj _ _, h | .neq _ _, .disj _ _, h | .neq _ _, .allNum _ _, h
    | .neq _ _, .exNum _ _, h | .neq _ _, .allSet _ _, h | .neq _ _, .exSet _ _, h
    | .mem _ _, .eq _ _, h | .mem _ _, .neq _ _, h | .mem _ _, .nmem _ _, h
    | .mem _ _, .conj _ _, h | .mem _ _, .disj _ _, h | .mem _ _, .allNum _ _, h
    | .mem _ _, .exNum _ _, h | .mem _ _, .allSet _ _, h | .mem _ _, .exSet _ _, h
    | .nmem _ _, .eq _ _, h | .nmem _ _, .neq _ _, h | .nmem _ _, .mem _ _, h
    | .nmem _ _, .conj _ _, h | .nmem _ _, .disj _ _, h | .nmem _ _, .allNum _ _, h
    | .nmem _ _, .exNum _ _, h | .nmem _ _, .allSet _ _, h | .nmem _ _, .exSet _ _, h
    | .conj _ _, .eq _ _, h | .conj _ _, .neq _ _, h | .conj _ _, .mem _ _, h
    | .conj _ _, .nmem _ _, h | .conj _ _, .disj _ _, h | .conj _ _, .allNum _ _, h
    | .conj _ _, .exNum _ _, h | .conj _ _, .allSet _ _, h | .conj _ _, .exSet _ _, h
    | .disj _ _, .eq _ _, h | .disj _ _, .neq _ _, h | .disj _ _, .mem _ _, h
    | .disj _ _, .nmem _ _, h | .disj _ _, .conj _ _, h | .disj _ _, .allNum _ _, h
    | .disj _ _, .exNum _ _, h | .disj _ _, .allSet _ _, h | .disj _ _, .exSet _ _, h
    | .allNum _ _, .eq _ _, h | .allNum _ _, .neq _ _, h | .allNum _ _, .mem _ _, h
    | .allNum _ _, .nmem _ _, h | .allNum _ _, .conj _ _, h | .allNum _ _, .disj _ _, h
    | .allNum _ _, .exNum _ _, h | .allNum _ _, .allSet _ _, h | .allNum _ _, .exSet _ _, h
    | .exNum _ _, .eq _ _, h | .exNum _ _, .neq _ _, h | .exNum _ _, .mem _ _, h
    | .exNum _ _, .nmem _ _, h | .exNum _ _, .conj _ _, h | .exNum _ _, .disj _ _, h
    | .exNum _ _, .allNum _ _, h | .exNum _ _, .allSet _ _, h | .exNum _ _, .exSet _ _, h
    | .allSet _ _, .eq _ _, h | .allSet _ _, .neq _ _, h | .allSet _ _, .mem _ _, h
    | .allSet _ _, .nmem _ _, h | .allSet _ _, .conj _ _, h | .allSet _ _, .disj _ _, h
    | .allSet _ _, .allNum _ _, h | .allSet _ _, .exNum _ _, h | .allSet _ _, .exSet _ _, h
    | .exSet _ _, .eq _ _, h | .exSet _ _, .neq _ _, h | .exSet _ _, .mem _ _, h
    | .exSet _ _, .nmem _ _, h | .exSet _ _, .conj _ _, h | .exSet _ _, .disj _ _, h
    | .exSet _ _, .allNum _ _, h | .exSet _ _, .exNum _ _, h | .exSet _ _, .allSet _ _, h =>
      False.elim h
end

mutual
  theorem setRefEquiv_trans : ∀ {r1 r2 r3 : SetRef},
      SetRefEquiv r1 r2 → SetRefEquiv r2 r3 → SetRefEquiv r1 r3
    | .var _, .var _, .var _, h1, h2 => h1.trans h2
    | .pred _ _, .pred _ _, .pred _ _, ⟨hx1, hf1⟩, ⟨hx2, hf2⟩ =>
      ⟨hx1.trans hx2, termEquiv_trans hf1 hf2⟩
    | .var _, .var _, .pred _ _, _, h2 => False.elim h2
    | .var _, .pred _ _, _, h1, _ => False.elim h1
    | .pred _ _, .var _, _, h1, _ => False.elim h1
    | .pred _ _, .pred _ _, .var _, _, h2 => False.elim h2

  theorem termEquiv_trans : ∀ {f1 f2 f3 : CForm},
      TermEquiv f1 f2 → TermEquiv f2 f3 → TermEquiv f1 f3
    | .eq _ _, f2, f3, h1, h2 => by
      cases f2 <;> simp [TermEquiv] at h1
      cases f3 <;> simp [TermEquiv] at h2
      exact ⟨ctermEquiv_trans h1.1 h2.1, ctermEquiv_trans h1.2 h2.2⟩
    | .neq _ _, f2, f3, h1, h2 => by
      cases f2 <;> simp [TermEquiv] at h1
      cases f3 <;> simp [TermEquiv] at h2
      exact ⟨ctermEquiv_trans h1.1 h2.1, ctermEquiv_trans h1.2 h2.2⟩
    | .mem _ _, f2, f3, h1, h2 => by
      cases f2 <;> simp [TermEquiv] at h1
      cases f3 <;> simp [TermEquiv] at h2
      exact ⟨ctermEquiv_trans h1.1 h2.1, setRefEquiv_trans h1.2 h2.2⟩
    | .nmem _ _, f2, f3, h1, h2 => by
      cases f2 <;> simp [TermEquiv] at h1
      cases f3 <;> simp [TermEquiv] at h2
      exact ⟨ctermEquiv_trans h1.1 h2.1, setRefEquiv_trans h1.2 h2.2⟩
    | .conj _ _, f2, f3, h1, h2 => by
      cases f2 <;> simp [TermEquiv] at h1
      cases f3 <;> simp [TermEquiv] at h2
      exact ⟨termEquiv_trans h1.1 h2.1, termEquiv_trans h1.2 h2.2⟩
    | .disj _ _, f2, f3, h1, h2 => by
      cases f2 <;> simp [TermEquiv] at h1
      cases f3 <;> simp [TermEquiv] at h2
      exact ⟨termEquiv_trans h1.1 h2.1, termEquiv_trans h1.2 h2.2⟩
    | .allNum _ _, f2, f3, h1, h2 => by
      cases f2 <;> simp [TermEquiv] at h1
      cases f3 <;> simp [TermEquiv] at h2
      exact ⟨h1.1.trans h2.1, termEquiv_trans h1.2 h2.2⟩
    | .exNum _ _, f2, f3, h1, h2 => by
      cases f2 <;> simp [TermEquiv] at h1
      cases f3 <;> simp [TermEquiv] at h2
      exact ⟨h1.1.trans h2.1, termEquiv_trans h1.2 h2.2⟩
    | .allSet _ _, f2, f3, h1, h2 => by
      cases f2 <;> simp [TermEquiv] at h1
      cases f3 <;> simp [TermEquiv] at h2
      exact ⟨h1.1.trans h2.1, termEquiv_trans h1.2 h2.2⟩
    | .exSet _ _, f2, f3, h1, h2 => by
      cases f2 <;> simp [TermEquiv] at h1
      cases f3 <;> simp [TermEquiv] at h2
      exact ⟨h1.1.trans h2.1, termEquiv_trans h1.2 h2.2⟩
end

theorem termEquiv_negC : ∀ {f1 f2 : CForm}, TermEquiv f1 f2 → TermEquiv (negC f1) (negC f2)
  | .eq _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; exact h
  | .neq _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; exact h
  | .mem _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; exact h
  | .nmem _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; exact h
  | .conj _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨termEquiv_negC h.1, termEquiv_negC h.2⟩
  | .disj _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨termEquiv_negC h.1, termEquiv_negC h.2⟩
  | .allNum _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨h.1, termEquiv_negC h.2⟩
  | .exNum _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨h.1, termEquiv_negC h.2⟩
  | .allSet _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨h.1, termEquiv_negC h.2⟩
  | .exSet _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨h.1, termEquiv_negC h.2⟩

theorem termEquiv_highRank : ∀ {f1 f2 : CForm}, TermEquiv f1 f2 → highRank f1 = highRank f2
  | .eq _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; rfl
  | .neq _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; rfl
  | .mem _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; rfl
  | .nmem _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; rfl
  | .conj _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    simp [highRank, termEquiv_highRank h.1, termEquiv_highRank h.2]
  | .disj _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    simp [highRank, termEquiv_highRank h.1, termEquiv_highRank h.2]
  | .allNum _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    simp [highRank, termEquiv_highRank h.2]
  | .exNum _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    simp [highRank, termEquiv_highRank h.2]
  | .allSet _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    simp [highRank, termEquiv_highRank h.2]
  | .exSet _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    simp [highRank, termEquiv_highRank h.2]

mutual
  theorem setRefEquiv_refRank : ∀ {r1 r2 : SetRef}, SetRefEquiv r1 r2 → refRank r1 = refRank r2
    | .var _, .var _, _ => rfl
    | .pred _ _, .pred _ _, ⟨_, hf⟩ => termEquiv_arRank hf
    | .var _, .pred _ _, h => False.elim h
    | .pred _ _, .var _, h => False.elim h

  theorem termEquiv_arRank : ∀ {f1 f2 : CForm}, TermEquiv f1 f2 → arRank f1 = arRank f2
    | .eq _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; rfl
    | .neq _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; rfl
    | .mem _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; simp [arRank, setRefEquiv_refRank h.2]
    | .nmem _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; simp [arRank, setRefEquiv_refRank h.2]
    | .conj _ _, f2, h => by
      cases f2 <;> simp [TermEquiv] at h
      simp [arRank, termEquiv_arRank h.1, termEquiv_arRank h.2]
    | .disj _ _, f2, h => by
      cases f2 <;> simp [TermEquiv] at h
      simp [arRank, termEquiv_arRank h.1, termEquiv_arRank h.2]
    | .allNum _ _, f2, h => by
      cases f2 <;> simp [TermEquiv] at h
      simp [arRank, termEquiv_arRank h.2]
    | .exNum _ _, f2, h => by
      cases f2 <;> simp [TermEquiv] at h
      simp [arRank, termEquiv_arRank h.2]
    | .allSet _ _, f2, h => by
      cases f2 <;> simp [TermEquiv] at h
      simp [arRank, termEquiv_arRank h.2]
    | .exSet _ _, f2, h => by
      cases f2 <;> simp [TermEquiv] at h
      simp [arRank, termEquiv_arRank h.2]
end

mutual
  theorem setRefEquiv_isArPredRef : ∀ {r1 r2 : SetRef},
      SetRefEquiv r1 r2 → isArPredRef r1 = isArPredRef r2
    | .var _, .var _, _ => rfl
    | .pred _ _, .pred _ _, ⟨_, hf⟩ => by
      simp [isArPredRef, termEquiv_highRank hf, termEquiv_noFreeSetVar hf]
    | .var _, .pred _ _, h => False.elim h
    | .pred _ _, .var _, h => False.elim h

  theorem termEquiv_noFreeSetVar : ∀ {f1 f2 : CForm},
      TermEquiv f1 f2 → noFreeSetVar f1 = noFreeSetVar f2
    | .eq _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; rfl
    | .neq _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; rfl
    | .mem _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; exact setRefEquiv_isArPredRef h.2
    | .nmem _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; exact setRefEquiv_isArPredRef h.2
    | .conj _ _, f2, h => by
      cases f2 <;> simp [TermEquiv] at h
      simp [noFreeSetVar, termEquiv_noFreeSetVar h.1, termEquiv_noFreeSetVar h.2]
    | .disj _ _, f2, h => by
      cases f2 <;> simp [TermEquiv] at h
      simp [noFreeSetVar, termEquiv_noFreeSetVar h.1, termEquiv_noFreeSetVar h.2]
    | .allNum _ _, f2, h => by
      cases f2 <;> simp [TermEquiv] at h
      simp [noFreeSetVar, termEquiv_noFreeSetVar h.2]
    | .exNum _ _, f2, h => by
      cases f2 <;> simp [TermEquiv] at h
      simp [noFreeSetVar, termEquiv_noFreeSetVar h.2]
    | .allSet _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; rfl
    | .exSet _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; rfl
end

theorem termEquiv_isTrueLit {f1 f2 : CForm} (h : TermEquiv f1 f2) :
    isTrueLit f1 = isTrueLit f2 := by
  cases f1 <;> cases f2 <;> simp [TermEquiv] at h <;> try rfl
  · simp [isTrueLit, ctermEquiv_evalTerm h.1, ctermEquiv_evalTerm h.2]
  · simp [isTrueLit, ctermEquiv_evalTerm h.1, ctermEquiv_evalTerm h.2]

theorem termEquiv_isConj2 {f1 f2 : CForm} (h : TermEquiv f1 f2) :
    isConj2 f1 = isConj2 f2 := by
  cases f1 <;> cases f2 <;> simp [TermEquiv] at h <;> rfl

theorem termEquiv_isDisj2 {f1 f2 : CForm} (h : TermEquiv f1 f2) :
    isDisj2 f1 = isDisj2 f2 := by
  cases f1 <;> cases f2 <;> simp [TermEquiv] at h <;> rfl

theorem termEquiv_wellTypedIdx {f1 f2 : CForm} (h : TermEquiv f1 f2) (ξ : Idx) :
    WellTypedIdx f1 ξ ↔ WellTypedIdx f2 ξ := by
  cases f1 <;> cases f2 <;> simp [TermEquiv] at h
  all_goals try (cases ξ <;> exact Iff.rfl)
  · rcases h with ⟨_, hr⟩
    cases ‹SetRef› <;> cases ‹SetRef› <;> simp [SetRefEquiv] at hr
    · cases ξ <;> exact Iff.rfl
    · cases ξ <;> simp [WellTypedIdx, termEquiv_highRank hr.2]
  · rcases h with ⟨_, hr⟩
    cases ‹SetRef› <;> cases ‹SetRef› <;> simp [SetRefEquiv] at hr
    · cases ξ <;> exact Iff.rfl
    · cases ξ <;> simp [WellTypedIdx, termEquiv_highRank hr.2]

theorem termEquiv_substNumC (x k : Nat) : ∀ {f1 f2 : CForm},
    TermEquiv f1 f2 → TermEquiv (substNumC x k f1) (substNumC x k f2)
  | .eq _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨ctermEquiv_substTerm x k h.1, ctermEquiv_substTerm x k h.2⟩
  | .neq _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨ctermEquiv_substTerm x k h.1, ctermEquiv_substTerm x k h.2⟩
  | .mem _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨ctermEquiv_substTerm x k h.1, h.2⟩
  | .nmem _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨ctermEquiv_substTerm x k h.1, h.2⟩
  | .conj _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨termEquiv_substNumC x k h.1, termEquiv_substNumC x k h.2⟩
  | .disj _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨termEquiv_substNumC x k h.1, termEquiv_substNumC x k h.2⟩
  | .allNum y1 f1, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    rcases h with ⟨hy, hf⟩; subst hy
    simp only [substNumC]
    by_cases hbx : (y1 == x) = true
    · simp only [hbx]; exact ⟨rfl, hf⟩
    · simp only [hbx]; exact ⟨rfl, termEquiv_substNumC x k hf⟩
  | .exNum y1 f1, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    rcases h with ⟨hy, hf⟩; subst hy
    simp only [substNumC]
    by_cases hbx : (y1 == x) = true
    · simp only [hbx]; exact ⟨rfl, hf⟩
    · simp only [hbx]; exact ⟨rfl, termEquiv_substNumC x k hf⟩
  | .allSet _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨h.1, termEquiv_substNumC x k h.2⟩
  | .exSet _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨h.1, termEquiv_substNumC x k h.2⟩

theorem termEquiv_substSetC (X : Nat) {P Q : SetRef} (hPQ : SetRefEquiv P Q) : ∀ {f1 f2 : CForm},
    TermEquiv f1 f2 → TermEquiv (substSetC X P f1) (substSetC X Q f2)
  | .eq _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; exact h
  | .neq _ _, f2, h => by cases f2 <;> simp [TermEquiv] at h; exact h
  | .mem t1 r1, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    rcases h with ⟨ht, hr⟩
    refine ⟨ht, ?_⟩
    cases r1 with
    | var Y1 =>
      cases ‹SetRef› <;> simp [SetRefEquiv] at hr
      subst hr
      simp only []
      by_cases hX : (Y1 == X) = true <;> simp [hX, hPQ, SetRefEquiv]
    | pred j φ =>
      cases ‹SetRef› <;> simp [SetRefEquiv] at hr
      exact hr
  | .nmem t1 r1, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    rcases h with ⟨ht, hr⟩
    refine ⟨ht, ?_⟩
    cases r1 with
    | var Y1 =>
      cases ‹SetRef› <;> simp [SetRefEquiv] at hr
      subst hr
      simp only []
      by_cases hX : (Y1 == X) = true <;> simp [hX, hPQ, SetRefEquiv]
    | pred j φ =>
      cases ‹SetRef› <;> simp [SetRefEquiv] at hr
      exact hr
  | .conj _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨termEquiv_substSetC X hPQ h.1, termEquiv_substSetC X hPQ h.2⟩
  | .disj _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨termEquiv_substSetC X hPQ h.1, termEquiv_substSetC X hPQ h.2⟩
  | .allNum _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨h.1, termEquiv_substSetC X hPQ h.2⟩
  | .exNum _ _, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    exact ⟨h.1, termEquiv_substSetC X hPQ h.2⟩
  | .allSet Y1 f1, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    rcases h with ⟨hY, hf⟩; subst hY
    simp only [substSetC]
    by_cases hYX : (Y1 == X) = true
    · simp only [hYX]; exact ⟨rfl, hf⟩
    · simp only [hYX]; exact ⟨rfl, termEquiv_substSetC X hPQ hf⟩
  | .exSet Y1 f1, f2, h => by
    cases f2 <;> simp [TermEquiv] at h
    rcases h with ⟨hY, hf⟩; subst hY
    simp only [substSetC]
    by_cases hYX : (Y1 == X) = true
    · simp only [hYX]; exact ⟨rfl, hf⟩
    · simp only [hYX]; exact ⟨rfl, termEquiv_substSetC X hPQ hf⟩

theorem termEquiv_compC {f1 f2 : CForm} (h : TermEquiv f1 f2) {ξ : Idx}
    (hWT : WellTypedIdx f1 ξ) : TermEquiv (compC f1 ξ) (compC f2 ξ) := by
  cases f1 <;> cases f2 <;> simp [TermEquiv] at h
  · cases ξ <;> cases hWT
  · cases ξ <;> cases hWT
  · rcases h with ⟨ht, hr⟩
    cases ‹SetRef› <;> cases ‹SetRef› <;> simp [SetRefEquiv] at hr
    · cases ξ <;> cases hWT
    · rcases hr with ⟨hj, hφ⟩; subst hj
      cases ξ <;> simp [WellTypedIdx] at hWT
      simp only [compC, ctermEquiv_evalTerm ht]
      exact termEquiv_substNumC _ _ hφ
  · rcases h with ⟨ht, hr⟩
    cases ‹SetRef› <;> cases ‹SetRef› <;> simp [SetRefEquiv] at hr
    · cases ξ <;> cases hWT
    · rcases hr with ⟨hj, hφ⟩; subst hj
      cases ξ <;> simp [WellTypedIdx] at hWT
      simp only [compC, ctermEquiv_evalTerm ht]
      exact termEquiv_negC (termEquiv_substNumC _ _ hφ)
  · cases ξ with
    | bit b => cases b <;> simp [compC, h]
    | _ => cases hWT
  · cases ξ with
    | bit b => cases b <;> simp [compC, h]
    | _ => cases hWT
  · rcases h with ⟨hx, hf⟩; subst hx
    cases ξ with
    | num k => simp only [compC]; exact termEquiv_substNumC _ k hf
    | _ => cases hWT
  · rcases h with ⟨hx, hf⟩; subst hx
    cases ξ with
    | num k => simp only [compC]; exact termEquiv_substNumC _ k hf
    | _ => cases hWT
  · rcases h with ⟨hX, hf⟩; subst hX
    cases ξ with
    | pred j φ => simp only [compC]; exact termEquiv_substSetC _ (setRefEquiv_refl _) hf
    | _ => cases hWT
  · rcases h with ⟨hX, hf⟩; subst hX
    cases ξ with
    | pred j φ => simp only [compC]; exact termEquiv_substSetC _ (setRefEquiv_refl _) hf
    | _ => cases hWT

private theorem arRank_pos_of_isConj2 {A : CForm} (h : isConj2 A = true) : 1 ≤ arRank A := by
  cases A <;> simp [isConj2, arRank] at h ⊢

private theorem arRank_pos_of_isDisj2 {A : CForm} (h : isDisj2 A = true) : 1 ≤ arRank A := by
  cases A <;> simp [isDisj2, arRank] at h ⊢

/-- Constructive arithmetic identity derivation for any two `TermEquiv` closed arithmetic formulas
    `A` and `B` (`A ∈ Γ`, `negC B ∈ Γ`), with the exact same ordinal `2 * arRank A + 2` as `ClosedH0.id`! -/
def arTermEquivId :
    ∀ n : Nat, ∀ {Γ : List CForm} (A B : CForm),
      arRank A ≤ n → highRank A = 0 → noFreeSetVar A = true →
      TermEquiv A B → A ∈ Γ → negC B ∈ Γ →
      ClosedH0 Γ 0 (O_nat (2 * arRank A + 2))
  | n, Γ, A, B, hr, hAr, hCl, hTE, hA, hNegB =>
    if hC2 : isConj2 A = true then
      match n with
      | 0 => False.elim (by have := arRank_pos_of_isConj2 hC2; omega)
      | n' + 1 =>
        have hD2 : isDisj2 (negC B) = true := by
          rw [isDisj2_negC, ← termEquiv_isConj2 hTE]; exact hC2
        have hPos2 : ordLt O_zero (O_nat (2 * arRank A + 2)) := nat_ord_lt (by omega : 0 < 2 * arRank A + 2)
        have hPos1 : ordLt O_zero (O_nat (2 * arRank A + 1)) := nat_ord_lt (by omega : 0 < 2 * arRank A + 1)
        .conj A hA hC2 hPos2
          (fun ξ => (compC A ξ :: Γ, 0, O_nat (2 * arRank A + 1)))
          (fun ξ hWT =>
            have hWTB : WellTypedIdx B ξ := (termEquiv_wellTypedIdx hTE ξ).mp hWT
            have hWTNB : WellTypedIdx (negC B) ξ := (wellTypedIdx_negC B ξ).mpr hWTB
            have hArComp : arRank (compC A ξ) < arRank A := ar_part hAr hWT
            have hClComp := compC_preserves_ar_closed hAr hCl hWT
            have hTEComp : TermEquiv (compC A ξ) (compC B ξ) := termEquiv_compC hTE hWT
            .disj (negC B) ξ (List.mem_cons_of_mem _ hNegB) hD2 hWTNB hPos1
              (arTermEquivId n' (compC A ξ) (compC B ξ)
                (by omega) hClComp.1 hClComp.2 hTEComp
                (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                (by rw [dual_part hWTB]; exact List.mem_cons_self ..))
              (subseq_refl _) (Nat.le_refl 0)
              (nat_ord_lt (by omega : 2 * arRank (compC A ξ) + 2 < 2 * arRank A + 1)))
          (fun _ _ => subseq_refl _)
          (fun _ _ => Nat.le_refl 0)
          (fun _ _ => nat_ord_lt (by omega))
    else if hD2 : isDisj2 A = true then
      match n with
      | 0 => False.elim (by have := arRank_pos_of_isDisj2 hD2; omega)
      | n' + 1 =>
        have hC2 : isConj2 (negC B) = true := by
          rw [isConj2_negC, ← termEquiv_isDisj2 hTE]; exact hD2
        have hPos2 : ordLt O_zero (O_nat (2 * arRank A + 2)) := nat_ord_lt (by omega : 0 < 2 * arRank A + 2)
        have hPos1 : ordLt O_zero (O_nat (2 * arRank A + 1)) := nat_ord_lt (by omega : 0 < 2 * arRank A + 1)
        .conj (negC B) hNegB hC2 hPos2
          (fun ξ => (compC (negC B) ξ :: Γ, 0, O_nat (2 * arRank A + 1)))
          (fun ξ hWTNB =>
            have hWTB : WellTypedIdx B ξ := (wellTypedIdx_negC B ξ).mp hWTNB
            have hWTA : WellTypedIdx A ξ := (termEquiv_wellTypedIdx hTE ξ).mpr hWTB
            have hArB : highRank B = 0 := (termEquiv_highRank hTE).symm.trans hAr
            have hClB : noFreeSetVar B = true := (termEquiv_noFreeSetVar hTE).symm.trans hCl
            have hArComp : arRank (compC (negC B) ξ) < arRank A := by
              rw [← dual_part hWTB, arRank_negC, ← termEquiv_arRank (termEquiv_compC hTE hWTA)]
              exact ar_part hAr hWTA
            have hClComp := compC_preserves_ar_closed (by rw [highRank_negC]; exact hArB)
              (by rw [noFreeSetVar_negC]; exact hClB) hWTNB
            have hTEComp : TermEquiv (compC (negC B) ξ) (negC (compC A ξ)) := by
              rw [← dual_part hWTB]
              exact termEquiv_negC (termEquiv_symm (termEquiv_compC hTE hWTA))
            .disj A ξ (List.mem_cons_of_mem _ hA) hD2 hWTA hPos1
              (arTermEquivId n' (compC (negC B) ξ) (negC (compC A ξ))
                (by omega) hClComp.1 hClComp.2 hTEComp
                (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                (by rw [negC_involutive]; exact List.mem_cons_self ..))
              (subseq_refl _) (Nat.le_refl 0)
              (nat_ord_lt (by omega : 2 * arRank (compC (negC B) ξ) + 2 < 2 * arRank A + 1)))
          (fun _ _ => subseq_refl _)
          (fun _ _ => Nat.le_refl 0)
          (fun _ _ => nat_ord_lt (by omega))
    else
      if hTrueA : isTrueLit A = true then
        .rep (.ax A hA hTrueA) (subseq_refl Γ) (Nat.le_refl 0)
          (nat_ord_lt (by omega : 0 < 2 * arRank A + 2))
          (nat_ord_lt (by omega : 0 < 2 * arRank A + 2))
      else
        have hTrueNB : isTrueLit (negC B) = true := by
          rw [isTrueLit_negC_iff_isFalseLit]
          have hTrueB : isTrueLit B ≠ true := by
            rw [← termEquiv_isTrueLit hTE]; exact hTrueA
          cases A with
          | eq s1 t1 =>
            cases B <;> simp [TermEquiv] at hTE
            simp only [isTrueLit] at hTrueB
            simp only [isFalseLit, bne_iff_ne]
            intro heq; exact hTrueB (beq_iff_eq.mpr heq)
          | neq s1 t1 =>
            cases B with
            | neq s2 t2 =>
              simp only [isTrueLit] at hTrueB
              simp only [isFalseLit, beq_iff_eq]
              by_cases h : evalTerm s2 = evalTerm t2
              · exact h
              · exact False.elim (hTrueB (bne_iff_ne.mpr h))
            | _ => simp [TermEquiv] at hTE
          | _ =>
            simp [isConj2, isDisj2] at hC2 hD2
        .rep (.ax (negC B) hNegB hTrueNB) (subseq_refl Γ) (Nat.le_refl 0)
          (nat_ord_lt (by omega : 0 < 2 * arRank A + 2))
          (nat_ord_lt (by omega : 0 < 2 * arRank A + 2))

/-- Subsequence inclusion modulo `TermEquiv`. -/
def SubseqTE (Γ Δ : List CForm) : Prop :=
  ∀ F ∈ Γ, ∃ G ∈ Δ, TermEquiv F G

theorem subseqTE_refl (Γ : List CForm) : SubseqTE Γ Γ :=
  fun F hF => ⟨F, hF, termEquiv_refl F⟩

theorem subseqTE_of_subseq {Γ Δ : List CForm} (h : Subseq Γ Δ) : SubseqTE Γ Δ :=
  fun F hF => ⟨F, h F hF, termEquiv_refl F⟩

theorem subseqTE_trans_subseq {Γ Δ Θ : List CForm} (h1 : Subseq Γ Δ) (h2 : SubseqTE Δ Θ) :
    SubseqTE Γ Θ :=
  fun F hF => h2 F (h1 F hF)

theorem subseqTE_cons {Γ Δ : List CForm} {A A' : CForm}
    (hA : TermEquiv A A') (hSub : SubseqTE Γ Δ) : SubseqTE (A :: Γ) (A' :: Δ) := by
  intro F hF
  rcases List.mem_cons.mp hF with rfl | hmem
  · exact ⟨A', List.mem_cons_self .., hA⟩
  · rcases hSub F hmem with ⟨G, hG, hTE⟩
    exact ⟨G, List.mem_cons_of_mem _ hG, hTE⟩

/-- **Exact `ClosedH0` Lifting along `SubseqTE` (`closedH0MapTermEquiv`)**:
    Lifts ANY `ClosedH0 Γ b α` derivation along weakening, permutation, contraction, AND
    arbitrary `TermEquiv` term replacements while preserving BOTH `b` and `α` IDENTICALLY! -/
noncomputable def closedH0MapTermEquiv {Γ Δ : List CForm} {b : Nat} {α : NFOrd}
    (hSub : SubseqTE Γ Δ) : ClosedH0 Γ b α → ClosedH0 Δ b α
  | .ax L hIn hTrue =>
    let hEx := hSub L hIn
    let L' := Classical.choose hEx
    let hSpec := Classical.choose_spec hEx
    .ax L' hSpec.1 (by rw [← termEquiv_isTrueLit hSpec.2]; exact hTrue)
  | .id A hAr hCl hA hNeg =>
    let hEx1 := hSub A hA
    let A' := Classical.choose hEx1
    let hSpec1 := Classical.choose_spec hEx1
    let hEx2 := hSub (negC A) hNeg
    let NB' := Classical.choose hEx2
    let hSpec2 := Classical.choose_spec hEx2
    have hAr' : highRank A' = 0 := (termEquiv_highRank hSpec1.2).symm.trans hAr
    have hCl' : noFreeSetVar A' = true := (termEquiv_noFreeSetVar hSpec1.2).symm.trans hCl
    have hTE' : TermEquiv A' (negC NB') := by
      have h1 := termEquiv_symm hSpec1.2
      have h2 := termEquiv_negC hSpec2.2
      rw [negC_involutive] at h2
      exact termEquiv_trans h1 h2
    have hRankEq : arRank A' = arRank A := (termEquiv_arRank hSpec1.2).symm
    have hD := arTermEquivId (arRank A') A' (negC NB') (Nat.le_refl _) hAr' hCl' hTE'
      hSpec1.1 (by rw [negC_involutive]; exact hSpec2.1)
    hRankEq ▸ hD
  | .idS A ξ hAr hCl hC2 hWT hNeg hComp =>
    let hEx1 := hSub (negC A) hNeg
    let NB' := Classical.choose hEx1
    let hSpec1 := Classical.choose_spec hEx1
    let hEx2 := hSub (compC A ξ) hComp
    let C' := Classical.choose hEx2
    let hSpec2 := Classical.choose_spec hEx2
    have hD2 : isDisj2 NB' = true := by
      rw [← termEquiv_isDisj2 hSpec1.2, isDisj2_negC]; exact hC2
    have hWT' : WellTypedIdx NB' ξ :=
      (termEquiv_wellTypedIdx hSpec1.2 ξ).mp ((wellTypedIdx_negC A ξ).mpr hWT)
    have hPos1 : ordLt O_zero (O_nat (2 * arRank A + 1)) := nat_ord_lt (by omega : 0 < 2 * arRank A + 1)
    have hClC := compC_preserves_ar_closed hAr hCl hWT
    have hArC' : highRank C' = 0 := (termEquiv_highRank hSpec2.2).symm.trans hClC.1
    have hClC' : noFreeSetVar C' = true := (termEquiv_noFreeSetVar hSpec2.2).symm.trans hClC.2
    have hTEC : TermEquiv C' (negC (compC NB' ξ)) := by
      have h1 : TermEquiv (compC (negC A) ξ) (compC NB' ξ) :=
        termEquiv_compC hSpec1.2 ((wellTypedIdx_negC A ξ).mpr hWT)
      rw [← dual_part hWT] at h1
      have h2 := termEquiv_negC h1
      rw [negC_involutive] at h2
      exact termEquiv_trans (termEquiv_symm hSpec2.2) h2
    have hRankLt : arRank C' < arRank A := by
      rw [← termEquiv_arRank hSpec2.2]; exact ar_part hAr hWT
    .disj NB' ξ hSpec1.1 hD2 hWT' hPos1
      (arTermEquivId (arRank C') C' (negC (compC NB' ξ)) (Nat.le_refl _) hArC' hClC' hTEC
        (List.mem_cons_of_mem _ hSpec2.1)
        (by rw [negC_involutive]; exact List.mem_cons_self ..))
      (subseq_refl _) (Nat.le_refl 0)
      (nat_ord_lt (by omega : 2 * arRank C' + 2 < 2 * arRank A + 1))
  | .rep c hSubC hB hOrd hPos =>
    .rep (closedH0MapTermEquiv (subseqTE_trans_subseq hSubC hSub) c)
      (subseq_refl Δ) hB hOrd hPos
  | .conj A hIn hC2 hPos childSpec children hSubC hB hOrd =>
    let hEx := hSub A hIn
    let A' := Classical.choose hEx
    let hSpec := Classical.choose_spec hEx
    have hC2' : isConj2 A' = true := (termEquiv_isConj2 hSpec.2).symm.trans hC2
    .conj A' hSpec.1 hC2' hPos
      (fun ξ => (compC A' ξ :: Δ, (childSpec ξ).2.1, (childSpec ξ).2.2))
      (fun ξ hWT' =>
        have hWT : WellTypedIdx A ξ := (termEquiv_wellTypedIdx hSpec.2 ξ).mpr hWT'
        closedH0MapTermEquiv
          (subseqTE_trans_subseq (hSubC ξ hWT) (subseqTE_cons (termEquiv_compC hSpec.2 hWT) hSub))
          (children ξ hWT))
      (fun _ _ => subseq_refl _)
      (fun ξ hWT' => hB ξ ((termEquiv_wellTypedIdx hSpec.2 ξ).mpr hWT'))
      (fun ξ hWT' => hOrd ξ ((termEquiv_wellTypedIdx hSpec.2 ξ).mpr hWT'))
  | .disj A ζ hIn hD2 hWT hPos c hSubC hB hOrd =>
    let hEx := hSub A hIn
    let A' := Classical.choose hEx
    let hSpec := Classical.choose_spec hEx
    have hD2' : isDisj2 A' = true := (termEquiv_isDisj2 hSpec.2).symm.trans hD2
    have hWT' : WellTypedIdx A' ζ := (termEquiv_wellTypedIdx hSpec.2 ζ).mp hWT
    .disj A' ζ hSpec.1 hD2' hWT' hPos
      (closedH0MapTermEquiv
        (subseqTE_trans_subseq hSubC (subseqTE_cons (termEquiv_compC hSpec.2 hWT) hSub)) c)
      (subseq_refl _) hB hOrd
  | .cut C hC hPos c0 c1 hSub0 hSub1 hB0 hB1 hOrd0 hOrd1 =>
    .cut C hC hPos
      (closedH0MapTermEquiv (subseqTE_trans_subseq hSub0 (subseqTE_cons (termEquiv_refl C) hSub)) c0)
      (closedH0MapTermEquiv (subseqTE_trans_subseq hSub1 (subseqTE_cons (termEquiv_refl (negC C)) hSub)) c1)
      (subseq_refl _) (subseq_refl _) hB0 hB1 hOrd0 hOrd1

/-- Pure structural weakening on `ClosedH0` preserving `b` and `α` identically. -/
noncomputable def closedH0Weaken {Γ Δ : List CForm} {b : Nat} {α : NFOrd}
    (hSub : Subseq Γ Δ) (d : ClosedH0 Γ b α) : ClosedH0 Δ b α :=
  closedH0MapTermEquiv (subseqTE_of_subseq hSub) d

/-! ## Section 2: Masked Two-Sorted Environment Closing & `nnfToCForm` (Lemma 2.1) -/

abbrev NumEnv := Nat → Option Nat
abbrev SetEnv := Nat → Option SetRef

def maskN (ηN : NumEnv) (x : Nat) : NumEnv := fun y => if y = x then none else ηN y
def setN (ηN : NumEnv) (x k : Nat) : NumEnv := fun y => if y = x then some k else ηN y
def maskS (ηS : SetEnv) (X : Nat) : SetEnv := fun Y => if Y = X then none else ηS Y
def setS (ηS : SetEnv) (X : Nat) (P : SetRef) : SetEnv := fun Y => if Y = X then some P else ηS Y

def defaultNumEnv : NumEnv := fun _ => some 0
def defaultSetEnv : SetEnv := fun _ => some EMPTY_PRED

/-- Predicator-only set environment invariant (every assigned set variable maps to a valid
    closed arithmetic predicator, never a bare `SetRef.var`). -/
def OnlyPreds (ηS : SetEnv) : Prop :=
  ∀ X P, ηS X = some P → isArPredRef P = true

/-- Complete valid two-sorted closing environment at the top level of a sequent. -/
def ValidEnv (ηN : NumEnv) (ηS : SetEnv) : Prop :=
  (∀ x, ∃ k, ηN x = some k) ∧ (∀ X, ∃ P, ηS X = some P ∧ isArPredRef P = true)

theorem validEnv_onlyPreds {ηN : NumEnv} {ηS : SetEnv} (h : ValidEnv ηN ηS) : OnlyPreds ηS := by
  intro X P hP
  rcases h.2 X with ⟨Q, hQ, hAr⟩
  rw [hQ] at hP
  cases hP
  exact hAr

theorem validEnv_default : ValidEnv defaultNumEnv defaultSetEnv := by
  refine ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨EMPTY_PRED, rfl, rfl⟩⟩

theorem onlyPreds_maskS {ηS : SetEnv} (h : OnlyPreds ηS) (X : Nat) : OnlyPreds (maskS ηS X) := by
  intro Y P hP
  unfold maskS at hP
  by_cases hYX : Y = X
  · simp [hYX] at hP
  · simp [hYX] at hP; exact h Y P hP

theorem onlyPreds_setS {ηS : SetEnv} (h : OnlyPreds ηS) (X : Nat) {P : SetRef}
    (hP : isArPredRef P = true) : OnlyPreds (setS ηS X P) := by
  intro Y Q hQ
  unfold setS at hQ
  by_cases hYX : Y = X
  · simp [hYX] at hQ; subst hQ; exact hP
  · simp [hYX] at hQ; exact h Y Q hQ

theorem validEnv_setN {ηN : NumEnv} {ηS : SetEnv} (h : ValidEnv ηN ηS) (x k : Nat) :
    ValidEnv (setN ηN x k) ηS := by
  refine ⟨fun y => ?_, h.2⟩
  by_cases hyx : y = x
  · exact ⟨k, by simp [setN, hyx]⟩
  · rcases h.1 y with ⟨m, hm⟩; exact ⟨m, by simp [setN, hyx, hm]⟩

theorem validEnv_setS {ηN : NumEnv} {ηS : SetEnv} (h : ValidEnv ηN ηS) (X : Nat) {P : SetRef}
    (hP : isArPredRef P = true) : ValidEnv ηN (setS ηS X P) := by
  refine ⟨h.1, fun Y => ?_⟩
  by_cases hYX : Y = X
  · exact ⟨P, by simp [setS, hYX], hP⟩
  · rcases h.2 Y with ⟨Q, hQ, hAr⟩; exact ⟨Q, by simp [setS, hYX, hQ], hAr⟩

theorem maskN_maskN_self (ηN : NumEnv) (x : Nat) : maskN (maskN ηN x) x = maskN ηN x := by
  funext y; by_cases h : y = x <;> simp [maskN, h]

theorem maskN_setN_self (ηN : NumEnv) (x k : Nat) : maskN (setN ηN x k) x = maskN ηN x := by
  funext y; by_cases h : y = x <;> simp [maskN, setN, h]

theorem maskN_comm (ηN : NumEnv) (x y : Nat) : maskN (maskN ηN x) y = maskN (maskN ηN y) x := by
  funext z; by_cases h1 : z = y <;> by_cases h2 : z = x <;> simp [maskN, h1, h2]

theorem setN_maskN_comm (ηN : NumEnv) {x y : Nat} (hne : y ≠ x) (k : Nat) :
    setN (maskN ηN y) x k = maskN (setN ηN x k) y := by
  funext z
  by_cases h1 : z = y
  · subst h1; simp [maskN, setN, hne]
  · by_cases h2 : z = x <;> simp [maskN, setN, h1, h2, hne.symm]

theorem maskS_maskS_self (ηS : SetEnv) (X : Nat) : maskS (maskS ηS X) X = maskS ηS X := by
  funext Y; by_cases h : Y = X <;> simp [maskS, h]

theorem maskS_setS_self (ηS : SetEnv) (X : Nat) (P : SetRef) :
    maskS (setS ηS X P) X = maskS ηS X := by
  funext Y; by_cases h : Y = X <;> simp [maskS, setS, h]

theorem maskS_comm (ηS : SetEnv) (X Y : Nat) : maskS (maskS ηS X) Y = maskS (maskS ηS Y) X := by
  funext Z; by_cases h1 : Z = Y <;> by_cases h2 : Z = X <;> simp [maskS, h1, h2]

theorem setS_maskS_comm (ηS : SetEnv) {X Y : Nat} (hne : Y ≠ X) (P : SetRef) :
    setS (maskS ηS Y) X P = maskS (setS ηS X P) Y := by
  funext Z
  by_cases h1 : Z = Y
  · subst h1; simp [maskS, setS, hne]
  · by_cases h2 : Z = X <;> simp [maskS, setS, h1, h2, hne.symm]

/-- Close a `TargetCalculus.Term` under a masked number environment `ηN`. -/
def closeTerm (ηN : NumEnv) : TC_Term → CTerm
  | .zero      => .num 0
  | .var x     => match ηN x with | some k => .num k | none => .var x
  | .succ t    => .succ (closeTerm ηN t)
  | .add t1 t2 => .add (closeTerm ηN t1) (closeTerm ηN t2)
  | .mul t1 t2 => .mul (closeTerm ηN t1) (closeTerm ηN t2)

/-- Close a `TargetCalculus.NNFForm` under masked two-sorted environments `(ηN, ηS)`. -/
def closeNNF (ηN : NumEnv) (ηS : SetEnv) : TC_NNFForm → CForm
  | .eq t1 t2   => .eq (closeTerm ηN t1) (closeTerm ηN t2)
  | .neq t1 t2  => .neq (closeTerm ηN t1) (closeTerm ηN t2)
  | .mem t X    => .mem (closeTerm ηN t) (match ηS X with | some P => P | none => .var X)
  | .nmem t X   => .nmem (closeTerm ηN t) (match ηS X with | some P => P | none => .var X)
  | .and f1 f2  => .conj (closeNNF ηN ηS f1) (closeNNF ηN ηS f2)
  | .or f1 f2   => .disj (closeNNF ηN ηS f1) (closeNNF ηN ηS f2)
  | .all x f    => .allNum x (closeNNF (maskN ηN x) ηS f)
  | .ex x f     => .exNum x (closeNNF (maskN ηN x) ηS f)
  | .allSet X f => .allSet X (closeNNF ηN (maskS ηS X) f)
  | .exSet X f  => .exSet X (closeNNF ηN (maskS ηS X) f)

/-- Close an entire one-sided `TargetCalculus` sequent. -/
def closeSeq (ηN : NumEnv) (ηS : SetEnv) (Γ : List TC_NNFForm) : List CForm :=
  Γ.map (closeNNF ηN ηS)

/-- Pure syntactic translation `termToCTerm : TargetCalculus.Term → A2ControlledDescent.CTerm`. -/
def termToCTerm : TC_Term → CTerm := closeTerm (fun _ => none)

/-- Pure syntactic translation `nnfToCForm : TargetCalculus.NNFForm → A2ControlledDescent.CForm`. -/
def nnfToCForm : TC_NNFForm → CForm := closeNNF (fun _ => none) (fun _ => none)

/-- **Lemma 2.1(1) (`closeNNF_dualNNF`)**: closing commutes with NNF dualization. -/
theorem closeNNF_dualNNF (ηN : NumEnv) (ηS : SetEnv) (f : TC_NNFForm) :
    closeNNF ηN ηS (ProtocolC.TargetCalculus.dualNNF f) = negC (closeNNF ηN ηS f) := by
  induction f generalizing ηN ηS with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 => simp [ProtocolC.TargetCalculus.dualNNF, closeNNF, negC, ih1, ih2]
  | or _ _ ih1 ih2 => simp [ProtocolC.TargetCalculus.dualNNF, closeNNF, negC, ih1, ih2]
  | all _ _ ih => simp [ProtocolC.TargetCalculus.dualNNF, closeNNF, negC, ih]
  | ex _ _ ih => simp [ProtocolC.TargetCalculus.dualNNF, closeNNF, negC, ih]
  | allSet _ _ ih => simp [ProtocolC.TargetCalculus.dualNNF, closeNNF, negC, ih]
  | exSet _ _ ih => simp [ProtocolC.TargetCalculus.dualNNF, closeNNF, negC, ih]

theorem nnfToCForm_dualNNF (f : TC_NNFForm) :
    nnfToCForm (ProtocolC.TargetCalculus.dualNNF f) = negC (nnfToCForm f) :=
  closeNNF_dualNNF (fun _ => none) (fun _ => none) f

/-- **Lemma 2.1(2a) (`closeTerm_substTerm`)**: unconditional masking/numeral-substitution identity. -/
theorem closeTerm_substTerm (ηN : NumEnv) (x k : Nat) (t : TC_Term) :
    substTerm x k (closeTerm (maskN ηN x) t) = closeTerm (setN ηN x k) t := by
  induction t with
  | zero => rfl
  | var y =>
    by_cases hyx : y = x
    · subst hyx; simp [closeTerm, maskN, setN, substTerm]
    · have hne : (y == x) = false := beq_false_of_ne hyx
      simp only [closeTerm, maskN, setN, hyx, ↓reduceIte]
      cases ηN y with
      | none => simp [substTerm, hne]
      | some m => rfl
  | succ _ ih => simp [closeTerm, substTerm, ih]
  | add _ _ ih1 ih2 => simp [closeTerm, substTerm, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [closeTerm, substTerm, ih1, ih2]

/-- **Lemma 2.1(2b) (`closeNNF_substNumC`)**: unconditional number-component identity. -/
theorem closeNNF_substNumC (ηN : NumEnv) (ηS : SetEnv) (x k : Nat) (f : TC_NNFForm) :
    substNumC x k (closeNNF (maskN ηN x) ηS f) = closeNNF (setN ηN x k) ηS f := by
  induction f generalizing ηN ηS with
  | eq _ _ | neq _ _ => simp [closeNNF, substNumC, closeTerm_substTerm]
  | mem _ _ | nmem _ _ => simp [closeNNF, substNumC, closeTerm_substTerm]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [closeNNF, substNumC, ih1, ih2]
  | all y f ih | ex y f ih =>
    by_cases hyx : y = x
    · subst hyx
      simp only [closeNNF, substNumC, beq_self_eq_true, ↓reduceIte, maskN_maskN_self, maskN_setN_self]
    · have hne : (y == x) = false := beq_false_of_ne hyx
      simp only [closeNNF, substNumC, hne, Bool.false_eq_true, ↓reduceIte]
      rw [maskN_comm, ih (maskN ηN y) ηS, setN_maskN_comm ηN hyx k]
  | allSet _ _ ih | exSet _ _ ih => simp [closeNNF, substNumC, ih]

/-- **Lemma 2.1(2c) (`closeNNF_substSetC`)**: set-component identity under predicator environments. -/
theorem closeNNF_substSetC (ηN : NumEnv) {ηS : SetEnv} (hPred : OnlyPreds ηS)
    (X : Nat) (P : SetRef) (f : TC_NNFForm) :
    substSetC X P (closeNNF ηN (maskS ηS X) f) = closeNNF ηN (setS ηS X P) f := by
  induction f generalizing ηN ηS with
  | eq _ _ | neq _ _ => rfl
  | mem t Y | nmem t Y =>
    by_cases hYX : Y = X
    · subst hYX; simp [closeNNF, substSetC, maskS, setS]
    · have hne : (Y == X) = false := beq_false_of_ne hYX
      simp only [closeNNF, substSetC, maskS, setS, hYX, ↓reduceIte]
      cases hY : ηS Y with
      | none => simp [hne]
      | some Q =>
        have hAr := hPred Y Q hY
        cases Q with
        | var _ => simp [isArPredRef] at hAr
        | pred _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [closeNNF, substSetC, ih1 ηN hPred, ih2 ηN hPred]
  | all x _ ih | ex x _ ih => simp [closeNNF, substSetC, ih (maskN ηN x) hPred]
  | allSet Y f ih | exSet Y f ih =>
    by_cases hYX : Y = X
    · subst hYX
      simp only [closeNNF, substSetC, beq_self_eq_true, ↓reduceIte, maskS_maskS_self, maskS_setS_self]
    · have hne : (Y == X) = false := beq_false_of_ne hYX
      simp only [closeNNF, substSetC, hne, Bool.false_eq_true, ↓reduceIte]
      rw [maskS_comm, ih ηN (onlyPreds_maskS hPred Y), setS_maskS_comm ηS hYX P]

/-- **Lemma 2.1(3a)**: term closing depends only on `termVars t`. -/
theorem closeTerm_coincide {η1 η2 : NumEnv} {t : TC_Term}
    (h : ∀ x ∈ ProtocolC.TargetCalculus.termVars t, η1 x = η2 x) :
    closeTerm η1 t = closeTerm η2 t := by
  induction t with
  | zero => rfl
  | var x => simp [closeTerm, h x (by simp [ProtocolC.TargetCalculus.termVars])]
  | succ _ ih => simp [closeTerm, ih h]
  | add _ _ ih1 ih2 =>
    simp [closeTerm,
      ih1 (fun x hx => h x (by simp [ProtocolC.TargetCalculus.termVars, hx])),
      ih2 (fun x hx => h x (by simp [ProtocolC.TargetCalculus.termVars, hx]))]
  | mul _ _ ih1 ih2 =>
    simp [closeTerm,
      ih1 (fun x hx => h x (by simp [ProtocolC.TargetCalculus.termVars, hx])),
      ih2 (fun x hx => h x (by simp [ProtocolC.TargetCalculus.termVars, hx]))]

/-- **Lemma 2.1(3b)**: formula closing depends only on `freeVarsNNF f` and `freeSetVarsNNF f`. -/
theorem closeNNF_coincide {ηN1 ηN2 : NumEnv} {ηS1 ηS2 : SetEnv} {f : TC_NNFForm}
    (hN : ∀ x ∈ ProtocolC.TargetCalculus.freeVarsNNF f, ηN1 x = ηN2 x)
    (hS : ∀ X ∈ ProtocolC.TargetCalculus.freeSetVarsNNF f, ηS1 X = ηS2 X) :
    closeNNF ηN1 ηS1 f = closeNNF ηN2 ηS2 f := by
  induction f generalizing ηN1 ηN2 ηS1 ηS2 with
  | eq t1 t2 | neq t1 t2 =>
    have ht1 : closeTerm ηN1 t1 = closeTerm ηN2 t1 :=
      closeTerm_coincide (fun x hx => hN x (by simp [ProtocolC.TargetCalculus.freeVarsNNF, hx]))
    have ht2 : closeTerm ηN1 t2 = closeTerm ηN2 t2 :=
      closeTerm_coincide (fun x hx => hN x (by simp [ProtocolC.TargetCalculus.freeVarsNNF, hx]))
    simp [closeNNF, ht1, ht2]
  | mem t X | nmem t X =>
    have ht : closeTerm ηN1 t = closeTerm ηN2 t :=
      closeTerm_coincide (fun x hx => hN x (by simp [ProtocolC.TargetCalculus.freeVarsNNF, hx]))
    simp [closeNNF, ht, hS X (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF])]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [closeNNF,
      ih1 (fun x hx => hN x (by simp [ProtocolC.TargetCalculus.freeVarsNNF, hx]))
          (fun X hX => hS X (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hX])),
      ih2 (fun x hx => hN x (by simp [ProtocolC.TargetCalculus.freeVarsNNF, hx]))
          (fun X hX => hS X (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hX]))]
  | all x f ih | ex x f ih =>
    simp only [closeNNF]
    congr 1
    apply ih
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [maskN]
      · simp [maskN, hyx]
        exact hN y (by simp [ProtocolC.TargetCalculus.freeVarsNNF, hy, hyx])
    · exact hS
  | allSet X f ih | exSet X f ih =>
    simp only [closeNNF]
    congr 1
    apply ih hN
    intro Y hY
    by_cases hYX : Y = X
    · subst hYX; simp [maskS]
    · simp [maskS, hYX]
      exact hS Y (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hY, hYX])

theorem closeNNF_setN_not_mem {ηN : NumEnv} {ηS : SetEnv} {x k : Nat} {f : TC_NNFForm}
    (hx : x ∉ ProtocolC.TargetCalculus.freeVarsNNF f) :
    closeNNF (setN ηN x k) ηS f = closeNNF ηN ηS f := by
  apply closeNNF_coincide
  · intro y hy
    have hne : y ≠ x := fun heq => hx (heq ▸ hy)
    simp [setN, hne]
  · intro _ _; rfl

theorem closeNNF_setS_not_mem {ηN : NumEnv} {ηS : SetEnv} {X : Nat} {P : SetRef} {f : TC_NNFForm}
    (hX : X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF f) :
    closeNNF ηN (setS ηS X P) f = closeNNF ηN ηS f := by
  apply closeNNF_coincide
  · intro _ _; rfl
  · intro Y hY
    have hne : Y ≠ X := fun heq => hX (heq ▸ hY)
    simp [setS, hne]

theorem closeNNF_eq_nnfToCForm (ηN : NumEnv) (ηS : SetEnv) {f : TC_NNFForm}
    (hN : ∀ x, x ∉ ProtocolC.TargetCalculus.freeVarsNNF f)
    (hS : ∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF f) :
    closeNNF ηN ηS f = nnfToCForm f :=
  closeNNF_coincide (fun x hx => False.elim (hN x hx)) (fun X hX => False.elim (hS X hX))

/-- **Lemma 2.1(4a)**: exact closing identity for number-variable substitution `substNNF x (.var y)`. -/
theorem closeTerm_substTerm_var {ηN : NumEnv} {x y k : Nat} (hy : ηN y = some k) (t : TC_Term) :
    closeTerm ηN (ProtocolC.TargetCalculus.substTerm x (.var y) t) = closeTerm (setN ηN x k) t := by
  induction t with
  | zero => rfl
  | var z =>
    by_cases hzx : z = x
    · subst hzx; simp [ProtocolC.TargetCalculus.substTerm, closeTerm, setN, hy]
    · have hne : (z == x) = false := beq_false_of_ne hzx
      simp [ProtocolC.TargetCalculus.substTerm, hne, closeTerm, setN, hzx]
  | succ _ ih => simp [ProtocolC.TargetCalculus.substTerm, closeTerm, ih]
  | add _ _ ih1 ih2 => simp [ProtocolC.TargetCalculus.substTerm, closeTerm, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [ProtocolC.TargetCalculus.substTerm, closeTerm, ih1, ih2]

theorem closeNNF_substNNF_var {ηN : NumEnv} {ηS : SetEnv} {x y k : Nat} {f : TC_NNFForm}
    (hy : ηN y = some k) (hfree : ProtocolC.TargetCalculus.freeForTermNNF x (.var y) f = true) :
    closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x (.var y) f) = closeNNF (setN ηN x k) ηS f := by
  induction f generalizing ηN ηS with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ =>
    simp [ProtocolC.TargetCalculus.substNNF, closeNNF, closeTerm_substTerm_var hy]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [ProtocolC.TargetCalculus.freeForTermNNF] at hfree
    simp [ProtocolC.TargetCalculus.substNNF, closeNNF, ih1 hy hfree.1, ih2 hy hfree.2]
  | all z f ih | ex z f ih =>
    by_cases hzx : z = x
    · subst hzx
      simp only [ProtocolC.TargetCalculus.substNNF, beq_self_eq_true, ↓reduceIte, closeNNF,
        maskN_setN_self]
    · have hne : (z == x) = false := beq_false_of_ne hzx
      by_cases hxf : x ∈ ProtocolC.TargetCalculus.freeVarsNNF f
      · simp [ProtocolC.TargetCalculus.freeForTermNNF, hne, hxf, ProtocolC.TargetCalculus.termVars] at hfree
        simp only [ProtocolC.TargetCalculus.substNNF, hne, Bool.false_eq_true, ↓reduceIte, closeNNF]
        have hy' : maskN ηN z y = some k := by simp [maskN, Ne.symm hfree.1, hy]
        rw [ih hy' hfree.2, setN_maskN_comm ηN hzx k]
      · have hxall : x ∉ ProtocolC.TargetCalculus.freeVarsNNF (.all z f) := by
          simp [ProtocolC.TargetCalculus.freeVarsNNF, hxf]
        have hxex : x ∉ ProtocolC.TargetCalculus.freeVarsNNF (.ex z f) := by
          simp [ProtocolC.TargetCalculus.freeVarsNNF, hxf]
        first
        | rw [ProtocolC.TargetCalculus.substNNF_of_not_mem hxall, closeNNF_setN_not_mem hxall]
        | rw [ProtocolC.TargetCalculus.substNNF_of_not_mem hxex, closeNNF_setN_not_mem hxex]
  | allSet _ _ ih | exSet _ _ ih =>
    simp [ProtocolC.TargetCalculus.substNNF, closeNNF, ih hy hfree]

/-- **Lemma 2.1(4b)**: exact closing identity for set-variable substitution `substSetNNF X Y`. -/
theorem closeNNF_substSetNNF_var {ηN : NumEnv} {ηS : SetEnv} {X Y : Nat} {P : SetRef}
    {f : TC_NNFForm}
    (hY : ηS Y = some P) (hfree : ProtocolC.TargetCalculus.freeForSetNNF X Y f = true) :
    closeNNF ηN ηS (ProtocolC.TargetCalculus.substSetNNF X Y f) = closeNNF ηN (setS ηS X P) f := by
  induction f generalizing ηN ηS with
  | eq _ _ | neq _ _ => rfl
  | mem t Z | nmem t Z =>
    by_cases hZX : Z = X
    · subst hZX; simp [ProtocolC.TargetCalculus.substSetNNF, closeNNF, setS, hY]
    · have hne : (Z == X) = false := beq_false_of_ne hZX
      simp [ProtocolC.TargetCalculus.substSetNNF, hne, closeNNF, setS, hZX]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [ProtocolC.TargetCalculus.freeForSetNNF] at hfree
    simp [ProtocolC.TargetCalculus.substSetNNF, closeNNF, ih1 hY hfree.1, ih2 hY hfree.2]
  | all _ _ ih | ex _ _ ih =>
    simp [ProtocolC.TargetCalculus.substSetNNF, closeNNF, ih hY hfree]
  | allSet Z f ih | exSet Z f ih =>
    by_cases hZX : Z = X
    · subst hZX
      simp only [ProtocolC.TargetCalculus.substSetNNF, beq_self_eq_true, ↓reduceIte, closeNNF,
        maskS_setS_self]
    · have hne : (Z == X) = false := beq_false_of_ne hZX
      by_cases hXf : X ∈ ProtocolC.TargetCalculus.freeSetVarsNNF f
      · simp [ProtocolC.TargetCalculus.freeForSetNNF, hne, hXf] at hfree
        simp only [ProtocolC.TargetCalculus.substSetNNF, hne, Bool.false_eq_true, ↓reduceIte, closeNNF]
        have hY' : maskS ηS Z Y = some P := by simp [maskS, Ne.symm hfree.1, hY]
        rw [ih hY' hfree.2, setS_maskS_comm ηS hZX P]
      · have hXall : X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF (.allSet Z f) := by
          simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hXf]
        have hXex : X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF (.exSet Z f) := by
          simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hXf]
        first
        | rw [ProtocolC.TargetCalculus.substSetNNF_of_not_mem hXall, closeNNF_setS_not_mem hXall]
        | rw [ProtocolC.TargetCalculus.substSetNNF_of_not_mem hXex, closeNNF_setS_not_mem hXex]

/-- **Lemma 2.1(4c)**: `TermEquiv` closing identity for ARBITRARY compound-term substitution `substNNF x u`. -/
theorem evalCTerm_closeTerm_closed {ηN : NumEnv} {u : TC_Term}
    (hClosed : ∀ z ∈ ProtocolC.TargetCalculus.termVars u, ∃ m, ηN z = some m) (ρ : Nat → Nat) :
    evalCTerm ρ (closeTerm ηN u) = evalTerm (closeTerm ηN u) := by
  induction u with
  | zero => rfl
  | var z =>
    rcases hClosed z (by simp [ProtocolC.TargetCalculus.termVars]) with ⟨m, hm⟩
    simp [closeTerm, hm, evalCTerm, evalTerm]
  | succ _ ih => simp [closeTerm, evalCTerm, evalTerm, ih hClosed]
  | add _ _ ih1 ih2 =>
    simp [closeTerm, evalCTerm, evalTerm,
      ih1 (fun z hz => hClosed z (by simp [ProtocolC.TargetCalculus.termVars, hz])),
      ih2 (fun z hz => hClosed z (by simp [ProtocolC.TargetCalculus.termVars, hz]))]
  | mul _ _ ih1 ih2 =>
    simp [closeTerm, evalCTerm, evalTerm,
      ih1 (fun z hz => hClosed z (by simp [ProtocolC.TargetCalculus.termVars, hz])),
      ih2 (fun z hz => hClosed z (by simp [ProtocolC.TargetCalculus.termVars, hz]))]

theorem closeTerm_substTerm_equiv {ηN : NumEnv} {x : Nat} {u t : TC_Term}
    (hClosed : ∀ z ∈ ProtocolC.TargetCalculus.termVars u, ∃ m, ηN z = some m) :
    CTermEquiv (closeTerm ηN (ProtocolC.TargetCalculus.substTerm x u t))
               (closeTerm (setN ηN x (evalTerm (closeTerm ηN u))) t) := by
  induction t with
  | zero => exact ctermEquiv_refl _
  | var z =>
    by_cases hzx : z = x
    · subst hzx
      intro ρ
      simp only [ProtocolC.TargetCalculus.substTerm, beq_self_eq_true, ↓reduceIte, closeTerm, setN,
        evalCTerm]
      exact evalCTerm_closeTerm_closed hClosed ρ
    · have hne : (z == x) = false := beq_false_of_ne hzx
      simp only [ProtocolC.TargetCalculus.substTerm, hne, Bool.false_eq_true, ↓reduceIte, closeTerm,
        setN, hzx]
      exact ctermEquiv_refl _
  | succ _ ih =>
    intro ρ; simp only [ProtocolC.TargetCalculus.substTerm, closeTerm, evalCTerm, ih ρ]
  | add _ _ ih1 ih2 =>
    intro ρ; simp only [ProtocolC.TargetCalculus.substTerm, closeTerm, evalCTerm, ih1 ρ, ih2 ρ]
  | mul _ _ ih1 ih2 =>
    intro ρ; simp only [ProtocolC.TargetCalculus.substTerm, closeTerm, evalCTerm, ih1 ρ, ih2 ρ]

theorem closeNNF_substNNF_termEquiv {ηN : NumEnv} {ηS : SetEnv} {x : Nat} {u : TC_Term}
    {f : TC_NNFForm}
    (hClosed : ∀ z ∈ ProtocolC.TargetCalculus.termVars u, ∃ m, ηN z = some m)
    (hfree : ProtocolC.TargetCalculus.freeForTermNNF x u f = true) :
    TermEquiv (closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x u f))
              (closeNNF (setN ηN x (evalTerm (closeTerm ηN u))) ηS f) := by
  induction f generalizing ηN ηS with
  | eq _ _ | neq _ _ =>
    exact ⟨closeTerm_substTerm_equiv hClosed, closeTerm_substTerm_equiv hClosed⟩
  | mem _ _ | nmem _ _ =>
    exact ⟨closeTerm_substTerm_equiv hClosed, setRefEquiv_refl _⟩
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [ProtocolC.TargetCalculus.freeForTermNNF] at hfree
    exact ⟨ih1 hClosed hfree.1, ih2 hClosed hfree.2⟩
  | all y f ih | ex y f ih =>
    by_cases hyx : y = x
    · subst hyx
      simp only [ProtocolC.TargetCalculus.substNNF, beq_self_eq_true, ↓reduceIte, closeNNF,
        maskN_setN_self]
      exact termEquiv_refl _
    · have hne : (y == x) = false := beq_false_of_ne hyx
      by_cases hxf : x ∈ ProtocolC.TargetCalculus.freeVarsNNF f
      · simp [ProtocolC.TargetCalculus.freeForTermNNF, hne, hxf] at hfree
        simp only [ProtocolC.TargetCalculus.substNNF, hne, Bool.false_eq_true, ↓reduceIte, closeNNF]
        have hClosed' : ∀ z ∈ ProtocolC.TargetCalculus.termVars u, ∃ m, maskN ηN y z = some m := by
          intro z hz
          have hzy : z ≠ y := fun heq => hfree.1 (heq ▸ hz)
          rcases hClosed z hz with ⟨m, hm⟩
          exact ⟨m, by simp [maskN, hzy, hm]⟩
        have hEqU : closeTerm (maskN ηN y) u = closeTerm ηN u := by
          apply closeTerm_coincide
          intro z hz
          have hzy : z ≠ y := fun heq => hfree.1 (heq ▸ hz)
          simp [maskN, hzy]
        have hRec := ih (ηS := ηS) hClosed' hfree.2
        rw [hEqU, setN_maskN_comm ηN hyx] at hRec
        exact ⟨rfl, hRec⟩
      · have hxall : x ∉ ProtocolC.TargetCalculus.freeVarsNNF (.all y f) := by
          simp [ProtocolC.TargetCalculus.freeVarsNNF, hxf]
        have hxex : x ∉ ProtocolC.TargetCalculus.freeVarsNNF (.ex y f) := by
          simp [ProtocolC.TargetCalculus.freeVarsNNF, hxf]
        first
        | (rw [ProtocolC.TargetCalculus.substNNF_of_not_mem hxall, closeNNF_setN_not_mem hxall]; exact termEquiv_refl _)
        | (rw [ProtocolC.TargetCalculus.substNNF_of_not_mem hxex, closeNNF_setN_not_mem hxex]; exact termEquiv_refl _)
  | allSet _ _ ih | exSet _ _ ih =>
    exact ⟨rfl, ih hClosed hfree⟩

/-- High rank directly on `TargetCalculus.NNFForm`. -/
def highRankNNF : TC_NNFForm → Nat
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => 0
  | .and a b | .or a b                        => highNext (max (highRankNNF a) (highRankNNF b))
  | .all _ f | .ex _ f                        => highNext (highRankNNF f)
  | .allSet _ f | .exSet _ f                  => highRankNNF f + 1

theorem highRank_closeNNF (ηN : NumEnv) (ηS : SetEnv) (f : TC_NNFForm) :
    highRank (closeNNF ηN ηS f) = highRankNNF f := by
  induction f generalizing ηN ηS with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [closeNNF, highRank, highRankNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [closeNNF, highRank, highRankNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => simp [closeNNF, highRank, highRankNNF, ih]

theorem highRankNNF_eq_zero_of_isArithmetic {f : TC_NNFForm}
    (h : ProtocolC.TargetCalculus.isArithmeticNNF f = true) : highRankNNF f = 0 := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [ProtocolC.TargetCalculus.isArithmeticNNF] at h
    simp [highRankNNF, highNext, ih1 h.1, ih2 h.2]
  | all _ _ ih | ex _ _ ih =>
    simp [ProtocolC.TargetCalculus.isArithmeticNNF] at h
    simp [highRankNNF, highNext, ih h]
  | allSet _ _ | exSet _ _ => simp [ProtocolC.TargetCalculus.isArithmeticNNF] at h

theorem isArithmeticNNF_nnf (f : TC_Form) (p : TC_Polarity) :
    ProtocolC.TargetCalculus.isArithmeticNNF (ProtocolC.TargetCalculus.nnf f p) =
    ProtocolC.TargetCalculus.isArithmetic f := by
  induction f generalizing p with
  | eq _ _ | mem _ _ => cases p <;> rfl
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    cases p <;> simp [ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.isArithmeticNNF,
      ProtocolC.TargetCalculus.isArithmetic, ih1, ih2]
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih =>
    cases p <;> simp [ProtocolC.TargetCalculus.nnf, ProtocolC.TargetCalculus.isArithmeticNNF,
      ProtocolC.TargetCalculus.isArithmetic, ih]

theorem noFreeSetVar_closeNNF_arith {ηN : NumEnv} {ηS : SetEnv} {f : TC_NNFForm}
    (hAr : ProtocolC.TargetCalculus.isArithmeticNNF f = true)
    (hS : ∀ X ∈ ProtocolC.TargetCalculus.freeSetVarsNNF f, ∃ P, ηS X = some P ∧ isArPredRef P = true) :
    noFreeSetVar (closeNNF ηN ηS f) = true := by
  induction f generalizing ηN with
  | eq _ _ | neq _ _ => rfl
  | mem _ X | nmem _ X =>
    rcases hS X (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF]) with ⟨P, hP, hArP⟩
    simp [closeNNF, hP, noFreeSetVar, hArP]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp [ProtocolC.TargetCalculus.isArithmeticNNF] at hAr
    simp [closeNNF, noFreeSetVar,
      ih1 hAr.1 (fun X hX => hS X (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hX])),
      ih2 hAr.2 (fun X hX => hS X (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hX]))]
  | all _ _ ih | ex _ _ ih => exact ih hAr hS
  | allSet _ _ | exSet _ _ => simp [ProtocolC.TargetCalculus.isArithmeticNNF] at hAr

theorem noFreeSetVar_nnfToCForm_arith {f : TC_NNFForm}
    (hAr : ProtocolC.TargetCalculus.isArithmeticNNF f = true)
    (hNoS : ∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF f) :
    noFreeSetVar (nnfToCForm f) = true :=
  noFreeSetVar_closeNNF_arith hAr (fun X hX => False.elim (hNoS X hX))

theorem highRankNNF_le_nnfLen (f : TC_NNFForm) :
    highRankNNF f ≤ ProtocolC.TargetCalculus.nnfLen f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [highRankNNF]
  | and a b ih1 ih2 | or a b ih1 ih2 =>
    simp only [highRankNNF, highNext, ProtocolC.TargetCalculus.nnfLen]
    split <;> omega
  | all x f ih | ex x f ih =>
    simp only [highRankNNF, highNext, ProtocolC.TargetCalculus.nnfLen]
    split <;> omega
  | allSet X f ih | exSet X f ih =>
    simp only [highRankNNF, ProtocolC.TargetCalculus.nnfLen]; omega

/-! ## Section 3: Standard-Model Semantic Equivalence (`A2.holds` ↔ `TC.holdsNNF`) -/

/-- Default standard-model environment `(0, ∅)` matching `TargetIFormula.lean`. -/
def defaultEnv : TC_Env := (fun _ => 0, fun _ _ => False)

theorem evalTerm_closeTerm_some (ρ : Nat → Nat) (t : TC_Term) :
    evalTerm (closeTerm (fun x => some (ρ x)) t) = ProtocolC.TargetCalculus.evalTerm ρ t := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | succ _ ih => simp [closeTerm, evalTerm, ProtocolC.TargetCalculus.evalTerm, ih]
  | add _ _ ih1 ih2 => simp [closeTerm, evalTerm, ProtocolC.TargetCalculus.evalTerm, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [closeTerm, evalTerm, ProtocolC.TargetCalculus.evalTerm, ih1, ih2]

/-- **Standard-Model Semantic Equivalence (`holds_closeNNF_iff`)**:
    For every arithmetic `TargetCalculus.NNFForm` with no free set variables and every valuation `ρ`,
    `A2ControlledDescent.holds` on the closed translation is equivalent to `TargetCalculus.holdsNNF`! -/
theorem holds_closeNNF_iff (ρ : Nat → Nat) (f : TC_NNFForm)
    (hAr : ProtocolC.TargetCalculus.isArithmeticNNF f = true)
    (hNoS : ∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF f) :
    holds (closeNNF (fun x => some (ρ x)) defaultSetEnv f) ↔
    ProtocolC.TargetCalculus.holdsNNF (ρ, fun _ _ => False) f := by
  induction f generalizing ρ with
  | eq t1 t2 =>
    simp only [closeNNF, ProtocolC.TargetCalculus.holdsNNF]
    unfold holds
    rw [evalTerm_closeTerm_some, evalTerm_closeTerm_some]
  | neq t1 t2 =>
    simp only [closeNNF, ProtocolC.TargetCalculus.holdsNNF]
    unfold holds
    rw [evalTerm_closeTerm_some, evalTerm_closeTerm_some]
  | mem _ X | nmem _ X =>
    exact False.elim (hNoS X (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF]))
  | and f1 f2 ih1 ih2 =>
    simp [ProtocolC.TargetCalculus.isArithmeticNNF] at hAr
    simp only [closeNNF, ProtocolC.TargetCalculus.holdsNNF]
    unfold holds
    exact and_congr
      (ih1 ρ hAr.1 (fun X hX => hNoS X (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hX])))
      (ih2 ρ hAr.2 (fun X hX => hNoS X (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hX])))
  | or f1 f2 ih1 ih2 =>
    simp [ProtocolC.TargetCalculus.isArithmeticNNF] at hAr
    simp only [closeNNF, ProtocolC.TargetCalculus.holdsNNF]
    unfold holds
    exact or_congr
      (ih1 ρ hAr.1 (fun X hX => hNoS X (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hX])))
      (ih2 ρ hAr.2 (fun X hX => hNoS X (by simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hX])))
  | all x f ih =>
    simp only [closeNNF, ProtocolC.TargetCalculus.holdsNNF]
    unfold holds
    apply forall_congr'
    intro k
    rw [closeNNF_substNumC]
    have hSetEq : setN (fun y => some (ρ y)) x k =
                  fun y => some (ProtocolC.TargetCalculus.updateNum ρ x k y) := by
      funext y; by_cases hy : y = x <;> simp [setN, ProtocolC.TargetCalculus.updateNum, hy]
    rw [hSetEq]
    exact ih (ProtocolC.TargetCalculus.updateNum ρ x k) hAr hNoS
  | ex x f ih =>
    simp only [closeNNF, ProtocolC.TargetCalculus.holdsNNF]
    unfold holds
    apply exists_congr
    intro k
    rw [closeNNF_substNumC]
    have hSetEq : setN (fun y => some (ρ y)) x k =
                  fun y => some (ProtocolC.TargetCalculus.updateNum ρ x k y) := by
      funext y; by_cases hy : y = x <;> simp [setN, ProtocolC.TargetCalculus.updateNum, hy]
    rw [hSetEq]
    exact ih (ProtocolC.TargetCalculus.updateNum ρ x k) hAr hNoS
  | allSet _ _ | exSet _ _ => simp [ProtocolC.TargetCalculus.isArithmeticNNF] at hAr

/-- **Closed Sentence Semantic Equivalence (`holds_nnfToCForm_iff`)**:
    For every closed arithmetic `NNFForm`, `A2.holds (nnfToCForm f) ↔ TC.holdsNNF defaultEnv f`. -/
theorem holds_nnfToCForm_iff (f : TC_NNFForm)
    (hAr : ProtocolC.TargetCalculus.isArithmeticNNF f = true)
    (hNoV : ∀ x, x ∉ ProtocolC.TargetCalculus.freeVarsNNF f)
    (hNoS : ∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF f) :
    holds (nnfToCForm f) ↔ ProtocolC.TargetCalculus.holdsNNF defaultEnv f := by
  rw [← closeNNF_eq_nnfToCForm (fun _ => some 0) defaultSetEnv hNoV hNoS]
  exact holds_closeNNF_iff (fun _ => 0) f hAr hNoS

/-- **Existential Witness Semantic Equivalence (`holds_exNum_witness_iff`)**:
    On any closed arithmetic existential sentence `.ex x body`, a numerical witness `u : Nat`
    satisfies `A2.holds (substNumC x u (nnfToCForm body))` iff it satisfies
    `TC.holdsNNF (envUpdateNum defaultEnv x u) body`! -/
theorem holds_exNum_witness_iff (x : Nat) (body : TC_NNFForm)
    (hAr : ProtocolC.TargetCalculus.isArithmeticNNF body = true)
    (hNoV : ∀ y, y ∉ ProtocolC.TargetCalculus.freeVarsNNF (.ex x body))
    (hNoS : ∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF body) (u : Nat) :
    holds (substNumC x u (nnfToCForm body)) ↔
    ProtocolC.TargetCalculus.holdsNNF (ProtocolC.TargetCalculus.envUpdateNum defaultEnv x u) body := by
  have hMask : closeNNF (maskN (fun _ => some 0) x) defaultSetEnv body = nnfToCForm body := by
    apply closeNNF_coincide
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [maskN]
      · exfalso; apply hNoV y
        simp [ProtocolC.TargetCalculus.freeVarsNNF, hy, hyx]
    · intro X hX; exact False.elim (hNoS X hX)
  rw [← hMask, closeNNF_substNumC]
  have hSetEq : setN (fun _ => some 0) x u =
                fun y => some (ProtocolC.TargetCalculus.updateNum (fun _ => 0) x u y) := by
    funext y; by_cases hy : y = x <;> simp [setN, ProtocolC.TargetCalculus.updateNum, hy]
  rw [hSetEq]
  exact holds_closeNNF_iff (ProtocolC.TargetCalculus.updateNum (fun _ => 0) x u) body hAr hNoS

/-! ## Section 4: Proof Metrics, Initial `H0`/`H2` Ordinals & `≤ 8 * L^2 + 32 * L + 29` Vertex Bound -/

/-- BI-nesting depth `b(p)` matching Manuscript Section 2.3 (`proof_metrics(p)[0]`). -/
def proofBIDepth : {Γ : List TC_NNFForm} → TC_RWProof Γ → Nat
  | _, .ax1 _ _ _ | _, .ax2Subst _ _ _ _ _ _ | _, .ia _ _ _ | _, .ca _ _ _ _ _ _
  | _, .reflex _ _ | _, .addzero _ _ | _, .addsucc _ _ _ | _, .mulzero _ _
  | _, .mulsucc _ _ _ | _, .succinj _ _ _ | _, .succnonzero _ _ => 0
  | _, .or0 _ _ _ p | _, .or1 _ _ _ p | _, .allNum _ _ _ _ _ _ _ p
  | _, .allSet _ _ _ _ _ _ _ p | _, .exNum _ _ _ _ _ p | _, .exSet _ _ _ _ _ p
  | _, .wk _ p => proofBIDepth p
  | _, .and _ _ _ p1 p2 | _, .cut _ _ p1 p2 => max (proofBIDepth p1) (proofBIDepth p2)
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p2 =>
      proofBIDepth p2 + 1

/-- Proof height `h(p)` matching Manuscript Section 2.3 (`proof_metrics(p)[1]`). -/
def proofHeight : {Γ : List TC_NNFForm} → TC_RWProof Γ → Nat
  | _, .ax1 _ _ _ | _, .ax2Subst _ _ _ _ _ _ | _, .ia _ _ _ | _, .ca _ _ _ _ _ _
  | _, .reflex _ _ | _, .addzero _ _ | _, .addsucc _ _ _ | _, .mulzero _ _
  | _, .mulsucc _ _ _ | _, .succinj _ _ _ | _, .succnonzero _ _ => 0
  | _, .or0 _ _ _ p | _, .or1 _ _ _ p | _, .allNum _ _ _ _ _ _ _ p
  | _, .allSet _ _ _ _ _ _ _ p | _, .exNum _ _ _ _ _ p | _, .exSet _ _ _ _ _ p =>
      proofHeight p + 1
  | _, .wk _ p => proofHeight p
  | _, .and _ _ _ p1 p2 | _, .cut _ _ p1 p2 => max (proofHeight p1) (proofHeight p2) + 1
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p2 =>
      proofHeight p2 + 1

/-- High-cut rank budget `d(p)` matching Manuscript Section 2.3 (`h0_high_bound`). -/
def proofHighBound : {Γ : List TC_NNFForm} → TC_RWProof Γ → Nat
  | _, .ax1 _ _ _ | _, .ax2Subst _ _ _ _ _ _ | _, .ia _ _ _ | _, .ca _ _ _ _ _ _
  | _, .reflex _ _ | _, .addzero _ _ | _, .addsucc _ _ _ | _, .mulzero _ _
  | _, .mulsucc _ _ _ | _, .succinj _ _ _ | _, .succnonzero _ _ => 0
  | _, .or0 _ _ _ p | _, .or1 _ _ _ p | _, .allNum _ _ _ _ _ _ _ p
  | _, .allSet _ _ _ _ _ _ _ p | _, .exNum _ _ _ _ _ p | _, .exSet _ _ _ _ _ p
  | _, .wk _ p => proofHighBound p
  | _, .and _ _ _ p1 p2 => max (proofHighBound p1) (proofHighBound p2)
  | _, .cut _ f p1 p2 => max (highRankNNF f) (max (proofHighBound p1) (proofHighBound p2))
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p2 =>
      max 5 (proofHighBound p2)

/-- Exact initial `H0` ordinal `ω^{b(p)+1} · (h(p)+2)` (Manuscript Proposition 2.1). -/
def initialH0Ord {Γ : List TC_NNFForm} (p : TC_RWProof Γ) : NFOrd :=
  O_omegaPowTimes (O_nat (proofBIDepth p + 1)) (proofHeight p + 2)

/-- Exact initial `H2` ordinal `ε_{exp_ω^{d(p)}(ω^{b(p)+1} · (h(p)+2))}` (Proposition 3.3). -/
def initialH2Ord {Γ : List TC_NNFForm} (p : TC_RWProof Γ) : NFOrd :=
  mkPhi1 (iterOmegaPow (proofHighBound p) (initialH0Ord p))

/-- Exact Gallier ordinal tree vertex count `2 * N(α_init) - 1` matching Proposition 3.3(2)
    and `ProtocolC.A2LifetimeRank28.gallierN_alphaInit`. -/
def alphaInitVerts (b h d : Nat) : Nat :=
  2 * ((h + 2) * (4 * b + 6) - 1 + 2 * d + 4) - 1

private theorem foldl_add_ge (xs : List Nat) (acc : Nat) : acc ≤ xs.foldl (· + ·) acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.foldl]
    exact Nat.le_trans (Nat.le_add_right acc x) (ih (acc + x))

private theorem groupWidth_singleton_ge (w : Nat) : w + 2 ≤ ProtocolC.TargetCalculus.groupWidth [w] := by
  simp [ProtocolC.TargetCalculus.groupWidth]; omega

private theorem groupWidth_ge_two (ws : List Nat) : 2 ≤ ProtocolC.TargetCalculus.groupWidth ws := by
  unfold ProtocolC.TargetCalculus.groupWidth
  have := foldl_add_ge ws 0
  omega

theorem proofBIDepth_le_rwLen {Γ : List TC_NNFForm} (p : TC_RWProof Γ) :
    proofBIDepth p ≤ ProtocolC.TargetCalculus.rwLen p := by
  induction p with
  | ax1 _ _ _ | ax2Subst _ _ _ _ _ _ | ia _ _ _ | ca _ _ _ _ _ _
  | reflex _ _ | addzero _ _ | addsucc _ _ _ | mulzero _ _
  | mulsucc _ _ _ | succinj _ _ _ | succnonzero _ _ =>
    simp [proofBIDepth]
  | or0 _ _ _ _ ih | or1 _ _ _ _ ih | allNum _ _ _ _ _ _ _ _ ih
  | allSet _ _ _ _ _ _ _ _ ih | exNum _ _ _ _ _ _ ih | exSet _ _ _ _ _ _ ih =>
    simp only [proofBIDepth, ProtocolC.TargetCalculus.rwLen]; omega
  | wk _ _ ih => exact ih
  | and _ _ _ _ _ ih1 ih2 | cut _ _ _ _ ih1 ih2 =>
    simp only [proofBIDepth, ProtocolC.TargetCalculus.rwLen]; omega
  | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih2 =>
    simp only [proofBIDepth, ProtocolC.TargetCalculus.rwLen]; omega

theorem proofHeight_le_rwLen {Γ : List TC_NNFForm} (p : TC_RWProof Γ) :
    proofHeight p ≤ ProtocolC.TargetCalculus.rwLen p := by
  induction p with
  | ax1 _ _ _ | ax2Subst _ _ _ _ _ _ | ia _ _ _ | ca _ _ _ _ _ _
  | reflex _ _ | addzero _ _ | addsucc _ _ _ | mulzero _ _
  | mulsucc _ _ _ | succinj _ _ _ | succnonzero _ _ =>
    simp [proofHeight]
  | or0 _ _ _ _ ih | or1 _ _ _ _ ih | allNum _ _ _ _ _ _ _ _ ih
  | allSet _ _ _ _ _ _ _ _ ih | exNum _ _ _ _ _ _ ih | exSet _ _ _ _ _ _ ih =>
    simp only [proofHeight, ProtocolC.TargetCalculus.rwLen]; omega
  | wk _ _ ih => exact ih
  | and _ _ _ _ _ ih1 ih2 | cut _ _ _ _ ih1 ih2 =>
    simp only [proofHeight, ProtocolC.TargetCalculus.rwLen]; omega
  | bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih2 =>
    simp only [proofHeight, ProtocolC.TargetCalculus.rwLen]; omega

theorem proofHighBound_le_rwLen {Γ : List TC_NNFForm} (p : TC_RWProof Γ) :
    proofHighBound p ≤ ProtocolC.TargetCalculus.rwLen p := by
  induction p with
  | ax1 _ _ _ | ax2Subst _ _ _ _ _ _ | ia _ _ _ | ca _ _ _ _ _ _
  | reflex _ _ | addzero _ _ | addsucc _ _ _ | mulzero _ _
  | mulsucc _ _ _ | succinj _ _ _ | succnonzero _ _ =>
    simp [proofHighBound]
  | or0 _ _ _ _ ih | or1 _ _ _ _ ih | allNum _ _ _ _ _ _ _ _ ih
  | allSet _ _ _ _ _ _ _ _ ih | exNum _ _ _ _ _ _ ih | exSet _ _ _ _ _ _ ih =>
    simp only [proofHighBound, ProtocolC.TargetCalculus.rwLen]; omega
  | wk _ _ ih => exact ih
  | and _ _ _ _ _ ih1 ih2 =>
    simp only [proofHighBound, ProtocolC.TargetCalculus.rwLen]; omega
  | cut side f _ _ ih1 ih2 =>
    have hf := highRankNNF_le_nnfLen f
    have hgw := groupWidth_singleton_ge (ProtocolC.TargetCalculus.nnfLen f)
    simp only [proofHighBound, ProtocolC.TargetCalculus.rwLen]; omega
  | bi side x Y Z y rel B a U b V wfSet _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih2 =>
    have h1 := groupWidth_ge_two (side.map ProtocolC.TargetCalculus.nnfLen)
    have h2 := groupWidth_ge_two ([x + 2, Y + 2, Z + 2, y + 2,
      ProtocolC.TargetCalculus.asciiLen rel, ProtocolC.TargetCalculus.nnfLen B,
      a + 2, U + 2, b + 2, V + 2, wfSet + 2])
    simp only [proofHighBound, ProtocolC.TargetCalculus.rwLen, ProtocolC.TargetCalculus.seqWidth]
    have hbi : "BI".length = 2 := rfl
    rw [hbi]; omega

/-- **Proposition 3.3(2) Exact Quadratic Vertex Bound (`alphaInitVerts_le_quad`)**:
    Whenever `b ≤ L`, `h ≤ L`, `d ≤ L`, the initial Gallier ordinal tree vertex count satisfies
    `alphaInitVerts b h d ≤ 8 * L^2 + 32 * L + 29`! -/
theorem alphaInitVerts_le_quad {L b h d : Nat} (hb : b ≤ L) (hh : h ≤ L) (hd : d ≤ L) :
    alphaInitVerts b h d ≤ 8 * L ^ 2 + 32 * L + 29 := by
  unfold alphaInitVerts
  have hmul : (h + 2) * (4 * b + 6) ≤ (L + 2) * (4 * L + 6) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hexp : (L + 2) * (4 * L + 6) = 4 * L ^ 2 + 14 * L + 12 := by
    have hsq : L ^ 2 = L * L := Nat.pow_two L
    rw [hsq]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h1 : L * (4 * L) = 4 * (L * L) := by
      rw [← Nat.mul_assoc, Nat.mul_comm L 4, Nat.mul_assoc]
    have h2 : 2 * (4 * L) = 8 * L := by omega
    have h3 : L * 6 = 6 * L := Nat.mul_comm L 6
    omega
  have hge : 1 ≤ (h + 2) * (4 * b + 6) := by
    have h1 : 2 ≤ h + 2 := by omega
    have h2 : 6 ≤ 4 * b + 6 := by omega
    exact Nat.le_trans (by decide : 1 ≤ 2 * 6) (Nat.mul_le_mul h1 h2)
  omega

/-- **Exact Initial Ordinal Vertex Bound for ANY `RWProof p`**:
    `alphaInitVerts (proofBIDepth p) (proofHeight p) (proofHighBound p) ≤ 8 * L^2 + 32 * L + 29`
    where `L = rwLen p`! -/
theorem initialH2Ord_vertex_bound {Γ : List TC_NNFForm} (p : TC_RWProof Γ) :
    alphaInitVerts (proofBIDepth p) (proofHeight p) (proofHighBound p) ≤
    8 * (ProtocolC.TargetCalculus.rwLen p) ^ 2 + 32 * ProtocolC.TargetCalculus.rwLen p + 29 :=
  alphaInitVerts_le_quad (proofBIDepth_le_rwLen p) (proofHeight_le_rwLen p) (proofHighBound_le_rwLen p)

/-! ## Section 5: Derived `ClosedH0` Gadgets (`CA`, `IA`, and Natural-Order `BI`) -/

private abbrev O_omega : NFOrd := mkOmegaPow O_one

private theorem omega_plus_nat_lt_omega_two (k : Nat) :
    ordLt (nsum O_omega (O_nat k)) (O_omegaPowTimes (O_nat 1) 2) := by
  have h2 : O_omegaPowTimes (O_nat 1) 2 = nsum O_omega O_omega := by
    simp [O_omegaPowTimes, nsum_zero_left, O_omega, O_nat, O_one]
  rw [h2]
  exact nsum_lt_right O_omega (nat_lt_omega k)

private theorem nat_lt_omega_plus (m k : Nat) :
    ordLt (O_nat m) (nsum O_omega (O_nat k)) := by
  have h1 : ordLt (O_nat m) O_omega := nat_lt_omega m
  cases k with
  | zero =>
    have h0 : O_nat 0 = O_zero := rfl
    rw [h0, nsum_zero_right]; exact h1
  | succ k' => exact ordLt_trans h1 (lt_nsum_of_pos O_omega (nat_ord_lt (by omega : 0 < k' + 1)))

private theorem omega_plus_pos (k : Nat) : ordLt O_zero (nsum O_omega (O_nat k)) :=
  nat_lt_omega_plus 0 k

private theorem omega_times_pos (b h : Nat) :
    ordLt O_zero (O_omegaPowTimes (O_nat (b + 1)) (h + 2)) :=
  omegaPowTimes_lt_exp (nat_ord_lt (by omega : 0 < b + 1)) 0 (by omega : 0 < h + 2)

private theorem omega_plus_lt_omegaPowTimes (k γ m : Nat) (hγ : 1 ≤ γ) (hm : 2 ≤ m) :
    ordLt (nsum O_omega (O_nat k)) (O_omegaPowTimes (O_nat γ) m) := by
  have h1 := omega_plus_nat_lt_omega_two k
  by_cases hγ1 : γ = 1
  · subst hγ1
    by_cases hm2 : m = 2
    · subst hm2; exact h1
    · exact ordLt_trans h1 (omegaPowTimes_lt_coeff (O_nat 1) (by omega))
  · exact ordLt_trans h1 (omegaPowTimes_lt_exp (nat_ord_lt (by omega : 1 < γ)) 2 (by omega))

/-- **Derived `CA` Gadget (`closedH0_ca`, Manuscript Prop 2.2(3))**:
    Constructs a valid `ClosedH0` derivation for any arithmetic comprehension instance `CA(x, M, U)`
    at ordinal `ω · 2` and high-cut bound `0`. -/
def closedH0_ca {Γ : List CForm} {ηN : NumEnv} {ηS : SetEnv} (hVal : ValidEnv ηN ηS)
    (x : Nat) (matrix : TC_Form) (U : Nat)
    (hAr : ProtocolC.TargetCalculus.isArithmetic matrix = true)
    (hU_fresh : U ∉ ProtocolC.TargetCalculus.allSetVars matrix)
    (hIn : closeNNF ηN ηS (ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.compForm x matrix U) .pos) ∈ Γ) :
    ClosedH0 Γ 0 (O_omegaPowTimes (O_nat 1) 2) := by
  let M_nnf := ProtocolC.TargetCalculus.nnf matrix .pos
  let M_x := closeNNF (maskN ηN x) ηS M_nnf
  have hArM : ProtocolC.TargetCalculus.isArithmeticNNF M_nnf = true := by
    dsimp [M_nnf]; rw [isArithmeticNNF_nnf]; exact hAr
  have hHighMx : highRank M_x = 0 := by
    dsimp [M_x]; rw [highRank_closeNNF]; exact highRankNNF_eq_zero_of_isArithmetic hArM
  have hNoFreeMx : noFreeSetVar M_x = true :=
    noFreeSetVar_closeNNF_arith hArM (fun X _ => hVal.2 X)
  have hU_not_free : U ∉ ProtocolC.TargetCalculus.freeSetVarsNNF M_nnf := by
    intro hm
    have hm' := (ProtocolC.TargetCalculus.mem_freeSetVarsNNF_nnf U matrix .pos).mp hm
    exact hU_fresh (ProtocolC.TargetCalculus.freeSetVars_subset_allSetVars hm')
  let P : SetRef := .pred x M_x
  have hArP : isArPredRef P = true := by simp [P, isArPredRef, hHighMx, hNoFreeMx]
  let c_ca := closeNNF ηN ηS (ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.compForm x matrix U) .pos)
  have hc_ca_eq : c_ca = .exSet U (.allNum x (.conj (.disj (negC M_x) (.mem (.var x) (.var U)))
                                                     (.disj (.nmem (.var x) (.var U)) M_x))) := by
    dsimp [c_ca, ProtocolC.TargetCalculus.compForm, ProtocolC.TargetCalculus.nnf, closeNNF]
    have hNeg : ProtocolC.TargetCalculus.nnf matrix .neg = ProtocolC.TargetCalculus.dualNNF M_nnf := by
      dsimp [M_nnf]; rw [ProtocolC.TargetCalculus.dualNNF_nnf]; rfl
    have hMaskU : closeNNF (maskN ηN x) (maskS ηS U) M_nnf = M_x := by
      apply closeNNF_coincide
      · intro _ _; rfl
      · intro Y hY
        have hYU : Y ≠ U := fun heq => hU_not_free (heq ▸ hY)
        simp [maskS, hYU]
    have hVarX : closeTerm (maskN ηN x) (.var x) = .var x := by simp [closeTerm, maskN]
    have hMaskU_self : maskS ηS U U = none := by simp [maskS]
    rw [hNeg, closeNNF_dualNNF, hMaskU, hVarX, hMaskU_self]
  have hSubstU_Mx : substSetC U P M_x = M_x := by
    have h1 : closeNNF (maskN ηN x) (maskS ηS U) M_nnf = M_x := by
      apply closeNNF_coincide
      · intro _ _; rfl
      · intro Y hY
        have hYU : Y ≠ U := fun heq => hU_not_free (heq ▸ hY)
        simp [maskS, hYU]
    calc substSetC U P M_x
        = substSetC U P (closeNNF (maskN ηN x) (maskS ηS U) M_nnf) := by rw [h1]
      _ = closeNNF (maskN ηN x) (setS ηS U P) M_nnf :=
            closeNNF_substSetC (maskN ηN x) (validEnv_onlyPreds hVal) U P M_nnf
      _ = M_x := closeNNF_setS_not_mem hU_not_free
  have hComp0 : compC c_ca (.pred x M_x) =
      .allNum x (.conj (.disj (negC M_x) (.mem (.var x) P))
                       (.disj (.nmem (.var x) P) M_x)) := by
    rw [hc_ca_eq]
    simp only [compC, substSetC, beq_self_eq_true, ↓reduceIte, ← negC_substSetC, hSubstU_Mx, P]
  let c_all := compC c_ca (.pred x M_x)
  have hD2_ca : isDisj2 c_ca = true := by rw [hc_ca_eq]; rfl
  have hWT_ca : WellTypedIdx c_ca (.pred x M_x) := by
    rw [hc_ca_eq]; exact ⟨hHighMx, hNoFreeMx⟩
  refine .rep ?_ (subseq_refl Γ) (Nat.le_refl 0)
    (omega_plus_nat_lt_omega_two 7) (omega_times_pos 0 0)
  -- CA0: Disj on c_ca at P (ω+7 → ω+6)
  refine .disj c_ca (.pred x M_x) hIn hD2_ca hWT_ca (omega_plus_pos 7) ?_
    (subseq_refl _) (Nat.le_refl 0) (nsum_lt_right O_omega (nat_ord_lt (by omega : 6 < 7)))
  -- CA1: Conj on c_all at any n : Nat (ω+6 → 2r+8)
  have hC2_all : isConj2 c_all = true := by dsimp [c_all]; rw [hComp0]; rfl
  refine .conj c_all (List.mem_cons_self ..) hC2_all (omega_plus_pos 6)
    (fun ξ => match ξ with
      | .num n => (compC c_all (.num n) :: c_all :: Γ, 0, O_nat (2 * arRank (substNumC x n M_x) + 8))
      | _      => (c_all :: Γ, 0, O_zero))
    (fun ξ hWT1 => ?_)
    (fun ξ hWT1 => by
      dsimp [c_all] at hWT1; rw [hComp0] at hWT1
      cases ξ <;> simp [WellTypedIdx] at hWT1
      exact subseq_refl _)
    (fun ξ hWT1 => by
      dsimp [c_all] at hWT1; rw [hComp0] at hWT1
      cases ξ <;> simp [WellTypedIdx] at hWT1
      exact Nat.le_refl 0)
    (fun ξ hWT1 => by
      dsimp [c_all] at hWT1; rw [hComp0] at hWT1
      cases ξ <;> simp [WellTypedIdx] at hWT1
      exact nat_lt_omega_plus _ 6)
  dsimp [c_all] at hWT1; rw [hComp0] at hWT1
  cases ξ with
  | num n =>
    let M_n := substNumC x n M_x
    have hHighMn : highRank M_n = 0 := by dsimp [M_n]; rw [highRank_substNumC]; exact hHighMx
    have hNoFreeMn : noFreeSetVar M_n = true := by
      dsimp [M_n]; rw [noFreeSetVar_substNumC]; exact hNoFreeMx
    have hComp1 : compC c_all (.num n) =
        .conj (.disj (negC M_n) (.mem (.num n) P)) (.disj (.nmem (.num n) P) M_n) := by
      dsimp [c_all]; rw [hComp0]
      simp [compC, substNumC, substTerm, negC_substNumC, M_n]
    let c_iff := compC c_all (.num n)
    have hC2_iff : isConj2 c_iff = true := by dsimp [c_iff]; rw [hComp1]; rfl
    let Γ2 := c_iff :: c_all :: Γ
    -- CA2: Conj on c_iff at bit d (2r+8 → 2r+7)
    refine .conj c_iff (List.mem_cons_self ..) hC2_iff (nat_ord_lt (by dsimp [M_n]; omega : 0 < 2 * arRank M_n + 8))
      (fun ξ2 => (compC c_iff ξ2 :: Γ2, 0, O_nat (2 * arRank M_n + 7)))
      (fun ξ2 hWT2 => ?_)
      (fun _ _ => subseq_refl _)
      (fun _ _ => Nat.le_refl 0)
      (fun _ _ => nat_ord_lt (by dsimp [M_n]; omega))
    dsimp [c_iff] at hWT2; rw [hComp1] at hWT2
    cases ξ2 with
    | bit d =>
      cases d with
      | false =>
        let imp0 := compC c_iff (.bit false)
        have hImp0 : imp0 = .disj (negC M_n) (.mem (.num n) P) := by
          dsimp [imp0, c_iff]; rw [hComp1]; rfl
        have hD2_0 : isDisj2 imp0 = true := by rw [hImp0]; rfl
        have hWT_0a : WellTypedIdx imp0 (.bit false) := by rw [hImp0]; trivial
        have hWT_0b : WellTypedIdx imp0 (.bit true) := by rw [hImp0]; trivial
        -- CA3: Disj 0 → negC M_n (2r+7 → 2r+6)
        refine .disj imp0 (.bit false) (List.mem_cons_self ..) hD2_0 hWT_0a
          (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 7)) ?_
          (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega : 2 * arRank M_n + 6 < 2 * arRank M_n + 7))
        -- CA4: Disj 1 → mem n P (2r+6 → 2r+5)
        refine .disj imp0 (.bit true) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hD2_0 hWT_0b
          (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 6)) ?_
          (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega : 2 * arRank M_n + 5 < 2 * arRank M_n + 6))
        -- CA5: Conj on mem n P → M_n (2r+5 → 2r+2)
        have hComp0a : compC imp0 (.bit false) = negC M_n := by rw [hImp0]; rfl
        have hComp0b : compC imp0 (.bit true) = .mem (.num n) P := by rw [hImp0]; rfl
        have hMemIn : CForm.mem (.num n) P ∈ compC imp0 (.bit true) :: compC imp0 (.bit false) :: imp0 :: Γ2 := by
          rw [← hComp0b]; exact List.mem_cons_self ..
        have hNegIn : negC M_n ∈ compC imp0 (.bit true) :: compC imp0 (.bit false) :: imp0 :: Γ2 := by
          rw [← hComp0a]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        refine .conj (.mem (.num n) P) hMemIn rfl (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 5))
          (fun _ => (M_n :: compC imp0 (.bit true) :: compC imp0 (.bit false) :: imp0 :: Γ2,
                     0, O_nat (2 * arRank M_n + 2)))
          (fun ξ3 hWT3 =>
            .id M_n hHighMn hNoFreeMn (List.mem_cons_self ..) (List.mem_cons_of_mem _ hNegIn))
          (fun ξ3 hWT3 => by
            cases ξ3 <;> simp [P, WellTypedIdx] at hWT3
            simp [compC, P, evalTerm, M_n]; exact subseq_refl _)
          (fun _ _ => Nat.le_refl 0)
          (fun _ _ => nat_ord_lt (by omega))
      | true =>
        let imp1 := compC c_iff (.bit true)
        have hImp1 : imp1 = .disj (.nmem (.num n) P) M_n := by
          dsimp [imp1, c_iff]; rw [hComp1]; rfl
        have hD2_1 : isDisj2 imp1 = true := by rw [hImp1]; rfl
        have hWT_1a : WellTypedIdx imp1 (.bit false) := by rw [hImp1]; trivial
        have hWT_1b : WellTypedIdx imp1 (.bit true) := by rw [hImp1]; trivial
        -- CA3: Disj 0 → nmem n P (2r+7 → 2r+6)
        refine .disj imp1 (.bit false) (List.mem_cons_self ..) hD2_1 hWT_1a
          (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 7)) ?_
          (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega : 2 * arRank M_n + 6 < 2 * arRank M_n + 7))
        -- CA4: Disj 1 → M_n (2r+6 → 2r+5)
        refine .disj imp1 (.bit true) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hD2_1 hWT_1b
          (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 6)) ?_
          (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega : 2 * arRank M_n + 5 < 2 * arRank M_n + 6))
        -- CA5: Disj .unit on nmem n P → negC M_n (2r+5 → 2r+2)
        have hComp1a : compC imp1 (.bit false) = .nmem (.num n) P := by rw [hImp1]; rfl
        have hComp1b : compC imp1 (.bit true) = M_n := by rw [hImp1]; rfl
        have hNmemIn : CForm.nmem (.num n) P ∈ compC imp1 (.bit true) :: compC imp1 (.bit false) :: imp1 :: Γ2 := by
          rw [← hComp1a]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        have hMnIn : M_n ∈ compC imp1 (.bit true) :: compC imp1 (.bit false) :: imp1 :: Γ2 := by
          rw [← hComp1b]; exact List.mem_cons_self ..
        have hWT_nm : WellTypedIdx (.nmem (.num n) P) .unit := hHighMx
        refine .disj (.nmem (.num n) P) .unit hNmemIn rfl hWT_nm
          (nat_ord_lt (by omega : 0 < 2 * arRank M_n + 5))
          (.id M_n hHighMn hNoFreeMn (List.mem_cons_of_mem _ hMnIn) (List.mem_cons_self ..))
          (by simp [compC, P, evalTerm, M_n]; exact subseq_refl _)
          (Nat.le_refl 0)
          (nat_ord_lt (by omega))
    | _ => simp [WellTypedIdx] at hWT2
  | _ => simp [WellTypedIdx] at hWT1

/-- Inductive chain helper for `IA` (Manuscript Prop 2.2(4): `IA_Chain → IA_And → Id`). -/
private def closedH0_iaChain (x : Nat) (P : SetRef) (hArP : isArPredRef P = true) :
    ∀ (n : Nat) {Γ : List CForm},
      CForm.nmem (.num 0) P ∈ Γ →
      CForm.exNum x (.conj (.mem (.var x) P) (.nmem (.succ (.var x)) P)) ∈ Γ →
      CForm.mem (.num n) P ∈ Γ →
      ClosedH0 Γ 0 (O_nat (2 * arRank (.mem (.num 0) P) + 3 + 2 * n))
  | 0, Γ, h0, _, hMem =>
    have hHigh0 : highRank (.mem (.num 0) P) = 0 := rfl
    have hNoFree0 : noFreeSetVar (.mem (.num 0) P) = true := hArP
    .rep (.id (.mem (.num 0) P) hHigh0 hNoFree0 hMem h0)
      (subseq_refl Γ) (Nat.le_refl 0)
      (nat_ord_lt (by omega : 2 * arRank (.mem (.num 0) P) + 2 < 2 * arRank (.mem (.num 0) P) + 3 + 2 * 0))
      (nat_ord_lt (by omega : 0 < 2 * arRank (.mem (.num 0) P) + 3 + 2 * 0))
  | k + 1, Γ, h0, hStep, hMem =>
    let rP := arRank (.mem (.num 0) P)
    let negStep := CForm.exNum x (.conj (.mem (.var x) P) (.nmem (.succ (.var x)) P))
    let inst := CForm.conj (.mem (.num k) P) (.nmem (.succ (.num k)) P)
    have hCompStep : compC negStep (.num k) = inst := by
      simp [negStep, inst, compC, substNumC, substTerm]
    -- IA_Chain (k+1) → IA_And
    .disj negStep (.num k) hStep rfl trivial
      (nat_ord_lt (by omega : 0 < 2 * rP + 3 + 2 * (k + 1)))
      -- IA_And: Conj on inst
      (.conj inst (by rw [← hCompStep]; exact List.mem_cons_self ..) rfl
        (nat_ord_lt (by omega : 0 < 2 * rP + 2 + 2 * (k + 1)))
        (fun ξ => match ξ with
          | .bit false => (.mem (.num k) P :: compC negStep (.num k) :: Γ, 0, O_nat (2 * rP + 3 + 2 * k))
          | .bit true  => (.nmem (.succ (.num k)) P :: compC negStep (.num k) :: Γ, 0, O_nat (2 * rP + 2))
          | _          => (Γ, 0, O_zero))
        (fun ξ hWT =>
          match ξ with
          | .bit false =>
            closedH0_iaChain x P hArP k
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h0))
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hStep))
              (List.mem_cons_self ..)
          | .bit true =>
            have hTE : TermEquiv (.mem (.num (k + 1)) P) (.mem (.succ (.num k)) P) :=
              ⟨fun _ => rfl, setRefEquiv_refl P⟩
            have hRankEq : arRank (.mem (.num (k + 1)) P) = rP := rfl
            hRankEq ▸ arTermEquivId (arRank (.mem (.num (k + 1)) P))
              (.mem (.num (k + 1)) P) (.mem (.succ (.num k)) P) (Nat.le_refl _) rfl hArP hTE
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hMem))
              (List.mem_cons_self ..)
          | .num _ | .pred _ _ | .unit => False.elim hWT)
        (fun ξ hWT => by
          cases ξ with
          | bit b => cases b <;> simp [inst, compC, subseq_refl]
          | _ => cases hWT)
        (fun ξ hWT => by
          cases ξ with
          | bit b => cases b <;> exact Nat.le_refl 0
          | _ => cases hWT)
        (fun ξ hWT => by
          cases ξ with
          | bit b => cases b <;> exact nat_ord_lt (by omega)
          | _ => cases hWT))
      (subseq_refl _) (Nat.le_refl 0)
      (nat_ord_lt (by omega : 2 * rP + 2 + 2 * (k + 1) < 2 * rP + 3 + 2 * (k + 1)))

/-- **Derived `IA` Gadget (`closedH0_ia`, Manuscript Prop 2.2(4))**:
    Constructs a valid `ClosedH0` derivation for any second-order induction axiom `IA(x, U)`
    at ordinal `ω · 2` and high-cut bound `0`. -/
def closedH0_ia {Γ : List CForm} {ηN : NumEnv} {ηS : SetEnv} (x U : Nat)
    (hIn : closeNNF ηN ηS (ProtocolC.TargetCalculus.inductionForm x U) ∈ Γ) :
    ClosedH0 Γ 0 (O_omegaPowTimes (O_nat 1) 2) := by
  let c_ia := closeNNF ηN ηS (ProtocolC.TargetCalculus.inductionForm x U)
  have hc_ia_eq : c_ia =
      .allSet U (.disj (.disj (.nmem (.num 0) (.var U))
                              (.exNum x (.conj (.mem (.var x) (.var U))
                                               (.nmem (.succ (.var x)) (.var U)))))
                       (.allNum x (.mem (.var x) (.var U)))) := by
    dsimp [c_ia, ProtocolC.TargetCalculus.inductionForm, ProtocolC.TargetCalculus.nnf,
           ProtocolC.TargetCalculus.Polarity.flip, closeNNF]
    have hXm : maskN ηN x x = none := by simp [maskN]
    have hU : maskS ηS U U = none := by simp [maskS]
    simp [closeTerm, hXm, hU]
  refine .rep ?_ (subseq_refl Γ) (Nat.le_refl 0)
    (omega_plus_nat_lt_omega_two 7) (omega_times_pos 0 0)
  have hC2_ia : isConj2 c_ia = true := by rw [hc_ia_eq]; rfl
  -- IA_Unpack: Conj on c_ia at any arithmetic predicator P (ω+7 → ω+6)
  refine .conj c_ia hIn hC2_ia (omega_plus_pos 7)
    (fun ξ => (compC c_ia ξ :: Γ, 0, nsum O_omega (O_nat 6)))
    (fun ξ hWT => ?_)
    (fun _ _ => subseq_refl _)
    (fun _ _ => Nat.le_refl 0)
    (fun _ _ => nsum_lt_right O_omega (nat_ord_lt (by omega : 6 < 7)))
  rw [hc_ia_eq] at hWT
  cases ξ with
  | pred j φ =>
    let P : SetRef := .pred j φ
    have hArP : isArPredRef P = true := by
      simp [P, isArPredRef, hWT.1, hWT.2]
    let d1 := compC c_ia (.pred j φ)
    let d2 := CForm.disj (.nmem (.num 0) P)
                (.exNum x (.conj (.mem (.var x) P) (.nmem (.succ (.var x)) P)))
    let aAll := CForm.allNum x (.mem (.var x) P)
    have hd1 : d1 = .disj d2 aAll := by
      dsimp [d1]; rw [hc_ia_eq]
      simp [d2, aAll, P, compC, substSetC]
    have hD2_1 : isDisj2 d1 = true := by rw [hd1]; rfl
    have hWT_1a : WellTypedIdx d1 (.bit false) := by rw [hd1]; trivial
    have hWT_1b : WellTypedIdx d1 (.bit true) := by rw [hd1]; trivial
    -- IA_U1: Disj 0 on d1 → d2 (ω+6 → ω+5)
    refine .disj d1 (.bit false) (List.mem_cons_self ..) hD2_1 hWT_1a (omega_plus_pos 6) ?_
      (subseq_refl _) (Nat.le_refl 0) (nsum_lt_right O_omega (nat_ord_lt (by omega : 5 < 6)))
    -- IA_U2: Disj 1 on d1 → aAll (ω+5 → ω+4)
    refine .disj d1 (.bit true) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) hD2_1 hWT_1b
      (omega_plus_pos 5) ?_
      (subseq_refl _) (Nat.le_refl 0) (nsum_lt_right O_omega (nat_ord_lt (by omega : 4 < 5)))
    have hComp1a : compC d1 (.bit false) = d2 := by rw [hd1]; rfl
    have hComp1b : compC d1 (.bit true) = aAll := by rw [hd1]; rfl
    -- IA_U3: Disj 0 on d2 → nmem 0 P (ω+4 → ω+3)
    refine .disj d2 (.bit false)
      (by rw [← hComp1a]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl trivial
      (omega_plus_pos 4) ?_
      (subseq_refl _) (Nat.le_refl 0) (nsum_lt_right O_omega (nat_ord_lt (by omega : 3 < 4)))
    -- IA_U4: Disj 1 on d2 → negStep (ω+3 → ω+2)
    refine .disj d2 (.bit true)
      (by rw [← hComp1a]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      rfl trivial (omega_plus_pos 3) ?_
      (subseq_refl _) (Nat.le_refl 0) (nsum_lt_right O_omega (nat_ord_lt (by omega : 2 < 3)))
    -- IA_U5: Conj on aAll at n : Nat (ω+2 → IA_Chain)
    let Γ5 := compC d2 (.bit true) :: compC d2 (.bit false) :: compC d1 (.bit true) ::
              compC d1 (.bit false) :: d1 :: Γ
    have hAllIn : aAll ∈ Γ5 := by
      dsimp [Γ5]; rw [← hComp1b]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    have h0In : CForm.nmem (.num 0) P ∈ Γ5 :=
      List.mem_cons_of_mem _ (List.mem_cons_self ..)
    have hStepIn : CForm.exNum x (.conj (.mem (.var x) P) (.nmem (.succ (.var x)) P)) ∈ Γ5 :=
      List.mem_cons_self ..
    refine .conj aAll hAllIn rfl (omega_plus_pos 2)
      (fun ξ2 => match ξ2 with
        | .num n => (.mem (.num n) P :: Γ5, 0, O_nat (2 * arRank (.mem (.num 0) P) + 3 + 2 * n))
        | _      => (Γ5, 0, O_zero))
      (fun ξ2 hWT2 =>
        match ξ2 with
        | .num n =>
          closedH0_iaChain x P hArP n
            (List.mem_cons_of_mem _ h0In)
            (List.mem_cons_of_mem _ hStepIn)
            (List.mem_cons_self ..)
        | .bit _ | .pred _ _ | .unit => False.elim hWT2)
      (fun ξ2 hWT2 => by
        cases ξ2 with
        | num n => simp only [aAll, compC, substNumC, substTerm, beq_self_eq_true, ↓reduceIte]; exact subseq_refl _
        | _ => cases hWT2)
      (fun ξ2 hWT2 => by
        cases ξ2 with
        | num _ => exact Nat.le_refl 0
        | _ => cases hWT2)
      (fun ξ2 hWT2 => by
        cases ξ2 with
        | num _ => exact nat_lt_omega_plus _ 2
        | _ => cases hWT2)
  | _ => cases hWT

/-- Helper: extract the exact gap-variable witness and arithmetic inequality for `naturalRelation`. -/
private theorem naturalRelation_counter_ge
    {x y a k j : Nat} {rel : TC_Form} {ηN : NumEnv} {ηS : SetEnv}
    (hNat : ProtocolC.TargetCalculus.naturalRelation rel y x = true)
    (hfree_a : ProtocolC.TargetCalculus.freeForTerm x (.var a) rel = true)
    (hya : y ≠ a) (hjk : k ≤ j) :
    let atA := ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.substForm x (.var a) rel) .pos
    let negAtA := negC (closeNNF (setN (setN ηN a k) y j) ηS atA)
    isConj2 negAtA = true ∧
    ∀ ξ, WellTypedIdx negAtA ξ → isTrueLit (compC negAtA ξ) = true := by
  unfold ProtocolC.TargetCalculus.naturalRelation at hNat
  by_cases hxy : x = y
  · subst hxy; simp at hNat
  · have hxyb : (x == y) = false := beq_false_of_ne hxy
    simp only [hxyb, Bool.false_eq_true, ↓reduceIte] at hNat
    cases rel with
    | ex g body =>
      cases body with
      | eq lhs rhs =>
        cases rhs with
        | var x' =>
          by_cases hbad : (x' != x || g == x || g == y) = true
          · simp [hbad] at hNat
          · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hNat
            simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or] at hbad
            have hx' : x' = x := by
              cases Classical.em (x' = x) with
              | inl heq => exact heq
              | inr hne => exact False.elim (hbad.1.1 hne)
            have hgx : g ≠ x := hbad.1.2
            have hgy : g ≠ y := hbad.2
            cases hx'
            have hga : g ≠ a := by
              have hgx_b : (g == x) = false := beq_false_of_ne hgx
              have hxin : x ∈ ProtocolC.TargetCalculus.freeVars (.eq lhs (.var x)) := by
                simp [ProtocolC.TargetCalculus.freeVars, ProtocolC.TargetCalculus.termVars]
              simp [ProtocolC.TargetCalculus.freeForTerm, hgx_b, hxin,
                ProtocolC.TargetCalculus.termVars] at hfree_a
              exact hfree_a
            simp only [Bool.or_eq_true, beq_iff_eq] at hNat
            have hgxb : (g == x) = false := beq_false_of_ne hgx
            have hyxb : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
            have hEqA : maskN (setN (setN ηN a k) y j) g a = some k := by
              simp [maskN, setN, Ne.symm hga, Ne.symm hya]
            have hEqY : maskN (setN (setN ηN a k) y j) g y = some j := by
              simp [maskN, setN, Ne.symm hgy]
            have hEqG : maskN (setN (setN ηN a k) y j) g g = none := by
              simp [maskN]
            rcases hNat with ((rfl | rfl) | rfl) | rfl
            · refine ⟨by simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, negC, isConj2], fun ξ hWT => ?_⟩
              cases ξ with
              | num gv =>
                simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                  hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, closeTerm, negC,
                  hEqA, hEqY, hEqG, compC, substNumC, substTerm, isTrueLit, evalTerm]
                omega
              | _ =>
                simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                  hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, negC, WellTypedIdx] at hWT
            · refine ⟨by simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, negC, isConj2], fun ξ hWT => ?_⟩
              cases ξ with
              | num gv =>
                simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                  hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, closeTerm, negC,
                  hEqA, hEqY, hEqG, compC, substNumC, substTerm, isTrueLit, evalTerm]
                omega
              | _ =>
                simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                  hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, negC, WellTypedIdx] at hWT
            · refine ⟨by simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, negC, isConj2], fun ξ hWT => ?_⟩
              cases ξ with
              | num gv =>
                simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                  hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, closeTerm, negC,
                  hEqA, hEqY, hEqG, compC, substNumC, substTerm, isTrueLit, evalTerm]
                omega
              | _ =>
                simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                  hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, negC, WellTypedIdx] at hWT
            · refine ⟨by simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, negC, isConj2], fun ξ hWT => ?_⟩
              cases ξ with
              | num gv =>
                simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                  hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, closeTerm, negC,
                  hEqA, hEqY, hEqG, compC, substNumC, substTerm, isTrueLit, evalTerm]
                omega
              | _ =>
                simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.substTerm,
                  hgxb, hyxb, ProtocolC.TargetCalculus.nnf, closeNNF, negC, WellTypedIdx] at hWT
        | _ => simp at hNat
      | _ => simp at hNat
    | _ => simp at hNat

/-- **Derived Natural-Order `BI` Unfolding Gadget (`closedH0_bi`, Manuscript Prop 2.1(10) & 2.2(5))**:
    Given the compiled recursive step family `mkP2` for `p2` and `checkDomain`'s natural-order
    hypotheses, constructs `ClosedH0 (closeSeq ηN ηS (biValue b V :: side)) (max 5 d2) (ω^{b2+2}·(h2+3))`! -/
noncomputable def closedH0_bi
    {side : List TC_NNFForm} {x Y Z y : Nat} {rel : TC_Form} {B : TC_NNFForm}
    {a U b V b2 h2 d2 : Nat}
    {ηN : NumEnv} {ηS : SetEnv} (hVal : ValidEnv ηN ηS)
    (hya : y ≠ a)
    (hYZ : Y ≠ Z) (hZU : Z ≠ U) (hZV : Z ≠ V)
    (hrel_arith : ProtocolC.TargetCalculus.isArithmetic rel = true)
    (hB_arith : ProtocolC.TargetCalculus.isArithmeticNNF B = true)
    (hNat : ProtocolC.TargetCalculus.naturalRelation rel y x = true)
    (hy_B : y ∉ ProtocolC.TargetCalculus.freeVarsNNF B)
    (ha_side : ∀ q ∈ side, a ∉ ProtocolC.TargetCalculus.freeVarsNNF q)
    (hU_side : ∀ q ∈ side, U ∉ ProtocolC.TargetCalculus.freeSetVarsNNF q)
    (ha_B : a ∉ ProtocolC.TargetCalculus.freeVarsNNF B)
    (hU_B : U ∉ ProtocolC.TargetCalculus.freeSetVarsNNF B)
    (hfree_rel_a : ProtocolC.TargetCalculus.freeForTerm x (.var a) rel = true)
    (hfree_B_y : ProtocolC.TargetCalculus.freeForTermNNF x (.var y) B = true)
    (hfree_B_a : ProtocolC.TargetCalculus.freeForTermNNF x (.var a) B = true)
    (hfree_B_b : ProtocolC.TargetCalculus.freeForTermNNF x (.var b) B = true)
    (hfree_B_aU : ProtocolC.TargetCalculus.freeForSetNNF Y U (ProtocolC.TargetCalculus.substNNF x (.var a) B) = true)
    (hfree_B_bV : ProtocolC.TargetCalculus.freeForSetNNF Y V (ProtocolC.TargetCalculus.substNNF x (.var b) B) = true)
    (mkP2 : ∀ (k : Nat) (Q : SetRef), isArPredRef Q = true →
      ClosedH0 (closeSeq (setN ηN a k) (setS ηS U Q)
        (ProtocolC.TargetCalculus.biCounter x Y Z y a rel B ::
         ProtocolC.TargetCalculus.biValue x Y Z a U B :: side))
        d2 (O_omegaPowTimes (O_nat (b2 + 1)) (h2 + 2))) :
    ClosedH0 (closeSeq ηN ηS (ProtocolC.TargetCalculus.biValue x Y Z b V B :: side))
      (max 5 d2) (O_omegaPowTimes (O_nat (b2 + 2)) (h2 + 3)) := by
  let Γ := closeSeq ηN ηS side
  let γ := b2 + 1
  let H := h2 + 6
  let bp := max 5 d2
  let valC (k : Nat) (Q : SetRef) : CForm :=
    .exSet Z (closeNNF (setN ηN x k) (maskS (setS ηS Y Q) Z) B)
  -- Helper: closing `biValue a U` under `(setN ηN a k, setS ηS U Q)` equals `valC k Q`.
  have hValAU : ∀ (k : Nat) (Q : SetRef),
      closeNNF (setN ηN a k) (setS ηS U Q) (ProtocolC.TargetCalculus.biValue x Y Z a U B) = valC k Q := by
    intro k Q
    dsimp [ProtocolC.TargetCalculus.biValue, closeNNF, valC]
    congr 1
    have hU_eq : maskS (setS ηS U Q) Z U = some Q := by simp [maskS, setS, Ne.symm hZU]
    have ha_eq : setN ηN a k a = some k := by simp [setN]
    rw [closeNNF_substSetNNF_var hU_eq hfree_B_aU, closeNNF_substNNF_var ha_eq hfree_B_a]
    apply closeNNF_coincide
    · intro z hz
      have hza : z ≠ a := fun heq => ha_B (heq ▸ hz)
      by_cases hzx : z = x <;> simp [setN, hzx, hza]
    · intro W hW
      have hWU : W ≠ U := fun heq => hU_B (heq ▸ hW)
      by_cases hWZ : W = Z
      · subst hWZ; simp [setS, maskS, hYZ.symm]
      · by_cases hWY : W = Y
        · subst hWY; simp [setS, maskS, hYZ]
        · simp [setS, maskS, hWZ, hWY, hWU]
  -- Helper: closing `biValue b V` under `(ηN, ηS)` equals `valC k_b Q_V`.
  have hValBV : ∀ (kb : Nat) (QV : SetRef), ηN b = some kb → ηS V = some QV →
      closeNNF ηN ηS (ProtocolC.TargetCalculus.biValue x Y Z b V B) = valC kb QV := by
    intro kb QV hkb hQV
    dsimp [ProtocolC.TargetCalculus.biValue, closeNNF, valC]
    congr 1
    have hV_eq : maskS ηS Z V = some QV := by simp [maskS, Ne.symm hZV, hQV]
    rw [closeNNF_substSetNNF_var hV_eq hfree_B_bV, closeNNF_substNNF_var hkb hfree_B_b]
    apply closeNNF_coincide
    · intro _ _; rfl
    · intro W _
      by_cases hWZ : W = Z
      · subst hWZ; simp [setS, maskS, hYZ.symm]
      · by_cases hWY : W = Y
        · subst hWY; simp [setS, maskS, hYZ]
        · simp [setS, maskS, hWZ, hWY]
  -- Helper: closing `side` under `(setN ηN a k, setS ηS U Q)` equals `Γ`.
  have hSideEq : ∀ (k : Nat) (Q : SetRef),
      closeSeq (setN ηN a k) (setS ηS U Q) side = Γ := by
    intro k Q
    dsimp [Γ, closeSeq]
    apply List.map_congr_left
    intro q hq
    rw [closeNNF_setS_not_mem (hU_side q hq), closeNNF_setN_not_mem (ha_side q hq)]
  -- Helper: `highRank` of `valC k Q` is `1`, and `highRank` of `counter_k` is `3`.
  have hHighB : highRankNNF B = 0 := highRankNNF_eq_zero_of_isArithmetic hB_arith
  have hHighVal : ∀ k Q, highRank (valC k Q) = 1 := by
    intro k Q; dsimp [valC]; simp [highRank, highRank_closeNNF, hHighB]
  let counterC (k : Nat) (Q : SetRef) : CForm :=
    closeNNF (setN ηN a k) (setS ηS U Q) (ProtocolC.TargetCalculus.biCounter x Y Z y a rel B)
  have hHighAtA : highRankNNF (ProtocolC.TargetCalculus.nnf
      (ProtocolC.TargetCalculus.substForm x (.var a) rel) .pos) = 0 := by
    apply highRankNNF_eq_zero_of_isArithmetic
    rw [isArithmeticNNF_nnf]
    have hSubAr : ∀ (f : TC_Form), ProtocolC.TargetCalculus.isArithmetic f = true →
        ProtocolC.TargetCalculus.isArithmetic (ProtocolC.TargetCalculus.substForm x (.var a) f) = true := by
      intro f hf
      induction f with
      | eq _ _ | mem _ _ => rfl
      | neg _ ih => exact ih hf
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
        simp [ProtocolC.TargetCalculus.isArithmetic] at hf
        simp [ProtocolC.TargetCalculus.substForm, ProtocolC.TargetCalculus.isArithmetic, ih1 hf.1, ih2 hf.2]
      | all z _ ih | ex z _ ih =>
        simp [ProtocolC.TargetCalculus.isArithmetic] at hf
        simp only [ProtocolC.TargetCalculus.substForm]
        split
        · exact hf
        · exact ih hf
      | allSet _ _ | exSet _ _ => simp [ProtocolC.TargetCalculus.isArithmetic] at hf
    exact hSubAr rel hrel_arith
  have hHighCounter : ∀ k Q, highRank (counterC k Q) = 3 := by
    intro k Q
    dsimp [counterC, ProtocolC.TargetCalculus.biCounter]
    simp only [closeNNF, highRank, highRank_closeNNF, closeNNF_dualNNF, highRank_negC, hHighAtA]
    have hSubB : highRankNNF (ProtocolC.TargetCalculus.substNNF x (.var y) B) = 0 := by
      apply highRankNNF_eq_zero_of_isArithmetic
      have hSubArN : ∀ (f : TC_NNFForm), ProtocolC.TargetCalculus.isArithmeticNNF f = true →
          ProtocolC.TargetCalculus.isArithmeticNNF (ProtocolC.TargetCalculus.substNNF x (.var y) f) = true := by
        intro f hf
        induction f with
        | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
        | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
          simp [ProtocolC.TargetCalculus.isArithmeticNNF] at hf
          simp [ProtocolC.TargetCalculus.substNNF, ProtocolC.TargetCalculus.isArithmeticNNF, ih1 hf.1, ih2 hf.2]
        | all _ _ ih | ex _ _ ih =>
          simp [ProtocolC.TargetCalculus.isArithmeticNNF] at hf
          simp only [ProtocolC.TargetCalculus.substNNF]
          split
          · exact hf
          · exact ih hf
        | allSet _ _ | exSet _ _ => simp [ProtocolC.TargetCalculus.isArithmeticNNF] at hf
      exact hSubArN B hB_arith
    rw [hSubB]; rfl
  -- Main strong recursion `unfoldBI` on `k : Nat`!
  have unfoldBI : ∀ (k : Nat) (Q : SetRef), isArPredRef Q = true →
      ClosedH0 (valC k Q :: Γ) bp (O_omegaPowTimes (O_nat γ) (H * (k + 1) + 1)) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro Q hQ
      let Γ_k := valC k Q :: Γ
      have hPosU : ordLt O_zero (O_omegaPowTimes (O_nat γ) (H * (k + 1) + 1)) :=
        omegaPowTimes_lt_exp (nat_ord_lt (by dsimp [γ]; omega : 0 < γ)) 0 (by omega)
      have hMulK : H * (k + 1) = H * k + H := Nat.mul_succ H k
      -- UnfoldBI: Cut on `counterC k Q`
      refine .cut (b0 := d2) (b1 := bp)
        (α0 := O_omegaPowTimes (O_nat γ) (h2 + 2))
        (α1 := O_omegaPowTimes (O_nat γ) (H * k + 5))
        (counterC k Q) (by rw [hHighCounter]; dsimp [bp]; omega) hPosU ?_ ?_
        (subseq_refl _) (subseq_refl _)
        (by dsimp [bp]; omega) (Nat.le_refl bp)
        (omegaPowTimes_lt_coeff (O_nat γ) (by rw [hMulK]; dsimp [H]; omega))
        (omegaPowTimes_lt_coeff (O_nat γ) (by rw [hMulK]; dsimp [H]; omega))
      · -- Left branch of Cut: `mkP2 k Q hQ`
        have hSeqEq : closeSeq (setN ηN a k) (setS ηS U Q)
            (ProtocolC.TargetCalculus.biCounter x Y Z y a rel B ::
             ProtocolC.TargetCalculus.biValue x Y Z a U B :: side) =
            counterC k Q :: Γ_k := by
          simp only [closeSeq, List.map_cons]
          rw [hValAU k Q]
          have hS := hSideEq k Q
          dsimp [closeSeq] at hS
          rw [hS]
        exact hSeqEq ▸ mkP2 k Q hQ
      · -- Right branch of Cut: `CounterBI` at ordinal `ω^γ · (H * k + 5)`
        let atA := ProtocolC.TargetCalculus.nnf (ProtocolC.TargetCalculus.substForm x (.var a) rel) .pos
        let negCnt := negC (counterC k Q)
        have hNegCntEq : negCnt = .allNum y (.allSet Y (.exSet Z (.disj
            (negC (closeNNF (maskN (setN ηN a k) y) (maskS (maskS (setS ηS U Q) Y) Z) atA))
            (closeNNF (maskN (setN ηN a k) y) (maskS (maskS (setS ηS U Q) Y) Z)
              (ProtocolC.TargetCalculus.substNNF x (.var y) B))))) := by
          dsimp [negCnt, counterC, atA, ProtocolC.TargetCalculus.biCounter]
          simp [closeNNF, negC, closeNNF_dualNNF, negC_involutive]
        have hPos5 : ordLt O_zero (O_omegaPowTimes (O_nat γ) (H * k + 5)) :=
          omegaPowTimes_lt_exp (nat_ord_lt (by dsimp [γ]; omega : 0 < γ)) 0 (by omega)
        have hPos4 : ordLt O_zero (O_omegaPowTimes (O_nat γ) (H * k + 4)) :=
          omegaPowTimes_lt_exp (nat_ord_lt (by dsimp [γ]; omega : 0 < γ)) 0 (by omega)
        -- CounterBI: Conj on `negCnt` (`allNum y`) at `j : Nat` (H*k+5 → H*k+4)
        refine .conj negCnt (List.mem_cons_self ..) (by rw [hNegCntEq]; rfl) hPos5
          (fun ξ1 => (compC negCnt ξ1 :: negCnt :: Γ_k, bp, O_omegaPowTimes (O_nat γ) (H * k + 4)))
          (fun ξ1 hWT1 => ?_)
          (fun _ _ => subseq_refl _)
          (fun _ _ => Nat.le_refl bp)
          (fun _ _ => omegaPowTimes_lt_coeff (O_nat γ) (by omega : H * k + 4 < H * k + 5))
        rw [hNegCntEq] at hWT1
        cases ξ1 with
        | num j =>
          let negCntY := compC negCnt (.num j)
          have hNegCntYEq : negCntY = .allSet Y (.exSet Z (.disj
              (negC (closeNNF (setN (setN ηN a k) y j) (maskS (maskS (setS ηS U Q) Y) Z) atA))
              (closeNNF (setN (setN ηN a k) y j) (maskS (maskS (setS ηS U Q) Y) Z)
                (ProtocolC.TargetCalculus.substNNF x (.var y) B)))) := by
            dsimp [negCntY]; rw [hNegCntEq]
            simp only [compC, substNumC, ← negC_substNumC, closeNNF_substNumC]
          let Γ_y := negCntY :: negCnt :: Γ_k
          -- CounterBI_Y: Conj on `negCntY` (`allSet Y`) at `Q' : SetRef`
          refine .conj negCntY (List.mem_cons_self ..) (by rw [hNegCntYEq]; rfl) hPos4
            (fun ξ2 =>
              if j < k then (compC negCntY ξ2 :: Γ_y, bp, O_omegaPowTimes (O_nat γ) (H * k + 3))
              else (compC negCntY ξ2 :: Γ_y, 0, O_nat 4))
            (fun ξ2 hWT2 => ?_)
            (fun ξ2 _ => by split <;> exact subseq_refl _)
            (fun ξ2 _ => by split; exact Nat.le_refl bp; exact Nat.zero_le bp)
            (fun ξ2 _ => by
              split
              · exact omegaPowTimes_lt_coeff (O_nat γ) (by omega : H * k + 3 < H * k + 4)
              · exact omegaPowTimes_lt_exp (nat_ord_lt (by dsimp [γ]; omega : 0 < γ)) 4 (by omega))
          rw [hNegCntYEq] at hWT2
          cases ξ2 with
          | pred jP φP =>
            let Q' : SetRef := .pred jP φP
            have hQ' : isArPredRef Q' = true := by simp [Q', isArPredRef, hWT2.1, hWT2.2]
            have hPredS : OnlyPreds (maskS (setS ηS U Q) Z) :=
              onlyPreds_maskS (onlyPreds_setS (validEnv_onlyPreds hVal) U hQ) Z
            let exZForm := compC negCntY (.pred jP φP)
            have hExZEq : exZForm = .exSet Z (.disj
                (negC (closeNNF (setN (setN ηN a k) y j) (maskS (setS (setS ηS U Q) Y Q') Z) atA))
                (closeNNF (setN (setN ηN a k) y j) (maskS (setS (setS ηS U Q) Y Q') Z)
                  (ProtocolC.TargetCalculus.substNNF x (.var y) B))) := by
              dsimp [exZForm]; rw [hNegCntYEq]
              simp only [compC, substSetC, beq_false_of_ne hYZ.symm,
                Bool.false_eq_true, ↓reduceIte, ← negC_substSetC]
              rw [maskS_comm (setS ηS U Q) Y Z,
                  closeNNF_substSetC _ hPredS Y Q' atA,
                  closeNNF_substSetC _ hPredS Y Q' (ProtocolC.TargetCalculus.substNNF x (.var y) B),
                  setS_maskS_comm (setS ηS U Q) hYZ.symm Q']
            by_cases hjk : j < k
            · -- Branch `j < k`: `CounterBI_lt` → Cut `valC j Q'` (left: `ih j hjk Q'`, right: `BridgeZ0..Z2`)
              simp only [hjk, ↓reduceIte]
              have hPos3 : ordLt O_zero (O_omegaPowTimes (O_nat γ) (H * k + 3)) :=
                omegaPowTimes_lt_exp (nat_ord_lt (by dsimp [γ]; omega : 0 < γ)) 0 (by omega)
              refine .cut (b0 := bp) (b1 := 0)
                (α0 := O_omegaPowTimes (O_nat γ) (H * (j + 1) + 1))
                (α1 := nsum O_omega (O_nat 3))
                (valC j Q') (by rw [hHighVal]; dsimp [bp]; omega) hPos3 ?_ ?_
                (subseq_refl _) (subseq_refl _)
                (Nat.le_refl bp) (Nat.zero_le bp)
                (omegaPowTimes_lt_coeff (O_nat γ)
                  (by have : H * (j + 1) ≤ H * k := Nat.mul_le_mul_left H hjk; omega))
                (omega_plus_lt_omegaPowTimes 3 γ (H * k + 3) (by dsimp [γ]; omega) (by omega))
              · -- Left child of Cut: strong IH `ih j hjk Q' hQ'` weakened to `valC j Q' :: exZForm :: Γ_y`!
                exact closedH0Weaken (fun F hF => by
                  rcases List.mem_cons.mp hF with rfl | hG
                  · exact List.mem_cons_self ..
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hG)))))
                  (ih j hjk Q' hQ')
              · -- Right child of Cut: `BridgeZ0 → BridgeZ1 → BridgeZ2 → Id` (ord `ω + 3`)
                let Γ_br := negC (valC j Q') :: exZForm :: Γ_y
                -- BridgeZ0: Conj on `negC (valC j Q') = allSet Z (negC B_{j,Q'})` at `R`
                refine .conj (negC (valC j Q')) (List.mem_cons_self ..) rfl (omega_plus_pos 3)
                  (fun ξ3 => match ξ3 with
                    | .pred jR φR =>
                      (compC (negC (valC j Q')) (.pred jR φR) :: Γ_br, 0,
                       O_nat (2 * arRank (closeNNF (setN ηN x j) (setS (setS ηS Y Q') Z (.pred jR φR)) B) + 4))
                    | _ => (Γ_br, 0, O_zero))
                  (fun ξ3 hWT3 => ?_)
                  (fun ξ3 hWT3 => by
                    cases ξ3 <;> simp [valC, negC, WellTypedIdx] at hWT3
                    exact subseq_refl _)
                  (fun ξ3 hWT3 => by
                    cases ξ3 <;> simp [valC, negC, WellTypedIdx] at hWT3
                    exact Nat.le_refl 0)
                  (fun ξ3 hWT3 => by
                    cases ξ3 <;> simp [valC, negC, WellTypedIdx] at hWT3
                    exact nat_lt_omega_plus _ 3)
                cases ξ3 with
                | pred jR φR =>
                  let R : SetRef := .pred jR φR
                  have hR : isArPredRef R = true := by
                    simp [valC, negC, WellTypedIdx] at hWT3
                    simp [R, isArPredRef, hWT3.1, hWT3.2]
                  let B_jQR := closeNNF (setN ηN x j) (setS (setS ηS Y Q') Z R) B
                  have hPredVal : OnlyPreds (setS ηS Y Q') :=
                    onlyPreds_setS (validEnv_onlyPreds hVal) Y hQ'
                  have hCompVal : compC (negC (valC j Q')) (.pred jR φR) = negC B_jQR := by
                    dsimp [valC, negC, compC, B_jQR]
                    rw [← negC_substSetC, closeNNF_substSetC _ hPredVal Z R B]
                  have hPredCnt : OnlyPreds (setS (setS ηS U Q) Y Q') :=
                    onlyPreds_setS (onlyPreds_setS (validEnv_onlyPreds hVal) U hQ) Y hQ'
                  have hCompExZ : compC exZForm (.pred jR φR) = .disj
                      (negC (closeNNF (setN (setN ηN a k) y j) (setS (setS (setS ηS U Q) Y Q') Z R) atA))
                      B_jQR := by
                    rw [hExZEq]
                    simp only [compC, substSetC, ← negC_substSetC]
                    rw [closeNNF_substSetC _ hPredCnt Z (.pred jR φR) atA,
                        closeNNF_substSetC _ hPredCnt Z (.pred jR φR) (ProtocolC.TargetCalculus.substNNF x (.var y) B)]
                    congr 1
                    have hy_eq : setN (setN ηN a k) y j y = some j := by simp [setN]
                    rw [closeNNF_substNNF_var hy_eq hfree_B_y]
                    apply closeNNF_coincide
                    · intro z hz
                      have hza : z ≠ a := fun heq => ha_B (heq ▸ hz)
                      have hzy : z ≠ y := fun heq => hy_B (heq ▸ hz)
                      by_cases hzx : z = x <;> simp [setN, hzx, hzy, hza]
                    · intro W hW
                      have hWU : W ≠ U := fun heq => hU_B (heq ▸ hW)
                      dsimp [R]
                      by_cases hWZ : W = Z
                      · subst hWZ; simp [setS]
                      · by_cases hWY : W = Y
                        · subst hWY; simp [setS, hYZ]
                        · simp [setS, hWZ, hWY, hWU]
                  -- BridgeZ1: Disj on `exZForm` at `R` (2r+4 → 2r+3)
                  have hD2_exZ : isDisj2 exZForm = true := by rw [hExZEq]; rfl
                  have hWT_exZ : WellTypedIdx exZForm (.pred jR φR) := by
                    rw [hExZEq]; simp [valC, negC, WellTypedIdx] at hWT3; exact hWT3
                  refine .disj exZForm (.pred jR φR)
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
                    hD2_exZ hWT_exZ (nat_ord_lt (by omega : 0 < 2 * arRank B_jQR + 4)) ?_
                    (subseq_refl _) (Nat.le_refl 0)
                    (nat_ord_lt (by omega : 2 * arRank B_jQR + 3 < 2 * arRank B_jQR + 4))
                  -- BridgeZ2: Disj 1 on `compC exZForm R` → `B_jQR` (2r+3 → 2r+2)
                  let orR := compC exZForm (.pred jR φR)
                  have hD2_orR : isDisj2 orR = true := by dsimp [orR]; rw [hCompExZ]; rfl
                  have hWT_orR : WellTypedIdx orR (.bit true) := by dsimp [orR]; rw [hCompExZ]; trivial
                  have hHighBj : highRank B_jQR = 0 := by
                    dsimp [B_jQR]; rw [highRank_closeNNF]; exact hHighB
                  have hNoFreeBj : noFreeSetVar B_jQR = true :=
                    noFreeSetVar_closeNNF_arith hB_arith (fun W _ =>
                      by by_cases h1 : W = Z
                         · exact ⟨R, by simp [setS, h1], hR⟩
                         · by_cases h2 : W = Y
                           · exact ⟨Q', by simp [setS, h2, hYZ], hQ'⟩
                           · rcases hVal.2 W with ⟨PW, hPW, hArPW⟩
                             exact ⟨PW, by simp [setS, h1, h2, hPW], hArPW⟩)
                  refine .disj orR (.bit true) (List.mem_cons_self ..) hD2_orR hWT_orR
                    (nat_ord_lt (by omega : 0 < 2 * arRank B_jQR + 3))
                    (.id B_jQR hHighBj hNoFreeBj
                      (by have : compC orR (.bit true) = B_jQR := by dsimp [orR]; rw [hCompExZ]; rfl
                          rw [← this]; exact List.mem_cons_self ..)
                      (by rw [← hCompVal]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
                    (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega))
                | _ => simp [valC, negC, WellTypedIdx] at hWT3
            · -- Branch `j ≥ k`: `CounterBI_ge → ge1 → ge2 → AxNode` (4 → 3 → 2 → 0)
              simp only [hjk, ↓reduceIte]
              have hge : k ≤ j := by omega
              have hD2_exZ : isDisj2 exZForm = true := by rw [hExZEq]; rfl
              have hWT_exZ_emp : WellTypedIdx exZForm (.pred 0 (.neq (.num 0) (.num 0))) := by
                rw [hExZEq]; exact ⟨rfl, rfl⟩
              -- CounterBI_ge: Disj on `exZForm` at `EMPTY_PRED` (4 → 3)
              refine .disj exZForm (.pred 0 (.neq (.num 0) (.num 0))) (List.mem_cons_self ..)
                hD2_exZ hWT_exZ_emp (nat_ord_lt (by omega : 0 < 4)) ?_
                (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega : 3 < 4))
              let orEmp := compC exZForm (.pred 0 (.neq (.num 0) (.num 0)))
              have hPredCnt : OnlyPreds (setS (setS ηS U Q) Y Q') :=
                onlyPreds_setS (onlyPreds_setS (validEnv_onlyPreds hVal) U hQ) Y hQ'
              have hOrEmpEq : orEmp = .disj
                  (negC (closeNNF (setN (setN ηN a k) y j) (setS (setS (setS ηS U Q) Y Q') Z EMPTY_PRED) atA))
                  (closeNNF (setN (setN ηN a k) y j) (setS (setS (setS ηS U Q) Y Q') Z EMPTY_PRED)
                    (ProtocolC.TargetCalculus.substNNF x (.var y) B)) := by
                dsimp [orEmp]; rw [hExZEq]
                simp only [compC, substSetC, ← negC_substSetC, EMPTY_PRED,
                  closeNNF_substSetC _ hPredCnt Z _ atA,
                  closeNNF_substSetC _ hPredCnt Z _ (ProtocolC.TargetCalculus.substNNF x (.var y) B)]
              have hD2_orE : isDisj2 orEmp = true := by rw [hOrEmpEq]; rfl
              have hWT_orE : WellTypedIdx orEmp (.bit false) := by rw [hOrEmpEq]; trivial
              -- CounterBI_ge1: Disj 0 on `orEmp` → `negAtA` (3 → 2)
              refine .disj orEmp (.bit false) (List.mem_cons_self ..) hD2_orE hWT_orE
                (nat_ord_lt (by omega : 0 < 3)) ?_
                (subseq_refl _) (Nat.le_refl 0) (nat_ord_lt (by omega : 2 < 3))
              -- CounterBI_ge2: Conj on `negAtA` → `AxNode` (2 → 0)
              have hNegAtAEq : compC orEmp (.bit false) =
                  negC (closeNNF (setN (setN ηN a k) y j) (setS (setS (setS ηS U Q) Y Q') Z EMPTY_PRED) atA) := by
                rw [hOrEmpEq]; rfl
              have hGap := naturalRelation_counter_ge
                (ηN := ηN) (ηS := setS (setS (setS ηS U Q) Y Q') Z EMPTY_PRED)
                hNat hfree_rel_a hya hge
              refine .conj (compC orEmp (.bit false)) (List.mem_cons_self ..)
                (by rw [hNegAtAEq]; exact hGap.1) (nat_ord_lt (by omega : 0 < 2))
                (fun ξ3 => (compC (compC orEmp (.bit false)) ξ3 :: compC orEmp (.bit false) :: orEmp :: exZForm :: Γ_y, 0, O_zero))
                (fun ξ3 hWT3 =>
                  .ax (compC (compC orEmp (.bit false)) ξ3) (List.mem_cons_self ..)
                    (by rw [hNegAtAEq] at hWT3 ⊢; exact hGap.2 ξ3 hWT3))
                (fun _ _ => subseq_refl _)
                (fun _ _ => Nat.le_refl 0)
                (fun _ _ => nat_ord_lt (by omega : 0 < 2))
          | _ => cases hWT2
        | _ => cases hWT1
  -- Top of `BI`: unpack `ηN b = some kb` and `ηS V = some QV`, step via `rep` to `unfoldBI kb QV`!
  let kb := Classical.choose (hVal.1 b)
  let hkb := Classical.choose_spec (hVal.1 b)
  let QV := Classical.choose (hVal.2 V)
  let hSpecV := Classical.choose_spec (hVal.2 V)
  have hTopEq : closeSeq ηN ηS (ProtocolC.TargetCalculus.biValue x Y Z b V B :: side) = valC kb QV :: Γ := by
    simp only [closeSeq, List.map_cons, hValBV kb QV hkb hSpecV.1]; rfl
  rw [hTopEq]
  exact .rep (unfoldBI kb QV hSpecV.2) (subseq_refl _) (Nat.le_refl bp)
    (omegaPowTimes_lt_exp (nat_ord_lt (by omega : γ < b2 + 2)) (H * (kb + 1) + 1) (by omega))
    (omega_times_pos (b2 + 1) (h2 + 1))

/-! ## Section 6: Master Constructive Compiler `rwProofToClosedH0` & `rwProofToH2Root` -/

/-- **Master Compiler (`rwProofToClosedH0`)**:
    Compiles EVERY rule of `ProtocolC.TargetCalculus.RWProof` satisfying `checkDomain`
    directly into a valid `A2ControlledDescent.ClosedH0` derivation with exact high-cut
    budget `proofHighBound p` and initial ordinal `initialH0Ord p = ω^{b(p)+1}·(h(p)+2)`! -/
noncomputable def rwProofToClosedH0 {Γ : List TC_NNFForm} (p : TC_RWProof Γ)
    (hDom : ProtocolC.TargetCalculus.checkDomain p)
    (ηN : NumEnv) (ηS : SetEnv) (hVal : ValidEnv ηN ηS) :
    ClosedH0 (closeSeq ηN ηS Γ) (proofHighBound p) (initialH0Ord p) :=
  match p with
  | .ax1 side atom hatom =>
    match atom with
    | .eq t1 t2 =>
      let s1 := closeTerm ηN t1
      let s2 := closeTerm ηN t2
      if hEq : evalTerm s1 = evalTerm s2 then
        .rep (.ax (.eq s1 s2) (List.mem_cons_self ..) (by simp [isTrueLit, hEq]))
          (subseq_refl _) (Nat.le_refl 0) (omega_times_pos 0 0) (omega_times_pos 0 0)
      else
        .rep (.ax (.neq s1 s2) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp [isTrueLit, hEq]))
          (subseq_refl _) (Nat.le_refl 0) (omega_times_pos 0 0) (omega_times_pos 0 0)
    | .mem t X =>
      have hArA : highRank (closeNNF ηN ηS (.mem t X)) = 0 := rfl
      have hClA : noFreeSetVar (closeNNF ηN ηS (.mem t X)) = true :=
        noFreeSetVar_closeNNF_arith rfl (fun Y _ => hVal.2 Y)
      .rep (.id (closeNNF ηN ηS (.mem t X)) hArA hClA
            (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (subseq_refl _) (Nat.le_refl 0)
        (ordLt_trans (nat_lt_omega _) (omegaPowTimes_lt_coeff (O_nat 1) (by omega : 1 < 2)))
        (omega_times_pos 0 0)
    | .neq _ _ | .nmem _ _ | .and _ _ | .or _ _ | .all _ _ | .ex _ _ | .allSet _ _ | .exSet _ _ =>
      False.elim (by simp [ProtocolC.TargetCalculus.isAtomNNF] at hatom)
  | .ax2Subst side x lit s t hlit =>
    let cs := closeTerm ηN s
    let ct := closeTerm ηN t
    if hNeq : evalTerm cs ≠ evalTerm ct then
      .rep (.ax (.neq cs ct) (List.mem_cons_self ..) (by simp [isTrueLit, hNeq]))
        (subseq_refl _) (Nat.le_refl 0) (omega_times_pos 0 0) (omega_times_pos 0 0)
    else
      have hEqST : evalTerm cs = evalTerm ct := by omega
      have hFreeS : ProtocolC.TargetCalculus.freeForTermNNF x s lit = true := by
        cases lit <;> simp [ProtocolC.TargetCalculus.isLiteralNNF] at hlit <;> rfl
      have hFreeT : ProtocolC.TargetCalculus.freeForTermNNF x t lit = true := by
        cases lit <;> simp [ProtocolC.TargetCalculus.isLiteralNNF] at hlit <;> rfl
      have hTE : TermEquiv (closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x t lit))
                           (closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x s lit)) := by
        have h1 := closeNNF_substNNF_termEquiv (ηN := ηN) (ηS := ηS) (fun z _ => hVal.1 z) hFreeT
        have h2 := closeNNF_substNNF_termEquiv (ηN := ηN) (ηS := ηS) (fun z _ => hVal.1 z) hFreeS
        rw [← hEqST] at h1
        exact termEquiv_trans h1 (termEquiv_symm h2)
      have hArL : ProtocolC.TargetCalculus.isArithmeticNNF (ProtocolC.TargetCalculus.substNNF x t lit) = true := by
        cases lit <;> simp [ProtocolC.TargetCalculus.isLiteralNNF] at hlit <;> rfl
      let cT := closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x t lit)
      let cS := closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x s lit)
      have hHighT : highRank cT = 0 := by
        dsimp [cT]; rw [highRank_closeNNF]; exact highRankNNF_eq_zero_of_isArithmetic hArL
      have hClT : noFreeSetVar cT = true :=
        noFreeSetVar_closeNNF_arith hArL (fun X _ => hVal.2 X)
      .rep (arTermEquivId (arRank cT) cT cS (Nat.le_refl _) hHighT hClT hTE
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            (by rw [← closeNNF_dualNNF]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        (subseq_refl _) (Nat.le_refl 0)
        (ordLt_trans (nat_lt_omega _) (omegaPowTimes_lt_coeff (O_nat 1) (by omega : 1 < 2)))
        (omega_times_pos 0 0)
  | .ia side x U =>
    closedH0_ia x U (List.mem_cons_self ..)
  | .ca side x matrix U harith hU_fresh =>
    closedH0_ca hVal x matrix U harith hU_fresh (List.mem_cons_self ..)
  | .reflex side t =>
    .rep (.ax (.eq (closeTerm ηN t) (closeTerm ηN t)) (List.mem_cons_self ..) (by simp [isTrueLit]))
      (subseq_refl _) (Nat.le_refl 0) (omega_times_pos 0 0) (omega_times_pos 0 0)
  | .addzero side x =>
    .rep (.ax (closeNNF ηN ηS (.eq (.add (.var x) .zero) (.var x))) (List.mem_cons_self ..)
          (by rcases hVal.1 x with ⟨k, hk⟩; simp [closeNNF, closeTerm, hk, isTrueLit, evalTerm]))
      (subseq_refl _) (Nat.le_refl 0) (omega_times_pos 0 0) (omega_times_pos 0 0)
  | .addsucc side x y =>
    .rep (.ax (closeNNF ηN ηS (.eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y)))))
          (List.mem_cons_self ..)
          (by rcases hVal.1 x with ⟨kx, hkx⟩; rcases hVal.1 y with ⟨ky, hky⟩
              simp [closeNNF, closeTerm, hkx, hky, isTrueLit, evalTerm]; omega))
      (subseq_refl _) (Nat.le_refl 0) (omega_times_pos 0 0) (omega_times_pos 0 0)
  | .mulzero side x =>
    .rep (.ax (closeNNF ηN ηS (.eq (.mul (.var x) .zero) .zero)) (List.mem_cons_self ..)
          (by rcases hVal.1 x with ⟨k, hk⟩; simp [closeNNF, closeTerm, hk, isTrueLit, evalTerm]))
      (subseq_refl _) (Nat.le_refl 0) (omega_times_pos 0 0) (omega_times_pos 0 0)
  | .mulsucc side x y =>
    .rep (.ax (closeNNF ηN ηS (.eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x))))
          (List.mem_cons_self ..)
          (by rcases hVal.1 x with ⟨kx, hkx⟩; rcases hVal.1 y with ⟨ky, hky⟩
              simp [closeNNF, closeTerm, hkx, hky, isTrueLit, evalTerm, Nat.mul_succ]))
      (subseq_refl _) (Nat.le_refl 0) (omega_times_pos 0 0) (omega_times_pos 0 0)
  | .succinj side x y =>
    let vx := closeTerm ηN (.var x)
    let vy := closeTerm ηN (.var y)
    if hEq : evalTerm vx = evalTerm vy then
      .rep (.ax (.eq vx vy) (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (by simp [isTrueLit, hEq]))
        (subseq_refl _) (Nat.le_refl 0) (omega_times_pos 0 0) (omega_times_pos 0 0)
    else
      .rep (.ax (.neq (.succ vx) (.succ vy)) (List.mem_cons_self ..)
            (by simp [isTrueLit, evalTerm]; omega))
        (subseq_refl _) (Nat.le_refl 0) (omega_times_pos 0 0) (omega_times_pos 0 0)
  | .succnonzero side x =>
    .rep (.ax (closeNNF ηN ηS (.neq (.succ (.var x)) .zero)) (List.mem_cons_self ..)
          (by rcases hVal.1 x with ⟨k, hk⟩; simp [closeNNF, closeTerm, hk, isTrueLit, evalTerm]))
      (subseq_refl _) (Nat.le_refl 0) (omega_times_pos 0 0) (omega_times_pos 0 0)
  | .or0 side a b p =>
    .disj (closeNNF ηN ηS (.or a b)) (.bit false) (List.mem_cons_self ..) rfl trivial
      (omega_times_pos (proofBIDepth p) (proofHeight p + 1))
      (rwProofToClosedH0 p hDom.2 ηN ηS hVal)
      (fun F hF => by
        rcases List.mem_cons.mp hF with rfl | hS
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS))
      (Nat.le_refl _)
      (omegaPowTimes_lt_coeff (O_nat (proofBIDepth p + 1)) (by simp [proofHeight]))
  | .or1 side a b p =>
    .disj (closeNNF ηN ηS (.or a b)) (.bit true) (List.mem_cons_self ..) rfl trivial
      (omega_times_pos (proofBIDepth p) (proofHeight p + 1))
      (rwProofToClosedH0 p hDom.2 ηN ηS hVal)
      (fun F hF => by
        rcases List.mem_cons.mp hF with rfl | hS
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS))
      (Nat.le_refl _)
      (omegaPowTimes_lt_coeff (O_nat (proofBIDepth p + 1)) (by simp [proofHeight]))
  | .and side a b p1 p2 =>
    let d1 := rwProofToClosedH0 p1 hDom.2.1 ηN ηS hVal
    let d2 := rwProofToClosedH0 p2 hDom.2.2 ηN ηS hVal
    have hOrd1 : ordLt (initialH0Ord p1) (initialH0Ord (.and side a b p1 p2)) := by
      dsimp [initialH0Ord, proofBIDepth, proofHeight]
      by_cases hlt : proofBIDepth p1 < max (proofBIDepth p1) (proofBIDepth p2)
      · exact omegaPowTimes_lt_exp (nat_ord_lt (by omega : proofBIDepth p1 + 1 < max (proofBIDepth p1) (proofBIDepth p2) + 1)) _ (by omega)
      · have heq : max (proofBIDepth p1) (proofBIDepth p2) = proofBIDepth p1 := by omega
        rw [heq]; exact omegaPowTimes_lt_coeff (O_nat (proofBIDepth p1 + 1))
          (by omega : proofHeight p1 + 2 < max (proofHeight p1) (proofHeight p2) + 1 + 2)
    have hOrd2 : ordLt (initialH0Ord p2) (initialH0Ord (.and side a b p1 p2)) := by
      dsimp [initialH0Ord, proofBIDepth, proofHeight]
      by_cases hlt : proofBIDepth p2 < max (proofBIDepth p1) (proofBIDepth p2)
      · exact omegaPowTimes_lt_exp (nat_ord_lt (by omega : proofBIDepth p2 + 1 < max (proofBIDepth p1) (proofBIDepth p2) + 1)) _ (by omega)
      · have heq : max (proofBIDepth p1) (proofBIDepth p2) = proofBIDepth p2 := by omega
        rw [heq]; exact omegaPowTimes_lt_coeff (O_nat (proofBIDepth p2 + 1))
          (by omega : proofHeight p2 + 2 < max (proofHeight p1) (proofHeight p2) + 1 + 2)
    .conj (closeNNF ηN ηS (.and a b)) (List.mem_cons_self ..) rfl
      (omega_times_pos _ _)
      (fun ξ => match ξ with
        | .bit false => (closeSeq ηN ηS (a :: side), proofHighBound p1, initialH0Ord p1)
        | .bit true  => (closeSeq ηN ηS (b :: side), proofHighBound p2, initialH0Ord p2)
        | _          => (closeSeq ηN ηS (.and a b :: side), 0, O_zero))
      (fun ξ hWT => match ξ with
        | .bit false => d1
        | .bit true  => d2
        | .num _ | .pred _ _ | .unit => False.elim hWT)
      (fun ξ hWT => by
        cases ξ with
        | bit fl =>
          cases fl <;> intro F hF <;> rcases List.mem_cons.mp hF with rfl | hS
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS)
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS)
        | _ => cases hWT)
      (fun ξ hWT => by
        cases ξ with
        | bit fl => cases fl <;> simp [proofHighBound] <;> omega
        | _ => cases hWT)
      (fun ξ hWT => by
        cases ξ with
        | bit fl => cases fl; exact hOrd1; exact hOrd2
        | _ => cases hWT)
  | .allNum side x body eigen hfree he_side he_f p =>
    .conj (closeNNF ηN ηS (.all x body)) (List.mem_cons_self ..) rfl
      (omega_times_pos (proofBIDepth p) (proofHeight p + 1))
      (fun ξ => match ξ with
        | .num k => (closeSeq (setN ηN eigen k) ηS (ProtocolC.TargetCalculus.substNNF x (.var eigen) body :: side),
                     proofHighBound p, initialH0Ord p)
        | _      => (closeSeq ηN ηS (.all x body :: side), 0, O_zero))
      (fun ξ hWT => match ξ with
        | .num k => rwProofToClosedH0 p hDom.2 (setN ηN eigen k) ηS (validEnv_setN hVal eigen k)
        | .bit _ | .pred _ _ | .unit => False.elim hWT)
      (fun ξ hWT => by
        cases ξ with
        | num k =>
          have hSubEq : closeNNF (setN ηN eigen k) ηS (ProtocolC.TargetCalculus.substNNF x (.var eigen) body) =
              compC (closeNNF ηN ηS (.all x body)) (.num k) := by
            simp only [closeNNF, compC, closeNNF_substNumC]
            have he_eq : setN ηN eigen k eigen = some k := by simp [setN]
            rw [closeNNF_substNNF_var he_eq hfree]
            apply closeNNF_coincide
            · intro z hz
              by_cases hzx : z = x
              · subst hzx; simp [setN]
              · have hze : z ≠ eigen := by
                  intro heq; subst heq; apply he_f
                  simp [ProtocolC.TargetCalculus.freeVarsNNF, hz, hzx]
                simp [setN, hzx, hze]
            · intro _ _; rfl
          have hSideEq : closeSeq (setN ηN eigen k) ηS side = closeSeq ηN ηS side := by
            dsimp [closeSeq]
            apply List.map_congr_left
            intro q hq
            exact closeNNF_setN_not_mem (he_side q hq)
          intro F hF
          simp only [closeSeq, List.map_cons] at hF
          rcases List.mem_cons.mp hF with rfl | hS
          · rw [hSubEq]; exact List.mem_cons_self ..
          · have hS' : F ∈ closeSeq ηN ηS side := by rw [← hSideEq]; exact hS
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS')
        | _ => cases hWT)
      (fun ξ hWT => by
        cases ξ with
        | num _ => exact Nat.le_refl _
        | _ => cases hWT)
      (fun ξ hWT => by
        cases ξ with
        | num _ => exact omegaPowTimes_lt_coeff (O_nat (proofBIDepth p + 1)) (by simp [proofHeight])
        | _ => cases hWT)
  | .allSet side X body eigen hfree he_side he_f p =>
    .conj (closeNNF ηN ηS (.allSet X body)) (List.mem_cons_self ..) rfl
      (omega_times_pos (proofBIDepth p) (proofHeight p + 1))
      (fun ξ => match ξ with
        | .pred j φ =>
          (closeSeq ηN (setS ηS eigen (.pred j φ)) (ProtocolC.TargetCalculus.substSetNNF X eigen body :: side),
           proofHighBound p, initialH0Ord p)
        | _ => (closeSeq ηN ηS (.allSet X body :: side), 0, O_zero))
      (fun ξ hWT => match ξ with
        | .pred j φ =>
          have hArP : isArPredRef (.pred j φ) = true := by
            simp [closeNNF, WellTypedIdx] at hWT; simp [isArPredRef, hWT.1, hWT.2]
          rwProofToClosedH0 p hDom.2 ηN (setS ηS eigen (.pred j φ)) (validEnv_setS hVal eigen hArP)
        | .bit _ | .num _ | .unit => False.elim hWT)
      (fun ξ hWT => by
        cases ξ with
        | pred j φ =>
          have hSubEq : closeNNF ηN (setS ηS eigen (.pred j φ)) (ProtocolC.TargetCalculus.substSetNNF X eigen body) =
              compC (closeNNF ηN ηS (.allSet X body)) (.pred j φ) := by
            simp only [closeNNF, compC, closeNNF_substSetC ηN (validEnv_onlyPreds hVal)]
            have he_eq : setS ηS eigen (.pred j φ) eigen = some (.pred j φ) := by simp [setS]
            rw [closeNNF_substSetNNF_var he_eq hfree]
            apply closeNNF_coincide
            · intro _ _; rfl
            · intro W hW
              by_cases hWX : W = X
              · subst hWX; simp [setS]
              · have hWe : W ≠ eigen := by
                  intro heq; subst heq; apply he_f
                  simp [ProtocolC.TargetCalculus.freeSetVarsNNF, hW, hWX]
                simp [setS, hWX, hWe]
          have hSideEq : closeSeq ηN (setS ηS eigen (.pred j φ)) side = closeSeq ηN ηS side := by
            dsimp [closeSeq]
            apply List.map_congr_left
            intro q hq
            exact closeNNF_setS_not_mem (he_side q hq)
          intro F hF
          simp only [closeSeq, List.map_cons] at hF
          rcases List.mem_cons.mp hF with rfl | hS
          · rw [hSubEq]; exact List.mem_cons_self ..
          · have hS' : F ∈ closeSeq ηN ηS side := by rw [← hSideEq]; exact hS
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS')
        | _ => cases hWT)
      (fun ξ hWT => by
        cases ξ with
        | pred _ _ => exact Nat.le_refl _
        | _ => cases hWT)
      (fun ξ hWT => by
        cases ξ with
        | pred _ _ => exact omegaPowTimes_lt_coeff (O_nat (proofBIDepth p + 1)) (by simp [proofHeight])
        | _ => cases hWT)
  | .exNum side x body t hfree p =>
    let k := evalTerm (closeTerm ηN t)
    let dp := rwProofToClosedH0 p hDom.2 ηN ηS hVal
    have hTE : TermEquiv (closeNNF ηN ηS (ProtocolC.TargetCalculus.substNNF x t body))
                         (compC (closeNNF ηN ηS (.ex x body)) (.num k)) := by
      simp only [closeNNF, compC, closeNNF_substNumC]
      exact closeNNF_substNNF_termEquiv (fun z _ => hVal.1 z) hfree
    let dp' := closedH0MapTermEquiv
      (subseqTE_cons hTE (subseqTE_of_subseq (fun F hF => List.mem_cons_of_mem _ hF))) dp
    .disj (closeNNF ηN ηS (.ex x body)) (.num k) (List.mem_cons_self ..) rfl trivial
      (omega_times_pos (proofBIDepth p) (proofHeight p + 1))
      dp' (subseq_refl _) (Nat.le_refl _)
      (omegaPowTimes_lt_coeff (O_nat (proofBIDepth p + 1)) (by simp [proofHeight]))
  | .exSet side X body Y hfree p =>
    let hExY := hVal.2 Y
    let hSpec := Classical.choose_spec hExY
    match hP : Classical.choose hExY with
    | .var _ => False.elim (by have := hSpec.2; rw [hP] at this; simp [isArPredRef] at this)
    | .pred j φ =>
      have hWT : WellTypedIdx (closeNNF ηN ηS (.exSet X body)) (.pred j φ) := by
        have hAr := hSpec.2; rw [hP] at hAr
        simp only [isArPredRef, Bool.and_eq_true, beq_iff_eq] at hAr
        exact hAr
      have hSubEq : closeNNF ηN ηS (ProtocolC.TargetCalculus.substSetNNF X Y body) =
          compC (closeNNF ηN ηS (.exSet X body)) (.pred j φ) := by
        simp only [closeNNF, compC, closeNNF_substSetC ηN (validEnv_onlyPreds hVal)]
        exact closeNNF_substSetNNF_var (hP ▸ hSpec.1) hfree
      .disj (closeNNF ηN ηS (.exSet X body)) (.pred j φ) (List.mem_cons_self ..) rfl hWT
        (omega_times_pos (proofBIDepth p) (proofHeight p + 1))
        (rwProofToClosedH0 p hDom.2 ηN ηS hVal)
        (fun F hF => by
          rcases List.mem_cons.mp hF with rfl | hS
          · rw [hSubEq]; exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS))
        (Nat.le_refl _)
        (omegaPowTimes_lt_coeff (O_nat (proofBIDepth p + 1)) (by simp [proofHeight]))
  | .cut side f p1 p2 =>
    have hOrd1 : ordLt (initialH0Ord p1) (initialH0Ord (.cut side f p1 p2)) := by
      dsimp [initialH0Ord, proofBIDepth, proofHeight]
      by_cases hlt : proofBIDepth p1 < max (proofBIDepth p1) (proofBIDepth p2)
      · exact omegaPowTimes_lt_exp (nat_ord_lt (by omega : proofBIDepth p1 + 1 < max (proofBIDepth p1) (proofBIDepth p2) + 1)) _ (by omega)
      · have heq : max (proofBIDepth p1) (proofBIDepth p2) = proofBIDepth p1 := by omega
        rw [heq]; exact omegaPowTimes_lt_coeff (O_nat (proofBIDepth p1 + 1))
          (by omega : proofHeight p1 + 2 < max (proofHeight p1) (proofHeight p2) + 1 + 2)
    have hOrd2 : ordLt (initialH0Ord p2) (initialH0Ord (.cut side f p1 p2)) := by
      dsimp [initialH0Ord, proofBIDepth, proofHeight]
      by_cases hlt : proofBIDepth p2 < max (proofBIDepth p1) (proofBIDepth p2)
      · exact omegaPowTimes_lt_exp (nat_ord_lt (by omega : proofBIDepth p2 + 1 < max (proofBIDepth p1) (proofBIDepth p2) + 1)) _ (by omega)
      · have heq : max (proofBIDepth p1) (proofBIDepth p2) = proofBIDepth p2 := by omega
        rw [heq]; exact omegaPowTimes_lt_coeff (O_nat (proofBIDepth p2 + 1))
          (by omega : proofHeight p2 + 2 < max (proofHeight p1) (proofHeight p2) + 1 + 2)
    .cut (closeNNF ηN ηS f)
      (by rw [highRank_closeNNF]; simp [proofHighBound]; omega)
      (omega_times_pos _ _)
      (rwProofToClosedH0 p1 hDom.2.1 ηN ηS hVal)
      (rwProofToClosedH0 p2 hDom.2.2 ηN ηS hVal)
      (subseq_refl _)
      (by simp only [closeSeq, List.map_cons, closeNNF_dualNNF]; exact subseq_refl _)
      (by simp [proofHighBound]; omega)
      (by simp [proofHighBound]; omega)
      hOrd1 hOrd2
  | .wk hsub p =>
    closedH0Weaken (fun F hF => by
      rcases List.mem_map.mp hF with ⟨g, hg, rfl⟩
      exact List.mem_map.mpr ⟨g, hsub g hg, rfl⟩)
      (rwProofToClosedH0 p hDom.2 ηN ηS hVal)
  | .bi side x Y Z y rel B a U b V _
      _ _ _ hya _ _ hYZ _ _ _ hZU hZV _ _ _ _
      hrel_arith hB_arith hy_B ha_side hU_side ha_B hU_B _ _ _ _ _
      hfree_rel_a hfree_B_y hfree_B_a hfree_B_b hfree_B_aU hfree_B_bV _ p2 =>
    closedH0_bi hVal hya hYZ hZU hZV
      hrel_arith hB_arith hDom.2.1 hy_B ha_side hU_side ha_B hU_B
      hfree_rel_a hfree_B_y hfree_B_a hfree_B_b hfree_B_aU hfree_B_bV
      (fun k Q hQ =>
        rwProofToClosedH0 p2 hDom.2.2.2.2 (setN ηN a k) (setS ηS U Q)
          (validEnv_setS (validEnv_setN hVal a k) U hQ))

/-- Package a compiled `RWProof` directly into an `A2ControlledDescent.ClosedH0Node` (`< ε₀`). -/
noncomputable def rwProofToClosedH0Node {Γ : List TC_NNFForm} (p : TC_RWProof Γ)
    (hDom : ProtocolC.TargetCalculus.checkDomain p) : ClosedH0Node :=
  ⟨closeSeq defaultNumEnv defaultSetEnv Γ,
   proofHighBound p,
   initialH0Ord p,
   omegaPowTimes_nat_lt_eps0 (proofBIDepth p + 1) (proofHeight p + 2),
   rwProofToClosedH0 p hDom defaultNumEnv defaultSetEnv validEnv_default⟩

/-- Construct the concrete Stage-2 `H2` Buchholz root `t0 = F(E1^d(H0(p)))` from any checked `RWProof`. -/
noncomputable def rwProofToH2Root {Γ : List TC_NNFForm} (p : TC_RWProof Γ)
    (hDom : ProtocolC.TargetCalculus.checkDomain p) : H2 concreteH0System :=
  h2Root concreteH0System (rwProofToClosedH0Node p hDom)

/-- **Combined Compilation & `H2` Invariant Theorem (`rwProofToH2Root_spec`)**:
    For ANY checked `RWProof p`, `rwProofToH2Root p hDom` satisfies:
    1. `H2.WF` (full Stage-2 local correctness `LC`),
    2. `h2_ar_bound = 0` (cut-free along every descent step),
    3. exact end sequent `closeSeq defaultNumEnv defaultSetEnv Γ`,
    4. exact initial ordinal `initialH2Ord p < φ₁(φ₁(0)) < φ₂(0)`,
    5. exact Gallier vertex count `alphaInitVerts ≤ 8 * (rwLen p)^2 + 32 * (rwLen p) + 29`! -/
theorem rwProofToH2Root_spec {Γ : List TC_NNFForm} (p : TC_RWProof Γ)
    (hDom : ProtocolC.TargetCalculus.checkDomain p) :
    let t0 := rwProofToH2Root p hDom
    H2.WF concreteH0System t0 ∧
    h2_ar_bound concreteH0System t0 = 0 ∧
    h2_end concreteH0System t0 = closeSeq defaultNumEnv defaultSetEnv Γ ∧
    h2_ord concreteH0System t0 = initialH2Ord p ∧
    ordLt (h2_ord concreteH0System t0) (mkPhi1 (mkPhi1 O_zero)) ∧
    alphaInitVerts (proofBIDepth p) (proofHeight p) (proofHighBound p) ≤
      8 * (ProtocolC.TargetCalculus.rwLen p) ^ 2 + 32 * ProtocolC.TargetCalculus.rwLen p + 29 := by
  have hMain := theorem_2_1_main_LC_and_ordinal concreteH0System (rwProofToClosedH0Node p hDom) trivial
  refine ⟨hMain.1, hMain.2.1, hMain.2.2.1, ?_, hMain.2.2.2, initialH2Ord_vertex_bound p⟩
  -- Verify `h2_ord (h2Root ...) = initialH2Ord p`
  have hWrapOrd : ∀ (d : Nat) (s : H1 concreteH0System),
      h1_ord concreteH0System (wrapE1 concreteH0System d s) = iterOmegaPow d (h1_ord concreteH0System s) := by
    intro d s
    induction d with
    | zero => rfl
    | succ d ih => simp only [wrapE1, h1_ord, iterOmegaPow, ih]
  dsimp [rwProofToH2Root, h2Root, h2_ord]
  rw [hWrapOrd]
  rfl

/-! ## Section 7: End-to-End Controlled-Descent Extraction Theorems -/

theorem nnfToCForm_ex (x : Nat) (body : TC_NNFForm) :
    nnfToCForm (.ex x body) = .exNum x (nnfToCForm body) := by
  unfold nnfToCForm
  simp only [closeNNF]
  have hMaskNone : maskN (fun _ => none) x = (fun _ => none) := by
    funext y; by_cases h : y = x <;> simp [maskN, h]
  rw [hMaskNone]

/-- **General Closed `Σ⁰₁` Controlled-Descent Witness Extraction (`rwProof_sigma01_controlled_descent_extraction`)**:
    From ANY closed `RWProof [.ex x body]` satisfying `checkDomain` where `.ex x body` is a closed
    arithmetic sentence, compiles `p` into `ClosedH0 → H1 → H2` and extracts a true numerical witness
    `∃ u : Nat, TC.holdsNNF (envUpdateNum defaultEnv x u) body` via `theorem_2_2_concrete_extraction`! -/
theorem rwProof_sigma01_controlled_descent_extraction
    (x : Nat) (body : TC_NNFForm)
    (hAr : ProtocolC.TargetCalculus.isArithmeticNNF body = true)
    (hNoV : ∀ y, y ∉ ProtocolC.TargetCalculus.freeVarsNNF (.ex x body))
    (hNoS : ∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF body)
    (p : TC_RWProof [.ex x body])
    (hDom : ProtocolC.TargetCalculus.checkDomain p) :
    ∃ u : Nat,
      holds (substNumC x u (nnfToCForm body)) ∧
      ProtocolC.TargetCalculus.holdsNNF (ProtocolC.TargetCalculus.envUpdateNum defaultEnv x u) body := by
  let node := rwProofToClosedH0Node p hDom
  have hCloseEq : closeNNF defaultNumEnv defaultSetEnv (.ex x body) = .exNum x (nnfToCForm body) := by
    rw [closeNNF_eq_nnfToCForm defaultNumEnv defaultSetEnv hNoV hNoS, nnfToCForm_ex]
  have hHighT : highRank (.exNum x (nnfToCForm body)) = 0 := by
    rw [← nnfToCForm_ex]
    unfold nnfToCForm
    rw [highRank_closeNNF]
    exact highRankNNF_eq_zero_of_isArithmetic hAr
  have hClosedT : noFreeSetVar (.exNum x (nnfToCForm body)) = true :=
    noFreeSetVar_nnfToCForm_arith hAr hNoS
  have hEnd : ∀ F ∈ node.Γ, F = .exNum x (nnfToCForm body) := by
    intro F hF
    dsimp [node, rwProofToClosedH0Node, closeSeq] at hF
    simp only [List.mem_singleton] at hF
    rw [hF, hCloseEq]
  rcases theorem_2_2_concrete_extraction node x (nnfToCForm body) hHighT hClosedT hEnd with ⟨u, hu⟩
  exact ⟨u, hu, (holds_exNum_witness_iff x body hAr hNoV hNoS u).mp hu⟩

/-- Canonical body of `exists_u_I_form` under `nnf . .pos`. -/
def exists_u_I_body_nnf : TC_NNFForm :=
  ProtocolC.TargetCalculus.nnf
    (ProtocolC.TargetCalculus.lowerLt 41
      (ProtocolC.TargetCalculus.existsBelow [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (.var 0)
        ProtocolC.TargetCalculus.iBody)) .pos

theorem exists_u_I_nnf_eq :
    ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos =
    .ex 0 exists_u_I_body_nnf := rfl

/-- **Main End-to-End Theorem (`rwProof_controlled_descent_extraction`)**:
    From ANY closed `RWProof [nnf exists_u_I_form .pos]` satisfying `checkDomain p`,
    constructively compiles `p` into a verified Stage-2 Buchholz descent root `t0 : H2 concreteH0System`
    with:
    - `H2.WF concreteH0System t0`,
    - `h2_ar_bound concreteH0System t0 = 0`,
    - `ordLt (h2_ord concreteH0System t0) (mkPhi1 (mkPhi1 O_zero))` (`< φ₂(0)`),
    - Gallier initial ordinal vertex bound `≤ 8 * (rwLen p)^2 + 32 * (rwLen p) + 29`,
    and extracts via `A2ControlledDescent.theorem_2_2_concrete_extraction` a true numerical witness
    `∃ u : Nat, ProtocolC.TargetCalculus.I_sat_arith u`! -/
theorem rwProof_controlled_descent_extraction
    (p : TC_RWProof [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos])
    (hDom : ProtocolC.TargetCalculus.checkDomain p) :
    let t0 := rwProofToH2Root p hDom
    H2.WF concreteH0System t0 ∧
    h2_ar_bound concreteH0System t0 = 0 ∧
    ordLt (h2_ord concreteH0System t0) (mkPhi1 (mkPhi1 O_zero)) ∧
    alphaInitVerts (proofBIDepth p) (proofHeight p) (proofHighBound p) ≤
      8 * (ProtocolC.TargetCalculus.rwLen p) ^ 2 + 32 * ProtocolC.TargetCalculus.rwLen p + 29 ∧
    ∃ u : Nat, ProtocolC.TargetCalculus.I_sat_arith u := by
  have hSpec := rwProofToH2Root_spec p hDom
  have hAr : ProtocolC.TargetCalculus.isArithmeticNNF exists_u_I_body_nnf = true := by
    have hFull : ProtocolC.TargetCalculus.isArithmeticNNF
        (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) = true := by
      rw [isArithmeticNNF_nnf]
      exact ProtocolC.TargetCalculus.exists_u_I_form_isArithmetic
    rw [exists_u_I_nnf_eq] at hFull
    exact hFull
  have hNoV : ∀ y, y ∉ ProtocolC.TargetCalculus.freeVarsNNF (.ex 0 exists_u_I_body_nnf) := by
    intro y hy
    rw [← exists_u_I_nnf_eq, ProtocolC.TargetCalculus.mem_freeVarsNNF_nnf] at hy
    exact ProtocolC.TargetCalculus.exists_u_I_form_closed y hy
  have hNoS : ∀ X, X ∉ ProtocolC.TargetCalculus.freeSetVarsNNF exists_u_I_body_nnf := by
    intro X hX
    have hX' : X ∈ ProtocolC.TargetCalculus.freeSetVarsNNF
        (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) := by
      rw [exists_u_I_nnf_eq]; exact hX
    rw [ProtocolC.TargetCalculus.mem_freeSetVarsNNF_nnf,
        ProtocolC.TargetCalculus.exists_u_I_form_noSetVars] at hX'
    cases hX'
  rcases rwProof_sigma01_controlled_descent_extraction 0 exists_u_I_body_nnf hAr hNoV hNoS p hDom with
    ⟨u, _, huNNF⟩
  have hExNNF : ProtocolC.TargetCalculus.holdsNNF defaultEnv
      (ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos) := by
    rw [exists_u_I_nnf_eq]
    exact ⟨u, huNNF⟩
  have hForm : ProtocolC.TargetCalculus.holds defaultEnv ProtocolC.TargetCalculus.exists_u_I_form :=
    (ProtocolC.TargetCalculus.holdsNNF_nnf_iff defaultEnv _).mp hExNNF
  have hSat : ∃ u' : Nat, ProtocolC.TargetCalculus.I_sat_arith u' :=
    (ProtocolC.TargetCalculus.holds_exists_u_I_iff defaultEnv).mp hForm
  exact ⟨hSpec.1, hSpec.2.1, hSpec.2.2.2.2.1, hSpec.2.2.2.2.2, hSat⟩

end ProtocolC.RWToClosedH0
