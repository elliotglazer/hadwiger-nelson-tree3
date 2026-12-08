import ProtocolC.TargetCalculus
import ProtocolC.FirstOrderSyntaxAndSubstitution
import ProtocolC.PRInterpretation
import ProtocolC.TargetIFormula

/-!
# Protocol C (`PC-ACA0-SEMANTICS`): Arithmetical Comprehension, Induction, Hierarchy & Kleene Normal Form

Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus, FirstOrderSyntaxAndSubstitution,
PRInterpretation, TargetIFormula}` only — no Mathlib, no incomplete proofs, no compiler-trusted
decision tactics, no custom axioms, and no hardcoded paths).

Formally proves:
1. **Standard Second-Order Model Soundness of `ACA₀` in `TargetCalculus`**:
   - `isArith : NNFForm → Bool` (`TargetCalculus.isArithmeticNNF`), invariance under `negNNF` and
     substitution, and set-environment coincidence (`holdsNNF_isArith_coincide`).
   - Explicit comprehension witness `comprehensionSet` and validity of the `NNFForm` comprehension
     schema (`aca0_comprehension_witness`, `aca0_comprehension_sound`, `aca0_comprehension_unique`).
   - Full induction (`aca0_induction_sound`, `aca0_induction_axiom_sound`), strong/course-of-values
     induction (`aca0_strong_induction_sound`), the least-number principle
     (`aca0_least_number_principle`), and second-order set induction (`aca0_set_induction_sound`).
2. **Arithmetical Hierarchy (`Δ⁰₀`, `Σ⁰_k`, `Π⁰_k`) & Bounded Quantification Preservation**:
   - `isDelta0`, `isSigma0`, `isPi0` on `TargetCalculus.NNFForm` with exact duality
     (`isDelta0_negNNF`, `isSigma0_negNNF`, `isPi0_negNNF`), closure under `and` / `or` / `ex` /
     `all` and lowered bounded quantifiers, hierarchy monotonicity, and inclusion in `isArith`.
   - Compositional kernel proof that the exact canonical target sentence `exists_u_I_form`
     satisfies `isArith (nnf exists_u_I_form .pos) = true` and
     `isSigma0 1 (nnf exists_u_I_form .pos) = true` (`exists_u_I_isArith`, `exists_u_I_isSigma0_1`).
3. **Kleene `T`-Predicate, Bounded-Step Universal Evaluator & `Σ⁰₁`-Definability**:
   - Computable bijection `pair2` / `unpair2` and Gödel sequence/tape coding (`encodeList`,
     `decodeList`, `encodeHistory`, `decodeHistory`) with exact round-trip theorems.
   - Decidable PR history checker (`checkStepBool`, `checkHistoryBool`) proved equivalent to
     `PRInterpretation.ValidStep` / `ValidHistory`.
   - Kleene `T`-predicate `kleeneT (table) (e x w : Nat) : Bool`, output extractor
     `kleeneU (w : Nat) : Nat`, bounded-step universal evaluator `evalBounded`, Kleene normal form
     (`kleene_normal_form`, `kleene_normal_form_multi`, `U_graph_iff_kleene_normal_form`), and
     exact `Σ⁰₁`-definability (`kleene_graph_isSigma01`).
-/

namespace ProtocolC.ArithmeticalComprehensionAndInduction

open ProtocolC.TargetCalculus
open ProtocolC.FirstOrderSyntaxAndSubstitution
open ProtocolC.PRInterpretation

/-! ## Section 1: Standard Second-Order Model Soundness of `ACA₀` in `TargetCalculus` -/

/-- Exact syntactic negation on `TargetCalculus.NNFForm` (definitional alias of `dualNNF`). -/
abbrev negNNF (φ : NNFForm) : NNFForm := dualNNF φ

/-- Arithmetical `NNFForm` predicate: zero second-order set quantifiers (`allSet`, `exSet`). -/
abbrev isArith (φ : NNFForm) : Bool := isArithmeticNNF φ

theorem isArith_negNNF (φ : NNFForm) : isArith (negNNF φ) = isArith φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [isArith, negNNF, isArithmeticNNF, dualNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [isArith, negNNF, isArithmeticNNF, dualNNF, ih]
  | allSet _ _ _ | exSet _ _ _ => rfl

theorem isArith_nnf (f : Form) (p : Polarity) : isArith (nnf f p) = isArithmetic f := by
  induction f generalizing p with
  | eq _ _ | mem _ _ => cases p <;> rfl
  | neg _ ih => exact ih p.flip
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
    cases p <;> simp [isArith, nnf, isArithmeticNNF, isArithmetic, ih1, ih2]
  | all _ _ ih | ex _ _ ih =>
    cases p <;> simp [isArith, nnf, isArithmeticNNF, isArithmetic, ih]
  | allSet _ _ _ | exSet _ _ _ =>
    cases p <;> rfl

theorem isArith_substNNF (x : Nat) (s : Term) (φ : NNFForm) :
    isArith (substNNF x s φ) = isArith φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [isArith, isArithmeticNNF, substNNF, ih1, ih2]
  | all y _ ih | ex y _ ih =>
    by_cases h : y = x
    · subst h; simp [substNNF]
    · have hne : (y == x) = false := beq_false_of_ne h
      simp [isArith, isArithmeticNNF, substNNF, hne, ih]
  | allSet _ _ _ | exSet _ _ _ => rfl

theorem isArith_substSetNNF (X Y : Nat) (φ : NNFForm) :
    isArith (substSetNNF X Y φ) = isArith φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [isArith, isArithmeticNNF, substSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [isArith, isArithmeticNNF, substSetNNF, ih]
  | allSet Z _ _ | exSet Z _ _ =>
    by_cases h : Z = X
    · subst h; simp [isArith, isArithmeticNNF, substSetNNF]
    · have hne : (Z == X) = false := beq_false_of_ne h
      simp [isArith, isArithmeticNNF, substSetNNF, hne]

/-- Coincidence lemma for `holdsNNF` with respect to both number and set environments. -/
theorem holdsNNF_coincide {env1 env2 : Env} {φ : NNFForm}
    (hn : ∀ x ∈ freeVarsNNF φ, env1.1 x = env2.1 x)
    (hs : ∀ X ∈ freeSetVarsNNF φ, ∀ n, env1.2 X n ↔ env2.2 X n) :
    holdsNNF env1 φ ↔ holdsNNF env2 φ := by
  induction φ generalizing env1 env2 with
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
  | and _ _ ih1 ih2 =>
    exact and_congr
      (ih1 (fun x hx => hn x (by simp [freeVarsNNF, hx]))
           (fun X hX => hs X (by simp [freeSetVarsNNF, hX])))
      (ih2 (fun x hx => hn x (by simp [freeVarsNNF, hx]))
           (fun X hX => hs X (by simp [freeSetVarsNNF, hX])))
  | or _ _ ih1 ih2 =>
    exact or_congr
      (ih1 (fun x hx => hn x (by simp [freeVarsNNF, hx]))
           (fun X hX => hs X (by simp [freeSetVarsNNF, hX])))
      (ih2 (fun x hx => hn x (by simp [freeVarsNNF, hx]))
           (fun X hX => hs X (by simp [freeSetVarsNNF, hX])))
  | all x _ ih =>
    apply forall_congr'
    intro n
    apply ih
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [envUpdateNum, updateNum]
      · simp [envUpdateNum, updateNum, hyx]
        exact hn y (by simp [freeVarsNNF, hy, hyx])
    · intro X hX; exact hs X hX
  | ex x _ ih =>
    apply exists_congr
    intro n
    apply ih
    · intro y hy
      by_cases hyx : y = x
      · subst hyx; simp [envUpdateNum, updateNum]
      · simp [envUpdateNum, updateNum, hyx]
        exact hn y (by simp [freeVarsNNF, hy, hyx])
    · intro X hX; exact hs X hX
  | allSet X _ ih =>
    apply forall_congr'
    intro S
    apply ih
    · intro y hy; exact hn y hy
    · intro Y hY n
      by_cases hYX : Y = X
      · subst hYX; simp [envUpdateSet, updateSet]
      · simp [envUpdateSet, updateSet, hYX]
        exact hs Y (by simp [freeSetVarsNNF, hY, hYX]) n
  | exSet X _ ih =>
    apply exists_congr
    intro S
    apply ih
    · intro y hy; exact hn y hy
    · intro Y hY n
      by_cases hYX : Y = X
      · subst hYX; simp [envUpdateSet, updateSet]
      · simp [envUpdateSet, updateSet, hYX]
        exact hs Y (by simp [freeSetVarsNNF, hY, hYX]) n

/-- Updating an unused set variable does not change truth of an `NNFForm`. -/
theorem holdsNNF_updateSet_not_mem {env : Env} {X : Nat} {S : Nat → Prop} {φ : NNFForm}
    (h : X ∉ freeSetVarsNNF φ) :
    holdsNNF (envUpdateSet env X S) φ ↔ holdsNNF env φ := by
  apply holdsNNF_coincide
  · intro _ _; rfl
  · intro Y hY n
    have hne : Y ≠ X := fun heq => h (heq ▸ hY)
    simp [envUpdateSet, updateSet, hne]

/-- Standard-model comprehension set defined by an `NNFForm` `φ(x)` under `(ρ, σ)`. -/
def comprehensionSet (ρ : Nat → Nat) (σ : Nat → Nat → Prop) (x : Nat) (φ : NNFForm) :
    Nat → Prop :=
  fun n => holdsNNF (updateNum ρ x n, σ) φ

/-- Exact `TargetCalculus.NNFForm` encoding of the `ACA₀` comprehension axiom
    `∃ X ∀ x ((x ∈ X → φ(x)) ∧ (φ(x) → x ∈ X))`. -/
def aca0ComprehensionNNF (X x : Nat) (φ : NNFForm) : NNFForm :=
  .exSet X (.all x (.and (.or (.nmem (.var x) X) φ) (.or (.mem (.var x) X) (negNNF φ))))

/-- **Semantic `ACA₀` Comprehension Witness**:
    For every arithmetical formula `φ : NNFForm` (`isArith φ = true`) and environment `(ρ, σ)`,
    `S := comprehensionSet ρ σ x φ` satisfies `∀ n, S n ↔ holdsNNF (updateNum ρ x n, σ) φ`. -/
theorem aca0_comprehension_witness (ρ : Nat → Nat) (σ : Nat → Nat → Prop)
    (x : Nat) (φ : NNFForm) (_harith : isArith φ = true) :
    ∃ S : Nat → Prop, ∀ n : Nat, S n ↔ holdsNNF (updateNum ρ x n, σ) φ :=
  ⟨comprehensionSet ρ σ x φ, fun _ => Iff.rfl⟩

/-- **Standard-Model Soundness of the `ACA₀` Comprehension Axiom Schema (`aca0_comprehension_sound`)**:
    For every arithmetical `φ : NNFForm` with `X ∉ freeSetVarsNNF φ`, the exact NNF comprehension
    sentence `∃ X ∀ x (x ∈ X ↔ φ(x))` holds in `(ℕ, 𝒫(ℕ))` under every `(ρ, σ)`. -/
theorem aca0_comprehension_sound (ρ : Nat → Nat) (σ : Nat → Nat → Prop)
    (X x : Nat) (φ : NNFForm) (_harith : isArith φ = true)
    (hX : X ∉ freeSetVarsNNF φ) :
    holdsNNF (ρ, σ) (aca0ComprehensionNNF X x φ) := by
  refine ⟨comprehensionSet ρ σ x φ, ?_⟩
  intro n
  have hφ : holdsNNF (envUpdateNum (envUpdateSet (ρ, σ) X (comprehensionSet ρ σ x φ)) x n) φ ↔
      holdsNNF (updateNum ρ x n, σ) φ := by
    have hcomm : envUpdateNum (envUpdateSet (ρ, σ) X (comprehensionSet ρ σ x φ)) x n =
        envUpdateSet (updateNum ρ x n, σ) X (comprehensionSet ρ σ x φ) := rfl
    rw [hcomm]
    exact holdsNNF_updateSet_not_mem hX
  have hmem : (envUpdateNum (envUpdateSet (ρ, σ) X (comprehensionSet ρ σ x φ)) x n).2 X
      (evalTerm (envUpdateNum (envUpdateSet (ρ, σ) X (comprehensionSet ρ σ x φ)) x n).1 (.var x)) ↔
      holdsNNF (updateNum ρ x n, σ) φ := by
    simp [envUpdateNum, envUpdateSet, updateNum, updateSet, evalTerm, comprehensionSet]
  constructor
  · cases Classical.em (holdsNNF (updateNum ρ x n, σ) φ) with
    | inl ht => exact Or.inr (hφ.mpr ht)
    | inr hf => exact Or.inl (fun hm => hf (hmem.mp hm))
  · cases Classical.em (holdsNNF (updateNum ρ x n, σ) φ) with
    | inl ht => exact Or.inl (hmem.mpr ht)
    | inr hf =>
      refine Or.inr ?_
      rw [holdsNNF_dual_iff]
      exact fun h => hf (hφ.mp h)

/-- Extensional uniqueness of the comprehension set witnessing `φ(x)`. -/
theorem aca0_comprehension_unique {ρ : Nat → Nat} {σ : Nat → Nat → Prop}
    {x : Nat} {φ : NNFForm} {S₁ S₂ : Nat → Prop}
    (h₁ : ∀ n, S₁ n ↔ holdsNNF (updateNum ρ x n, σ) φ)
    (h₂ : ∀ n, S₂ n ↔ holdsNNF (updateNum ρ x n, σ) φ) :
    ∀ n, S₁ n ↔ S₂ n :=
  fun n => (h₁ n).trans (h₂ n).symm

/-- **Full Induction Soundness over `Nat` (`aca0_induction_sound`)**:
    Every `TargetCalculus.NNFForm` obeys mathematical induction in `(ℕ, 𝒫(ℕ))`. -/
theorem aca0_induction_sound (env : Env) (x : Nat) (φ : NNFForm)
    (hbase : holdsNNF (envUpdateNum env x 0) φ)
    (hstep : ∀ n : Nat,
      holdsNNF (envUpdateNum env x n) φ → holdsNNF (envUpdateNum env x (n + 1)) φ) :
    ∀ n : Nat, holdsNNF (envUpdateNum env x n) φ := by
  intro n
  induction n with
  | zero => exact hbase
  | succ k ih => exact hstep k ih

/-- Exact `TargetCalculus.NNFForm` encoding of the induction axiom for `φ(x)`:
    `(φ(0) ∧ ∀ x (φ(x) → φ(s(x)))) → ∀ x φ(x)` in NNF. -/
def aca0InductionNNF (x : Nat) (φ : NNFForm) : NNFForm :=
  .or (negNNF (substNNF x .zero φ))
    (.or (.ex x (.and φ (negNNF (substNNF x (.succ (.var x)) φ))))
         (.all x φ))

private theorem freeForTermNNF_zero (x : Nat) (φ : NNFForm) :
    freeForTermNNF x .zero φ = true := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [freeForTermNNF, ih1, ih2]
  | all y f ih | ex y f ih =>
    simp only [freeForTermNNF]
    split
    · rfl
    · simp [termVars, ih]
  | allSet _ _ ih | exSet _ _ ih => exact ih

/-- **Syntactic `NNFForm` Validity of the Induction Axiom (`aca0_induction_axiom_sound`)**:
    Whenever `s(x)` is free for `x` in `φ`, the exact NNF induction sentence `aca0InductionNNF x φ`
    holds in `(ℕ, 𝒫(ℕ))` under every environment `env`. -/
theorem aca0_induction_axiom_sound (env : Env) (x : Nat) (φ : NNFForm)
    (hfree : freeForTermNNF x (.succ (.var x)) φ = true) :
    holdsNNF env (aca0InductionNNF x φ) := by
  cases Classical.em (holdsNNF (envUpdateNum env x 0) φ) with
  | inr hnot0 =>
    refine Or.inl ?_
    rw [holdsNNF_dual_iff]
    intro hsub
    have h0 := (holdsNNF_substNNF_capture_avoiding (freeForTermNNF_zero x φ)).mp hsub
    exact hnot0 h0
  | inl h0 =>
    cases Classical.em (∀ n, holdsNNF (envUpdateNum env x n) φ →
        holdsNNF (envUpdateNum env x (n + 1)) φ) with
    | inl hstep =>
      exact Or.inr (Or.inr (aca0_induction_sound env x φ h0 hstep))
    | inr hnotstep =>
      refine Or.inr (Or.inl ?_)
      have hcex : ∃ n, holdsNNF (envUpdateNum env x n) φ ∧
          ¬ holdsNNF (envUpdateNum env x (n + 1)) φ := by
        cases Classical.em (∃ n, holdsNNF (envUpdateNum env x n) φ ∧
            ¬ holdsNNF (envUpdateNum env x (n + 1)) φ) with
        | inl hex => exact hex
        | inr hnex =>
          exfalso
          apply hnotstep
          intro n hn
          cases Classical.em (holdsNNF (envUpdateNum env x (n + 1)) φ) with
          | inl hs => exact hs
          | inr hns => exact False.elim (hnex ⟨n, hn, hns⟩)
      rcases hcex with ⟨n, hn, hns⟩
      refine ⟨n, hn, ?_⟩
      rw [holdsNNF_dual_iff]
      intro hsub
      have hsucc := (holdsNNF_substNNF_capture_avoiding hfree).mp hsub
      have heq : envUpdateNum (envUpdateNum env x n) x
          (evalTerm (envUpdateNum env x n).1 (.succ (.var x))) =
          envUpdateNum env x (n + 1) := by
        simp [envUpdateNum, evalTerm, updateNum, updateNum_same]
      rw [heq] at hsucc
      exact hns hsucc

/-- **Strong (Course-of-Values) Induction Soundness (`aca0_strong_induction_sound`)**:
    For every `φ : NNFForm`, `env : Env`, and `x : Nat`, strong induction holds in `(ℕ, 𝒫(ℕ))`. -/
theorem aca0_strong_induction_sound (env : Env) (x : Nat) (φ : NNFForm)
    (hstep : ∀ n : Nat,
      (∀ m : Nat, m < n → holdsNNF (envUpdateNum env x m) φ) →
      holdsNNF (envUpdateNum env x n) φ) :
    ∀ n : Nat, holdsNNF (envUpdateNum env x n) φ := by
  intro n
  exact Nat.strongRecOn n (fun k ih => hstep k ih)

/-- **Least Number Principle (`aca0_least_number_principle`)**:
    Every nonempty `NNFForm`-definable subset of `ℕ` has a least element. -/
theorem aca0_least_number_principle (env : Env) (x : Nat) (φ : NNFForm)
    (hex : ∃ n : Nat, holdsNNF (envUpdateNum env x n) φ) :
    ∃ n₀ : Nat,
      holdsNNF (envUpdateNum env x n₀) φ ∧
      ∀ m : Nat, m < n₀ → ¬ holdsNNF (envUpdateNum env x m) φ := by
  rcases hex with ⟨N, hN⟩
  have haux : ∀ k : Nat, holdsNNF (envUpdateNum env x k) φ →
      ∃ n₀ : Nat,
        holdsNNF (envUpdateNum env x n₀) φ ∧
        ∀ m : Nat, m < n₀ → ¬ holdsNNF (envUpdateNum env x m) φ := by
    intro k
    exact Nat.strongRecOn k fun n ih hn => by
      cases Classical.em (∃ m : Nat, m < n ∧ holdsNNF (envUpdateNum env x m) φ) with
      | inl hlt =>
        rcases hlt with ⟨m, hmn, hm⟩
        exact ih m hmn hm
      | inr hnlt =>
        refine ⟨n, hn, fun m hmn hm => hnlt ⟨m, hmn, hm⟩⟩
  exact haux N hN

/-- **Second-Order Set Induction Axiom (`aca0_set_induction_sound`)**:
    In `(ℕ, 𝒫(ℕ))`, every set `S : Nat → Prop` containing `0` and closed under `+1` is all of `ℕ`. -/
theorem aca0_set_induction_sound (S : Nat → Prop)
    (h0 : S 0) (hs : ∀ n : Nat, S n → S (n + 1)) : ∀ n : Nat, S n := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih => exact hs k ih

/-- Exact second-order `ACA₀` induction derivation: for any arithmetical `φ`,
    comprehension + set induction yields `aca0_induction_sound`. -/
theorem aca0_arith_induction_from_comprehension (ρ : Nat → Nat) (σ : Nat → Nat → Prop)
    (x : Nat) (φ : NNFForm) (harith : isArith φ = true)
    (hbase : holdsNNF (updateNum ρ x 0, σ) φ)
    (hstep : ∀ n, holdsNNF (updateNum ρ x n, σ) φ → holdsNNF (updateNum ρ x (n + 1), σ) φ) :
    ∀ n : Nat, holdsNNF (updateNum ρ x n, σ) φ := by
  rcases aca0_comprehension_witness ρ σ x φ harith with ⟨S, hS⟩
  have hall : ∀ n, S n :=
    aca0_set_induction_sound S
      ((hS 0).mpr hbase)
      (fun n hn => (hS (n + 1)).mpr (hstep n ((hS n).mp hn)))
  exact fun n => (hS n).mp (hall n)

/-! ## Section 2: Arithmetical Hierarchy (`Δ⁰₀`, `Σ⁰_k`, `Π⁰_k`) & Bounded Quantification -/

/-- Recognizes a lowered positive `<` literal `∃ g (t1 + s(g) = t2)` with `g` fresh in `t1, t2`. -/
def isBoundedLtAtom : NNFForm → Bool
  | .ex g (.eq (.add t1 (.succ (.var g'))) t2) =>
      (g' == g) && !(g ∈ termVars t1) && !(g ∈ termVars t2)
  | _ => false

/-- Recognizes a lowered negative `≮` literal `∀ g (t1 + s(g) ≠ t2)` with `g` fresh in `t1, t2`. -/
def isBoundedNltAtom : NNFForm → Bool
  | .all g (.neq (.add t1 (.succ (.var g'))) t2) =>
      (g' == g) && !(g ∈ termVars t1) && !(g ∈ termVars t2)
  | _ => false

theorem isBoundedLtAtom_negNNF (φ : NNFForm) :
    isBoundedLtAtom (negNNF φ) = isBoundedNltAtom φ := by
  cases φ with
  | all g body =>
    cases body with
    | neq l r =>
      cases l with
      | add t1 t2 =>
        cases t2 with
        | succ u =>
          cases u with
          | var g' => rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem isBoundedNltAtom_negNNF (φ : NNFForm) :
    isBoundedNltAtom (negNNF φ) = isBoundedLtAtom φ := by
  have h := isBoundedLtAtom_negNNF (negNNF φ)
  simp only [negNNF, dualNNF_involutive] at h
  exact h.symm

/-- Matches the body of a lowered bounded existential `∃ x < lim, inner` and returns `some inner`. -/
def matchBoundedEx (x : Nat) : NNFForm → Option NNFForm
  | .and (.ex g (.eq (.add (.var v') (.succ (.var g'))) lim)) inner =>
      if (v' == x) && (g' == g) && (g != x) && !(x ∈ termVars lim) && !(g ∈ termVars lim)
      then some inner else none
  | _ => none

/-- Matches the body of a lowered bounded universal `∀ x < lim, inner` and returns `some inner`. -/
def matchBoundedAll (x : Nat) : NNFForm → Option NNFForm
  | .or (.all g (.neq (.add (.var v') (.succ (.var g'))) lim)) inner =>
      if (v' == x) && (g' == g) && (g != x) && !(x ∈ termVars lim) && !(g ∈ termVars lim)
      then some inner else none
  | _ => none

theorem matchBoundedEx_size {x : Nat} {body inner : NNFForm}
    (h : matchBoundedEx x body = some inner) : nnfSize inner < nnfSize body := by
  unfold matchBoundedEx at h
  split at h
  · split at h
    · injection h with heq; subst heq; simp [nnfSize]; omega
    · cases h
  · cases h

theorem matchBoundedAll_size {x : Nat} {body inner : NNFForm}
    (h : matchBoundedAll x body = some inner) : nnfSize inner < nnfSize body := by
  unfold matchBoundedAll at h
  split at h
  · split at h
    · injection h with heq; subst heq; simp [nnfSize]; omega
    · cases h
  · cases h

theorem matchBoundedEx_isArith {x : Nat} {body inner : NNFForm}
    (h : matchBoundedEx x body = some inner) (hi : isArith inner = true) :
    isArith body = true := by
  unfold matchBoundedEx at h
  split at h
  · split at h
    · injection h with heq; subst heq; simp [isArith, isArithmeticNNF] at hi ⊢; exact hi
    · cases h
  · cases h

theorem matchBoundedAll_isArith {x : Nat} {body inner : NNFForm}
    (h : matchBoundedAll x body = some inner) (hi : isArith inner = true) :
    isArith body = true := by
  unfold matchBoundedAll at h
  split at h
  · split at h
    · injection h with heq; subst heq; simp [isArith, isArithmeticNNF] at hi ⊢; exact hi
    · cases h
  · cases h

theorem matchBoundedEx_negNNF (x : Nat) (body : NNFForm) :
    matchBoundedEx x (negNNF body) = (matchBoundedAll x body).map negNNF := by
  cases body with
  | or lhs inner =>
    cases lhs with
    | all g bd =>
      cases bd with
      | neq l r =>
        cases l with
        | add u1 u2 =>
          cases u1 with
          | var v' =>
            cases u2 with
            | succ u3 =>
              cases u3 with
              | var g' =>
                simp only [negNNF, dualNNF, matchBoundedEx, matchBoundedAll]
                split <;> rfl
              | _ => rfl
            | _ => rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem matchBoundedAll_negNNF (x : Nat) (body : NNFForm) :
    matchBoundedAll x (negNNF body) = (matchBoundedEx x body).map negNNF := by
  have h := matchBoundedEx_negNNF x (negNNF body)
  simp only [negNNF, dualNNF_involutive] at h
  cases hma : matchBoundedAll x (negNNF body) with
  | none =>
    simp only [negNNF] at hma
    rw [hma] at h; simp at h
    simp [h]
  | some u =>
    simp only [negNNF] at hma
    rw [hma] at h; simp at h
    rw [h]
    simp [negNNF, dualNNF_involutive]

/-- Canonical `Δ⁰₀` (bounded-quantifier) recognizer on `TargetCalculus.NNFForm`.
    Recognizes atomic formulas, Boolean combinations, lowered `<` / `≮` literals, and lowered
    bounded quantifiers `∃ x < lim, φ` and `∀ x < lim, φ` (matching `TargetIFormula.lowerLt`). -/
def isDelta0 : NNFForm → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .mem _ _ => true
  | .nmem _ _ => true
  | .and φ₁ φ₂ => isDelta0 φ₁ && isDelta0 φ₂
  | .or φ₁ φ₂ => isDelta0 φ₁ && isDelta0 φ₂
  | .ex x body =>
      isBoundedLtAtom (.ex x body) ||
      match h : matchBoundedEx x body with
      | some inner =>
          have _ : nnfSize inner < nnfSize (.ex x body) := by
            have := matchBoundedEx_size h; simp [nnfSize]; omega
          isDelta0 inner
      | none => false
  | .all x body =>
      isBoundedNltAtom (.all x body) ||
      match h : matchBoundedAll x body with
      | some inner =>
          have _ : nnfSize inner < nnfSize (.all x body) := by
            have := matchBoundedAll_size h; simp [nnfSize]; omega
          isDelta0 inner
      | none => false
  | .allSet _ _ => false
  | .exSet _ _ => false
termination_by φ => nnfSize φ
decreasing_by
  all_goals first
    | (simp [nnfSize]; omega)
    | assumption

private theorem isDelta0_ex_eq (x : Nat) (body : NNFForm) :
    isDelta0 (.ex x body) =
      (isBoundedLtAtom (.ex x body) ||
        match matchBoundedEx x body with
        | some inner => isDelta0 inner
        | none => false) := by
  conv => lhs; unfold isDelta0
  split <;> rename_i heq <;> simp [heq]

private theorem isDelta0_all_eq (x : Nat) (body : NNFForm) :
    isDelta0 (.all x body) =
      (isBoundedNltAtom (.all x body) ||
        match matchBoundedAll x body with
        | some inner => isDelta0 inner
        | none => false) := by
  conv => lhs; unfold isDelta0
  split <;> rename_i heq <;> simp [heq]

/-- Exact `Δ⁰₀` self-duality under `negNNF`. -/
theorem isDelta0_negNNF (φ : NNFForm) : isDelta0 (negNNF φ) = isDelta0 φ := by
  match φ with
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ =>
    conv => lhs; unfold isDelta0
    conv => rhs; unfold isDelta0
    rfl
  | .allSet _ _ | .exSet _ _ =>
    conv => lhs; unfold isDelta0
    conv => rhs; unfold isDelta0
    rfl
  | .and φ₁ φ₂ | .or φ₁ φ₂ =>
    have ih1 := isDelta0_negNNF φ₁
    have ih2 := isDelta0_negNNF φ₂
    conv => lhs; unfold isDelta0
    conv => rhs; unfold isDelta0
    simp only [negNNF, dualNNF] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | .ex x body =>
    simp only [negNNF, dualNNF]
    rw [isDelta0_all_eq, isDelta0_ex_eq]
    have hat : isBoundedNltAtom (.all x (dualNNF body)) = isBoundedLtAtom (.ex x body) := by
      simpa [negNNF, dualNNF] using isBoundedNltAtom_negNNF (.ex x body)
    have hma : matchBoundedAll x (dualNNF body) = (matchBoundedEx x body).map negNNF := by
      simpa [negNNF] using matchBoundedAll_negNNF x body
    rw [hat, hma]
    cases hm : matchBoundedEx x body with
    | none => rfl
    | some inner =>
      have hsz : nnfSize inner < nnfSize (.ex x body) := by
        have := matchBoundedEx_size hm; simp [nnfSize]; omega
      have ih_in := isDelta0_negNNF inner
      simp [ih_in]
  | .all x body =>
    simp only [negNNF, dualNNF]
    rw [isDelta0_ex_eq, isDelta0_all_eq]
    have hat : isBoundedLtAtom (.ex x (dualNNF body)) = isBoundedNltAtom (.all x body) := by
      simpa [negNNF, dualNNF] using isBoundedLtAtom_negNNF (.all x body)
    have hme : matchBoundedEx x (dualNNF body) = (matchBoundedAll x body).map negNNF := by
      simpa [negNNF] using matchBoundedEx_negNNF x body
    rw [hat, hme]
    cases hm : matchBoundedAll x body with
    | none => rfl
    | some inner =>
      have hsz : nnfSize inner < nnfSize (.all x body) := by
        have := matchBoundedAll_size hm; simp [nnfSize]; omega
      have ih_in := isDelta0_negNNF inner
      simp [ih_in]
termination_by nnfSize φ
decreasing_by
  all_goals first
    | (simp [nnfSize]; omega)
    | assumption

private theorem isBoundedLtAtom_isArith {x : Nat} {body : NNFForm}
    (h : isBoundedLtAtom (.ex x body) = true) : isArith body = true := by
  unfold isBoundedLtAtom at h
  split at h
  · rename_i heq
    injection heq with _ hbody
    subst hbody; rfl
  · cases h

private theorem isBoundedNltAtom_isArith {x : Nat} {body : NNFForm}
    (h : isBoundedNltAtom (.all x body) = true) : isArith body = true := by
  unfold isBoundedNltAtom at h
  split at h
  · rename_i heq
    injection heq with _ hbody
    subst hbody; rfl
  · cases h

/-- Every `Δ⁰₀` formula is arithmetical (`isArith = true`). -/
theorem isDelta0_imp_isArith {φ : NNFForm} (h : isDelta0 φ = true) :
    isArith φ = true := by
  match φ with
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .allSet _ _ | .exSet _ _ => unfold isDelta0 at h; cases h
  | .and φ₁ φ₂ | .or φ₁ φ₂ =>
    unfold isDelta0 at h
    simp only [Bool.and_eq_true] at h
    have h1 := isDelta0_imp_isArith h.1
    have h2 := isDelta0_imp_isArith h.2
    simp [isArith, isArithmeticNNF] at h1 h2 ⊢
    exact ⟨h1, h2⟩
  | .ex x body =>
    rw [isDelta0_ex_eq] at h
    simp only [Bool.or_eq_true] at h
    simp only [isArith, isArithmeticNNF]
    cases h with
    | inl hat => exact isBoundedLtAtom_isArith hat
    | inr hm =>
      cases hme : matchBoundedEx x body with
      | none => rw [hme] at hm; cases hm
      | some inner =>
        have hsz : nnfSize inner < nnfSize (.ex x body) := by
          have := matchBoundedEx_size hme; simp [nnfSize]; omega
        rw [hme] at hm
        exact matchBoundedEx_isArith hme (isDelta0_imp_isArith hm)
  | .all x body =>
    rw [isDelta0_all_eq] at h
    simp only [Bool.or_eq_true] at h
    simp only [isArith, isArithmeticNNF]
    cases h with
    | inl hat => exact isBoundedNltAtom_isArith hat
    | inr hm =>
      cases hma : matchBoundedAll x body with
      | none => rw [hma] at hm; cases hm
      | some inner =>
        have hsz : nnfSize inner < nnfSize (.all x body) := by
          have := matchBoundedAll_size hma; simp [nnfSize]; omega
        rw [hma] at hm
        exact matchBoundedAll_isArith hma (isDelta0_imp_isArith hm)
termination_by nnfSize φ
decreasing_by
  all_goals first
    | (simp [nnfSize]; omega)
    | assumption

/-- Single-level structural step of the arithmetical hierarchy classifier. -/
def isArithClassStep (isSigma : Bool) (prev : NNFForm → Bool) : NNFForm → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .mem _ _ => true
  | .nmem _ _ => true
  | .and φ₁ φ₂ => isArithClassStep isSigma prev φ₁ && isArithClassStep isSigma prev φ₂
  | .or φ₁ φ₂ => isArithClassStep isSigma prev φ₁ && isArithClassStep isSigma prev φ₂
  | .ex x body =>
      if isSigma then isArithClassStep true prev body
      else isDelta0 (.ex x body) || prev (.ex x body)
  | .all x body =>
      if !isSigma then isArithClassStep false prev body
      else isDelta0 (.all x body) || prev (.all x body)
  | .allSet _ _ => false
  | .exSet _ _ => false

/-- Unified arithmetical-hierarchy classifier (`isSigma = true` gives `Σ⁰_k`, `false` gives `Π⁰_k`).
    Structurally recursive in `k` (outer) and `φ` (inner `isArithClassStep`). -/
def isArithClass : Bool → Nat → NNFForm → Bool
  | _, 0, φ => isDelta0 φ
  | s, k + 1, φ => isArithClassStep s (isArithClass (!s) k) φ

/-- `Σ⁰_k` arithmetical-hierarchy predicate on `TargetCalculus.NNFForm`. -/
def isSigma0 (k : Nat) (φ : NNFForm) : Bool := isArithClass true k φ

/-- `Π⁰_k` arithmetical-hierarchy predicate on `TargetCalculus.NNFForm`. -/
def isPi0 (k : Nat) (φ : NNFForm) : Bool := isArithClass false k φ

private theorem isArithClassStep_negNNF (s : Bool) (p₁ p₂ : NNFForm → Bool)
    (hp : ∀ ψ, p₁ (negNNF ψ) = p₂ ψ) (φ : NNFForm) :
    isArithClassStep s p₁ (negNNF φ) = isArithClassStep (!s) p₂ φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | allSet _ _ _ | exSet _ _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [negNNF, dualNNF, isArithClassStep] at ih1 ih2 ⊢
    rw [ih1, ih2]
  | ex x body ihb =>
    cases s with
    | true =>
      simp only [negNNF, dualNNF, isArithClassStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have h1 : isDelta0 (.all x (dualNNF body)) = isDelta0 (.ex x body) := by
        simpa [negNNF, dualNNF] using isDelta0_negNNF (.ex x body)
      have h2 : p₁ (.all x (dualNNF body)) = p₂ (.ex x body) := hp (.ex x body)
      rw [h1, h2]
    | false =>
      simp only [negNNF, dualNNF, isArithClassStep, Bool.not_false, ↓reduceIte] at ihb ⊢
      exact ihb
  | all x body ihb =>
    cases s with
    | true =>
      simp only [negNNF, dualNNF, isArithClassStep, Bool.not_true, ↓reduceIte] at ihb ⊢
      exact ihb
    | false =>
      simp only [negNNF, dualNNF, isArithClassStep, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      have h1 : isDelta0 (.ex x (dualNNF body)) = isDelta0 (.all x body) := by
        simpa [negNNF, dualNNF] using isDelta0_negNNF (.all x body)
      have h2 : p₁ (.ex x (dualNNF body)) = p₂ (.all x body) := hp (.all x body)
      rw [h1, h2]

/-- Unified duality law for `isArithClass`. -/
theorem isArithClass_negNNF (s : Bool) (k : Nat) (φ : NNFForm) :
    isArithClass s k (negNNF φ) = isArithClass (!s) k φ := by
  induction k generalizing s φ with
  | zero => exact isDelta0_negNNF φ
  | succ k ihk =>
    simp only [isArithClass]
    apply isArithClassStep_negNNF
    intro ψ
    simpa [Bool.not_not] using ihk (!s) ψ

/-- **Exact `Σ⁰_k` / `Π⁰_k` Duality (`isSigma0_negNNF`)**. -/
theorem isSigma0_negNNF (k : Nat) (φ : NNFForm) :
    isSigma0 k (negNNF φ) = isPi0 k φ :=
  isArithClass_negNNF true k φ

/-- **Exact `Π⁰_k` / `Σ⁰_k` Duality (`isPi0_negNNF`)**. -/
theorem isPi0_negNNF (k : Nat) (φ : NNFForm) :
    isPi0 k (negNNF φ) = isSigma0 k φ :=
  isArithClass_negNNF false k φ

/-! ### Closure Laws, Hierarchy Monotonicity & Inclusion in `isArith` -/

private theorem matchBoundedEx_isArithClassStep (prev : NNFForm → Bool) {x : Nat}
    {body inner : NNFForm} (h : matchBoundedEx x body = some inner)
    (hi : isArithClassStep true prev inner = true) :
    isArithClassStep true prev body = true := by
  unfold matchBoundedEx at h
  split at h
  · split at h
    · injection h with heq; subst heq; simp [isArithClassStep, hi]
    · cases h
  · cases h

private theorem matchBoundedAll_isArithClassStep (prev : NNFForm → Bool) {x : Nat}
    {body inner : NNFForm} (h : matchBoundedAll x body = some inner)
    (hi : isArithClassStep false prev inner = true) :
    isArithClassStep false prev body = true := by
  unfold matchBoundedAll at h
  split at h
  · split at h
    · injection h with heq; subst heq; simp [isArithClassStep, hi]
    · cases h
  · cases h

private theorem isDelta0_imp_isArithClassStep (s : Bool) (prev : NNFForm → Bool)
    {φ : NNFForm} (h : isDelta0 φ = true) :
    isArithClassStep s prev φ = true := by
  match φ with
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .allSet _ _ | .exSet _ _ => unfold isDelta0 at h; cases h
  | .and φ₁ φ₂ | .or φ₁ φ₂ =>
    unfold isDelta0 at h
    simp only [Bool.and_eq_true] at h
    simp [isArithClassStep, isDelta0_imp_isArithClassStep s prev h.1,
          isDelta0_imp_isArithClassStep s prev h.2]
  | .ex x body =>
    cases s with
    | false => simp [isArithClassStep, h]
    | true =>
      simp only [isArithClassStep, ↓reduceIte]
      rw [isDelta0_ex_eq] at h
      simp only [Bool.or_eq_true] at h
      cases h with
      | inl hat =>
        unfold isBoundedLtAtom at hat
        split at hat
        · rename_i heq
          injection heq with _ hbody
          subst hbody; rfl
        · cases hat
      | inr hm =>
        cases hme : matchBoundedEx x body with
        | none => rw [hme] at hm; cases hm
        | some inner =>
          have hsz : nnfSize inner < nnfSize (.ex x body) := by
            have := matchBoundedEx_size hme; simp [nnfSize]; omega
          rw [hme] at hm
          exact matchBoundedEx_isArithClassStep prev hme
            (isDelta0_imp_isArithClassStep true prev hm)
  | .all x body =>
    cases s with
    | true => simp [isArithClassStep, h]
    | false =>
      simp only [isArithClassStep, Bool.not_false, ↓reduceIte]
      rw [isDelta0_all_eq] at h
      simp only [Bool.or_eq_true] at h
      cases h with
      | inl hat =>
        unfold isBoundedNltAtom at hat
        split at hat
        · rename_i heq
          injection heq with _ hbody
          subst hbody; rfl
        · cases hat
      | inr hm =>
        cases hma : matchBoundedAll x body with
        | none => rw [hma] at hm; cases hm
        | some inner =>
          have hsz : nnfSize inner < nnfSize (.all x body) := by
            have := matchBoundedAll_size hma; simp [nnfSize]; omega
          rw [hma] at hm
          exact matchBoundedAll_isArithClassStep prev hma
            (isDelta0_imp_isArithClassStep false prev hm)
termination_by nnfSize φ
decreasing_by
  all_goals first
    | (simp [nnfSize]; omega)
    | assumption

theorem isDelta0_imp_isArithClass (s : Bool) (k : Nat) {φ : NNFForm} (h : isDelta0 φ = true) :
    isArithClass s k φ = true := by
  cases k with
  | zero => exact h
  | succ k => exact isDelta0_imp_isArithClassStep s (isArithClass (!s) k) h

theorem isDelta0_imp_isSigma0 (k : Nat) {φ : NNFForm} (h : isDelta0 φ = true) :
    isSigma0 k φ = true :=
  isDelta0_imp_isArithClass true k h

theorem isDelta0_imp_isPi0 (k : Nat) {φ : NNFForm} (h : isDelta0 φ = true) :
    isPi0 k φ = true :=
  isDelta0_imp_isArithClass false k h

theorem isSigma0_and {k : Nat} {φ ψ : NNFForm}
    (h1 : isSigma0 k φ = true) (h2 : isSigma0 k ψ = true) :
    isSigma0 k (.and φ ψ) = true := by
  cases k <;> simp [isSigma0, isArithClass, isArithClassStep, isDelta0] at h1 h2 ⊢ <;> exact ⟨h1, h2⟩

theorem isSigma0_or {k : Nat} {φ ψ : NNFForm}
    (h1 : isSigma0 k φ = true) (h2 : isSigma0 k ψ = true) :
    isSigma0 k (.or φ ψ) = true := by
  cases k <;> simp [isSigma0, isArithClass, isArithClassStep, isDelta0] at h1 h2 ⊢ <;> exact ⟨h1, h2⟩

theorem isPi0_and {k : Nat} {φ ψ : NNFForm}
    (h1 : isPi0 k φ = true) (h2 : isPi0 k ψ = true) :
    isPi0 k (.and φ ψ) = true := by
  cases k <;> simp [isPi0, isArithClass, isArithClassStep, isDelta0] at h1 h2 ⊢ <;> exact ⟨h1, h2⟩

theorem isPi0_or {k : Nat} {φ ψ : NNFForm}
    (h1 : isPi0 k φ = true) (h2 : isPi0 k ψ = true) :
    isPi0 k (.or φ ψ) = true := by
  cases k <;> simp [isPi0, isArithClass, isArithClassStep, isDelta0] at h1 h2 ⊢ <;> exact ⟨h1, h2⟩

theorem isSigma0_ex {k : Nat} (hk : 1 ≤ k) (x : Nat) {φ : NNFForm}
    (h : isSigma0 k φ = true) :
    isSigma0 k (.ex x φ) = true := by
  cases k with
  | zero => omega
  | succ k' => exact h

theorem isPi0_all {k : Nat} (hk : 1 ≤ k) (x : Nat) {φ : NNFForm}
    (h : isPi0 k φ = true) :
    isPi0 k (.all x φ) = true := by
  cases k with
  | zero => omega
  | succ k' => exact h

/-- Lowered bounded existential quantifier in `NNFForm`: `∃ x < lim, φ`. -/
def boundedExNNF (g x : Nat) (lim : Term) (φ : NNFForm) : NNFForm :=
  .ex x (.and (.ex g (.eq (.add (.var x) (.succ (.var g))) lim)) φ)

/-- Lowered bounded universal quantifier in `NNFForm`: `∀ x < lim, φ`. -/
def boundedAllNNF (g x : Nat) (lim : Term) (φ : NNFForm) : NNFForm :=
  .all x (.or (.all g (.neq (.add (.var x) (.succ (.var g))) lim)) φ)

theorem boundedExNNF_negNNF (g x : Nat) (lim : Term) (φ : NNFForm) :
    negNNF (boundedExNNF g x lim φ) = boundedAllNNF g x lim (negNNF φ) := rfl

theorem isDelta0_boundedEx {g x : Nat} {lim : Term} {φ : NNFForm}
    (hgx : g ≠ x) (hx : x ∉ termVars lim) (hg : g ∉ termVars lim)
    (hφ : isDelta0 φ = true) :
    isDelta0 (boundedExNNF g x lim φ) = true := by
  unfold boundedExNNF
  rw [isDelta0_ex_eq]
  have hm : matchBoundedEx x (.and (.ex g (.eq (.add (.var x) (.succ (.var g))) lim)) φ) =
      some φ := by
    simp [matchBoundedEx, hgx, hx, hg]
  simp [hm, hφ]

theorem isDelta0_boundedAll {g x : Nat} {lim : Term} {φ : NNFForm}
    (hgx : g ≠ x) (hx : x ∉ termVars lim) (hg : g ∉ termVars lim)
    (hφ : isDelta0 φ = true) :
    isDelta0 (boundedAllNNF g x lim φ) = true := by
  unfold boundedAllNNF
  rw [isDelta0_all_eq]
  have hm : matchBoundedAll x (.or (.all g (.neq (.add (.var x) (.succ (.var g))) lim)) φ) =
      some φ := by
    simp [matchBoundedAll, hgx, hx, hg]
  simp [hm, hφ]

private theorem isArithClassStep_mono_prev (s : Bool) {p₁ p₂ : NNFForm → Bool}
    (hsub : ∀ ψ, p₁ ψ = true → p₂ ψ = true) {φ : NNFForm}
    (h : isArithClassStep s p₁ φ = true) :
    isArithClassStep s p₂ φ = true := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | allSet _ _ _ | exSet _ _ _ => simp [isArithClassStep] at h
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
    simp only [isArithClassStep, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 h.1, ih2 h.2⟩
  | ex x body ih =>
    cases s with
    | true => exact ih h
    | false =>
      simp only [isArithClassStep, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h ⊢
      cases h with
      | inl hd => exact Or.inl hd
      | inr hp => exact Or.inr (hsub _ hp)
  | all x body ih =>
    cases s with
    | false => exact ih h
    | true =>
      simp only [isArithClassStep, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true] at h ⊢
      cases h with
      | inl hd => exact Or.inl hd
      | inr hp => exact Or.inr (hsub _ hp)

/-- Simultaneous proof of hierarchy monotonicity (`s, k ⊆ s, k+1`) and cross-level embedding
    (`!s, k ⊆ s, k+1`) by simple structural induction on `k`! -/
theorem isArithClass_mono_and_embed (k : Nat) :
    (∀ s φ, isArithClass s k φ = true → isArithClass s (k + 1) φ = true) ∧
    (∀ s φ, isArithClass (!s) k φ = true → isArithClass s (k + 1) φ = true) := by
  induction k with
  | zero =>
    exact ⟨fun s _ h => isDelta0_imp_isArithClass s 1 h,
           fun s _ h => isDelta0_imp_isArithClass s 1 h⟩
  | succ k ih =>
    have hsame : ∀ s φ, isArithClass s (k + 1) φ = true → isArithClass s (k + 2) φ = true := by
      intro s φ h
      exact isArithClassStep_mono_prev s (fun ψ hψ => ih.1 (!s) ψ hψ) h
    have hcross : ∀ s φ, isArithClass (!s) (k + 1) φ = true → isArithClass s (k + 2) φ = true := by
      intro s φ h
      induction φ with
      | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
      | allSet _ _ _ | exSet _ _ _ => simp [isArithClass, isArithClassStep] at h
      | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
        simp only [isArithClass, isArithClassStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1 h.1, ih2 h.2⟩
      | ex x body _ =>
        cases s with
        | false =>
          simp only [isArithClass, isArithClassStep, Bool.false_eq_true, ↓reduceIte,
            Bool.or_eq_true]
          exact Or.inr h
        | true =>
          simp only [isArithClass, isArithClassStep, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Bool.or_eq_true] at h
          cases h with
          | inl hd => exact isDelta0_imp_isArithClass true (k + 2) hd
          | inr hs =>
            have h1 : isArithClass true (k + 1) (.ex x body) = true := ih.1 true (.ex x body) hs
            exact hsame true (.ex x body) h1
      | all x body _ =>
        cases s with
        | true =>
          simp only [isArithClass, isArithClassStep, Bool.not_true, Bool.false_eq_true,
            ↓reduceIte, Bool.or_eq_true]
          exact Or.inr h
        | false =>
          simp only [isArithClass, isArithClassStep, Bool.not_false, Bool.not_true,
            Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at h
          cases h with
          | inl hd => exact isDelta0_imp_isArithClass false (k + 2) hd
          | inr hp =>
            have h1 : isArithClass false (k + 1) (.all x body) = true := ih.1 false (.all x body) hp
            exact hsame false (.all x body) h1
    exact ⟨hsame, hcross⟩

theorem isArithClass_succ_of (s : Bool) (k : Nat) {φ : NNFForm}
    (h : isArithClass s k φ = true) :
    isArithClass s (k + 1) φ = true :=
  (isArithClass_mono_and_embed k).1 s φ h

theorem isArithClass_embed_succ (s : Bool) (k : Nat) {φ : NNFForm}
    (h : isArithClass (!s) k φ = true) :
    isArithClass s (k + 1) φ = true :=
  (isArithClass_mono_and_embed k).2 s φ h

theorem isSigma0_imp_isPi0_succ (k : Nat) {φ : NNFForm} (h : isSigma0 k φ = true) :
    isPi0 (k + 1) φ = true :=
  isArithClass_embed_succ false k h

theorem isPi0_imp_isSigma0_succ (k : Nat) {φ : NNFForm} (h : isPi0 k φ = true) :
    isSigma0 (k + 1) φ = true :=
  isArithClass_embed_succ true k h

theorem isSigma0_mono {k m : Nat} (hkm : k ≤ m) {φ : NNFForm} (h : isSigma0 k φ = true) :
    isSigma0 m φ = true := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact isArithClass_succ_of true _ ih

theorem isPi0_mono {k m : Nat} (hkm : k ≤ m) {φ : NNFForm} (h : isPi0 k φ = true) :
    isPi0 m φ = true := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact isArithClass_succ_of false _ ih

/-- Every `Σ⁰_k` or `Π⁰_k` formula is arithmetical (`isArith = true`). -/
theorem isArithClass_imp_isArith (s : Bool) (k : Nat) {φ : NNFForm}
    (h : isArithClass s k φ = true) :
    isArith φ = true := by
  induction k generalizing s φ with
  | zero => exact isDelta0_imp_isArith h
  | succ k ihk =>
    induction φ with
    | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
    | allSet _ _ _ | exSet _ _ _ => simp [isArithClass, isArithClassStep] at h
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 =>
      simp only [isArithClass, isArithClassStep, Bool.and_eq_true] at h
      simp [isArith, isArithmeticNNF, ih1 h.1, ih2 h.2]
    | ex x body ih =>
      cases s with
      | true => exact ih h
      | false =>
        simp only [isArithClass, isArithClassStep, Bool.false_eq_true, ↓reduceIte,
          Bool.or_eq_true] at h
        cases h with
        | inl hd => exact isDelta0_imp_isArith hd
        | inr hs => exact ihk true hs
    | all x body ih =>
      cases s with
      | false => exact ih h
      | true =>
        simp only [isArithClass, isArithClassStep, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, Bool.or_eq_true] at h
        cases h with
        | inl hd => exact isDelta0_imp_isArith hd
        | inr hp => exact ihk false hp

theorem isSigma0_imp_isArith (k : Nat) {φ : NNFForm} (h : isSigma0 k φ = true) :
    isArith φ = true :=
  isArithClass_imp_isArith true k h

theorem isPi0_imp_isArith (k : Nat) {φ : NNFForm} (h : isPi0 k φ = true) :
    isArith φ = true :=
  isArithClass_imp_isArith false k h

theorem sigma01_of_ex_delta0 (x : Nat) {φ : NNFForm} (h : isDelta0 φ = true) :
    isSigma0 1 (.ex x φ) = true :=
  isSigma0_ex (Nat.le_refl 1) x (isDelta0_imp_isSigma0 1 h)

/-! ### Exact `Σ⁰₁` & `isArith` Membership of the Canonical Target `exists_u_I_form` -/

/-- Bounded-quantifier (`Δ⁰₀`) recognizer on `<`-language `TargetCalculus.LtForm`. -/
def isBoundedLt : LtForm → Bool
  | .eq _ _ => true
  | .lt _ _ => true
  | .neg f => isBoundedLt f
  | .and f1 f2 => isBoundedLt f1 && isBoundedLt f2
  | .or f1 f2 => isBoundedLt f1 && isBoundedLt f2
  | .ex x body =>
      match body with
      | .and (.lt (.var v') lim) inner =>
          (v' == x) && !(x ∈ termVars lim) && isBoundedLt inner
      | _ => false
  | .all x body =>
      match body with
      | .or (.neg (.lt (.var v') lim)) inner =>
          (v' == x) && !(x ∈ termVars lim) && isBoundedLt inner
      | _ => false

private theorem isDelta0_nnf_lowerLt_pos (gap : Nat) (f : LtForm)
    (hb : isBoundedLt f = true) (hfresh : gap ∉ ltAllVars f) :
    isDelta0 (nnf (lowerLt gap f) .pos) = true := by
  match f with
  | .eq _ _ =>
    conv => lhs; unfold lowerLt nnf isDelta0
  | .lt t1 t2 =>
    simp only [ltAllVars, List.mem_append, not_or] at hfresh
    simp only [lowerLt, nnf]
    conv => lhs; unfold isDelta0
    simp [isBoundedLtAtom, hfresh.1, hfresh.2]
  | .neg f' =>
    simp only [lowerLt, nnf, Polarity.flip]
    change isDelta0 (nnf (lowerLt gap f') Polarity.pos.flip) = true
    rw [← dualNNF_nnf (lowerLt gap f') .pos]
    change isDelta0 (negNNF (nnf (lowerLt gap f') .pos)) = true
    rw [isDelta0_negNNF]
    exact isDelta0_nnf_lowerLt_pos gap f' hb hfresh
  | .and f1 f2 =>
    simp only [isBoundedLt, Bool.and_eq_true] at hb
    simp only [ltAllVars, List.mem_append, not_or] at hfresh
    simp only [lowerLt, nnf]
    conv => lhs; unfold isDelta0
    simp only [Bool.and_eq_true]
    exact ⟨isDelta0_nnf_lowerLt_pos gap f1 hb.1 hfresh.1,
           isDelta0_nnf_lowerLt_pos gap f2 hb.2 hfresh.2⟩
  | .or f1 f2 =>
    simp only [isBoundedLt, Bool.and_eq_true] at hb
    simp only [ltAllVars, List.mem_append, not_or] at hfresh
    simp only [lowerLt, nnf]
    conv => lhs; unfold isDelta0
    simp only [Bool.and_eq_true]
    exact ⟨isDelta0_nnf_lowerLt_pos gap f1 hb.1 hfresh.1,
           isDelta0_nnf_lowerLt_pos gap f2 hb.2 hfresh.2⟩
  | .ex x body =>
    match body with
    | .and (.lt (.var v') lim) inner =>
      simp only [isBoundedLt, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hb
      rcases hb with ⟨⟨hv', hx_lim⟩, hinner⟩
      subst hv'
      simp only [ltAllVars, termVars, List.mem_cons, List.mem_append, not_or] at hfresh
      have hgx : gap ≠ v' := hfresh.1
      have hglim : gap ∉ termVars lim := hfresh.2.1.2
      have hginner : gap ∉ ltAllVars inner := hfresh.2.2
      have hdi := isDelta0_nnf_lowerLt_pos gap inner hinner hginner
      exact isDelta0_boundedEx hgx hx_lim hglim hdi
    | .eq _ _ | .lt _ _ | .neg _ | .or _ _ | .all _ _ | .ex _ _
    | .and (.eq _ _) _ | .and (.neg _) _ | .and (.and _ _) _ | .and (.or _ _) _
    | .and (.all _ _) _ | .and (.ex _ _) _
    | .and (.lt .zero _) _ | .and (.lt (.succ _) _) _
    | .and (.lt (.add _ _) _) _ | .and (.lt (.mul _ _) _) _ =>
      simp [isBoundedLt] at hb
  | .all x body =>
    match body with
    | .or (.neg (.lt (.var v') lim)) inner =>
      simp only [isBoundedLt, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hb
      rcases hb with ⟨⟨hv', hx_lim⟩, hinner⟩
      subst hv'
      simp only [ltAllVars, termVars, List.mem_cons, List.mem_append, not_or] at hfresh
      have hgx : gap ≠ v' := hfresh.1
      have hglim : gap ∉ termVars lim := hfresh.2.1.2
      have hginner : gap ∉ ltAllVars inner := hfresh.2.2
      have hdi := isDelta0_nnf_lowerLt_pos gap inner hinner hginner
      exact isDelta0_boundedAll hgx hx_lim hglim hdi
    | .eq _ _ | .lt _ _ | .neg _ | .and _ _ | .all _ _ | .ex _ _
    | .or (.eq _ _) _ | .or (.lt _ _) _ | .or (.and _ _) _ | .or (.or _ _) _
    | .or (.all _ _) _ | .or (.ex _ _) _
    | .or (.neg (.eq _ _)) _ | .or (.neg (.neg _)) _ | .or (.neg (.and _ _)) _
    | .or (.neg (.or _ _)) _ | .or (.neg (.all _ _)) _ | .or (.neg (.ex _ _)) _
    | .or (.neg (.lt .zero _)) _ | .or (.neg (.lt (.succ _) _)) _
    | .or (.neg (.lt (.add _ _) _)) _ | .or (.neg (.lt (.mul _ _) _)) _ =>
      simp [isBoundedLt] at hb

/-- General compositional bridge: lowering any bounded `<`-formula `f` with a fresh `gap` variable
    and taking NNF (either polarity!) always yields a `Δ⁰₀` `NNFForm`! -/
theorem isDelta0_nnf_lowerLt (gap : Nat) (f : LtForm) (p : Polarity)
    (hb : isBoundedLt f = true) (hfresh : gap ∉ ltAllVars f) :
    isDelta0 (nnf (lowerLt gap f) p) = true := by
  cases p with
  | pos => exact isDelta0_nnf_lowerLt_pos gap f hb hfresh
  | neg =>
    change isDelta0 (nnf (lowerLt gap f) Polarity.pos.flip) = true
    rw [← dualNNF_nnf (lowerLt gap f) .pos]
    change isDelta0 (negNNF (nnf (lowerLt gap f) .pos)) = true
    rw [isDelta0_negNNF]
    exact isDelta0_nnf_lowerLt_pos gap f hb hfresh

private theorem isBoundedLt_joinAnd (fs : List LtForm)
    (h : ∀ f ∈ fs, isBoundedLt f = true) : isBoundedLt (joinAnd fs) = true := by
  match fs with
  | [] => rfl
  | [f] => exact h f (by simp)
  | f :: g :: rest =>
    simp only [joinAnd, isBoundedLt, Bool.and_eq_true]
    exact ⟨h f (by simp), isBoundedLt_joinAnd (g :: rest) (fun u hu => h u (by simp [hu]))⟩

private theorem isBoundedLt_joinOr (fs : List LtForm)
    (h : ∀ f ∈ fs, isBoundedLt f = true) : isBoundedLt (joinOr fs) = true := by
  match fs with
  | [] => rfl
  | [f] => exact h f (by simp)
  | f :: g :: rest =>
    simp only [joinOr, isBoundedLt, Bool.and_eq_true]
    exact ⟨h f (by simp), isBoundedLt_joinOr (g :: rest) (fun u hu => h u (by simp [hu]))⟩

private theorem isBoundedLt_existsBelow (vs : List Nat) (lim : Term) (body : LtForm)
    (hvs : ∀ v ∈ vs, v ∉ termVars lim) (hbody : isBoundedLt body = true) :
    isBoundedLt (existsBelow vs lim body) = true := by
  induction vs with
  | nil => exact hbody
  | cons v rest ih =>
    have hv : v ∉ termVars lim := hvs v (by simp)
    have hrest := ih (fun u hu => hvs u (by simp [hu]))
    unfold existsBelow at hrest ⊢
    simp [isBoundedLt, hv, hrest]

private theorem isBoundedLt_forallBelow_single (v : Nat) (lim : Term) (body : LtForm)
    (hv : v ∉ termVars lim) (hbody : isBoundedLt body = true) :
    isBoundedLt (forallBelow [v] [lim] body) = true := by
  simp [forallBelow, isBoundedLt, hv, hbody]

private theorem isBoundedLt_iBeta (index val num stride : Term)
    (h40 : 40 ∉ termVars num) :
    isBoundedLt (iBeta index val num stride) = true := by
  unfold iBeta
  apply isBoundedLt_existsBelow
  · intro v hv
    simp at hv; subst hv
    simp [termVars, h40]
  · apply isBoundedLt_joinAnd
    intro f hf
    simp at hf
    rcases hf with rfl | rfl <;> rfl

private theorem isBoundedLt_iPower (last base num stride : Term)
    (h13 : 13 ∉ termVars last) (h40 : 40 ∉ termVars num) :
    isBoundedLt (iPower last base num stride) = true := by
  unfold iPower
  apply isBoundedLt_joinAnd
  intro f hf
  simp at hf
  rcases hf with rfl | rfl
  · exact isBoundedLt_iBeta _ _ _ _ h40
  · apply isBoundedLt_forallBelow_single _ _ _ h13
    apply isBoundedLt_existsBelow
    · intro v hv; simp at hv; subst hv; decide
    · apply isBoundedLt_joinAnd
      intro g hg; simp at hg
      rcases hg with rfl | rfl <;> exact isBoundedLt_iBeta _ _ _ _ h40

private theorem isBoundedLt_iRead (pairs : List Term) (body : List Term → LtForm)
    (hbody : isBoundedLt (body (((List.range pairs.length).map (· + 20)).map Term.var)) = true) :
    isBoundedLt (iRead pairs body) = true := by
  unfold iRead
  apply isBoundedLt_existsBelow
  · intro v hv
    simp only [List.mem_map, List.mem_range] at hv
    rcases hv with ⟨j, _, rfl⟩
    simp [termVars]
  · apply isBoundedLt_joinAnd
    intro f hf
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at hf
    rcases hf with ⟨p, _, rfl⟩ | rfl
    · exact isBoundedLt_iBeta _ _ _ _ (by decide)
    · exact hbody

private theorem isBoundedLt_iInitialize : isBoundedLt iInitialize = true := by
  unfold iInitialize iTail
  apply isBoundedLt_joinAnd
  intro f hf; simp at hf
  rcases hf with rfl | rfl | rfl <;> exact isBoundedLt_iBeta _ _ _ _ (by decide)

private theorem isBoundedLt_iRecurrence : isBoundedLt iRecurrence = true := by
  unfold iRecurrence
  apply isBoundedLt_forallBelow_single _ _ _ (by decide)
  apply isBoundedLt_iRead
  decide

private theorem isBoundedLt_iSign : isBoundedLt iSign = true := by
  unfold iSign
  apply isBoundedLt_iRead
  decide

private theorem isBoundedLt_iCoordinates : isBoundedLt iCoordinates = true := by
  unfold iCoordinates
  apply isBoundedLt_forallBelow_single _ _ _ (by decide)
  apply isBoundedLt_existsBelow
  · intro v hv; simp at hv; subst hv; decide
  · apply isBoundedLt_joinAnd
    intro f hf; simp at hf
    rcases hf with rfl | rfl
    · exact isBoundedLt_iBeta _ _ _ _ (by decide)
    · apply isBoundedLt_forallBelow_single _ _ _ (by decide)
      apply isBoundedLt_joinAnd
      intro g hg; simp at hg
      rcases hg with rfl | rfl | rfl
      · exact isBoundedLt_iInitialize
      · exact isBoundedLt_iRecurrence
      · exact isBoundedLt_iSign

private theorem isBoundedLt_iDigit (idx : Term) : isBoundedLt (iDigit idx) = true := by
  unfold iDigit
  apply isBoundedLt_existsBelow
  · intro v hv; simp at hv; rcases hv with rfl | rfl | rfl <;> decide
  · apply isBoundedLt_joinAnd
    intro f hf; simp at hf
    rcases hf with rfl | rfl | rfl
    · exact isBoundedLt_iBeta _ _ _ _ (by decide)
    · rfl
    · rfl

private theorem isBoundedLt_iMono : isBoundedLt iMono = true := by
  unfold iMono
  apply isBoundedLt_existsBelow
  · intro v hv; simp at hv; rcases hv with rfl | rfl <;> decide
  · apply isBoundedLt_existsBelow
    · intro v hv; simp at hv; subst hv; decide
    · apply isBoundedLt_joinAnd
      intro f hf; simp at hf
      rcases hf with rfl | rfl | rfl | rfl
      · rfl
      · exact isBoundedLt_iDigit _
      · exact isBoundedLt_iDigit _
      · apply isBoundedLt_iRead
        decide

private theorem isBoundedLt_iBody : isBoundedLt iBody = true := by
  unfold iBody
  apply isBoundedLt_joinAnd
  intro f hf; simp at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · rfl
  · exact isBoundedLt_iPower _ _ _ _ (by decide) (by decide)
  · apply isBoundedLt_existsBelow
    · intro v hv; simp at hv; subst hv; decide
    · apply isBoundedLt_joinAnd
      intro g hg; simp at hg
      rcases hg with rfl | rfl
      · exact isBoundedLt_iBeta _ _ _ _ (by decide)
      · rfl
  · exact isBoundedLt_iPower _ _ _ _ (by decide) (by decide)
  · exact isBoundedLt_iCoordinates
  · apply isBoundedLt_existsBelow
    · intro v hv; simp at hv; subst hv; decide
    · apply isBoundedLt_joinAnd
      intro g hg; simp at hg
      rcases hg with rfl | rfl
      · exact isBoundedLt_iBeta _ _ _ _ (by decide)
      · apply isBoundedLt_forallBelow_single _ _ _ (by decide)
        exact isBoundedLt_iMono

/-- The inner matrix of `exists_u_I_lt` (inside `∃ v0`) is `Δ⁰₀` in the `<`-language. -/
theorem exists_u_I_matrix_isBoundedLt :
    isBoundedLt (existsBelow [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (.var 0) iBody) = true := by
  apply isBoundedLt_existsBelow
  · intro v hv
    simp at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact isBoundedLt_iBody

/-- The lowered NNF matrix `I(v0)` inside `exists_u_I_form` is strictly `Δ⁰₀`! -/
theorem exists_u_I_body_isDelta0 :
    isDelta0 (nnf (lowerLt 41 (existsBelow [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (.var 0) iBody)) .pos) =
      true := by
  have hfresh_all : 41 ∉ ltAllVars exists_u_I_lt := exists_u_I_lt_fresh41
  have hfresh_body : 41 ∉ ltAllVars (existsBelow [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] (.var 0) iBody) := by
    intro hm
    exact hfresh_all (List.mem_cons_of_mem 0 hm)
  exact isDelta0_nnf_lowerLt 41 _ .pos exists_u_I_matrix_isBoundedLt hfresh_body

/-- **Exact `Σ⁰₁` Classification of `exists_u_I_form` (`exists_u_I_isSigma0_1`)**:
    `nnf exists_u_I_form .pos` is genuinely `Σ⁰₁` (`isSigma0 1 = true`)! -/
theorem exists_u_I_isSigma0_1 :
    isSigma0 1 (nnf exists_u_I_form .pos) = true := by
  unfold exists_u_I_form exists_u_I_lt
  simp only [lowerLt, nnf]
  exact sigma01_of_ex_delta0 0 exists_u_I_body_isDelta0

/-- **Exact Arithmeticity of `exists_u_I_form` (`exists_u_I_isArith`)**:
    `nnf exists_u_I_form .pos` has zero second-order set quantifiers (`isArith = true`). -/
theorem exists_u_I_isArith :
    isArith (nnf exists_u_I_form .pos) = true :=
  isSigma0_imp_isArith 1 exists_u_I_isSigma0_1

/-- **Exact `Π⁰₁` Classification of `¬(∃ u I(u))`**:
    `negNNF (nnf exists_u_I_form .pos)` is `Π⁰₁` (`isPi0 1 = true`). -/
theorem exists_u_I_dual_isPi0_1 :
    isPi0 1 (negNNF (nnf exists_u_I_form .pos)) = true := by
  rw [isPi0_negNNF]
  exact exists_u_I_isSigma0_1

/-! ## Section 3: Kleene `T`-Predicate, Bounded-Step Universal Evaluator & `Σ⁰₁`-Definability -/

/-- Computable dyadic pairing bijection `ℕ × ℕ → ℕ`: `pair2 a b = 2^a * (2*b + 1) - 1`. -/
def pair2 (a b : Nat) : Nat :=
  2 ^ a * (2 * b + 1) - 1

/-- Strips factors of `2` from a positive natural `m ≥ 1`, returning `(a, b)` with
    `m = 2^a * (2*b + 1)`. -/
def stripPow2 (m : Nat) : Nat × Nat :=
  if h : m = 0 then (0, 0)
  else if m % 2 = 0 then
    let p := stripPow2 (m / 2)
    (p.1 + 1, p.2)
  else
    (0, m / 2)
termination_by m
decreasing_by
  omega

/-- Computable inverse of `pair2`: `unpair2 z := stripPow2 (z + 1)`. -/
def unpair2 (z : Nat) : Nat × Nat :=
  stripPow2 (z + 1)

theorem stripPow2_spec (a b : Nat) :
    stripPow2 (2 ^ a * (2 * b + 1)) = (a, b) := by
  induction a with
  | zero =>
    conv => lhs; unfold stripPow2
    have hne : 2 ^ 0 * (2 * b + 1) ≠ 0 := by simp
    have hmod : (2 ^ 0 * (2 * b + 1)) % 2 ≠ 0 := by simp
    simp only [hne, ↓reduceDIte, hmod, ↓reduceIte]
    simp
    omega
  | succ a ih =>
    conv => lhs; unfold stripPow2
    have hpow : 2 ^ (a + 1) * (2 * b + 1) = 2 * (2 ^ a * (2 * b + 1)) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ a) 2, Nat.mul_assoc]
    have hpos : 0 < 2 ^ a * (2 * b + 1) := Nat.mul_pos (Nat.two_pow_pos a) (by omega)
    have hne : 2 ^ (a + 1) * (2 * b + 1) ≠ 0 := by
      rw [hpow]; omega
    have hmod : (2 ^ (a + 1) * (2 * b + 1)) % 2 = 0 := by
      rw [hpow]; omega
    have hdiv : (2 ^ (a + 1) * (2 * b + 1)) / 2 = 2 ^ a * (2 * b + 1) := by
      rw [hpow]; omega
    simp only [hne, ↓reduceDIte, hmod, ↓reduceIte, hdiv, ih]

theorem unpair2_pair2 (a b : Nat) : unpair2 (pair2 a b) = (a, b) := by
  unfold unpair2 pair2
  have hpos : 0 < 2 ^ a := Nat.two_pow_pos a
  have hge : 1 ≤ 2 ^ a * (2 * b + 1) := by
    have : 1 ≤ 2 * b + 1 := by omega
    exact Nat.mul_pos hpos (by omega)
  have heq : 2 ^ a * (2 * b + 1) - 1 + 1 = 2 ^ a * (2 * b + 1) := by omega
  rw [heq]
  exact stripPow2_spec a b

theorem stripPow2_snd_lt {m : Nat} (hm : 0 < m) : (stripPow2 m).2 < m := by
  exact Nat.strongRecOn m (fun k ih hk => by
    conv => lhs; unfold stripPow2
    have hne : k ≠ 0 := by omega
    simp only [hne, ↓reduceDIte]
    split
    · next hev =>
      have hdiv_lt : k / 2 < k := by omega
      have hdiv_pos : 0 < k / 2 := by omega
      have hrec := ih (k / 2) hdiv_lt hdiv_pos
      exact Nat.lt_trans hrec hdiv_lt
    · omega) hm

theorem unpair2_snd_le (z : Nat) : (unpair2 z).2 ≤ z := by
  have h := stripPow2_snd_lt (m := z + 1) (by omega)
  unfold unpair2
  omega

/-- Computable Gödel encoding of `List Nat` into `Nat`. -/
def encodeList : List Nat → Nat
  | []      => 0
  | x :: xs => pair2 x (encodeList xs) + 1

/-- Computable Gödel decoding of `Nat` into `List Nat`. -/
def decodeList : Nat → List Nat
  | 0     => []
  | n + 1 =>
      let p := unpair2 n
      p.1 :: decodeList p.2
termination_by n => n
decreasing_by
  have := unpair2_snd_le n
  omega

theorem decodeList_encodeList (xs : List Nat) : decodeList (encodeList xs) = xs := by
  induction xs with
  | nil =>
    conv => lhs; unfold encodeList decodeList
  | cons x rest ih =>
    unfold encodeList
    conv => lhs; unfold decodeList
    simp only [unpair2_pair2, ih]

/-- Computable Gödel encoding of a `TapeEntry := Nat × List Nat × Nat`. -/
def encodeEntry (e : TapeEntry) : Nat :=
  pair2 e.1 (pair2 (encodeList e.2.1) e.2.2)

/-- Computable Gödel decoding of a `TapeEntry`. -/
def decodeEntry (z : Nat) : TapeEntry :=
  let (id, r) := unpair2 z
  let (argsCode, out) := unpair2 r
  (id, decodeList argsCode, out)

theorem decodeEntry_encodeEntry (e : TapeEntry) : decodeEntry (encodeEntry e) = e := by
  rcases e with ⟨id, args, out⟩
  simp [decodeEntry, encodeEntry, unpair2_pair2, decodeList_encodeList]

/-- Computable Gödel encoding of a bounded PR computation history `List TapeEntry`. -/
def encodeHistory (h : List TapeEntry) : Nat :=
  encodeList (h.map encodeEntry)

/-- Computable Gödel decoding of a witness `w : Nat` into a PR computation history. -/
def decodeHistory (w : Nat) : List TapeEntry :=
  (decodeList w).map decodeEntry

theorem decodeHistory_encodeHistory (h : List TapeEntry) :
    decodeHistory (encodeHistory h) = h := by
  unfold decodeHistory encodeHistory
  rw [decodeList_encodeList, List.map_map]
  have hid : (decodeEntry ∘ encodeEntry) = id := by
    funext e; exact decodeEntry_encodeEntry e
  rw [hid, List.map_id]

/-! ### Decidable Bounded-Tape Checker Equivalent to `PRInterpretation.ValidHistory` -/

/-- Decidable check for a `comp` step: finds `ys` recorded in `prev` for every `h ∈ hs`,
    then verifies `(g, ys, out) ∈ prev`. -/
def lookupEntryOut (prev : List TapeEntry) (id : Nat) (args : List Nat) : Option Nat :=
  match prev with
  | [] => none
  | (i, a, o) :: rest =>
      if i == id && a == args then some o else lookupEntryOut rest id args

theorem lookupEntryOut_some_imp_mem {prev : List TapeEntry} {id : Nat} {args : List Nat}
    {o : Nat} (h : lookupEntryOut prev id args = some o) :
    (id, args, o) ∈ prev := by
  induction prev with
  | nil => simp [lookupEntryOut] at h
  | cons hd tl ih =>
    rcases hd with ⟨i, a, out⟩
    simp only [lookupEntryOut] at h
    split at h
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      rcases hcond with ⟨rfl, rfl⟩
      injection h with ho
      subst ho
      exact List.Mem.head tl
    · exact List.Mem.tail _ (ih h)

/-- Decidable step checker matching `PRInterpretation.ValidStep`:
    checks whether `e = (id, args, out)` is validly justified by earlier tape entries `prev`.
    For `.comp`, iterates over all candidate `(g', ys, out') ∈ prev` matching `(g, _, out)`. -/
def checkStepBool (table : Nat → PRInstr) (prev : List TapeEntry) (e : TapeEntry) : Bool :=
  let (id, args, out) := e
  match table id with
  | .zero _ => out == 0
  | .succ => out == args.headD 0 + 1
  | .proj _ k => out == args.getD k 0
  | .comp g hs =>
      prev.any fun p =>
        let (gid, ys, gout) := p
        (gid == g) && (gout == out) && (ys.length == hs.length) &&
        ((hs.zip ys).all fun q => (q.1, args, q.2) ∈ prev)
  | .primRec b s =>
      match args with
      | [] => (b, [], out) ∈ prev
      | 0 :: rest => (b, rest, out) ∈ prev
      | (n + 1) :: rest =>
          prev.any fun p =>
            let (pid, pargs, pval) := p
            (pid == id) && (pargs == (n :: rest)) && ((s, n :: pval :: rest, out) ∈ prev)

private theorem all_zip_iff_forall_idx {hs ys : List Nat} (hlen : ys.length = hs.length)
    (P : Nat → Nat → Bool) :
    ((hs.zip ys).all fun q => P q.1 q.2) = true ↔
      ∀ j : Nat, (hj : j < hs.length) → P hs[j] (ys.getD j 0) = true := by
  induction hs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons h0 hs' ih =>
    cases ys with
    | nil => simp at hlen
    | cons y0 ys' =>
      simp only [List.length_cons] at hlen
      have hlen' : ys'.length = hs'.length := by omega
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true]
      constructor
      · rintro ⟨hhead, htail⟩ j hj
        cases j with
        | zero => simpa [List.getD] using hhead
        | succ j' =>
          have hj' : j' < hs'.length := by simp at hj; omega
          have h1 := (ih hlen').mp htail j' hj'
          simpa [List.getD] using h1
      · intro hall
        constructor
        · have h0 := hall 0 (by simp)
          simpa [List.getD] using h0
        · apply (ih hlen').mpr
          intro j' hj'
          have h1 := hall (j' + 1) (by simp; omega)
          simpa [List.getD] using h1

/-- Exact equivalence between the computable Boolean step checker and `PRInterpretation.ValidStep`. -/
theorem checkStepBool_eq_true_iff (table : Nat → PRInstr) (prev : List TapeEntry) (e : TapeEntry) :
    checkStepBool table prev e = true ↔ ValidStep table prev e := by
  rcases e with ⟨id, args, out⟩
  simp only [checkStepBool, ValidStep]
  cases h : table id with
  | zero ar => simp
  | succ => simp
  | proj ar k => simp
  | comp g hs =>
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rintro ⟨⟨gid, ys, gout⟩, hmem, ⟨⟨⟨rfl, rfl⟩, hlen⟩, hall⟩⟩
      refine ⟨ys, hlen, ?_, hmem⟩
      intro j hj
      have h1 := (all_zip_iff_forall_idx hlen (fun u y => decide ((u, args, y) ∈ prev))).mp hall j hj
      exact of_decide_eq_true h1
    · rintro ⟨ys, hlen, hinner, houter⟩
      refine ⟨(g, ys, out), houter, ⟨⟨⟨rfl, rfl⟩, hlen⟩, ?_⟩⟩
      apply (all_zip_iff_forall_idx hlen (fun u y => decide ((u, args, y) ∈ prev))).mpr
      intro j hj
      exact decide_eq_true (hinner j hj)
  | primRec b s =>
    cases args with
    | nil => simp
    | cons n rest =>
      cases n with
      | zero => simp
      | succ n' =>
        simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨pid, pargs, pval⟩, hmem, ⟨rfl, rfl⟩, hs_mem⟩
          exact ⟨pval, hmem, hs_mem⟩
        · rintro ⟨pval, hp_mem, hs_mem⟩
          exact ⟨(id, n' :: rest, pval), hp_mem, ⟨rfl, rfl⟩, hs_mem⟩

/-- Computable Boolean checker for full PR computation histories (snoc-ordered: head is newest
    entry, tail is the prefix of strictly earlier entries, matching `PRInterpretation.ValidHistory`). -/
def checkHistoryBool (table : Nat → PRInstr) : List TapeEntry → Bool
  | [] => true
  | e :: hist => checkStepBool table hist e && checkHistoryBool table hist

/-- Exact equivalence between `checkHistoryBool` and `PRInterpretation.ValidHistory`. -/
theorem checkHistoryBool_eq_true_iff (table : Nat → PRInstr) (h : List TapeEntry) :
    checkHistoryBool table h = true ↔ ValidHistory table h := by
  induction h with
  | nil =>
    exact ⟨fun _ => ValidHistory.nil, fun _ => rfl⟩
  | cons e hist ih =>
    simp only [checkHistoryBool, Bool.and_eq_true]
    constructor
    · rintro ⟨hstep, hrest⟩
      exact ValidHistory.cons (ih.mp hrest) ((checkStepBool_eq_true_iff table hist e).mp hstep)
    · intro hv
      cases hv with
      | cons hvh hvs =>
        exact ⟨(checkStepBool_eq_true_iff table hist e).mpr hvs, ih.mpr hvh⟩

/-! ### Kleene `T`-Predicate, Output Extractor `U`, & Normal Form Theorem -/

/-- Kleene output extractor `U(w)`: extracts the output value from the newest (head) entry of the
    Gödel-decoded PR computation history `w`. -/
def kleeneU (w : Nat) : Nat :=
  match decodeHistory w with
  | (_, _, out) :: _ => out
  | [] => 0

/-- Multi-arity Kleene `T`-predicate for a PR instruction table `table`:
    checks that `w` encodes a valid PR computation history whose final (head) entry is
    `(e, decodeList argsCode, _)`. -/
def kleeneT_multi (table : Nat → PRInstr) (e argsCode w : Nat) : Bool :=
  let h := decodeHistory w
  checkHistoryBool table h &&
  match h with
  | (id, args, _) :: _ => (id == e) && (args == decodeList argsCode)
  | [] => false

/-- Unary Kleene `T`-predicate `kleeneT (table) (e x w : Nat) : Bool`:
    checks that `w` encodes a valid PR computation history for instruction `e` on input `x`. -/
def kleeneT (table : Nat → PRInstr) (e x w : Nat) : Bool :=
  kleeneT_multi table e (encodeList [x]) w

/-- Helper: given any valid history `h` containing `entry`, trimming to the suffix starting at
    `entry` yields a valid history whose newest (head) entry is `entry`. -/
private theorem validHistory_trim_to_entry {table : Nat → PRInstr} {h : List TapeEntry}
    (hv : ValidHistory table h) {entry : TapeEntry} (hmem : entry ∈ h) :
    ∃ h' : List TapeEntry, ValidHistory table h' ∧ h'.head? = some entry := by
  induction hv with
  | nil => cases hmem
  | cons hv_hist hstep ih =>
    cases hmem with
    | head => exact ⟨_ :: _, ValidHistory.cons hv_hist hstep, rfl⟩
    | tail _ htail => exact ih htail

/-- **Multi-Arity Kleene Normal Form Theorem (`kleene_normal_form_multi`)**:
    For every well-ranked PR table `table`, instruction `e`, input tuple `args`, and output `y`:
    `evalTable table wf e args = y ↔ ∃ w, kleeneT_multi table e (encodeList args) w = true ∧ kleeneU w = y`. -/
theorem kleene_normal_form_multi (table : Nat → PRInstr) (wf : WellRanked table)
    (e : Nat) (args : List Nat) (y : Nat) :
    evalTable table wf e args = y ↔
      ∃ w : Nat, kleeneT_multi table e (encodeList args) w = true ∧ kleeneU w = y := by
  constructor
  · intro heval
    rcases exists_validHistory table wf e args with ⟨h, hv, hmem⟩
    rw [heval] at hmem
    rcases validHistory_trim_to_entry hv hmem with ⟨h', hv', hhead⟩
    cases h' with
    | nil => simp at hhead
    | cons hd tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      refine ⟨encodeHistory ((e, args, y) :: tl), ?_, ?_⟩
      · simp only [kleeneT_multi, decodeHistory_encodeHistory, decodeList_encodeList,
          Bool.and_eq_true]
        exact ⟨(checkHistoryBool_eq_true_iff table ((e, args, y) :: tl)).mpr hv', by simp⟩
      · simp [kleeneU, decodeHistory_encodeHistory]
  · rintro ⟨w, hT, hU⟩
    simp only [kleeneT_multi, decodeList_encodeList, Bool.and_eq_true] at hT
    rcases hT with ⟨hchk, hhd_cond⟩
    have hv : ValidHistory table (decodeHistory w) :=
      (checkHistoryBool_eq_true_iff table (decodeHistory w)).mp hchk
    cases hdec : decodeHistory w with
    | nil => rw [hdec] at hhd_cond; simp at hhd_cond
    | cons entry tl =>
      rcases entry with ⟨id, a, out⟩
      rw [hdec] at hhd_cond
      simp only [Bool.and_eq_true, beq_iff_eq] at hhd_cond
      rcases hhd_cond with ⟨rfl, rfl⟩
      have hout : out = y := by
        simpa [kleeneU, hdec] using hU
      subst hout
      have hmem : (id, a, out) ∈ decodeHistory w := by
        rw [hdec]; exact List.Mem.head tl
      exact (validHistory_sound table wf hv hmem).symm

/-- **Kleene Normal Form Theorem (`kleene_normal_form`)**:
    Every PR table evaluation `evalTable table wf e [x] = y` is witnessed by a single natural
    number `w` satisfying the decidable Kleene `T`-predicate `kleeneT table e x w = true` with
    output `kleeneU w = y`. -/
theorem kleene_normal_form (table : Nat → PRInstr) (wf : WellRanked table)
    (e x y : Nat) :
    evalTable table wf e [x] = y ↔
      ∃ w : Nat, kleeneT table e x w = true ∧ kleeneU w = y :=
  kleene_normal_form_multi table wf e [x] y

/-- Direct bridge between `PRInterpretation.U_graph` (the `ACA₀` comprehension graph) and
    Kleene Normal Form (`U_graph_iff_kleene_normal_form`). -/
theorem U_graph_iff_kleene_normal_form (table : Nat → PRInstr) (wf : WellRanked table)
    (e x y : Nat) :
    U_graph table (e, [x], y) ↔
      ∃ w : Nat, kleeneT table e x w = true ∧ kleeneU w = y := by
  rw [U_graph_iff_eval table wf, eq_comm]
  exact kleene_normal_form table wf e x y

/-- **Bounded-Step Universal Evaluator (`evalBounded`)**:
    Computably searches `w < bound` for the first witness satisfying `kleeneT table e x w = true`
    and returns `some (kleeneU w)`. -/
def evalBounded (table : Nat → PRInstr) (e x : Nat) : Nat → Option Nat
  | 0 => none
  | bound + 1 =>
      match evalBounded table e x bound with
      | some y => some y
      | none => if kleeneT table e x bound then some (kleeneU bound) else none

theorem evalBounded_sound_witness {table : Nat → PRInstr} {e x bound y : Nat}
    (h : evalBounded table e x bound = some y) :
    ∃ w : Nat, w < bound ∧ kleeneT table e x w = true ∧ kleeneU w = y := by
  induction bound with
  | zero => simp [evalBounded] at h
  | succ b ih =>
    cases hprev : evalBounded table e x b with
    | some y' =>
      simp only [evalBounded, hprev] at h
      injection h with hy
      subst hy
      rcases ih hprev with ⟨w, hwb, hT, hU⟩
      exact ⟨w, Nat.lt_succ_of_lt hwb, hT, hU⟩
    | none =>
      simp only [evalBounded, hprev] at h
      cases hTb : kleeneT table e x b with
      | true =>
        simp only [hTb, ↓reduceIte, Option.some.injEq] at h
        exact ⟨b, Nat.lt_succ_self b, hTb, h⟩
      | false =>
        simp [hTb] at h

/-- **Soundness of the Bounded-Step Universal Evaluator (`evalBounded_sound`)**. -/
theorem evalBounded_sound (table : Nat → PRInstr) (wf : WellRanked table)
    {e x bound y : Nat} (h : evalBounded table e x bound = some y) :
    evalTable table wf e [x] = y := by
  rcases evalBounded_sound_witness h with ⟨w, _, hT, hU⟩
  exact (kleene_normal_form table wf e x y).mpr ⟨w, hT, hU⟩

private theorem evalBounded_isSome_of_le {table : Nat → PRInstr} {e x w bound : Nat}
    (hw : w < bound) (hT : kleeneT table e x w = true) :
    (evalBounded table e x bound).isSome = true := by
  induction bound with
  | zero => omega
  | succ b ih =>
    cases hprev : evalBounded table e x b with
    | some y => simp [evalBounded, hprev]
    | none =>
      have hle : w ≤ b := by omega
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt =>
        have hs := ih hlt
        rw [hprev] at hs
        simp at hs
      | inr hwb =>
        subst hwb
        simp [evalBounded, hprev, hT]

/-- **Completeness of the Bounded-Step Universal Evaluator (`evalBounded_complete`)**:
    For every well-ranked PR table `table`, instruction `e`, and input `x`, there exists a finite
    bound at which `evalBounded` terminates with the exact value `evalTable table wf e [x]`. -/
theorem evalBounded_complete (table : Nat → PRInstr) (wf : WellRanked table)
    (e x : Nat) :
    ∃ bound : Nat, evalBounded table e x bound = some (evalTable table wf e [x]) := by
  rcases (kleene_normal_form table wf e x (evalTable table wf e [x])).mp rfl with ⟨w, hT, _⟩
  have hsome := evalBounded_isSome_of_le (bound := w + 1) (Nat.lt_succ_self w) hT
  cases hres : evalBounded table e x (w + 1) with
  | none => rw [hres] at hsome; simp at hsome
  | some y =>
    have hy := evalBounded_sound table wf hres
    exact ⟨w + 1, by rw [hres, hy]⟩

/-- Semantic `Σ⁰₁`-definability of a ternary relation `R : Nat → Nat → Nat → Prop`:
    there exists a computable Boolean matrix `P : Nat → Nat → Nat → Nat → Bool` such that
    `R e x y ↔ ∃ w, P e x y w = true`. -/
def IsSigma01Rel (R : Nat → Nat → Nat → Prop) : Prop :=
  ∃ P : Nat → Nat → Nat → Nat → Bool,
    ∀ e x y : Nat, R e x y ↔ ∃ w : Nat, P e x y w = true

/-- **Exact `Σ⁰₁`-Definability of PR Evaluation via Kleene's `T`-Predicate (`kleene_graph_isSigma01`)**. -/
theorem kleene_graph_isSigma01 (table : Nat → PRInstr) (wf : WellRanked table) :
    IsSigma01Rel (fun e x y => evalTable table wf e [x] = y) := by
  refine ⟨fun e x y w => kleeneT table e x w && (kleeneU w == y), ?_⟩
  intro e x y
  dsimp only
  rw [kleene_normal_form table wf e x y]
  constructor
  · rintro ⟨w, hT, hU⟩
    exact ⟨w, by simp [hT, hU]⟩
  · rintro ⟨w, hw⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hw
    exact ⟨w, hw.1, hw.2⟩

/-! ## Section 4: Master Bundled Theorem (`pc_aca0_semantics_master`) -/

/-- **Master `PC-ACA0-SEMANTICS` Certificate**:
    Simultaneously packages:
    1. `ACA₀` comprehension axiom soundness in `TargetCalculus.NNFForm` (`aca0_comprehension_sound`),
    2. Full induction, strong induction, and least-number principle over `Nat`,
    3. Exact `Σ⁰_k` / `Π⁰_k` duality (`isSigma0_negNNF`),
    4. Exact `isArith = true` and `isSigma0 1 = true` membership of `exists_u_I_form`, and
    5. Kleene `T`-predicate normal form & `Σ⁰₁`-definability of every well-ranked PR table. -/
theorem pc_aca0_semantics_master :
    (∀ ρ σ X x φ, isArith φ = true → X ∉ freeSetVarsNNF φ →
      holdsNNF (ρ, σ) (aca0ComprehensionNNF X x φ)) ∧
    (∀ env x φ, holdsNNF (envUpdateNum env x 0) φ →
      (∀ n, holdsNNF (envUpdateNum env x n) φ → holdsNNF (envUpdateNum env x (n + 1)) φ) →
      ∀ n, holdsNNF (envUpdateNum env x n) φ) ∧
    (∀ env x φ, (∃ n, holdsNNF (envUpdateNum env x n) φ) →
      ∃ n₀, holdsNNF (envUpdateNum env x n₀) φ ∧
        ∀ m, m < n₀ → ¬ holdsNNF (envUpdateNum env x m) φ) ∧
    (∀ k φ, isSigma0 k (negNNF φ) = isPi0 k φ) ∧
    (isArith (nnf exists_u_I_form .pos) = true ∧
      isSigma0 1 (nnf exists_u_I_form .pos) = true) ∧
    (∀ table (wf : WellRanked table) e x y,
      evalTable table wf e [x] = y ↔
        ∃ w, kleeneT table e x w = true ∧ kleeneU w = y) ∧
    (∀ table (wf : WellRanked table),
      IsSigma01Rel (fun e x y => evalTable table wf e [x] = y)) :=
  ⟨fun ρ σ X x φ ha hX => aca0_comprehension_sound ρ σ X x φ ha hX,
   fun env x φ h0 hs => aca0_induction_sound env x φ h0 hs,
   fun env x φ hex => aca0_least_number_principle env x φ hex,
   fun k φ => isSigma0_negNNF k φ,
   ⟨exists_u_I_isArith, exists_u_I_isSigma0_1⟩,
   fun table wf e x y => kleene_normal_form table wf e x y,
   fun table wf => kleene_graph_isSigma01 table wf⟩

end ProtocolC.ArithmeticalComprehensionAndInduction
