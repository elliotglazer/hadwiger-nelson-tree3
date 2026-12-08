/-
  Protocol C — Agent PC-FO-HERBRAND: Constructive Herbrand Witness Extraction,
  Standard-Model `Σ⁰₁` Witness Ceiling, Height-Preserving `allNum` Inversion &
  First-Order Quantifier Cut-Rank Reduction on `TargetCalculus.RWProof`.

  Pure Lean 4 (`Init` + `ProtocolC.TargetCalculus` +
  `ProtocolC.PropositionalCutEliminationRW` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `native_decide`, ZERO custom axioms):
    1. Constructive Herbrand Disjunction Extraction (`herbrandExtract`) on cut-free,
       BI-free, induction-free pure-FOL `TargetCalculus.RWProof`s (`rwIsPureFOLCutFree`)
       of pure-existential `Σ⁰₁` sequents (`isPropNNF` side formulas + `∃ x, φ(x)`):
         - Extracts a concrete finite witness term list `ts : List Term` together with
           a cut-free quantifier-free `RWProof` (`rwIsQuantFreePA`) of the Herbrand
           disjunction `ts.map (fun t => substNNF x t φ) ++ Δ`!
         - Proves exact quantitative bounds:
             * `ts.length ≤ rwNodes p`
             * `maxTermSize ts ≤ maxTermLen ts ≤ rwLen p`
             * `rwCutRank q = 0`, `rwCutCount q = 0`, `rwBICount q = 0`, `checkDomain q`
         - Also proves the pure-propositional specialization (`herbrandExtractProp`)
           yielding `rwIsPropositional q`!
    2. Exact Standard-Model Witness Ceiling Theorem (`sigma01_cutFree_explicit_witness_bound`):
       For ANY cut-free pure-FOL `RWProof` `p` of `[.ex x φ]` (`isPropNNF φ = true`) and
       ANY environment `env : Env`, extracts an explicit witness `u : Nat` such that:
         - `u = evalTerm env.1 t` for some Herbrand term `t ∈ herbrandTerms p`
         - `holdsNNF (envUpdateNum env x u) φ`
         - `u ≤ maxTermVal env.1 (herbrandTerms p)`
         - `(herbrandTerms p).length ≤ rwNodes p` and `maxTermSize (herbrandTerms p) ≤ rwLen p`.
    3. Constructive Variable-to-Term Substitution Transformer (`propSubstTermProof`),
       Height-Preserving `allNum` Inversion (`foInvertAllNumRoot`), and First-Order
       Principal `allNum`/`exNum` Cut-Rank Reduction (`foReduceQuantCut`,
       `foReduceAllExCutProp`):
         - Exact `rwHeight` and `rwCutRank` preservation of `propSubstTermProof`
         - Strict `rwCutRank` drop (`nnfComplexity body + 2 → ≤ nnfComplexity body + 1`)
           and strict `rwHeight` drop under `foReduceAllExCutProp`, preserving `checkDomain`!
    4. Concrete kernel-checked witnesses on `[∃ x, x = 0 ∨ x = S(0)]`,
       `[∃ x, x + 0 = x]`, a 2-witness branching conjunction proof, and a principal
       `allNum`/`exNum` quantifier cut!
-/

import ProtocolC.TargetCalculus
import ProtocolC.PropositionalCutEliminationRW

namespace ProtocolC.FirstOrderHerbrandWitnessRW

open ProtocolC.TargetCalculus
open ProtocolC.ATR0Calibration
open ProtocolC.NaturalOrderBarInductionSoundness
open ProtocolC.CutRankAndSubformulaComplexity
open ProtocolC.OneSidedTaitInversionAndContraction
open ProtocolC.PropositionalCutEliminationRW
open ProtocolC.RWProofCombinatorLibrary (noShadowSeq_pair)

/-! =========================================================================
    PART 1. TERM METRICS, SUBSTITUTION LEMMAS & PURE-FOL CUT-FREE FRAGMENT
    ========================================================================= -/

/-- Structural AST size of a `Term` (number of constructors, `≥ 1`). -/
def termSize : Term → Nat
  | .zero => 1
  | .var _ => 1
  | .succ t => 1 + termSize t
  | .add t1 t2 => 1 + termSize t1 + termSize t2
  | .mul t1 t2 => 1 + termSize t1 + termSize t2

/-- Maximum `termSize` over a list of witness terms. -/
def maxTermSize (ts : List Term) : Nat :=
  ts.foldl (fun acc t => max acc (termSize t)) 0

/-- Maximum serialized `termLen` over a list of witness terms. -/
def maxTermLen (ts : List Term) : Nat :=
  ts.foldl (fun acc t => max acc (termLen t)) 0

/-- Maximum standard-model value `evalTerm ρ t` over a list of witness terms. -/
def maxTermVal (ρ : Nat → Nat) (ts : List Term) : Nat :=
  ts.foldl (fun acc t => max acc (evalTerm ρ t)) 0

theorem termSize_le_termLen (t : Term) : termSize t ≤ termLen t := by
  induction t with
  | zero => exact Nat.le_refl 1
  | var k => simp only [termSize, termLen]; omega
  | succ _ ih => simp only [termSize, termLen]; omega
  | add _ _ ih1 ih2 => simp only [termSize, termLen]; omega
  | mul _ _ ih1 ih2 => simp only [termSize, termLen]; omega

private theorem foldl_max_init {α : Type} (f : α → Nat) (xs : List α) (a : Nat) :
    xs.foldl (fun acc x => max acc (f x)) a = max a (xs.foldl (fun acc x => max acc (f x)) 0) := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_max]
      rw [ih (max a (f x)), ih (f x)]
      omega

private theorem foldl_max_le {α : Type} (f g : α → Nat) (hfg : ∀ x, f x ≤ g x) (xs : List α) :
    xs.foldl (fun acc x => max acc (f x)) 0 ≤ xs.foldl (fun acc x => max acc (g x)) 0 := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_max]
      rw [foldl_max_init f xs (f x), foldl_max_init g xs (g x)]
      have h1 := hfg x
      omega

theorem maxTermSize_le_maxTermLen (ts : List Term) : maxTermSize ts ≤ maxTermLen ts :=
  foldl_max_le termSize termLen termSize_le_termLen ts

theorem maxTermLen_cons (t : Term) (ts : List Term) :
    maxTermLen (t :: ts) = max (termLen t) (maxTermLen ts) := by
  unfold maxTermLen
  simp only [List.foldl_cons, Nat.zero_max]
  exact foldl_max_init termLen ts (termLen t)

theorem maxTermLen_append (ts1 ts2 : List Term) :
    maxTermLen (ts1 ++ ts2) = max (maxTermLen ts1) (maxTermLen ts2) := by
  induction ts1 with
  | nil => simp [maxTermLen]
  | cons t ts1 ih =>
      simp only [List.cons_append, maxTermLen_cons, ih]
      omega

theorem evalTerm_le_maxTermVal (ρ : Nat → Nat) {t : Term} {ts : List Term} (ht : t ∈ ts) :
    evalTerm ρ t ≤ maxTermVal ρ ts := by
  induction ts with
  | nil => cases ht
  | cons s ss ih =>
      unfold maxTermVal
      simp only [List.foldl_cons, Nat.zero_max]
      rw [foldl_max_init (evalTerm ρ) ss (evalTerm ρ s)]
      cases ht with
      | head => exact Nat.le_max_left _ _
      | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

/-- Quantifier-free (`isPropNNF`) formulas are preserved by term substitution. -/
theorem isPropNNF_substNNF (x : Nat) (t : Term) (φ : NNFForm) :
    isPropNNF (substNNF x t φ) = isPropNNF φ := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ _ => rfl
  | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 => simp only [substNNF, isPropNNF, isQuantFreeNNF, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [substNNF, isPropNNF, isQuantFreeNNF, ih1, ih2]
  | all y f _ =>
      simp only [substNNF]
      cases h : (y == x) <;> rfl
  | ex y f _ =>
      simp only [substNNF]
      cases h : (y == x) <;> rfl
  | allSet _ _ _ => rfl
  | exSet _ _ _ => rfl

/-- Quantifier-free (`isPropNNF`) formulas are unconditionally capture-free for term substitution! -/
theorem isPropNNF_freeForTermNNF {φ : NNFForm} (hφ : isPropNNF φ = true) (x : Nat) (t : Term) :
    freeForTermNNF x t φ = true := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ _ => rfl
  | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 =>
      simp only [isPropNNF, isQuantFreeNNF, Bool.and_eq_true] at hφ
      simp only [freeForTermNNF, ih1 hφ.1, ih2 hφ.2]
      rfl
  | or f1 f2 ih1 ih2 =>
      simp only [isPropNNF, isQuantFreeNNF, Bool.and_eq_true] at hφ
      simp only [freeForTermNNF, ih1 hφ.1, ih2 hφ.2]
      rfl
  | all _ _ _ => cases hφ
  | ex _ _ _ => cases hφ
  | allSet _ _ _ => cases hφ
  | exSet _ _ _ => cases hφ

/-- Duality commutes with term substitution on `NNFForm`:
    `dualNNF (substNNF x t φ) = substNNF x t (dualNNF φ)`. -/
theorem dualNNF_substNNF (x : Nat) (t : Term) (φ : NNFForm) :
    dualNNF (substNNF x t φ) = substNNF x t (dualNNF φ) := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ _ => rfl
  | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 => simp only [dualNNF, substNNF, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [dualNNF, substNNF, ih1, ih2]
  | all y f ih =>
      simp only [dualNNF, substNNF]
      cases h : (y == x) with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, dualNNF, ih]
  | ex y f ih =>
      simp only [dualNNF, substNNF]
      cases h : (y == x) with
      | true => rfl
      | false => simp only [Bool.false_eq_true, ↓reduceIte, dualNNF, ih]
  | allSet _ f ih => simp only [dualNNF, substNNF, ih]
  | exSet _ f ih => simp only [dualNNF, substNNF, ih]

/-- Atoms are preserved by term substitution. -/
theorem isAtomNNF_substNNF (x : Nat) (t : Term) {atom : NNFForm} (h : isAtomNNF atom = true) :
    isAtomNNF (substNNF x t atom) = true := by
  cases atom <;> simp [isAtomNNF] at h <;> rfl

/-- Term-level substitution composition when `eigen` does not occur in `s` (unless `eigen = x`). -/
private theorem substTerm_substVar_fresh (x eigen : Nat) (t s : Term)
    (hf : eigen ≠ x → eigen ∉ termVars s) :
    substTerm eigen t (substTerm x (.var eigen) s) = substTerm x t s := by
  induction s with
  | zero => rfl
  | var z =>
      simp only [substTerm]
      cases hzx : (z == x) with
      | true =>
          have hzxEq : z = x := beq_iff_eq.mp hzx
          subst hzxEq
          simp only [↓reduceIte, substTerm, beq_self_eq_true]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, substTerm]
          cases hze : (z == eigen) with
          | true =>
              have hzeEq : z = eigen := beq_iff_eq.mp hze
              subst hzeEq
              have hne : z ≠ x := by intro heq; subst heq; simp at hzx
              exfalso
              exact hf hne (by simp [termVars])
          | false => rfl
  | succ s1 ih =>
      simp only [substTerm]
      exact congrArg Term.succ (ih (fun hne hm => hf hne (by simp [termVars]; exact hm)))
  | add s1 s2 ih1 ih2 =>
      simp only [substTerm]
      have h1 := ih1 (fun hne hm => hf hne (by simp [termVars]; exact Or.inl hm))
      have h2 := ih2 (fun hne hm => hf hne (by simp [termVars]; exact Or.inr hm))
      rw [h1, h2]
  | mul s1 s2 ih1 ih2 =>
      simp only [substTerm]
      have h1 := ih1 (fun hne hm => hf hne (by simp [termVars]; exact Or.inl hm))
      have h2 := ih2 (fun hne hm => hf hne (by simp [termVars]; exact Or.inr hm))
      rw [h1, h2]

/-- Quantifier-free formula substitution composition for a fresh eigenvariable `eigen`:
    `substNNF eigen t (substNNF x (.var eigen) body) = substNNF x t body`. -/
theorem substNNF_substVar_fresh_prop (x eigen : Nat) (t : Term) (body : NNFForm)
    (hprop : isPropNNF body = true)
    (hfresh : eigen ∉ freeVarsNNF (.all x body)) :
    substNNF eigen t (substNNF x (.var eigen) body) = substNNF x t body := by
  have hnotmem : eigen ≠ x → eigen ∉ freeVarsNNF body := by
    intro hne hm
    apply hfresh
    simp only [freeVarsNNF, List.mem_filter, bne_iff_ne]
    exact ⟨hm, hne⟩
  induction body with
  | eq s1 s2 =>
      simp only [substNNF]
      have h1 := substTerm_substVar_fresh x eigen t s1
        (fun hne hm => hnotmem hne (by simp [freeVarsNNF]; exact Or.inl hm))
      have h2 := substTerm_substVar_fresh x eigen t s2
        (fun hne hm => hnotmem hne (by simp [freeVarsNNF]; exact Or.inr hm))
      rw [h1, h2]
  | neq s1 s2 =>
      simp only [substNNF]
      have h1 := substTerm_substVar_fresh x eigen t s1
        (fun hne hm => hnotmem hne (by simp [freeVarsNNF]; exact Or.inl hm))
      have h2 := substTerm_substVar_fresh x eigen t s2
        (fun hne hm => hnotmem hne (by simp [freeVarsNNF]; exact Or.inr hm))
      rw [h1, h2]
  | mem s X =>
      simp only [substNNF]
      rw [substTerm_substVar_fresh x eigen t s (fun hne hm => hnotmem hne hm)]
  | nmem s X =>
      simp only [substNNF]
      rw [substTerm_substVar_fresh x eigen t s (fun hne hm => hnotmem hne hm)]
  | and f1 f2 ih1 ih2 =>
      simp only [isPropNNF, isQuantFreeNNF, Bool.and_eq_true] at hprop
      have hf1 : eigen ∉ freeVarsNNF (.all x f1) := by
        intro hm; apply hfresh
        simp only [freeVarsNNF, List.mem_filter, List.mem_append] at hm ⊢
        exact ⟨Or.inl hm.1, hm.2⟩
      have hf2 : eigen ∉ freeVarsNNF (.all x f2) := by
        intro hm; apply hfresh
        simp only [freeVarsNNF, List.mem_filter, List.mem_append] at hm ⊢
        exact ⟨Or.inr hm.1, hm.2⟩
      simp only [substNNF, ih1 hprop.1 hf1 (fun hne hm => hnotmem hne (by simp [freeVarsNNF]; exact Or.inl hm)),
        ih2 hprop.2 hf2 (fun hne hm => hnotmem hne (by simp [freeVarsNNF]; exact Or.inr hm))]
  | or f1 f2 ih1 ih2 =>
      simp only [isPropNNF, isQuantFreeNNF, Bool.and_eq_true] at hprop
      have hf1 : eigen ∉ freeVarsNNF (.all x f1) := by
        intro hm; apply hfresh
        simp only [freeVarsNNF, List.mem_filter, List.mem_append] at hm ⊢
        exact ⟨Or.inl hm.1, hm.2⟩
      have hf2 : eigen ∉ freeVarsNNF (.all x f2) := by
        intro hm; apply hfresh
        simp only [freeVarsNNF, List.mem_filter, List.mem_append] at hm ⊢
        exact ⟨Or.inr hm.1, hm.2⟩
      simp only [substNNF, ih1 hprop.1 hf1 (fun hne hm => hnotmem hne (by simp [freeVarsNNF]; exact Or.inl hm)),
        ih2 hprop.2 hf2 (fun hne hm => hnotmem hne (by simp [freeVarsNNF]; exact Or.inr hm))]
  | all _ _ _ => cases hprop
  | ex _ _ _ => cases hprop
  | allSet _ _ _ => cases hprop
  | exSet _ _ _ => cases hprop

/-! ### Pure-FOL Cut-Free Fragment & Quantifier-Free PA Cut-Free Fragment -/

/-- Cut-free, BI-free, induction-free quantifier-free PA fragment of `TargetCalculus.RWProof`:
    allows all quantifier-free leaves (`ax1`, `ax2Subst`, `reflex`, `addzero`..`succnonzero`),
    propositional connectives (`or0`, `or1`, `and`), and structural weakening (`wk`),
    with every sequent consisting strictly of `isPropNNF` formulas. -/
def rwIsQuantFreePA : {Γ : List NNFForm} → RWProof Γ → Prop
  | _, .ax1 side atom _ => ∀ f ∈ atom :: dualNNF atom :: side, isPropNNF f = true
  | _, .ax2Subst side x lit s t _ =>
      ∀ f ∈ .neq s t :: dualNNF (substNNF x s lit) :: substNNF x t lit :: side, isPropNNF f = true
  | _, .reflex side t => ∀ f ∈ .eq t t :: side, isPropNNF f = true
  | _, .addzero side x => ∀ f ∈ .eq (.add (.var x) .zero) (.var x) :: side, isPropNNF f = true
  | _, .addsucc side x y =>
      ∀ f ∈ .eq (.add (.var x) (.succ (.var y))) (.succ (.add (.var x) (.var y))) :: side, isPropNNF f = true
  | _, .mulzero side x => ∀ f ∈ .eq (.mul (.var x) .zero) .zero :: side, isPropNNF f = true
  | _, .mulsucc side x y =>
      ∀ f ∈ .eq (.mul (.var x) (.succ (.var y))) (.add (.mul (.var x) (.var y)) (.var x)) :: side, isPropNNF f = true
  | _, .succinj side x y =>
      ∀ f ∈ .neq (.succ (.var x)) (.succ (.var y)) :: .eq (.var x) (.var y) :: side, isPropNNF f = true
  | _, .succnonzero side x => ∀ f ∈ .neq (.succ (.var x)) .zero :: side, isPropNNF f = true
  | _, .or0 side a b p => (∀ f ∈ .or a b :: side, isPropNNF f = true) ∧ rwIsQuantFreePA p
  | _, .or1 side a b p => (∀ f ∈ .or a b :: side, isPropNNF f = true) ∧ rwIsQuantFreePA p
  | _, .and side a b p1 p2 =>
      (∀ f ∈ .and a b :: side, isPropNNF f = true) ∧ rwIsQuantFreePA p1 ∧ rwIsQuantFreePA p2
  | _, .wk (Δ := Δ) _ p => (∀ f ∈ Δ, isPropNNF f = true) ∧ rwIsQuantFreePA p
  | _, _ => False

/-- Cut-free, BI-free, induction-free pure first-order fragment of `TargetCalculus.RWProof`
    (`rwIsPureFOLCutFree`): allows all quantifier-free PA leaves, propositional connectives,
    first-order quantifiers (`allNum`, `exNum`), and `wk`; forbids `cut`, `bi`, `ia`, `ca`,
    `allSet`, `exSet`. -/
def rwIsPureFOLCutFree : {Γ : List NNFForm} → RWProof Γ → Prop
  | _, .ax1 _ _ _ => True
  | _, .ax2Subst _ _ _ _ _ _ => True
  | _, .reflex _ _ => True
  | _, .addzero _ _ => True
  | _, .addsucc _ _ _ => True
  | _, .mulzero _ _ => True
  | _, .mulsucc _ _ _ => True
  | _, .succinj _ _ _ => True
  | _, .succnonzero _ _ => True
  | _, .or0 _ _ _ p => rwIsPureFOLCutFree p
  | _, .or1 _ _ _ p => rwIsPureFOLCutFree p
  | _, .and _ _ _ p1 p2 => rwIsPureFOLCutFree p1 ∧ rwIsPureFOLCutFree p2
  | _, .allNum _ _ _ _ _ _ _ p => rwIsPureFOLCutFree p
  | _, .exNum _ _ _ _ _ p => rwIsPureFOLCutFree p
  | _, .wk _ p => rwIsPureFOLCutFree p
  | _, _ => False

/-- Pure-existential `Σ⁰₁` formula predicate: either quantifier-free (`isPropNNF`)
    or a single existential `.ex x φ` with quantifier-free matrix `φ`. -/
def isPureExistentialNNF : NNFForm → Bool
  | .ex _ body => isPropNNF body
  | f => isPropNNF f

/-- Every `rwIsQuantFreePA` proof is cut-free (`rwCutRank = 0`, `rwCutCount = 0`),
    BI-free (`rwBICount = 0`), and `checkDomain`-valid! -/
theorem rwIsQuantFreePA_metrics {Γ : List NNFForm} {p : RWProof Γ} (hp : rwIsQuantFreePA p) :
    rwCutRank p = 0 ∧ rwCutCount p = 0 ∧ rwBICount p = 0 ∧ checkDomain p := by
  induction p with
  | ax1 _ _ _ => exact ⟨rfl, rfl, rfl, noShadowSeq_of_propSeq hp⟩
  | ax2Subst _ _ _ _ _ _ => exact ⟨rfl, rfl, rfl, noShadowSeq_of_propSeq hp⟩
  | reflex _ _ => exact ⟨rfl, rfl, rfl, noShadowSeq_of_propSeq hp⟩
  | addzero _ _ => exact ⟨rfl, rfl, rfl, noShadowSeq_of_propSeq hp⟩
  | addsucc _ _ _ => exact ⟨rfl, rfl, rfl, noShadowSeq_of_propSeq hp⟩
  | mulzero _ _ => exact ⟨rfl, rfl, rfl, noShadowSeq_of_propSeq hp⟩
  | mulsucc _ _ _ => exact ⟨rfl, rfl, rfl, noShadowSeq_of_propSeq hp⟩
  | succinj _ _ _ => exact ⟨rfl, rfl, rfl, noShadowSeq_of_propSeq hp⟩
  | succnonzero _ _ => exact ⟨rfl, rfl, rfl, noShadowSeq_of_propSeq hp⟩
  | or0 _ _ _ _ ih =>
      rcases ih hp.2 with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, ⟨noShadowSeq_of_propSeq hp.1, h4⟩⟩
  | or1 _ _ _ _ ih =>
      rcases ih hp.2 with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, ⟨noShadowSeq_of_propSeq hp.1, h4⟩⟩
  | and _ _ _ _ _ ih1 ih2 =>
      rcases ih1 hp.2.1 with ⟨h1a, h2a, h3a, h4a⟩
      rcases ih2 hp.2.2 with ⟨h1b, h2b, h3b, h4b⟩
      refine ⟨?_, ?_, ?_, ⟨noShadowSeq_of_propSeq hp.1, h4a, h4b⟩⟩
      · simp only [rwCutRank, h1a, h1b]; rfl
      · simp only [rwCutCount, h2a, h2b]
      · simp only [rwBICount, h3a, h3b]
  | wk _ _ ih =>
      rcases ih hp.2 with ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, ⟨noShadowSeq_of_propSeq hp.1, h4⟩⟩
  | _ => exact False.elim hp

/-- Every `rwIsPureFOLCutFree` proof is cut-free (`rwCutRank = 0`, `rwCutCount = 0`)
    and BI-free (`rwBICount = 0`). -/
theorem rwIsPureFOLCutFree_cut_and_bi_free {Γ : List NNFForm} {p : RWProof Γ}
    (hp : rwIsPureFOLCutFree p) :
    rwCutRank p = 0 ∧ rwCutCount p = 0 ∧ rwBICount p = 0 := by
  induction p with
  | ax1 _ _ _ | ax2Subst _ _ _ _ _ _ | reflex _ _ | addzero _ _ | addsucc _ _ _
  | mulzero _ _ | mulsucc _ _ _ | succinj _ _ _ | succnonzero _ _ =>
      exact ⟨rfl, rfl, rfl⟩
  | or0 _ _ _ _ ih | or1 _ _ _ _ ih | allNum _ _ _ _ _ _ _ _ ih
  | exNum _ _ _ _ _ _ ih | wk _ _ ih =>
      exact ih hp
  | and _ _ _ _ _ ih1 ih2 =>
      rcases ih1 hp.1 with ⟨h1a, h2a, h3a⟩
      rcases ih2 hp.2 with ⟨h1b, h2b, h3b⟩
      refine ⟨?_, ?_, ?_⟩
      · simp only [rwCutRank, h1a, h1b]; rfl
      · simp only [rwCutCount, h2a, h2b]
      · simp only [rwBICount, h3a, h3b]
  | _ => exact False.elim hp


/-! =========================================================================
    PART 2. CONSTRUCTIVE HERBRAND DISJUNCTION EXTRACTION (`herbrandExtract`)
    ========================================================================= -/

/-- Exact Herbrand instantiation list `ts.map (fun t => substNNF x t φ)`. -/
def herbrandInsts (x : Nat) (φ : NNFForm) (ts : List Term) : List NNFForm :=
  ts.map (fun t => substNNF x t φ)

private theorem propSeq_cons' {f : NNFForm} {Δ : List NNFForm}
    (hf : isPropNNF f = true) (hΔ : ∀ g ∈ Δ, isPropNNF g = true) :
    ∀ g ∈ f :: Δ, isPropNNF g = true := by
  intro g hg
  cases hg with
  | head => exact hf
  | tail _ htail => exact hΔ g htail

private theorem propSeq_herbrandInsts {x : Nat} {φ : NNFForm} (hφ : isPropNNF φ = true)
    (ts : List Term) {Δ : List NNFForm} (hΔ : ∀ g ∈ Δ, isPropNNF g = true) :
    ∀ g ∈ herbrandInsts x φ ts ++ Δ, isPropNNF g = true := by
  intro g hg
  simp only [List.mem_append, herbrandInsts, List.mem_map] at hg
  rcases hg with ⟨t, _, rfl⟩ | hmem
  · rw [isPropNNF_substNNF]; exact hφ
  · exact hΔ g hmem

/-- Bundled Herbrand extraction certificate for a cut-free pure-FOL proof `p`. -/
structure HerbrandResult (x : Nat) (φ : NNFForm) (Δ : List NNFForm)
    (nodeBound lenBound : Nat) where
  terms : List Term
  proof : RWProof (herbrandInsts x φ terms ++ Δ)
  isQuantFree : rwIsQuantFreePA proof
  terms_len_le : terms.length ≤ nodeBound
  maxTermLen_le : maxTermLen terms ≤ lenBound

private theorem groupWidth_pair (a b : Nat) : groupWidth [a, b] = 3 + a + b := by
  simp [groupWidth]; omega

/-- Helper: construct a `HerbrandResult` from any quantifier-free leaf whose conclusion lies in `Δ`. -/
private def herbrandLeaf {x : Nat} {φ : NNFForm} {Δ : List NNFForm}
    {Γ0 : List NNFForm} (p0 : RWProof Γ0) (hp0 : rwIsQuantFreePA p0)
    (hsub : ∀ f ∈ Γ0, f ∈ Δ) (hΔ : ∀ g ∈ Δ, isPropNNF g = true)
    (nb lb : Nat) : HerbrandResult x φ Δ nb lb where
  terms := []
  proof := .wk hsub p0
  isQuantFree := ⟨hΔ, hp0⟩
  terms_len_le := Nat.zero_le nb
  maxTermLen_le := Nat.zero_le lb

private def herbrandStepOr0 {x : Nat} {φ a b : NNFForm} {Δ : List NNFForm} {n1 l1 lb : Nat}
    (hφ : isPropNNF φ = true) (hΔ : ∀ g ∈ Δ, isPropNNF g = true)
    (hor_mem : .or a b ∈ Δ) (hor_prop : isPropNNF (.or a b) = true) (ha_prop : isPropNNF a = true)
    (hlb : l1 ≤ lb) (r1 : HerbrandResult x φ (a :: Δ) n1 l1) :
    HerbrandResult x φ Δ (1 + n1) lb :=
  let H := herbrandInsts x φ r1.terms ++ Δ
  have hH_prop : ∀ g ∈ H, isPropNNF g = true := propSeq_herbrandInsts hφ r1.terms hΔ
  let q1 : RWProof (a :: H) :=
    .wk (fun f hf => by
      simp only [H, List.mem_append, List.mem_cons] at hf ⊢
      rcases hf with hinst | rfl | htail
      · exact Or.inr (Or.inl hinst)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr htail)) r1.proof
  let qOr : RWProof (.or a b :: H) := .or0 H a b q1
  let qFinal : RWProof H :=
    .wk (fun f hf => by
      cases hf with
      | head => exact List.mem_append_right _ hor_mem
      | tail _ htail => exact htail) qOr
  ⟨r1.terms, qFinal,
   ⟨hH_prop, ⟨propSeq_cons' hor_prop hH_prop, ⟨propSeq_cons' ha_prop hH_prop, r1.isQuantFree⟩⟩⟩,
   by have h := r1.terms_len_le; omega,
   Nat.le_trans r1.maxTermLen_le hlb⟩

private def herbrandStepOr1 {x : Nat} {φ a b : NNFForm} {Δ : List NNFForm} {n2 l2 lb : Nat}
    (hφ : isPropNNF φ = true) (hΔ : ∀ g ∈ Δ, isPropNNF g = true)
    (hor_mem : .or a b ∈ Δ) (hor_prop : isPropNNF (.or a b) = true) (hb_prop : isPropNNF b = true)
    (hlb : l2 ≤ lb) (r2 : HerbrandResult x φ (b :: Δ) n2 l2) :
    HerbrandResult x φ Δ (1 + n2) lb :=
  let H := herbrandInsts x φ r2.terms ++ Δ
  have hH_prop : ∀ g ∈ H, isPropNNF g = true := propSeq_herbrandInsts hφ r2.terms hΔ
  let q2 : RWProof (b :: H) :=
    .wk (fun f hf => by
      simp only [H, List.mem_append, List.mem_cons] at hf ⊢
      rcases hf with hinst | rfl | htail
      · exact Or.inr (Or.inl hinst)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr htail)) r2.proof
  let qOr : RWProof (.or a b :: H) := .or1 H a b q2
  let qFinal : RWProof H :=
    .wk (fun f hf => by
      cases hf with
      | head => exact List.mem_append_right _ hor_mem
      | tail _ htail => exact htail) qOr
  ⟨r2.terms, qFinal,
   ⟨hH_prop, ⟨propSeq_cons' hor_prop hH_prop, ⟨propSeq_cons' hb_prop hH_prop, r2.isQuantFree⟩⟩⟩,
   by have h := r2.terms_len_le; omega,
   Nat.le_trans r2.maxTermLen_le hlb⟩

private def herbrandStepAnd {x : Nat} {φ a b : NNFForm} {Δ : List NNFForm} {n1 n2 l1 l2 lb : Nat}
    (hφ : isPropNNF φ = true) (hΔ : ∀ g ∈ Δ, isPropNNF g = true)
    (hand_mem : .and a b ∈ Δ) (hand_prop : isPropNNF (.and a b) = true)
    (ha_prop : isPropNNF a = true) (hb_prop : isPropNNF b = true)
    (hlb1 : l1 ≤ lb) (hlb2 : l2 ≤ lb)
    (r1 : HerbrandResult x φ (a :: Δ) n1 l1)
    (r2 : HerbrandResult x φ (b :: Δ) n2 l2) :
    HerbrandResult x φ Δ (1 + n1 + n2) lb :=
  let ts := r1.terms ++ r2.terms
  let H := herbrandInsts x φ ts ++ Δ
  have hH_prop : ∀ g ∈ H, isPropNNF g = true := propSeq_herbrandInsts hφ ts hΔ
  let q1 : RWProof (a :: H) :=
    .wk (fun f hf => by
      simp only [H, ts, List.mem_append, List.mem_cons, herbrandInsts, List.mem_map] at hf ⊢
      rcases hf with ⟨t, ht, rfl⟩ | rfl | htail
      · exact Or.inr (Or.inl ⟨t, Or.inl ht, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr htail)) r1.proof
  let q2 : RWProof (b :: H) :=
    .wk (fun f hf => by
      simp only [H, ts, List.mem_append, List.mem_cons, herbrandInsts, List.mem_map] at hf ⊢
      rcases hf with ⟨t, ht, rfl⟩ | rfl | htail
      · exact Or.inr (Or.inl ⟨t, Or.inr ht, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr htail)) r2.proof
  let qAnd : RWProof (.and a b :: H) := .and H a b q1 q2
  let qFinal : RWProof H :=
    .wk (fun f hf => by
      cases hf with
      | head => exact List.mem_append_right _ hand_mem
      | tail _ htail => exact htail) qAnd
  ⟨ts, qFinal,
   ⟨hH_prop, ⟨propSeq_cons' hand_prop hH_prop,
     ⟨propSeq_cons' ha_prop hH_prop, r1.isQuantFree⟩,
     ⟨propSeq_cons' hb_prop hH_prop, r2.isQuantFree⟩⟩⟩,
   by have h1 := r1.terms_len_le; have h2 := r2.terms_len_le; simp only [ts, List.length_append]; omega,
   by have h1 := r1.maxTermLen_le; have h2 := r2.maxTermLen_le; simp only [ts, maxTermLen_append]; omega⟩

private def herbrandStepExNum {x y : Nat} {φ body : NNFForm} {Δ : List NNFForm} {n1 l1 lb : Nat}
    (t : Term) (hφ : isPropNNF φ = true) (hΔ : ∀ g ∈ Δ, isPropNNF g = true)
    (hExEq : y = x ∧ body = φ) (htle : termLen t ≤ lb) (hlb : l1 ≤ lb)
    (r1 : HerbrandResult x φ (substNNF y t body :: Δ) n1 l1) :
    HerbrandResult x φ Δ (1 + n1) lb :=
  let ts := t :: r1.terms
  let H := herbrandInsts x φ ts ++ Δ
  have hH_prop : ∀ g ∈ H, isPropNNF g = true := propSeq_herbrandInsts hφ ts hΔ
  let qFinal : RWProof H :=
    .wk (fun f hf => by
      simp only [H, ts, List.mem_append, List.mem_cons, herbrandInsts, List.map_cons] at hf ⊢
      rcases hf with hinst | rfl | htail
      · exact Or.inl (Or.inr hinst)
      · exact Or.inl (Or.inl (by rw [hExEq.1, hExEq.2]))
      · exact Or.inr htail) r1.proof
  ⟨ts, qFinal, ⟨hH_prop, r1.isQuantFree⟩,
   by have h := r1.terms_len_le; simp only [ts, List.length_cons]; omega,
   by have h := r1.maxTermLen_le; rw [maxTermLen_cons]; omega⟩

private def herbrandStepWk {x : Nat} {φ : NNFForm} {Δ : List NNFForm} {n1 l1 : Nat}
    (r1 : HerbrandResult x φ Δ n1 l1) :
    HerbrandResult x φ Δ (1 + n1) l1 :=
  ⟨r1.terms, r1.proof, r1.isQuantFree, by have h := r1.terms_len_le; omega, r1.maxTermLen_le⟩

private theorem isAtomNNF_ne_ex {a : NNFForm} (h : isAtomNNF a = true) {x : Nat} {φ : NNFForm} :
    a ≠ .ex x φ ∧ dualNNF a ≠ .ex x φ := by
  cases a <;> simp [isAtomNNF] at h <;> exact ⟨(fun h => by cases h), (fun h => by cases h)⟩

/-- **Constructive Herbrand Disjunction Extractor (`herbrandExtractAux`)**:
    Pure structural recursion on `p : RWProof Γ` (zero `termination_by`, fast kernel reduction!).
    Given ANY cut-free pure-FOL `RWProof` `p` of `Γ` where every formula in `Γ` is either
    `.ex x φ` (`isPropNNF φ = true`) or a quantifier-free formula in `Δ`, constructively
    extracts a finite witness term list `ts : List Term` and a cut-free quantifier-free
    `RWProof` of `herbrandInsts x φ ts ++ Δ` satisfying:
      - `ts.length ≤ rwNodes p`
      - `maxTermLen ts ≤ rwLen p` (and therefore `maxTermSize ts ≤ rwLen p`)! -/
def herbrandExtractAux (x : Nat) (φ : NNFForm) (hφ : isPropNNF φ = true) :
    {Γ : List NNFForm} → (p : RWProof Γ) → rwIsPureFOLCutFree p →
    (Δ : List NNFForm) → (∀ g ∈ Δ, isPropNNF g = true) →
    (∀ f ∈ Γ, f = .ex x φ ∨ f ∈ Δ) →
    HerbrandResult x φ Δ (rwNodes p) (rwLen p)
  | _, .ax1 _ atom hatom, _, Δ, hΔ, hsub =>
      have hne := isAtomNNF_ne_ex hatom (x := x) (φ := φ)
      have h1 : atom ∈ Δ := by
        rcases hsub atom List.mem_cons_self with heq | hmem
        · exact False.elim (hne.1 heq)
        · exact hmem
      have h2 : dualNNF atom ∈ Δ := by
        rcases hsub (dualNNF atom) (List.mem_cons_of_mem _ List.mem_cons_self) with heq | hmem
        · exact False.elim (hne.2 heq)
        · exact hmem
      herbrandLeaf (.ax1 [] atom hatom)
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact hΔ _ h1
          · exact hΔ _ h2)
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact h1
          · exact h2)
        hΔ _ _
  | _, .ax2Subst _ y lit s t hlit, _, Δ, hΔ, hsub =>
      have h1 : .neq s t ∈ Δ := by
        rcases hsub (.neq s t) List.mem_cons_self with heq | hmem
        · cases heq
        · exact hmem
      have h2 : dualNNF (substNNF y s lit) ∈ Δ := by
        rcases hsub (dualNNF (substNNF y s lit)) (List.mem_cons_of_mem _ List.mem_cons_self) with heq | hmem
        · cases lit <;> simp [isLiteralNNF] at hlit <;> simp [substNNF, dualNNF] at heq
        · exact hmem
      have h3 : substNNF y t lit ∈ Δ := by
        rcases hsub (substNNF y t lit) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) with heq | hmem
        · cases lit <;> simp [isLiteralNNF] at hlit <;> simp [substNNF] at heq
        · exact hmem
      herbrandLeaf (.ax2Subst [] y lit s t hlit)
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact hΔ _ h1
          · exact hΔ _ h2
          · exact hΔ _ h3)
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl | rfl
          · exact h1
          · exact h2
          · exact h3)
        hΔ _ _
  | _, .reflex _ t, _, Δ, hΔ, hsub =>
      have h1 : .eq t t ∈ Δ := by
        rcases hsub (.eq t t) List.mem_cons_self with heq | hmem
        · cases heq
        · exact hmem
      herbrandLeaf (.reflex [] t)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; rfl)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact h1)
        hΔ _ _
  | _, .addzero _ v, _, Δ, hΔ, hsub =>
      have h1 : .eq (.add (.var v) .zero) (.var v) ∈ Δ := by
        rcases hsub _ List.mem_cons_self with heq | hmem
        · cases heq
        · exact hmem
      herbrandLeaf (.addzero [] v)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; rfl)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact h1)
        hΔ _ _
  | _, .addsucc _ v w, _, Δ, hΔ, hsub =>
      have h1 : .eq (.add (.var v) (.succ (.var w))) (.succ (.add (.var v) (.var w))) ∈ Δ := by
        rcases hsub _ List.mem_cons_self with heq | hmem
        · cases heq
        · exact hmem
      herbrandLeaf (.addsucc [] v w)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; rfl)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact h1)
        hΔ _ _
  | _, .mulzero _ v, _, Δ, hΔ, hsub =>
      have h1 : .eq (.mul (.var v) .zero) .zero ∈ Δ := by
        rcases hsub _ List.mem_cons_self with heq | hmem
        · cases heq
        · exact hmem
      herbrandLeaf (.mulzero [] v)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; rfl)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact h1)
        hΔ _ _
  | _, .mulsucc _ v w, _, Δ, hΔ, hsub =>
      have h1 : .eq (.mul (.var v) (.succ (.var w))) (.add (.mul (.var v) (.var w)) (.var v)) ∈ Δ := by
        rcases hsub _ List.mem_cons_self with heq | hmem
        · cases heq
        · exact hmem
      herbrandLeaf (.mulsucc [] v w)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; rfl)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact h1)
        hΔ _ _
  | _, .succinj _ v w, _, Δ, hΔ, hsub =>
      have h1 : .neq (.succ (.var v)) (.succ (.var w)) ∈ Δ := by
        rcases hsub _ List.mem_cons_self with heq | hmem
        · cases heq
        · exact hmem
      have h2 : .eq (.var v) (.var w) ∈ Δ := by
        rcases hsub _ (List.mem_cons_of_mem _ List.mem_cons_self) with heq | hmem
        · cases heq
        · exact hmem
      herbrandLeaf (.succinj [] v w)
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl <;> rfl)
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact h1
          · exact h2)
        hΔ _ _
  | _, .succnonzero _ v, _, Δ, hΔ, hsub =>
      have h1 : .neq (.succ (.var v)) .zero ∈ Δ := by
        rcases hsub _ List.mem_cons_self with heq | hmem
        · cases heq
        · exact hmem
      herbrandLeaf (.succnonzero [] v)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; rfl)
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact h1)
        hΔ _ _
  | _, .or0 side a b p1, hp, Δ, hΔ, hsub =>
      have hor_mem : .or a b ∈ Δ := by
        rcases hsub (.or a b) List.mem_cons_self with heq | hmem
        · cases heq
        · exact hmem
      have hor_prop : isPropNNF (.or a b) = true := hΔ _ hor_mem
      have ha_prop : isPropNNF a = true := by simp [isPropNNF, isQuantFreeNNF] at hor_prop; exact hor_prop.1
      have hprem : ∀ f ∈ a :: side, f = .ex x φ ∨ f ∈ a :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem a hmem)
      herbrandStepOr0 hφ hΔ hor_mem hor_prop ha_prop (by simp only [rwLen]; omega)
        (herbrandExtractAux x φ hφ p1 hp (a :: Δ) (propSeq_cons' ha_prop hΔ) hprem)
  | _, .or1 side a b p2, hp, Δ, hΔ, hsub =>
      have hor_mem : .or a b ∈ Δ := by
        rcases hsub (.or a b) List.mem_cons_self with heq | hmem
        · cases heq
        · exact hmem
      have hor_prop : isPropNNF (.or a b) = true := hΔ _ hor_mem
      have hb_prop : isPropNNF b = true := by simp [isPropNNF, isQuantFreeNNF] at hor_prop; exact hor_prop.2
      have hprem : ∀ f ∈ b :: side, f = .ex x φ ∨ f ∈ b :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem b hmem)
      herbrandStepOr1 hφ hΔ hor_mem hor_prop hb_prop (by simp only [rwLen]; omega)
        (herbrandExtractAux x φ hφ p2 hp (b :: Δ) (propSeq_cons' hb_prop hΔ) hprem)
  | _, .and side a b p1 p2, hp, Δ, hΔ, hsub =>
      have hand_mem : .and a b ∈ Δ := by
        rcases hsub (.and a b) List.mem_cons_self with heq | hmem
        · cases heq
        · exact hmem
      have hand_prop : isPropNNF (.and a b) = true := hΔ _ hand_mem
      have ha_prop : isPropNNF a = true := by simp [isPropNNF, isQuantFreeNNF] at hand_prop; exact hand_prop.1
      have hb_prop : isPropNNF b = true := by simp [isPropNNF, isQuantFreeNNF] at hand_prop; exact hand_prop.2
      have hprem1 : ∀ f ∈ a :: side, f = .ex x φ ∨ f ∈ a :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem a hmem)
      have hprem2 : ∀ f ∈ b :: side, f = .ex x φ ∨ f ∈ b :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem b hmem)
      herbrandStepAnd hφ hΔ hand_mem hand_prop ha_prop hb_prop
        (by simp only [rwLen]; omega) (by simp only [rwLen]; omega)
        (herbrandExtractAux x φ hφ p1 hp.1 (a :: Δ) (propSeq_cons' ha_prop hΔ) hprem1)
        (herbrandExtractAux x φ hφ p2 hp.2 (b :: Δ) (propSeq_cons' hb_prop hΔ) hprem2)
  | _, .allNum _ y body _ _ _ _ _, _, Δ, hΔ, hsub =>
      False.elim (by
        rcases hsub (.all y body) List.mem_cons_self with heq | hmem
        · cases heq
        · have hp := hΔ (.all y body) hmem
          cases hp)
  | _, .exNum side y body t _ p1, hp, Δ, hΔ, hsub =>
      have hExEq : y = x ∧ body = φ := by
        rcases hsub (.ex y body) List.mem_cons_self with heq | hmem
        · injection heq with hy hb
          exact ⟨hy, hb⟩
        · have hbad := hΔ (.ex y body) hmem
          cases hbad
      have hinst_prop : isPropNNF (substNNF y t body) = true := by
        rw [isPropNNF_substNNF, hExEq.2]; exact hφ
      have hprem : ∀ f ∈ substNNF y t body :: side, f = .ex x φ ∨ f ∈ substNNF y t body :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem _ hmem)
      herbrandStepExNum t hφ hΔ hExEq
        (by simp only [rwLen, groupWidth_pair]; omega) (by simp only [rwLen]; omega)
        (herbrandExtractAux x φ hφ p1 hp (substNNF y t body :: Δ) (propSeq_cons' hinst_prop hΔ) hprem)
  | _, .wk hsub' p1, hp, Δ, hΔ, hsub =>
      herbrandStepWk (herbrandExtractAux x φ hφ p1 hp Δ hΔ (fun f hf => hsub f (hsub' f hf)))
  | _, .ia _ _ _, hp, _, _, _ => False.elim hp
  | _, .ca _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .allSet _ _ _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .exSet _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .cut _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, hp, _, _, _ =>
      False.elim hp

/-- Public Herbrand Disjunction Extractor for `RWProof (.ex x φ :: Δ)` (`isPropNNF φ = true`,
    `∀ g ∈ Δ, isPropNNF g = true`). -/
def herbrandExtract {x : Nat} {φ : NNFForm} {Δ : List NNFForm}
    (hφ : isPropNNF φ = true) (hΔ : ∀ g ∈ Δ, isPropNNF g = true)
    (p : RWProof (.ex x φ :: Δ)) (hp : rwIsPureFOLCutFree p) :
    HerbrandResult x φ Δ (rwNodes p) (rwLen p) :=
  herbrandExtractAux x φ hφ p hp Δ hΔ (fun f hf => by
    simp only [List.mem_cons] at hf
    exact hf)

/-- Extracted Herbrand witness term list for a cut-free pure-FOL proof of `[.ex x φ]`. -/
def herbrandTerms {x : Nat} {φ : NNFForm} (hφ : isPropNNF φ = true)
    (p : RWProof [.ex x φ]) (hp : rwIsPureFOLCutFree p) : List Term :=
  (herbrandExtract hφ (fun _ h => by cases h) p hp).terms

/-- **Master Constructive Herbrand Witness Extraction Theorem (`herbrand_witness_extraction`)**:
    For ANY cut-free pure-FOL `RWProof` `p` of `.ex x φ :: Δ` (with `isPropNNF φ = true` and
    quantifier-free side formulas `Δ`), constructs a finite witness list `ts : List Term` and
    a cut-free quantifier-free `RWProof q` of `herbrandInsts x φ ts ++ Δ` satisfying:
      1. `rwIsQuantFreePA q` (cut-free, BI-free, induction-free, `checkDomain q`),
      2. `ts.length ≤ rwNodes p`,
      3. `maxTermSize ts ≤ maxTermLen ts ∧ maxTermLen ts ≤ rwLen p`. -/
theorem herbrand_witness_extraction {x : Nat} {φ : NNFForm} {Δ : List NNFForm}
    (hφ : isPropNNF φ = true) (hΔ : ∀ g ∈ Δ, isPropNNF g = true)
    (p : RWProof (.ex x φ :: Δ)) (hp : rwIsPureFOLCutFree p) :
    let res := herbrandExtract hφ hΔ p hp
    rwIsQuantFreePA res.proof ∧
    rwCutRank res.proof = 0 ∧
    rwCutCount res.proof = 0 ∧
    rwBICount res.proof = 0 ∧
    checkDomain res.proof ∧
    res.terms.length ≤ rwNodes p ∧
    maxTermSize res.terms ≤ maxTermLen res.terms ∧
    maxTermLen res.terms ≤ rwLen p := by
  let res := herbrandExtract hφ hΔ p hp
  rcases rwIsQuantFreePA_metrics res.isQuantFree with ⟨hr0, hc0, hbi0, hcd⟩
  exact ⟨res.isQuantFree, hr0, hc0, hbi0, hcd,
         res.terms_len_le, maxTermSize_le_maxTermLen res.terms, res.maxTermLen_le⟩


/-! =========================================================================
    PART 3. EXACT STANDARD-MODEL `Σ⁰₁` WITNESS CEILING THEOREM
            (`sigma01_cutFree_explicit_witness_bound`)
    ========================================================================= -/

/-- **Exact Standard-Model `Σ⁰₁` Witness Ceiling Theorem (`sigma01_cutFree_explicit_witness_bound`)**:
    If a pure-existential sentence `[.ex x φ]` (`isPropNNF φ = true`) has a cut-free
    pure-FOL `RWProof` `p`, then in EVERY standard-model environment `env : Env` there
    exists an explicit witness `u : Nat` (the evaluation of one of the `≤ rwNodes p`
    extracted Herbrand terms `t ∈ herbrandTerms hφ p hp`) such that:
      1. `holdsNNF (envUpdateNum env x u) φ`,
      2. `u ≤ maxTermVal env.1 (herbrandTerms hφ p hp)`,
      3. `(herbrandTerms hφ p hp).length ≤ rwNodes p`,
      4. `maxTermSize (herbrandTerms hφ p hp) ≤ rwLen p`.
    (Uses `TargetCalculus.rwProof_sound_sequent`.) -/
theorem sigma01_cutFree_explicit_witness_bound {x : Nat} {φ : NNFForm}
    (hφ : isPropNNF φ = true)
    (p : RWProof [.ex x φ]) (hp : rwIsPureFOLCutFree p) (env : Env) :
    let ts := herbrandTerms hφ p hp
    ∃ t ∈ ts,
      let u := evalTerm env.1 t
      holdsNNF (envUpdateNum env x u) φ ∧
      u ≤ maxTermVal env.1 ts ∧
      ts.length ≤ rwNodes p ∧
      maxTermSize ts ≤ rwLen p := by
  let res := herbrandExtract hφ (fun _ h => by cases h) p hp
  have hsound := rwProof_sound_sequent res.proof env
  rcases hsound with ⟨g, hg, hhold⟩
  simp only [List.append_nil, herbrandInsts, List.mem_map] at hg
  rcases hg with ⟨t, ht, rfl⟩
  have hfree : freeForTermNNF x t φ = true := isPropNNF_freeForTermNNF hφ x t
  have hsat : holdsNNF (envUpdateNum env x (evalTerm env.1 t)) φ :=
    (holdsNNF_substNNF hfree).mp hhold
  exact ⟨t, ht, hsat,
         evalTerm_le_maxTermVal env.1 ht,
         res.terms_len_le,
         Nat.le_trans (maxTermSize_le_maxTermLen res.terms) res.maxTermLen_le⟩


/-! =========================================================================
    PART 4. CONSTRUCTIVE TERM-SUBSTITUTION TRANSFORMER, `allNum` INVERSION &
            FIRST-ORDER QUANTIFIER CUT-RANK REDUCTION (`foReduceQuantCut`)
    ========================================================================= -/

private def rwCast {Γ Δ : List NNFForm} (h : Γ = Δ) (p : RWProof Γ) : RWProof Δ :=
  h ▸ p

private theorem rwCast_isProp {Γ Δ : List NNFForm} (h : Γ = Δ) (p : RWProof Γ) :
    rwIsPropositional (rwCast h p) ↔ rwIsPropositional p := by
  cases h; exact Iff.rfl

private theorem rwCast_checkDomain {Γ Δ : List NNFForm} (h : Γ = Δ) (p : RWProof Γ) :
    checkDomain (rwCast h p) ↔ checkDomain p := by
  cases h; exact Iff.rfl

private theorem rwCast_height {Γ Δ : List NNFForm} (h : Γ = Δ) (p : RWProof Γ) :
    rwHeight (rwCast h p) = rwHeight p := by
  cases h; rfl

private theorem rwCast_cutRank {Γ Δ : List NNFForm} (h : Γ = Δ) (p : RWProof Γ) :
    rwCutRank (rwCast h p) = rwCutRank p := by
  cases h; rfl

private theorem rwCast_biCount {Γ Δ : List NNFForm} (h : Γ = Δ) (p : RWProof Γ) :
    rwBICount (rwCast h p) = rwBICount p := by
  cases h; rfl

/-- **Constructive Variable-to-Term Substitution Transformer on Propositional `RWProof`s
    (`propSubstTermProof`)**:
    Substitutes `eigen ↦ t` uniformly throughout a propositional `RWProof Γ`, producing
    a literal `RWProof (Γ.map (substNNF eigen t))` with EXACT same `rwHeight` and `rwCutRank`! -/
def propSubstTermProof (eigen : Nat) (t : Term) :
    {Γ : List NNFForm} → (p : RWProof Γ) → rwIsPropositional p →
    RWProof (Γ.map (substNNF eigen t))
  | _, .ax1 side atom hatom, _ =>
      have hseq : substNNF eigen t atom :: dualNNF (substNNF eigen t atom) :: side.map (substNNF eigen t) =
          (atom :: dualNNF atom :: side).map (substNNF eigen t) := by
        simp only [List.map_cons, dualNNF_substNNF]
      rwCast hseq (RWProof.ax1 (side.map (substNNF eigen t)) (substNNF eigen t atom)
        (isAtomNNF_substNNF eigen t hatom))
  | _, .reflex side s, _ =>
      RWProof.reflex (side.map (substNNF eigen t)) (substTerm eigen t s)
  | _, .or0 side a b p1, hp =>
      RWProof.or0 (side.map (substNNF eigen t)) (substNNF eigen t a) (substNNF eigen t b)
        (propSubstTermProof eigen t p1 hp.2)
  | _, .or1 side a b p2, hp =>
      RWProof.or1 (side.map (substNNF eigen t)) (substNNF eigen t a) (substNNF eigen t b)
        (propSubstTermProof eigen t p2 hp.2)
  | _, .and side a b p1 p2, hp =>
      RWProof.and (side.map (substNNF eigen t)) (substNNF eigen t a) (substNNF eigen t b)
        (propSubstTermProof eigen t p1 hp.2.1)
        (propSubstTermProof eigen t p2 hp.2.2)
  | _, .cut side f p1 p2, hp =>
      have hseq : (dualNNF f :: side).map (substNNF eigen t) =
          dualNNF (substNNF eigen t f) :: side.map (substNNF eigen t) := by
        simp only [List.map_cons, dualNNF_substNNF]
      let q1 := propSubstTermProof eigen t p1 hp.2.2.1
      let q2 := rwCast hseq (propSubstTermProof eigen t p2 hp.2.2.2)
      RWProof.cut (side.map (substNNF eigen t)) (substNNF eigen t f) q1 q2
  | _, .wk hsub p1, hp =>
      RWProof.wk (fun g hg => by
        simp only [List.mem_map] at hg ⊢
        rcases hg with ⟨f, hf, rfl⟩
        exact ⟨f, hsub f hf, rfl⟩) (propSubstTermProof eigen t p1 hp.2)
  | _, .ax2Subst _ _ _ _ _ _, hp => False.elim hp
  | _, .ia _ _ _, hp => False.elim hp
  | _, .ca _ _ _ _ _ _, hp => False.elim hp
  | _, .addzero _ _, hp => False.elim hp
  | _, .addsucc _ _ _, hp => False.elim hp
  | _, .mulzero _ _, hp => False.elim hp
  | _, .mulsucc _ _ _, hp => False.elim hp
  | _, .succinj _ _ _, hp => False.elim hp
  | _, .succnonzero _ _, hp => False.elim hp
  | _, .allNum _ _ _ _ _ _ _ _, hp => False.elim hp
  | _, .allSet _ _ _ _ _ _ _ _, hp => False.elim hp
  | _, .exNum _ _ _ _ _ _, hp => False.elim hp
  | _, .exSet _ _ _ _ _ _, hp => False.elim hp
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, hp =>
      False.elim hp

private theorem propSeq_map_subst (eigen : Nat) (t : Term) {Γ : List NNFForm}
    (h : ∀ f ∈ Γ, isPropNNF f = true) :
    ∀ g ∈ Γ.map (substNNF eigen t), isPropNNF g = true := by
  intro g hg
  simp only [List.mem_map] at hg
  rcases hg with ⟨f, hf, rfl⟩
  rw [isPropNNF_substNNF]
  exact h f hf

/-- `propSubstTermProof` preserves `rwIsPropositional`, `rwHeight`, and `rwCutRank` EXACTLY! -/
theorem propSubstTermProof_metrics (eigen : Nat) (t : Term) :
    {Γ : List NNFForm} → (p : RWProof Γ) → (hp : rwIsPropositional p) →
    rwIsPropositional (propSubstTermProof eigen t p hp) ∧
    rwHeight (propSubstTermProof eigen t p hp) = rwHeight p ∧
    rwCutRank (propSubstTermProof eigen t p hp) = rwCutRank p
  | _, .ax1 side atom hatom, hp => by
      have hprop := propSeq_map_subst eigen t hp
      simp only [propSubstTermProof]
      refine ⟨(rwCast_isProp _ _).mpr ?_, rwCast_height _ _, rwCast_cutRank _ _⟩
      intro f hf
      have hseq : substNNF eigen t atom :: dualNNF (substNNF eigen t atom) :: side.map (substNNF eigen t) =
          (atom :: dualNNF atom :: side).map (substNNF eigen t) := by
        simp only [List.map_cons, dualNNF_substNNF]
      exact hprop f (hseq ▸ hf)
  | _, .reflex side s, hp => by
      have hprop := propSeq_map_subst eigen t hp
      exact ⟨hprop, rfl, rfl⟩
  | _, .or0 side a b p1, hp => by
      rcases propSubstTermProof_metrics eigen t p1 hp.2 with ⟨hp1, hh1, hr1⟩
      have hprop := propSeq_map_subst eigen t hp.1
      refine ⟨⟨hprop, hp1⟩, ?_, hr1⟩
      change rwHeight (propSubstTermProof eigen t p1 hp.2) + 1 = rwHeight p1 + 1
      exact congrArg (· + 1) hh1
  | _, .or1 side a b p2, hp => by
      rcases propSubstTermProof_metrics eigen t p2 hp.2 with ⟨hp2, hh2, hr2⟩
      have hprop := propSeq_map_subst eigen t hp.1
      refine ⟨⟨hprop, hp2⟩, ?_, hr2⟩
      change rwHeight (propSubstTermProof eigen t p2 hp.2) + 1 = rwHeight p2 + 1
      exact congrArg (· + 1) hh2
  | _, .and side a b p1 p2, hp => by
      rcases propSubstTermProof_metrics eigen t p1 hp.2.1 with ⟨hp1, hh1, hr1⟩
      rcases propSubstTermProof_metrics eigen t p2 hp.2.2 with ⟨hp2, hh2, hr2⟩
      have hprop := propSeq_map_subst eigen t hp.1
      refine ⟨⟨hprop, hp1, hp2⟩, ?_, ?_⟩
      · change max (rwHeight (propSubstTermProof eigen t p1 hp.2.1))
            (rwHeight (propSubstTermProof eigen t p2 hp.2.2)) + 1 =
          max (rwHeight p1) (rwHeight p2) + 1
        rw [hh1, hh2]
      · change max (rwCutRank (propSubstTermProof eigen t p1 hp.2.1))
            (rwCutRank (propSubstTermProof eigen t p2 hp.2.2)) =
          max (rwCutRank p1) (rwCutRank p2)
        rw [hr1, hr2]
  | _, .cut side f p1 p2, hp => by
      rcases propSubstTermProof_metrics eigen t p1 hp.2.2.1 with ⟨hp1, hh1, hr1⟩
      rcases propSubstTermProof_metrics eigen t p2 hp.2.2.2 with ⟨hp2, hh2, hr2⟩
      have hf' : isPropNNF (substNNF eigen t f) = true := by rw [isPropNNF_substNNF]; exact hp.1
      have hside' := propSeq_map_subst eigen t hp.2.1
      refine ⟨⟨hf', hside', hp1, (rwCast_isProp _ _).mpr hp2⟩, ?_, ?_⟩
      · simp only [propSubstTermProof, rwHeight, rwCast_height]
        change max (rwHeight (propSubstTermProof eigen t p1 hp.2.2.1))
            (rwHeight (propSubstTermProof eigen t p2 hp.2.2.2)) + 1 =
          max (rwHeight p1) (rwHeight p2) + 1
        rw [hh1, hh2]
      · simp only [propSubstTermProof, rwCutRank, rwCast_cutRank, nnfComplexity_substNNF]
        change max (nnfComplexity f + 1)
            (max (rwCutRank (propSubstTermProof eigen t p1 hp.2.2.1))
              (rwCutRank (propSubstTermProof eigen t p2 hp.2.2.2))) =
          max (nnfComplexity f + 1) (max (rwCutRank p1) (rwCutRank p2))
        rw [hr1, hr2]
  | _, .wk hsub p1, hp => by
      rcases propSubstTermProof_metrics eigen t p1 hp.2 with ⟨hp1, hh1, hr1⟩
      have hprop := propSeq_map_subst eigen t hp.1
      exact ⟨⟨hprop, hp1⟩, hh1, hr1⟩
  | _, .ax2Subst _ _ _ _ _ _, hp => False.elim hp
  | _, .ia _ _ _, hp => False.elim hp
  | _, .ca _ _ _ _ _ _, hp => False.elim hp
  | _, .addzero _ _, hp => False.elim hp
  | _, .addsucc _ _ _, hp => False.elim hp
  | _, .mulzero _ _, hp => False.elim hp
  | _, .mulsucc _ _ _, hp => False.elim hp
  | _, .succinj _ _ _, hp => False.elim hp
  | _, .succnonzero _ _, hp => False.elim hp
  | _, .allNum _ _ _ _ _ _ _ _, hp => False.elim hp
  | _, .allSet _ _ _ _ _ _ _ _, hp => False.elim hp
  | _, .exNum _ _ _ _ _ _, hp => False.elim hp
  | _, .exSet _ _ _ _ _ _, hp => False.elim hp
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, hp =>
      False.elim hp

private theorem map_substNNF_fresh_eq (eigen : Nat) (t : Term) (side : List NNFForm)
    (hfresh : ∀ q ∈ side, eigen ∉ freeVarsNNF q) :
    side.map (substNNF eigen t) = side := by
  induction side with
  | nil => rfl
  | cons q qs ih =>
      simp only [List.map_cons]
      have hq : substNNF eigen t q = q := substNNF_of_not_mem (hfresh q (by simp))
      have hqs := ih (fun r hr => hfresh r (List.mem_cons_of_mem q hr))
      rw [hq, hqs]

/-- **Constructive Height-Preserving `allNum` Instantiation (`foInvertAllNumPremise`)**:
    Given the body derivation `pBody : RWProof (substNNF x (.var eigen) body :: side)` of an
    `allNum` rule (with fresh `eigen` and `isPropNNF body = true`), substitutes `eigen ↦ t`
    to obtain `RWProof (substNNF x t body :: side)` with EXACT same `rwHeight` and `rwCutRank`! -/
def foInvertAllNumPremise {side : List NNFForm} {x eigen : Nat} {body : NNFForm} (t : Term)
    (hbody : isPropNNF body = true)
    (he_side : ∀ q ∈ side, eigen ∉ freeVarsNNF q)
    (he_f : eigen ∉ freeVarsNNF (.all x body))
    (pBody : RWProof (substNNF x (.var eigen) body :: side))
    (hpBody : rwIsPropositional pBody) :
    RWProof (substNNF x t body :: side) :=
  have heq : (substNNF x (.var eigen) body :: side).map (substNNF eigen t) =
      substNNF x t body :: side := by
    simp only [List.map_cons, substNNF_substVar_fresh_prop x eigen t body hbody he_f,
      map_substNNF_fresh_eq eigen t side he_side]
  rwCast heq (propSubstTermProof eigen t pBody hpBody)

/-- **General First-Order Quantifier Cut Reducer (`foReduceQuantCut`)**:
    Replaces a cut on `.all x body` (cut-rank `nnfComplexity body + 2`) by a cut on
    `substNNF x t body` (cut-rank `nnfComplexity body + 1`, strictly lower by `1`!)
    from an instantiated left premise and the existential right premise. -/
def foReduceQuantCut {side : List NNFForm} {x : Nat} {body : NNFForm} (t : Term)
    (pBodyInst : RWProof (substNNF x t body :: side))
    (pInst : RWProof (substNNF x t (dualNNF body) :: side)) : RWProof side :=
  have hseq : substNNF x t (dualNNF body) :: side = dualNNF (substNNF x t body) :: side := by
    rw [dualNNF_substNNF]
  .cut side (substNNF x t body) pBodyInst (rwCast hseq pInst)

/-- **End-to-End Principal `allNum`/`exNum` Cut Reducer (`foReduceAllExCutProp`)**:
    Reduces a principal `allNum`/`exNum` cut directly by substituting the fresh eigenvariable
    `eigen ↦ t` via `foInvertAllNumPremise` and cutting on `substNNF x t body`! -/
def foReduceAllExCutProp {side : List NNFForm} {x eigen : Nat} {body : NNFForm} (t : Term)
    (hbody : isPropNNF body = true)
    (he_side : ∀ q ∈ side, eigen ∉ freeVarsNNF q)
    (he_f : eigen ∉ freeVarsNNF (.all x body))
    (pBody : RWProof (substNNF x (.var eigen) body :: side))
    (hpBody : rwIsPropositional pBody)
    (pInst : RWProof (substNNF x t (dualNNF body) :: side)) : RWProof side :=
  foReduceQuantCut t (foInvertAllNumPremise t hbody he_side he_f pBody hpBody) pInst

/-- **Master Quantifier Cut-Reduction Theorem (`foReduceAllExCutProp_spec`)**:
    Reducing a principal `allNum`/`exNum` cut via `foReduceAllExCutProp`:
      1. Preserves `checkDomain`,
      2. Preserves `rwBICount` (`= rwBICount pInst`, since `pBody` is propositional),
      3. Strictly drops `rwHeight` (`< rwHeight unreduced`),
      4. Strictly drops `rwCutRank` from `nnfComplexity body + 2` to `≤ nnfComplexity body + 1`
         whenever `rwCutRank pBody ≤ nnfComplexity body + 1` and `rwCutRank pInst ≤ nnfComplexity body + 1`! -/
theorem foReduceAllExCutProp_spec {side : List NNFForm} {x eigen : Nat} {body : NNFForm} (t : Term)
    (hbody : isPropNNF body = true)
    (hfree_e : freeForTermNNF x (.var eigen) body = true)
    (he_side : ∀ q ∈ side, eigen ∉ freeVarsNNF q)
    (he_f : eigen ∉ freeVarsNNF (.all x body))
    (hfree_t : freeForTermNNF x t (dualNNF body) = true)
    (pBody : RWProof (substNNF x (.var eigen) body :: side))
    (hpBody : rwIsPropositional pBody)
    (pInst : RWProof (substNNF x t (dualNNF body) :: side))
    (hcdInst : checkDomain pInst)
    (hrBody : rwCutRank pBody ≤ nnfComplexity body + 1)
    (hrInst : rwCutRank pInst ≤ nnfComplexity body + 1) :
    let pAll : RWProof (.all x body :: side) := .allNum side x body eigen hfree_e he_side he_f pBody
    let pEx : RWProof (dualNNF (.all x body) :: side) := .exNum side x (dualNNF body) t hfree_t pInst
    let unreduced : RWProof side := .cut side (.all x body) pAll pEx
    let reduced : RWProof side := foReduceAllExCutProp t hbody he_side he_f pBody hpBody pInst
    checkDomain reduced ∧
    rwBICount reduced = rwBICount pInst ∧
    rwHeight reduced < rwHeight unreduced ∧
    rwCutRank reduced ≤ nnfComplexity body + 1 ∧
    rwCutRank reduced < rwCutRank unreduced := by
  have hm := propSubstTermProof_metrics eigen t pBody hpBody
  have hInvProp : rwIsPropositional (foInvertAllNumPremise t hbody he_side he_f pBody hpBody) :=
    (rwCast_isProp _ _).mpr hm.1
  have hInvH : rwHeight (foInvertAllNumPremise t hbody he_side he_f pBody hpBody) = rwHeight pBody := by
    unfold foInvertAllNumPremise; rw [rwCast_height]; exact hm.2.1
  have hInvR : rwCutRank (foInvertAllNumPremise t hbody he_side he_f pBody hpBody) = rwCutRank pBody := by
    unfold foInvertAllNumPremise; rw [rwCast_cutRank]; exact hm.2.2
  have hInvCD : checkDomain (foInvertAllNumPremise t hbody he_side he_f pBody hpBody) :=
    rwIsPropositional_implies_checkDomain hInvProp
  have hInvBI : rwBICount (foInvertAllNumPremise t hbody he_side he_f pBody hpBody) = 0 :=
    rwIsPropositional_implies_biCount_zero hInvProp
  have hnsSide : noShadowSeq side :=
    (noShadowSeq_cons_iff.mp (checkDomain_conclusion_noShadow pInst hcdInst)).2
  refine ⟨⟨hnsSide, hInvCD, (rwCast_checkDomain _ _).mpr hcdInst⟩, ?_, ?_, ?_, ?_⟩
  · simp only [foReduceAllExCutProp, foReduceQuantCut, rwBICount, rwCast_biCount, hInvBI, Nat.zero_add]
  · simp only [foReduceAllExCutProp, foReduceQuantCut, rwHeight, rwCast_height, hInvH]
    omega
  · simp only [foReduceAllExCutProp, foReduceQuantCut, rwCutRank, rwCast_cutRank, nnfComplexity_substNNF, hInvR]
    omega
  · simp only [foReduceAllExCutProp, foReduceQuantCut, rwCutRank, rwCast_cutRank, nnfComplexity, nnfComplexity_substNNF, hInvR]
    omega


/-! =========================================================================
    PART 5. CONCRETE KERNEL-CHECKED HERBRAND & QUANTIFIER-CUT WITNESSES
    ========================================================================= -/

/-- Witness 1: Cut-free pure-FOL proof of `[∃ v0, v0 = 0 ∨ v0 = S(0)]`! -/
def sampleExOrProof : RWProof [.ex 0 (.or (.eq (.var 0) .zero) (.eq (.var 0) (.succ .zero)))] :=
  .exNum [] 0 (.or (.eq (.var 0) .zero) (.eq (.var 0) (.succ .zero))) .zero rfl
    (.or0 [] (.eq .zero .zero) (.eq .zero (.succ .zero)) (.reflex [] .zero))

theorem sampleHerbrandExOr_verified :
    let φ := NNFForm.or (.eq (.var 0) .zero) (.eq (.var 0) (.succ .zero))
    let ts := herbrandTerms (φ := φ) rfl sampleExOrProof trivial
    ts = [.zero] ∧
    ts.length = 1 ∧
    ts.length ≤ rwNodes sampleExOrProof ∧
    maxTermSize ts = 1 ∧
    maxTermLen ts ≤ rwLen sampleExOrProof ∧
    maxTermVal (fun _ => 0) ts = 0 := by
  have h := herbrand_witness_extraction (Δ := []) rfl (fun _ h => by cases h) sampleExOrProof trivial
  exact ⟨rfl, rfl, h.2.2.2.2.2.1, rfl, h.2.2.2.2.2.2.2, rfl⟩

/-- Witness 2: Cut-free pure-FOL proof of `[∃ v0, v0 + 0 = v0]` via PA `.addzero`! -/
def sampleExAddZeroProof : RWProof [.ex 0 (.eq (.add (.var 0) .zero) (.var 0))] :=
  .exNum [] 0 (.eq (.add (.var 0) .zero) (.var 0)) (.var 0) rfl (.addzero [] 0)

theorem sampleHerbrandAddZero_verified :
    let φ := NNFForm.eq (.add (.var 0) .zero) (.var 0)
    let ts := herbrandTerms (φ := φ) rfl sampleExAddZeroProof trivial
    ts = [.var 0] ∧
    ts.length = 1 ∧
    ts.length ≤ rwNodes sampleExAddZeroProof ∧
    maxTermSize ts = 1 ∧
    maxTermLen ts ≤ rwLen sampleExAddZeroProof := by
  have h := herbrand_witness_extraction (Δ := []) rfl (fun _ h => by cases h) sampleExAddZeroProof trivial
  exact ⟨rfl, rfl, h.2.2.2.2.2.1, rfl, h.2.2.2.2.2.2.2⟩

/-- Witness 3: Cut-free 2-witness branching proof of `[∃ v0, v0 = 0 ∨ v0 = S(0)]`
    combining witness `0` and witness `S(0)` in a conjunctive branch (`ts = [.zero, .succ .zero]`)! -/
def sampleExTwoWitnessProof :
    RWProof [.ex 0 (.or (.eq (.var 0) .zero) (.eq (.var 0) (.succ .zero))),
             .and (.eq .zero .zero) (.eq (.succ .zero) (.succ .zero))] :=
  let φ := NNFForm.or (.eq (.var 0) .zero) (.eq (.var 0) (.succ .zero))
  let pLeft : RWProof [.eq .zero .zero, .ex 0 φ] :=
    .wk (fun f hf => by simp at hf ⊢; exact Or.inr hf)
      (.exNum [] 0 φ .zero rfl (.or0 [] (.eq .zero .zero) (.eq .zero (.succ .zero)) (.reflex [] .zero)))
  let pRight : RWProof [.eq (.succ .zero) (.succ .zero), .ex 0 φ] :=
    .wk (fun f hf => by simp at hf ⊢; exact Or.inr hf)
      (.exNum [] 0 φ (.succ .zero) rfl
        (.or1 [] (.eq (.succ .zero) .zero) (.eq (.succ .zero) (.succ .zero)) (.reflex [] (.succ .zero))))
  .wk (fun f hf => by simp at hf ⊢; exact hf.symm)
    (.and [.ex 0 φ] (.eq .zero .zero) (.eq (.succ .zero) (.succ .zero)) pLeft pRight)

theorem sampleHerbrandTwoWitness_verified :
    let φ := NNFForm.or (.eq (.var 0) .zero) (.eq (.var 0) (.succ .zero))
    let side := [NNFForm.and (.eq .zero .zero) (.eq (.succ .zero) (.succ .zero))]
    let res := herbrandExtract (x := 0) (φ := φ) (Δ := side) rfl
      (fun g hg => by simp only [side, List.mem_singleton] at hg; subst hg; rfl)
      sampleExTwoWitnessProof ⟨trivial, trivial⟩
    res.terms = [.zero, .succ .zero] ∧
    res.terms.length = 2 ∧
    res.terms.length ≤ rwNodes sampleExTwoWitnessProof ∧
    maxTermVal (fun _ => 0) res.terms = 1 ∧
    rwCutRank res.proof = 0 ∧
    checkDomain res.proof := by
  let φ := NNFForm.or (.eq (.var 0) .zero) (.eq (.var 0) (.succ .zero))
  let side := [NNFForm.and (.eq .zero .zero) (.eq (.succ .zero) (.succ .zero))]
  have h := herbrand_witness_extraction (x := 0) (φ := φ) (Δ := side) rfl
    (fun g hg => by simp only [side, List.mem_singleton] at hg; subst hg; rfl)
    sampleExTwoWitnessProof ⟨trivial, trivial⟩
  exact ⟨rfl, rfl, h.2.2.2.2.2.1, rfl, h.2.1, h.2.2.2.2.1⟩

/-- Witness 4: Principal `allNum`/`exNum` quantifier cut on `.all 0 (.eq (.var 0) (.var 0))`
    reduced by `foReduceAllExCutProp`: `rwCutRank` strictly drops `2 → 1` and `rwHeight`
    strictly drops `3 → 2`, preserving `checkDomain` and `rwBICount = 0`! -/
theorem sampleQuantCut_verified :
    let body : NNFForm := .eq (.var 0) (.var 0)
    let side : List NNFForm := [.eq .zero .zero]
    let pBody : RWProof (substNNF 0 (.var 1) body :: side) := .reflex side (.var 1)
    let pInst : RWProof (substNNF 0 .zero (dualNNF body) :: side) :=
      .wk (fun f hf => by
        simp only [body, side, substNNF, substTerm, dualNNF, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        exact hf.symm) (.ax1 [] (.eq .zero .zero) rfl)
    let pAll : RWProof (.all 0 body :: side) :=
      .allNum side 0 body 1 rfl
        (fun q hq => by simp only [side, List.mem_singleton] at hq; subst hq; simp [freeVarsNNF, termVars])
        (by simp [body, freeVarsNNF, termVars]) pBody
    let pEx : RWProof (dualNNF (.all 0 body) :: side) :=
      .exNum side 0 (dualNNF body) .zero rfl pInst
    let unreduced : RWProof side := .cut side (.all 0 body) pAll pEx
    let reduced : RWProof side :=
      foReduceAllExCutProp (side := side) (x := 0) (eigen := 1) (body := body) .zero rfl
        (fun q hq => by simp only [side, List.mem_singleton] at hq; subst hq; simp [freeVarsNNF, termVars])
        (by simp [body, freeVarsNNF, termVars]) pBody
        (fun f hf => by
          simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl <;> rfl)
        pInst
    checkDomain reduced ∧
    rwCutRank unreduced = 2 ∧
    rwCutRank reduced = 1 ∧
    rwCutRank reduced < rwCutRank unreduced ∧
    rwHeight unreduced = 3 ∧
    rwHeight reduced = 2 ∧
    rwBICount reduced = 0 := by
  have hpBody : rwIsPropositional (RWProof.reflex [.eq .zero .zero] (.var 1)) := by
    intro f hf; simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl <;> rfl
  have hcdInst : checkDomain (RWProof.wk (Δ := [.neq .zero .zero, .eq .zero .zero])
      (fun f hf => by simp at hf ⊢; exact hf.symm) (.ax1 [] (.eq .zero .zero) rfl)) :=
    ⟨noShadowSeq_pair rfl rfl, noShadowSeq_pair rfl rfl⟩
  have hspec := foReduceAllExCutProp_spec (side := [.eq .zero .zero]) (x := 0) (eigen := 1)
    (body := .eq (.var 0) (.var 0)) .zero rfl rfl
    (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; simp [freeVarsNNF, termVars])
    (by simp [freeVarsNNF, termVars]) rfl
    (.reflex [.eq .zero .zero] (.var 1)) hpBody
    (.wk (fun f hf => by simp at hf ⊢; exact hf.symm) (.ax1 [] (.eq .zero .zero) rfl)) hcdInst
    (by simp [rwCutRank, nnfComplexity]) (by simp [rwCutRank, nnfComplexity])
  exact ⟨hspec.1, rfl, rfl, hspec.2.2.2.2, rfl, rfl, hspec.2.1⟩

end ProtocolC.FirstOrderHerbrandWitnessRW
