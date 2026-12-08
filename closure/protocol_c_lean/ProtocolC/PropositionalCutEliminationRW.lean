/-
  Protocol C — Agent PC-PROP-CUT-ELIM: Complete Constructive Propositional
  Cut Elimination on the Quantifier-Free Fragment of `TargetCalculus.RWProof`.

  Pure constructive Lean 4 (`Init` + `ProtocolC.OneSidedTaitInversionAndContraction`
  ONLY — ZERO Mathlib, ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms,
  100% constructive `#print axioms ⊆ {propext, Quot.sound}`):
    1. Structural Propositional Fragment (`isPropNNF`, `rwIsPropositional`) on
       `TargetCalculus.RWProof` (`ax1`, `reflex`, `or0`, `or1`, `and`, `wk`, `cut`),
       proving duality symmetry, closure under `rwSubsetWeakening`, `rwPermute`,
       and `rwContract`, plus `rwIsPropositional → checkDomain ∧ rwBICount = 0`.
    2. Height-Preserving, Cut-Rank-Preserving Deep Structural Inversion
       (`propInvertAndL`, `propInvertAndR`, `propInvertOr`) introducing ZERO new cuts
       and preserving `rwHeight ≤ rwHeight p` and `rwCutRank ≤ rwCutRank p`.
    3. Complete Single-Rank Cut Reduction (`propElimTopCut`, `propLowerCutRank`)
       handling BOTH atomic cuts (`k = 0`, via negative-literal cut elimination with
       `rwHeight ≤ rwHeight p1 + rwHeight p2`) and compound propositional cuts
       (`k ≥ 1`, via deep inversion + 2-cut reduction with
       `rwHeight ≤ max (rwHeight p1) (rwHeight p2) + 2`), uniformly satisfying
       `rwHeight (propLowerCutRank k p) ≤ 2 ^ (rwHeight p)`.
    4. Full Propositional Cut-Elimination Theorem (`propElimAllCuts`):
       for EVERY propositional `RWProof p` of `Γ`, constructs an actual literal
       cut-free `TargetCalculus.RWProof q` of `Γ` with:
         - `rwIsPropositional q`
         - `rwCutRank q = 0` (`rwIsCutFree q`)
         - `rwCutCount q = 0`
         - `rwBICount q = 0`
         - `checkDomain q`
         - `rwHeight q ≤ elimAllCuts (rwHeight p) (rwCutRank p)` (exact Gentzen–Tait
           `CutEliminationComplexity` tower bound!).
    5. Concrete kernel-checked multi-cut propositional `RWProof` witnesses (rank `3`
       and rank `2` nested `and`/`or` cuts) reduced by `propElimAllCuts` to literal
       cut-free proofs with `rwCutRank = 0`, `rwCutCount = 0`, `rwBICount = 0`,
       and `checkDomain` verified inside the Lean 4 kernel!
-/

import ProtocolC.OneSidedTaitInversionAndContraction

namespace ProtocolC.PropositionalCutEliminationRW

open ProtocolC.TargetCalculus
open ProtocolC.ATR0Calibration
open ProtocolC.NaturalOrderBarInductionSoundness
open ProtocolC.CutRankAndSubformulaComplexity
open ProtocolC.OneSidedTaitInversionAndContraction
open ProtocolC.CutEliminationComplexity

/-! =========================================================================
    PART 1. STRUCTURAL PROPOSITIONAL FRAGMENT (`isPropNNF`, `rwIsPropositional`)
    ========================================================================= -/

/-- Quantifier-free (propositional) `NNFForm` predicate (`eq`, `neq`, `mem`, `nmem`, `and`, `or`). -/
abbrev isPropNNF : NNFForm → Bool := isQuantFreeNNF

/-- Exact duality symmetry for `isPropNNF`: `isPropNNF (dualNNF φ) = isPropNNF φ`. -/
theorem isPropNNF_dual (φ : NNFForm) : isPropNNF (dualNNF φ) = isPropNNF φ := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ _ => rfl
  | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 => simp only [dualNNF, isPropNNF, isQuantFreeNNF, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [dualNNF, isPropNNF, isQuantFreeNNF, ih1, ih2]
  | all _ _ _ => rfl
  | ex _ _ _ => rfl
  | allSet _ _ _ => rfl
  | exSet _ _ _ => rfl

/-- Exact duality involution on `NNFForm`: `dualNNF (dualNNF φ) = φ`. -/
theorem dualNNF_invol (φ : NNFForm) : dualNNF (dualNNF φ) = φ := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ _ => rfl
  | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 => simp only [dualNNF, ih1, ih2]
  | or f1 f2 ih1 ih2 => simp only [dualNNF, ih1, ih2]
  | all _ f ih => simp only [dualNNF, ih]
  | ex _ f ih => simp only [dualNNF, ih]
  | allSet _ f ih => simp only [dualNNF, ih]
  | exSet _ f ih => simp only [dualNNF, ih]

/-- Structural propositional fragment of `TargetCalculus.RWProof`:
    allows `ax1`, `reflex`, `or0`, `or1`, `and`, `wk`, and `cut` exclusively on
    `isPropNNF` formulas. -/
def rwIsPropositional : {Γ : List NNFForm} → RWProof Γ → Prop
  | _, .ax1 side atom _ => ∀ f ∈ atom :: dualNNF atom :: side, isPropNNF f = true
  | _, .reflex side t => ∀ f ∈ .eq t t :: side, isPropNNF f = true
  | _, .or0 side a b p =>
      (∀ f ∈ .or a b :: side, isPropNNF f = true) ∧ rwIsPropositional p
  | _, .or1 side a b p =>
      (∀ f ∈ .or a b :: side, isPropNNF f = true) ∧ rwIsPropositional p
  | _, .and side a b p1 p2 =>
      (∀ f ∈ .and a b :: side, isPropNNF f = true) ∧
      rwIsPropositional p1 ∧ rwIsPropositional p2
  | _, .cut side f p1 p2 =>
      isPropNNF f = true ∧ (∀ g ∈ side, isPropNNF g = true) ∧
      rwIsPropositional p1 ∧ rwIsPropositional p2
  | _, .wk (Δ := Δ) _ p =>
      (∀ g ∈ Δ, isPropNNF g = true) ∧ rwIsPropositional p
  | _, _ => False

/-- Every propositional `RWProof` has an `isPropNNF` conclusion sequent. -/
theorem rwIsPropositional_conclusion {Γ : List NNFForm} {p : RWProof Γ}
    (hp : rwIsPropositional p) : ∀ f ∈ Γ, isPropNNF f = true := by
  cases p with
  | ax1 _ _ _ => exact hp
  | reflex _ _ => exact hp
  | or0 _ _ _ _ => exact hp.1
  | or1 _ _ _ _ => exact hp.1
  | and _ _ _ _ _ => exact hp.1
  | cut _ _ _ _ => exact hp.2.1
  | wk _ _ => exact hp.1
  | _ => exact False.elim hp

/-- Closure of `rwIsPropositional` under `rwSubsetWeakening`. -/
theorem rwIsPropositional_subsetWeakening {Γ Δ : List NNFForm}
    (hsub : ∀ f ∈ Γ, f ∈ Δ) {p : RWProof Γ}
    (hΔ : ∀ g ∈ Δ, isPropNNF g = true) (hp : rwIsPropositional p) :
    rwIsPropositional (rwSubsetWeakening hsub p) :=
  ⟨hΔ, hp⟩

/-- Unconditional closure of `rwIsPropositional` under `rwPermute`. -/
theorem rwIsPropositional_permute {Γ Δ : List NNFForm}
    (heqv : ∀ f, f ∈ Γ ↔ f ∈ Δ) {p : RWProof Γ} (hp : rwIsPropositional p) :
    rwIsPropositional (rwPermute heqv p) :=
  ⟨fun g hg => rwIsPropositional_conclusion hp g ((heqv g).mpr hg), hp⟩

/-- Unconditional closure of `rwIsPropositional` under `rwContract`. -/
theorem rwIsPropositional_contract {φ : NNFForm} {Γ : List NNFForm}
    {p : RWProof (φ :: φ :: Γ)} (hp : rwIsPropositional p) :
    rwIsPropositional (rwContract p) :=
  ⟨fun g hg => rwIsPropositional_conclusion hp g (List.mem_cons_of_mem φ hg), hp⟩

/-- Every `isPropNNF` sequent satisfies `noShadowSeq`. -/
theorem noShadowSeq_of_propSeq {Γ : List NNFForm} (h : ∀ f ∈ Γ, isPropNNF f = true) :
    noShadowSeq Γ :=
  fun f hf => isQuantFreeNNF_noShadow f (h f hf)

/-- Every propositional `RWProof` automatically satisfies `checkDomain`! -/
theorem rwIsPropositional_implies_checkDomain {Γ : List NNFForm} {p : RWProof Γ}
    (hp : rwIsPropositional p) : checkDomain p := by
  induction p with
  | ax1 _ _ _ => exact noShadowSeq_of_propSeq hp
  | reflex _ _ => exact noShadowSeq_of_propSeq hp
  | or0 _ _ _ _ ih => exact ⟨noShadowSeq_of_propSeq hp.1, ih hp.2⟩
  | or1 _ _ _ _ ih => exact ⟨noShadowSeq_of_propSeq hp.1, ih hp.2⟩
  | and _ _ _ _ _ ih1 ih2 =>
      exact ⟨noShadowSeq_of_propSeq hp.1, ih1 hp.2.1, ih2 hp.2.2⟩
  | cut _ _ _ _ ih1 ih2 =>
      exact ⟨noShadowSeq_of_propSeq hp.2.1, ih1 hp.2.2.1, ih2 hp.2.2.2⟩
  | wk _ _ ih => exact ⟨noShadowSeq_of_propSeq hp.1, ih hp.2⟩
  | _ => exact False.elim hp

/-- Every propositional `RWProof` automatically has zero BI inferences (`rwBICount p = 0`)! -/
theorem rwIsPropositional_implies_biCount_zero {Γ : List NNFForm} {p : RWProof Γ}
    (hp : rwIsPropositional p) : rwBICount p = 0 := by
  induction p with
  | ax1 _ _ _ => rfl
  | reflex _ _ => rfl
  | or0 _ _ _ _ ih => exact ih hp.2
  | or1 _ _ _ _ ih => exact ih hp.2
  | and _ _ _ _ _ ih1 ih2 =>
      simp only [rwBICount, ih1 hp.2.1, ih2 hp.2.2]
  | cut _ _ _ _ ih1 ih2 =>
      simp only [rwBICount, ih1 hp.2.2.1, ih2 hp.2.2.2]
  | wk _ _ ih => exact ih hp.2
  | _ => exact False.elim hp

/-- Every propositional `RWProof` lies inside `rwIsACA0`. -/
theorem rwIsPropositional_implies_isACA0 {Γ : List NNFForm} {p : RWProof Γ}
    (hp : rwIsPropositional p) : rwIsACA0 p :=
  ⟨rwIsPropositional_implies_biCount_zero hp, rwIsPropositional_implies_checkDomain hp⟩

/-- Every `RWProof` has positive derivation height (`1 ≤ rwHeight p`). -/
theorem rwHeight_pos {Γ : List NNFForm} (p : RWProof Γ) : 1 ≤ rwHeight p := by
  induction p with
  | wk _ _ ih => exact ih
  | _ => simp only [rwHeight]; omega

/-- Bundled propositional `RWProof` carrying exact cut-rank and derivation-height bounds. -/
structure PropBound (Γ : List NNFForm) (maxRank maxHeight : Nat) where
  proof : RWProof Γ
  isProp : rwIsPropositional proof
  rank_le : rwCutRank proof ≤ maxRank
  height_le : rwHeight proof ≤ maxHeight

private theorem propSeq_cons {f : NNFForm} {Δ : List NNFForm}
    (hf : isPropNNF f = true) (hΔ : ∀ g ∈ Δ, isPropNNF g = true) :
    ∀ g ∈ f :: Δ, isPropNNF g = true := by
  intro g hg
  cases hg with
  | head => exact hf
  | tail _ htail => exact hΔ g htail

private def PropBound.weakenBounds {Γ : List NNFForm} {r1 r2 h1 h2 : Nat}
    (b : PropBound Γ r1 h1) (hr : r1 ≤ r2) (hh : h1 ≤ h2) : PropBound Γ r2 h2 where
  proof := b.proof
  isProp := b.isProp
  rank_le := Nat.le_trans b.rank_le hr
  height_le := Nat.le_trans b.height_le hh

private def PropBound.cast {Γ Δ : List NNFForm} {r h : Nat}
    (heq : Γ = Δ) (b : PropBound Γ r h) : PropBound Δ r h :=
  heq ▸ b

private def PropBound.wk {Γ Δ : List NNFForm} {r h : Nat}
    (hsub : ∀ f ∈ Γ, f ∈ Δ) (hΔ : ∀ g ∈ Δ, isPropNNF g = true)
    (b : PropBound Γ r h) : PropBound Δ r h where
  proof := .wk hsub b.proof
  isProp := ⟨hΔ, b.isProp⟩
  rank_le := b.rank_le
  height_le := b.height_le

private def PropBound.ax1 {atom : NNFForm} (hatom : isAtomNNF atom = true)
    (h1 : isPropNNF atom = true) (h2 : isPropNNF (dualNNF atom) = true) :
    PropBound [atom, dualNNF atom] 0 1 where
  proof := .ax1 [] atom hatom
  isProp := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact h1
    · exact h2
  rank_le := Nat.le_refl 0
  height_le := Nat.le_refl 1

private def PropBound.reflex (t : Term) : PropBound [.eq t t] 0 1 where
  proof := .reflex [] t
  isProp := by intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl
  rank_le := Nat.le_refl 0
  height_le := Nat.le_refl 1

private def PropBound.or0 {side : List NNFForm} {a b : NNFForm} {r h : Nat}
    (hor : isPropNNF (.or a b) = true) (hside : ∀ g ∈ side, isPropNNF g = true)
    (b1 : PropBound (a :: side) r h) : PropBound (.or a b :: side) r (h + 1) where
  proof := .or0 side a b b1.proof
  isProp := ⟨propSeq_cons hor hside, b1.isProp⟩
  rank_le := b1.rank_le
  height_le := Nat.succ_le_succ b1.height_le

private def PropBound.or1 {side : List NNFForm} {a b : NNFForm} {r h : Nat}
    (hor : isPropNNF (.or a b) = true) (hside : ∀ g ∈ side, isPropNNF g = true)
    (b2 : PropBound (b :: side) r h) : PropBound (.or a b :: side) r (h + 1) where
  proof := .or1 side a b b2.proof
  isProp := ⟨propSeq_cons hor hside, b2.isProp⟩
  rank_le := b2.rank_le
  height_le := Nat.succ_le_succ b2.height_le

private def PropBound.and {side : List NNFForm} {a b : NNFForm} {r1 r2 h1 h2 : Nat}
    (hand : isPropNNF (.and a b) = true) (hside : ∀ g ∈ side, isPropNNF g = true)
    (b1 : PropBound (a :: side) r1 h1) (b2 : PropBound (b :: side) r2 h2) :
    PropBound (.and a b :: side) (max r1 r2) (max h1 h2 + 1) where
  proof := .and side a b b1.proof b2.proof
  isProp := ⟨propSeq_cons hand hside, b1.isProp, b2.isProp⟩
  rank_le := by
    simp only [rwCutRank]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans b1.rank_le (Nat.le_max_left _ _),
       Nat.le_trans b2.rank_le (Nat.le_max_right _ _)⟩
  height_le := by
    simp only [rwHeight]
    exact Nat.succ_le_succ
      (Nat.max_le.mpr
        ⟨Nat.le_trans b1.height_le (Nat.le_max_left _ _),
         Nat.le_trans b2.height_le (Nat.le_max_right _ _)⟩)

private def PropBound.cut {side : List NNFForm} {f : NNFForm} {r1 r2 h1 h2 : Nat}
    (hf : isPropNNF f = true) (hside : ∀ g ∈ side, isPropNNF g = true)
    (b1 : PropBound (f :: side) r1 h1) (b2 : PropBound (dualNNF f :: side) r2 h2) :
    PropBound side (max (nnfComplexity f + 1) (max r1 r2)) (max h1 h2 + 1) where
  proof := .cut side f b1.proof b2.proof
  isProp := ⟨hf, hside, b1.isProp, b2.isProp⟩
  rank_le := by
    simp only [rwCutRank]
    exact Nat.max_le.mpr
      ⟨Nat.le_max_left _ _,
       Nat.le_trans
         (Nat.max_le.mpr
           ⟨Nat.le_trans b1.rank_le (Nat.le_max_left _ _),
            Nat.le_trans b2.rank_le (Nat.le_max_right _ _)⟩)
         (Nat.le_max_right _ _)⟩
  height_le := by
    simp only [rwHeight]
    exact Nat.succ_le_succ
      (Nat.max_le.mpr
        ⟨Nat.le_trans b1.height_le (Nat.le_max_left _ _),
         Nat.le_trans b2.height_le (Nat.le_max_right _ _)⟩)


/-! =========================================================================
    PART 2. HEIGHT-PRESERVING, CUT-RANK-PRESERVING DEEP STRUCTURAL INVERSION
            (`propInvertAndL`, `propInvertAndR`, `propInvertOr`)
    ========================================================================= -/

/-- Deep structural left conjunctive inversion (generalized to `Γ ⊆ .and A B :: Δ`):
    introduces ZERO new cuts and preserves both `rwCutRank` and `rwHeight`! -/
def propInvertAndLAux (A B : NNFForm) (hA : isPropNNF A = true) :
    {Γ : List NNFForm} → (p : RWProof Γ) → rwIsPropositional p →
    (Δ : List NNFForm) → (∀ g ∈ Δ, isPropNNF g = true) →
    (∀ f ∈ Γ, f = .and A B ∨ f ∈ Δ) →
    PropBound (A :: Δ) (rwCutRank p) (rwHeight p)
  | _, .ax1 _ atom hatom, _, Δ, hΔ, hsub =>
      have hatom_ne : atom ≠ .and A B := by
        cases atom <;> simp [isAtomNNF] at hatom <;> intro h <;> cases h
      have hdual_ne : dualNNF atom ≠ .and A B := by
        cases atom <;> simp [isAtomNNF] at hatom <;> simp [dualNNF]
      have h1 : atom ∈ Δ := by
        rcases hsub atom (by simp) with heq | hmem
        · exact False.elim (hatom_ne heq)
        · exact hmem
      have h2 : dualNNF atom ∈ Δ := by
        rcases hsub (dualNNF atom) (by simp) with heq | hmem
        · exact False.elim (hdual_ne heq)
        · exact hmem
      (PropBound.ax1 hatom (hΔ atom h1) (hΔ (dualNNF atom) h2)).wk
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact List.mem_cons_of_mem A h1
          · exact List.mem_cons_of_mem A h2)
        (propSeq_cons hA hΔ)
  | _, .reflex _ t, _, Δ, hΔ, hsub =>
      have h1 : .eq t t ∈ Δ := by
        rcases hsub (.eq t t) (by simp) with heq | hmem
        · cases heq
        · exact hmem
      (PropBound.reflex t).wk
        (fun f hf => by
          simp only [List.mem_singleton] at hf; subst hf
          exact List.mem_cons_of_mem A h1)
        (propSeq_cons hA hΔ)
  | _, .or0 side a b p1, hp, Δ, hΔ, hsub =>
      have hor_mem : .or a b ∈ Δ := by
        rcases hsub (.or a b) (by simp) with heq | hmem
        · cases heq
        · exact hmem
      have hor_prop : isPropNNF (.or a b) = true := hΔ _ hor_mem
      have ha_prop : isPropNNF a = true := by simp [isPropNNF, isQuantFreeNNF] at hor_prop; exact hor_prop.1
      have hprem : ∀ f ∈ a :: side, f = .and A B ∨ f ∈ a :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem a hmem)
      let b1 := (propInvertAndLAux A B hA p1 hp.2 (a :: Δ) (propSeq_cons ha_prop hΔ) hprem).wk
        (Δ := a :: A :: Δ)
        (fun f hf => by
          simp only [List.mem_cons] at hf ⊢
          rcases hf with rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htail))
        (propSeq_cons ha_prop (propSeq_cons hA hΔ))
      (PropBound.or0 hor_prop (propSeq_cons hA hΔ) b1).wk
        (fun f hf => by
          cases hf with
          | head => exact List.mem_cons_of_mem A hor_mem
          | tail _ htail => exact htail)
        (propSeq_cons hA hΔ)
  | _, .or1 side a b p2, hp, Δ, hΔ, hsub =>
      have hor_mem : .or a b ∈ Δ := by
        rcases hsub (.or a b) (by simp) with heq | hmem
        · cases heq
        · exact hmem
      have hor_prop : isPropNNF (.or a b) = true := hΔ _ hor_mem
      have hb_prop : isPropNNF b = true := by simp [isPropNNF, isQuantFreeNNF] at hor_prop; exact hor_prop.2
      have hprem : ∀ f ∈ b :: side, f = .and A B ∨ f ∈ b :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem b hmem)
      let b2 := (propInvertAndLAux A B hA p2 hp.2 (b :: Δ) (propSeq_cons hb_prop hΔ) hprem).wk
        (Δ := b :: A :: Δ)
        (fun f hf => by
          simp only [List.mem_cons] at hf ⊢
          rcases hf with rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htail))
        (propSeq_cons hb_prop (propSeq_cons hA hΔ))
      (PropBound.or1 hor_prop (propSeq_cons hA hΔ) b2).wk
        (fun f hf => by
          cases hf with
          | head => exact List.mem_cons_of_mem A hor_mem
          | tail _ htail => exact htail)
        (propSeq_cons hA hΔ)
  | _, .and side a b p1 p2, hp, Δ, hΔ, hsub =>
      if hEq : a = A ∧ b = B then
        have hprem1 : ∀ f ∈ a :: side, f = .and A B ∨ f ∈ A :: Δ := by
          intro f hf
          cases hf with
          | head => exact Or.inr (by simp [hEq.1])
          | tail _ htail =>
              rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
              · exact Or.inl heq
              · exact Or.inr (List.mem_cons_of_mem A hmem)
        let b1 := (propInvertAndLAux A B hA p1 hp.2.1 (A :: Δ) (propSeq_cons hA hΔ) hprem1).wk
          (Δ := A :: Δ)
          (fun f hf => by
            simp only [List.mem_cons] at hf ⊢
            rcases hf with rfl | rfl | htail
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr htail)
          (propSeq_cons hA hΔ)
        b1.weakenBounds
          (by simp only [rwCutRank]; exact Nat.le_max_left _ _)
          (by simp only [rwHeight]; exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _))
      else
        have hand_mem : .and a b ∈ Δ := by
          rcases hsub (.and a b) (by simp) with heq | hmem
          · injection heq with ha hb
            exact False.elim (hEq ⟨ha, hb⟩)
          · exact hmem
        have hand_prop : isPropNNF (.and a b) = true := hΔ _ hand_mem
        have ha_prop : isPropNNF a = true := by simp [isPropNNF, isQuantFreeNNF] at hand_prop; exact hand_prop.1
        have hb_prop : isPropNNF b = true := by simp [isPropNNF, isQuantFreeNNF] at hand_prop; exact hand_prop.2
        have hprem1 : ∀ f ∈ a :: side, f = .and A B ∨ f ∈ a :: Δ := by
          intro f hf
          cases hf with
          | head => exact Or.inr (by simp)
          | tail _ htail =>
              rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
              · exact Or.inl heq
              · exact Or.inr (List.mem_cons_of_mem a hmem)
        have hprem2 : ∀ f ∈ b :: side, f = .and A B ∨ f ∈ b :: Δ := by
          intro f hf
          cases hf with
          | head => exact Or.inr (by simp)
          | tail _ htail =>
              rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
              · exact Or.inl heq
              · exact Or.inr (List.mem_cons_of_mem b hmem)
        let b1 := (propInvertAndLAux A B hA p1 hp.2.1 (a :: Δ) (propSeq_cons ha_prop hΔ) hprem1).wk
          (Δ := a :: A :: Δ)
          (fun f hf => by
            simp only [List.mem_cons] at hf ⊢
            rcases hf with rfl | rfl | htail
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htail))
          (propSeq_cons ha_prop (propSeq_cons hA hΔ))
        let b2 := (propInvertAndLAux A B hA p2 hp.2.2 (b :: Δ) (propSeq_cons hb_prop hΔ) hprem2).wk
          (Δ := b :: A :: Δ)
          (fun f hf => by
            simp only [List.mem_cons] at hf ⊢
            rcases hf with rfl | rfl | htail
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htail))
          (propSeq_cons hb_prop (propSeq_cons hA hΔ))
        (PropBound.and hand_prop (propSeq_cons hA hΔ) b1 b2).wk
          (fun f hf => by
            cases hf with
            | head => exact List.mem_cons_of_mem A hand_mem
            | tail _ htail => exact htail)
          (propSeq_cons hA hΔ)
  | _, .cut side f p1 p2, hp, Δ, hΔ, hsub =>
      have hf_prop : isPropNNF f = true := hp.1
      have hdf_prop : isPropNNF (dualNNF f) = true := by rw [isPropNNF_dual]; exact hf_prop
      have hprem1 : ∀ g ∈ f :: side, g = .and A B ∨ g ∈ f :: Δ := by
        intro g hg
        cases hg with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub g htail with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem f hmem)
      have hprem2 : ∀ g ∈ dualNNF f :: side, g = .and A B ∨ g ∈ dualNNF f :: Δ := by
        intro g hg
        cases hg with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub g htail with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem (dualNNF f) hmem)
      let b1 := (propInvertAndLAux A B hA p1 hp.2.2.1 (f :: Δ) (propSeq_cons hf_prop hΔ) hprem1).wk
        (Δ := f :: A :: Δ)
        (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htail))
        (propSeq_cons hf_prop (propSeq_cons hA hΔ))
      let b2 := (propInvertAndLAux A B hA p2 hp.2.2.2 (dualNNF f :: Δ) (propSeq_cons hdf_prop hΔ) hprem2).wk
        (Δ := dualNNF f :: A :: Δ)
        (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htail))
        (propSeq_cons hdf_prop (propSeq_cons hA hΔ))
      PropBound.cut hf_prop (propSeq_cons hA hΔ) b1 b2
  | _, .wk hsub' p1, hp, Δ, hΔ, hsub =>
      propInvertAndLAux A B hA p1 hp.2 Δ hΔ (fun f hf => hsub f (hsub' f hf))
  | _, .ax2Subst _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .ia _ _ _, hp, _, _, _ => False.elim hp
  | _, .ca _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .addzero _ _, hp, _, _, _ => False.elim hp
  | _, .addsucc _ _ _, hp, _, _, _ => False.elim hp
  | _, .mulzero _ _, hp, _, _, _ => False.elim hp
  | _, .mulsucc _ _ _, hp, _, _, _ => False.elim hp
  | _, .succinj _ _ _, hp, _, _, _ => False.elim hp
  | _, .succnonzero _ _, hp, _, _, _ => False.elim hp
  | _, .allNum _ _ _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .allSet _ _ _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .exNum _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .exSet _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, hp, _, _, _ =>
      False.elim hp

/-- Deep structural right conjunctive inversion (generalized to `Γ ⊆ .and A B :: Δ`). -/
def propInvertAndRAux (A B : NNFForm) (hB : isPropNNF B = true) :
    {Γ : List NNFForm} → (p : RWProof Γ) → rwIsPropositional p →
    (Δ : List NNFForm) → (∀ g ∈ Δ, isPropNNF g = true) →
    (∀ f ∈ Γ, f = .and A B ∨ f ∈ Δ) →
    PropBound (B :: Δ) (rwCutRank p) (rwHeight p)
  | _, .ax1 _ atom hatom, _, Δ, hΔ, hsub =>
      have hatom_ne : atom ≠ .and A B := by
        cases atom <;> simp [isAtomNNF] at hatom <;> intro h <;> cases h
      have hdual_ne : dualNNF atom ≠ .and A B := by
        cases atom <;> simp [isAtomNNF] at hatom <;> simp [dualNNF]
      have h1 : atom ∈ Δ := by
        rcases hsub atom (by simp) with heq | hmem
        · exact False.elim (hatom_ne heq)
        · exact hmem
      have h2 : dualNNF atom ∈ Δ := by
        rcases hsub (dualNNF atom) (by simp) with heq | hmem
        · exact False.elim (hdual_ne heq)
        · exact hmem
      (PropBound.ax1 hatom (hΔ atom h1) (hΔ (dualNNF atom) h2)).wk
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact List.mem_cons_of_mem B h1
          · exact List.mem_cons_of_mem B h2)
        (propSeq_cons hB hΔ)
  | _, .reflex _ t, _, Δ, hΔ, hsub =>
      have h1 : .eq t t ∈ Δ := by
        rcases hsub (.eq t t) (by simp) with heq | hmem
        · cases heq
        · exact hmem
      (PropBound.reflex t).wk
        (fun f hf => by
          simp only [List.mem_singleton] at hf; subst hf
          exact List.mem_cons_of_mem B h1)
        (propSeq_cons hB hΔ)
  | _, .or0 side a b p1, hp, Δ, hΔ, hsub =>
      have hor_mem : .or a b ∈ Δ := by
        rcases hsub (.or a b) (by simp) with heq | hmem
        · cases heq
        · exact hmem
      have hor_prop : isPropNNF (.or a b) = true := hΔ _ hor_mem
      have ha_prop : isPropNNF a = true := by simp [isPropNNF, isQuantFreeNNF] at hor_prop; exact hor_prop.1
      have hprem : ∀ f ∈ a :: side, f = .and A B ∨ f ∈ a :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem a hmem)
      let b1 := (propInvertAndRAux A B hB p1 hp.2 (a :: Δ) (propSeq_cons ha_prop hΔ) hprem).wk
        (Δ := a :: B :: Δ)
        (fun f hf => by
          simp only [List.mem_cons] at hf ⊢
          rcases hf with rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htail))
        (propSeq_cons ha_prop (propSeq_cons hB hΔ))
      (PropBound.or0 hor_prop (propSeq_cons hB hΔ) b1).wk
        (fun f hf => by
          cases hf with
          | head => exact List.mem_cons_of_mem B hor_mem
          | tail _ htail => exact htail)
        (propSeq_cons hB hΔ)
  | _, .or1 side a b p2, hp, Δ, hΔ, hsub =>
      have hor_mem : .or a b ∈ Δ := by
        rcases hsub (.or a b) (by simp) with heq | hmem
        · cases heq
        · exact hmem
      have hor_prop : isPropNNF (.or a b) = true := hΔ _ hor_mem
      have hb_prop : isPropNNF b = true := by simp [isPropNNF, isQuantFreeNNF] at hor_prop; exact hor_prop.2
      have hprem : ∀ f ∈ b :: side, f = .and A B ∨ f ∈ b :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem b hmem)
      let b2 := (propInvertAndRAux A B hB p2 hp.2 (b :: Δ) (propSeq_cons hb_prop hΔ) hprem).wk
        (Δ := b :: B :: Δ)
        (fun f hf => by
          simp only [List.mem_cons] at hf ⊢
          rcases hf with rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htail))
        (propSeq_cons hb_prop (propSeq_cons hB hΔ))
      (PropBound.or1 hor_prop (propSeq_cons hB hΔ) b2).wk
        (fun f hf => by
          cases hf with
          | head => exact List.mem_cons_of_mem B hor_mem
          | tail _ htail => exact htail)
        (propSeq_cons hB hΔ)
  | _, .and side a b p1 p2, hp, Δ, hΔ, hsub =>
      if hEq : a = A ∧ b = B then
        have hprem2 : ∀ f ∈ b :: side, f = .and A B ∨ f ∈ B :: Δ := by
          intro f hf
          cases hf with
          | head => exact Or.inr (by simp [hEq.2])
          | tail _ htail =>
              rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
              · exact Or.inl heq
              · exact Or.inr (List.mem_cons_of_mem B hmem)
        let b2 := (propInvertAndRAux A B hB p2 hp.2.2 (B :: Δ) (propSeq_cons hB hΔ) hprem2).wk
          (Δ := B :: Δ)
          (fun f hf => by
            simp only [List.mem_cons] at hf ⊢
            rcases hf with rfl | rfl | htail
            · exact Or.inl rfl
            · exact Or.inl rfl
            · exact Or.inr htail)
          (propSeq_cons hB hΔ)
        b2.weakenBounds
          (by simp only [rwCutRank]; exact Nat.le_max_right _ _)
          (by simp only [rwHeight]; exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
      else
        have hand_mem : .and a b ∈ Δ := by
          rcases hsub (.and a b) (by simp) with heq | hmem
          · injection heq with ha hb
            exact False.elim (hEq ⟨ha, hb⟩)
          · exact hmem
        have hand_prop : isPropNNF (.and a b) = true := hΔ _ hand_mem
        have ha_prop : isPropNNF a = true := by simp [isPropNNF, isQuantFreeNNF] at hand_prop; exact hand_prop.1
        have hb_prop : isPropNNF b = true := by simp [isPropNNF, isQuantFreeNNF] at hand_prop; exact hand_prop.2
        have hprem1 : ∀ f ∈ a :: side, f = .and A B ∨ f ∈ a :: Δ := by
          intro f hf
          cases hf with
          | head => exact Or.inr (by simp)
          | tail _ htail =>
              rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
              · exact Or.inl heq
              · exact Or.inr (List.mem_cons_of_mem a hmem)
        have hprem2 : ∀ f ∈ b :: side, f = .and A B ∨ f ∈ b :: Δ := by
          intro f hf
          cases hf with
          | head => exact Or.inr (by simp)
          | tail _ htail =>
              rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
              · exact Or.inl heq
              · exact Or.inr (List.mem_cons_of_mem b hmem)
        let b1 := (propInvertAndRAux A B hB p1 hp.2.1 (a :: Δ) (propSeq_cons ha_prop hΔ) hprem1).wk
          (Δ := a :: B :: Δ)
          (fun f hf => by
            simp only [List.mem_cons] at hf ⊢
            rcases hf with rfl | rfl | htail
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htail))
          (propSeq_cons ha_prop (propSeq_cons hB hΔ))
        let b2 := (propInvertAndRAux A B hB p2 hp.2.2 (b :: Δ) (propSeq_cons hb_prop hΔ) hprem2).wk
          (Δ := b :: B :: Δ)
          (fun f hf => by
            simp only [List.mem_cons] at hf ⊢
            rcases hf with rfl | rfl | htail
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htail))
          (propSeq_cons hb_prop (propSeq_cons hB hΔ))
        (PropBound.and hand_prop (propSeq_cons hB hΔ) b1 b2).wk
          (fun f hf => by
            cases hf with
            | head => exact List.mem_cons_of_mem B hand_mem
            | tail _ htail => exact htail)
          (propSeq_cons hB hΔ)
  | _, .cut side f p1 p2, hp, Δ, hΔ, hsub =>
      have hf_prop : isPropNNF f = true := hp.1
      have hdf_prop : isPropNNF (dualNNF f) = true := by rw [isPropNNF_dual]; exact hf_prop
      have hprem1 : ∀ g ∈ f :: side, g = .and A B ∨ g ∈ f :: Δ := by
        intro g hg
        cases hg with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub g htail with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem f hmem)
      have hprem2 : ∀ g ∈ dualNNF f :: side, g = .and A B ∨ g ∈ dualNNF f :: Δ := by
        intro g hg
        cases hg with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub g htail with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem (dualNNF f) hmem)
      let b1 := (propInvertAndRAux A B hB p1 hp.2.2.1 (f :: Δ) (propSeq_cons hf_prop hΔ) hprem1).wk
        (Δ := f :: B :: Δ)
        (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htail))
        (propSeq_cons hf_prop (propSeq_cons hB hΔ))
      let b2 := (propInvertAndRAux A B hB p2 hp.2.2.2 (dualNNF f :: Δ) (propSeq_cons hdf_prop hΔ) hprem2).wk
        (Δ := dualNNF f :: B :: Δ)
        (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr htail))
        (propSeq_cons hdf_prop (propSeq_cons hB hΔ))
      PropBound.cut hf_prop (propSeq_cons hB hΔ) b1 b2
  | _, .wk hsub' p1, hp, Δ, hΔ, hsub =>
      propInvertAndRAux A B hB p1 hp.2 Δ hΔ (fun f hf => hsub f (hsub' f hf))
  | _, .ax2Subst _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .ia _ _ _, hp, _, _, _ => False.elim hp
  | _, .ca _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .addzero _ _, hp, _, _, _ => False.elim hp
  | _, .addsucc _ _ _, hp, _, _, _ => False.elim hp
  | _, .mulzero _ _, hp, _, _, _ => False.elim hp
  | _, .mulsucc _ _ _, hp, _, _, _ => False.elim hp
  | _, .succinj _ _ _, hp, _, _, _ => False.elim hp
  | _, .succnonzero _ _, hp, _, _, _ => False.elim hp
  | _, .allNum _ _ _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .allSet _ _ _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .exNum _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .exSet _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, hp, _, _, _ =>
      False.elim hp

/-- Deep structural disjunctive inversion (generalized to `Γ ⊆ .or A B :: Δ`):
    introduces ZERO new cuts and preserves both `rwCutRank` and `rwHeight`! -/
def propInvertOrAux (A B : NNFForm) (hA : isPropNNF A = true) (hB : isPropNNF B = true) :
    {Γ : List NNFForm} → (p : RWProof Γ) → rwIsPropositional p →
    (Δ : List NNFForm) → (∀ g ∈ Δ, isPropNNF g = true) →
    (∀ f ∈ Γ, f = .or A B ∨ f ∈ Δ) →
    PropBound (A :: B :: Δ) (rwCutRank p) (rwHeight p)
  | _, .ax1 _ atom hatom, _, Δ, hΔ, hsub =>
      have hatom_ne : atom ≠ .or A B := by
        cases atom <;> simp [isAtomNNF] at hatom <;> intro h <;> cases h
      have hdual_ne : dualNNF atom ≠ .or A B := by
        cases atom <;> simp [isAtomNNF] at hatom <;> simp [dualNNF]
      have h1 : atom ∈ Δ := by
        rcases hsub atom (by simp) with heq | hmem
        · exact False.elim (hatom_ne heq)
        · exact hmem
      have h2 : dualNNF atom ∈ Δ := by
        rcases hsub (dualNNF atom) (by simp) with heq | hmem
        · exact False.elim (hdual_ne heq)
        · exact hmem
      (PropBound.ax1 hatom (hΔ atom h1) (hΔ (dualNNF atom) h2)).wk
        (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact List.mem_cons_of_mem A (List.mem_cons_of_mem B h1)
          · exact List.mem_cons_of_mem A (List.mem_cons_of_mem B h2))
        (propSeq_cons hA (propSeq_cons hB hΔ))
  | _, .reflex _ t, _, Δ, hΔ, hsub =>
      have h1 : .eq t t ∈ Δ := by
        rcases hsub (.eq t t) (by simp) with heq | hmem
        · cases heq
        · exact hmem
      (PropBound.reflex t).wk
        (fun f hf => by
          simp only [List.mem_singleton] at hf; subst hf
          exact List.mem_cons_of_mem A (List.mem_cons_of_mem B h1))
        (propSeq_cons hA (propSeq_cons hB hΔ))
  | _, .or0 side a b p1, hp, Δ, hΔ, hsub =>
      if hEq : a = A ∧ b = B then
        have hprem1 : ∀ f ∈ a :: side, f = .or A B ∨ f ∈ A :: Δ := by
          intro f hf
          cases hf with
          | head => exact Or.inr (by simp [hEq.1])
          | tail _ htail =>
              rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
              · exact Or.inl heq
              · exact Or.inr (List.mem_cons_of_mem A hmem)
        let b1 := (propInvertOrAux A B hA hB p1 hp.2 (A :: Δ) (propSeq_cons hA hΔ) hprem1).wk
          (Δ := A :: B :: Δ)
          (fun f hf => by
            simp only [List.mem_cons] at hf ⊢
            rcases hf with rfl | rfl | rfl | htail
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inr htail))
          (propSeq_cons hA (propSeq_cons hB hΔ))
        b1.weakenBounds (Nat.le_refl _) (Nat.le_succ _)
      else
        have hor_mem : .or a b ∈ Δ := by
          rcases hsub (.or a b) (by simp) with heq | hmem
          · injection heq with ha hb
            exact False.elim (hEq ⟨ha, hb⟩)
          · exact hmem
        have hor_prop : isPropNNF (.or a b) = true := hΔ _ hor_mem
        have ha_prop : isPropNNF a = true := by simp [isPropNNF, isQuantFreeNNF] at hor_prop; exact hor_prop.1
        have hprem1 : ∀ f ∈ a :: side, f = .or A B ∨ f ∈ a :: Δ := by
          intro f hf
          cases hf with
          | head => exact Or.inr (by simp)
          | tail _ htail =>
              rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
              · exact Or.inl heq
              · exact Or.inr (List.mem_cons_of_mem a hmem)
        let b1 := (propInvertOrAux A B hA hB p1 hp.2 (a :: Δ) (propSeq_cons ha_prop hΔ) hprem1).wk
          (Δ := a :: A :: B :: Δ)
          (fun f hf => by
            simp only [List.mem_cons] at hf ⊢
            rcases hf with rfl | rfl | rfl | htail
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr htail)))
          (propSeq_cons ha_prop (propSeq_cons hA (propSeq_cons hB hΔ)))
        (PropBound.or0 hor_prop (propSeq_cons hA (propSeq_cons hB hΔ)) b1).wk
          (fun f hf => by
            cases hf with
            | head => exact List.mem_cons_of_mem A (List.mem_cons_of_mem B hor_mem)
            | tail _ htail => exact htail)
          (propSeq_cons hA (propSeq_cons hB hΔ))
  | _, .or1 side a b p2, hp, Δ, hΔ, hsub =>
      if hEq : a = A ∧ b = B then
        have hprem2 : ∀ f ∈ b :: side, f = .or A B ∨ f ∈ B :: Δ := by
          intro f hf
          cases hf with
          | head => exact Or.inr (by simp [hEq.2])
          | tail _ htail =>
              rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
              · exact Or.inl heq
              · exact Or.inr (List.mem_cons_of_mem B hmem)
        let b2 := (propInvertOrAux A B hA hB p2 hp.2 (B :: Δ) (propSeq_cons hB hΔ) hprem2).wk
          (Δ := A :: B :: Δ)
          (fun f hf => by
            simp only [List.mem_cons] at hf ⊢
            rcases hf with rfl | rfl | rfl | htail
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr htail))
          (propSeq_cons hA (propSeq_cons hB hΔ))
        b2.weakenBounds (Nat.le_refl _) (Nat.le_succ _)
      else
        have hor_mem : .or a b ∈ Δ := by
          rcases hsub (.or a b) (by simp) with heq | hmem
          · injection heq with ha hb
            exact False.elim (hEq ⟨ha, hb⟩)
          · exact hmem
        have hor_prop : isPropNNF (.or a b) = true := hΔ _ hor_mem
        have hb_prop : isPropNNF b = true := by simp [isPropNNF, isQuantFreeNNF] at hor_prop; exact hor_prop.2
        have hprem2 : ∀ f ∈ b :: side, f = .or A B ∨ f ∈ b :: Δ := by
          intro f hf
          cases hf with
          | head => exact Or.inr (by simp)
          | tail _ htail =>
              rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
              · exact Or.inl heq
              · exact Or.inr (List.mem_cons_of_mem b hmem)
        let b2 := (propInvertOrAux A B hA hB p2 hp.2 (b :: Δ) (propSeq_cons hb_prop hΔ) hprem2).wk
          (Δ := b :: A :: B :: Δ)
          (fun f hf => by
            simp only [List.mem_cons] at hf ⊢
            rcases hf with rfl | rfl | rfl | htail
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr htail)))
          (propSeq_cons hb_prop (propSeq_cons hA (propSeq_cons hB hΔ)))
        (PropBound.or1 hor_prop (propSeq_cons hA (propSeq_cons hB hΔ)) b2).wk
          (fun f hf => by
            cases hf with
            | head => exact List.mem_cons_of_mem A (List.mem_cons_of_mem B hor_mem)
            | tail _ htail => exact htail)
          (propSeq_cons hA (propSeq_cons hB hΔ))
  | _, .and side a b p1 p2, hp, Δ, hΔ, hsub =>
      have hand_mem : .and a b ∈ Δ := by
        rcases hsub (.and a b) (by simp) with heq | hmem
        · cases heq
        · exact hmem
      have hand_prop : isPropNNF (.and a b) = true := hΔ _ hand_mem
      have ha_prop : isPropNNF a = true := by simp [isPropNNF, isQuantFreeNNF] at hand_prop; exact hand_prop.1
      have hb_prop : isPropNNF b = true := by simp [isPropNNF, isQuantFreeNNF] at hand_prop; exact hand_prop.2
      have hprem1 : ∀ f ∈ a :: side, f = .or A B ∨ f ∈ a :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem a hmem)
      have hprem2 : ∀ f ∈ b :: side, f = .or A B ∨ f ∈ b :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem b hmem)
      let b1 := (propInvertOrAux A B hA hB p1 hp.2.1 (a :: Δ) (propSeq_cons ha_prop hΔ) hprem1).wk
        (Δ := a :: A :: B :: Δ)
        (fun f hf => by
          simp only [List.mem_cons] at hf ⊢
          rcases hf with rfl | rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr htail)))
        (propSeq_cons ha_prop (propSeq_cons hA (propSeq_cons hB hΔ)))
      let b2 := (propInvertOrAux A B hA hB p2 hp.2.2 (b :: Δ) (propSeq_cons hb_prop hΔ) hprem2).wk
        (Δ := b :: A :: B :: Δ)
        (fun f hf => by
          simp only [List.mem_cons] at hf ⊢
          rcases hf with rfl | rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr htail)))
        (propSeq_cons hb_prop (propSeq_cons hA (propSeq_cons hB hΔ)))
      (PropBound.and hand_prop (propSeq_cons hA (propSeq_cons hB hΔ)) b1 b2).wk
        (fun f hf => by
          cases hf with
          | head => exact List.mem_cons_of_mem A (List.mem_cons_of_mem B hand_mem)
          | tail _ htail => exact htail)
        (propSeq_cons hA (propSeq_cons hB hΔ))
  | _, .cut side f p1 p2, hp, Δ, hΔ, hsub =>
      have hf_prop : isPropNNF f = true := hp.1
      have hdf_prop : isPropNNF (dualNNF f) = true := by rw [isPropNNF_dual]; exact hf_prop
      have hprem1 : ∀ g ∈ f :: side, g = .or A B ∨ g ∈ f :: Δ := by
        intro g hg
        cases hg with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub g htail with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem f hmem)
      have hprem2 : ∀ g ∈ dualNNF f :: side, g = .or A B ∨ g ∈ dualNNF f :: Δ := by
        intro g hg
        cases hg with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub g htail with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem (dualNNF f) hmem)
      let b1 := (propInvertOrAux A B hA hB p1 hp.2.2.1 (f :: Δ) (propSeq_cons hf_prop hΔ) hprem1).wk
        (Δ := f :: A :: B :: Δ)
        (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr htail)))
        (propSeq_cons hf_prop (propSeq_cons hA (propSeq_cons hB hΔ)))
      let b2 := (propInvertOrAux A B hA hB p2 hp.2.2.2 (dualNNF f :: Δ) (propSeq_cons hdf_prop hΔ) hprem2).wk
        (Δ := dualNNF f :: A :: B :: Δ)
        (fun g hg => by
          simp only [List.mem_cons] at hg ⊢
          rcases hg with rfl | rfl | rfl | htail
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr htail)))
        (propSeq_cons hdf_prop (propSeq_cons hA (propSeq_cons hB hΔ)))
      PropBound.cut hf_prop (propSeq_cons hA (propSeq_cons hB hΔ)) b1 b2
  | _, .wk hsub' p1, hp, Δ, hΔ, hsub =>
      propInvertOrAux A B hA hB p1 hp.2 Δ hΔ (fun f hf => hsub f (hsub' f hf))
  | _, .ax2Subst _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .ia _ _ _, hp, _, _, _ => False.elim hp
  | _, .ca _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .addzero _ _, hp, _, _, _ => False.elim hp
  | _, .addsucc _ _ _, hp, _, _, _ => False.elim hp
  | _, .mulzero _ _, hp, _, _, _ => False.elim hp
  | _, .mulsucc _ _ _, hp, _, _, _ => False.elim hp
  | _, .succinj _ _ _, hp, _, _, _ => False.elim hp
  | _, .succnonzero _ _, hp, _, _, _ => False.elim hp
  | _, .allNum _ _ _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .allSet _ _ _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .exNum _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .exSet _ _ _ _ _ _, hp, _, _, _ => False.elim hp
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, hp, _, _, _ =>
      False.elim hp

/-- Public height-preserving, cut-rank-preserving left conjunctive inversion. -/
def propInvertAndL {A B : NNFForm} {Γ : List NNFForm}
    (p : RWProof (.and A B :: Γ)) (hp : rwIsPropositional p) :
    PropBound (A :: Γ) (rwCutRank p) (rwHeight p) :=
  have hconc := rwIsPropositional_conclusion hp
  have hAnd : isPropNNF (.and A B) = true := hconc (.and A B) (by simp)
  have hA : isPropNNF A = true := by simp [isPropNNF, isQuantFreeNNF] at hAnd; exact hAnd.1
  have hΓ : ∀ g ∈ Γ, isPropNNF g = true := fun g hg => hconc g (List.mem_cons_of_mem _ hg)
  propInvertAndLAux A B hA p hp Γ hΓ (fun f hf => by
    simp only [List.mem_cons] at hf
    exact hf)

/-- Public height-preserving, cut-rank-preserving right conjunctive inversion. -/
def propInvertAndR {A B : NNFForm} {Γ : List NNFForm}
    (p : RWProof (.and A B :: Γ)) (hp : rwIsPropositional p) :
    PropBound (B :: Γ) (rwCutRank p) (rwHeight p) :=
  have hconc := rwIsPropositional_conclusion hp
  have hAnd : isPropNNF (.and A B) = true := hconc (.and A B) (by simp)
  have hB : isPropNNF B = true := by simp [isPropNNF, isQuantFreeNNF] at hAnd; exact hAnd.2
  have hΓ : ∀ g ∈ Γ, isPropNNF g = true := fun g hg => hconc g (List.mem_cons_of_mem _ hg)
  propInvertAndRAux A B hB p hp Γ hΓ (fun f hf => by
    simp only [List.mem_cons] at hf
    exact hf)

/-- Public height-preserving, cut-rank-preserving disjunctive inversion. -/
def propInvertOr {A B : NNFForm} {Γ : List NNFForm}
    (p : RWProof (.or A B :: Γ)) (hp : rwIsPropositional p) :
    PropBound (A :: B :: Γ) (rwCutRank p) (rwHeight p) :=
  have hconc := rwIsPropositional_conclusion hp
  have hOr : isPropNNF (.or A B) = true := hconc (.or A B) (by simp)
  have hA : isPropNNF A = true := by simp [isPropNNF, isQuantFreeNNF] at hOr; exact hOr.1
  have hB : isPropNNF B = true := by simp [isPropNNF, isQuantFreeNNF] at hOr; exact hOr.2
  have hΓ : ∀ g ∈ Γ, isPropNNF g = true := fun g hg => hconc g (List.mem_cons_of_mem _ hg)
  propInvertOrAux A B hA hB p hp Γ hΓ (fun f hf => by
    simp only [List.mem_cons] at hf
    exact hf)


/-! =========================================================================
    PART 3. ATOMIC CUT ELIMINATION, SINGLE-RANK REDUCTION (`propLowerCutRank`)
            & COMPLETE PROPOSITIONAL CUT ELIMINATION (`propElimAllCuts`)
    ========================================================================= -/

/-- Exact negative-literal predicate (`neq`, `nmem`). -/
def isNegLitNNF : NNFForm → Bool
  | .neq _ _ => true
  | .nmem _ _ => true
  | _ => false

/-- Exact cut-free atomic cut elimination eliminating a cut against a negative literal `negLit`:
    given cut-free propositional `pPos : RWProof (dualNNF negLit :: Δ)` and cut-free
    propositional `pNeg : RWProof Γ` with `Γ ⊆ negLit :: Δ`, produces a cut-free
    propositional `RWProof Δ` of height `≤ rwHeight pPos + rwHeight pNeg`! -/
def propElimNegLitCutAux (negLit : NNFForm) (hneg : isNegLitNNF negLit = true) :
    {Γ : List NNFForm} → (pNeg : RWProof Γ) → rwIsPropositional pNeg → rwCutRank pNeg = 0 →
    (Δ : List NNFForm) → (∀ g ∈ Δ, isPropNNF g = true) →
    (∀ f ∈ Γ, f = negLit ∨ f ∈ Δ) →
    (pPos : RWProof (dualNNF negLit :: Δ)) → rwIsPropositional pPos → rwCutRank pPos = 0 →
    PropBound Δ 0 (rwHeight pPos + rwHeight pNeg)
  | _, .ax1 _ atom hatom, _, _, Δ, hΔ, hsub, pPos, hpPos, hrPos =>
      have hatom_ne : atom ≠ negLit := by
        cases atom <;> simp [isAtomNNF] at hatom <;> cases negLit <;> simp [isNegLitNNF] at hneg <;> intro h <;> cases h
      have h1 : atom ∈ Δ := by
        rcases hsub atom (by simp) with heq | hmem
        · exact False.elim (hatom_ne heq)
        · exact hmem
      if hdual : dualNNF atom = negLit then
        have hpos_mem : dualNNF negLit ∈ Δ := by
          rw [← hdual, dualNNF_invol]
          exact h1
        let bPos : PropBound (dualNNF negLit :: Δ) 0 (rwHeight pPos) :=
          ⟨pPos, hpPos, hrPos ▸ Nat.le_refl 0, Nat.le_refl _⟩
        (bPos.wk (fun f hf => by
          cases hf with
          | head => exact hpos_mem
          | tail _ htail => exact htail) hΔ).weakenBounds
            (Nat.le_refl 0) (by simp only [rwHeight]; omega)
      else
        have h2 : dualNNF atom ∈ Δ := by
          rcases hsub (dualNNF atom) (by simp) with heq | hmem
          · exact False.elim (hdual heq)
          · exact hmem
        ((PropBound.ax1 hatom (hΔ atom h1) (hΔ (dualNNF atom) h2)).wk
          (fun f hf => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
            rcases hf with rfl | rfl
            · exact h1
            · exact h2) hΔ).weakenBounds
            (Nat.le_refl 0) (by simp only [rwHeight]; omega)
  | _, .reflex _ t, _, _, Δ, hΔ, hsub, _, _, _ =>
      have h1 : .eq t t ∈ Δ := by
        rcases hsub (.eq t t) (by simp) with heq | hmem
        · cases negLit <;> simp [isNegLitNNF] at hneg <;> cases heq
        · exact hmem
      ((PropBound.reflex t).wk
        (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact h1) hΔ).weakenBounds
        (Nat.le_refl 0) (by simp only [rwHeight]; omega)
  | _, .or0 side a b p1, hp, hr, Δ, hΔ, hsub, pPos, hpPos, hrPos =>
      have hor_mem : .or a b ∈ Δ := by
        rcases hsub (.or a b) (by simp) with heq | hmem
        · cases negLit <;> simp [isNegLitNNF] at hneg <;> cases heq
        · exact hmem
      have hor_prop : isPropNNF (.or a b) = true := hΔ _ hor_mem
      have ha_prop : isPropNNF a = true := by simp [isPropNNF, isQuantFreeNNF] at hor_prop; exact hor_prop.1
      have hpos_prop : isPropNNF (dualNNF negLit) = true :=
        rwIsPropositional_conclusion hpPos (dualNNF negLit) (by simp)
      let pPos' : RWProof (dualNNF negLit :: a :: Δ) :=
        .wk (fun f hf => by
          cases hf with
          | head => exact List.mem_cons_self
          | tail _ htail => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem a htail)) pPos
      have hprem : ∀ f ∈ a :: side, f = negLit ∨ f ∈ a :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem a hmem)
      let b1 := propElimNegLitCutAux negLit hneg p1 hp.2 hr (a :: Δ) (propSeq_cons ha_prop hΔ) hprem
        pPos' ⟨propSeq_cons hpos_prop (propSeq_cons ha_prop hΔ), hpPos⟩ hrPos
      ((PropBound.or0 hor_prop hΔ b1).wk (fun f hf => by
        cases hf with
        | head => exact hor_mem
        | tail _ htail => exact htail) hΔ).weakenBounds
        (Nat.le_refl 0) (by simp only [pPos', rwHeight]; omega)
  | _, .or1 side a b p2, hp, hr, Δ, hΔ, hsub, pPos, hpPos, hrPos =>
      have hor_mem : .or a b ∈ Δ := by
        rcases hsub (.or a b) (by simp) with heq | hmem
        · cases negLit <;> simp [isNegLitNNF] at hneg <;> cases heq
        · exact hmem
      have hor_prop : isPropNNF (.or a b) = true := hΔ _ hor_mem
      have hb_prop : isPropNNF b = true := by simp [isPropNNF, isQuantFreeNNF] at hor_prop; exact hor_prop.2
      have hpos_prop : isPropNNF (dualNNF negLit) = true :=
        rwIsPropositional_conclusion hpPos (dualNNF negLit) (by simp)
      let pPos' : RWProof (dualNNF negLit :: b :: Δ) :=
        .wk (fun f hf => by
          cases hf with
          | head => exact List.mem_cons_self
          | tail _ htail => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem b htail)) pPos
      have hprem : ∀ f ∈ b :: side, f = negLit ∨ f ∈ b :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem b hmem)
      let b2 := propElimNegLitCutAux negLit hneg p2 hp.2 hr (b :: Δ) (propSeq_cons hb_prop hΔ) hprem
        pPos' ⟨propSeq_cons hpos_prop (propSeq_cons hb_prop hΔ), hpPos⟩ hrPos
      ((PropBound.or1 hor_prop hΔ b2).wk (fun f hf => by
        cases hf with
        | head => exact hor_mem
        | tail _ htail => exact htail) hΔ).weakenBounds
        (Nat.le_refl 0) (by simp only [pPos', rwHeight]; omega)
  | _, .and side a b p1 p2, hp, hr, Δ, hΔ, hsub, pPos, hpPos, hrPos =>
      have hand_mem : .and a b ∈ Δ := by
        rcases hsub (.and a b) (by simp) with heq | hmem
        · cases negLit <;> simp [isNegLitNNF] at hneg <;> cases heq
        · exact hmem
      have hand_prop : isPropNNF (.and a b) = true := hΔ _ hand_mem
      have ha_prop : isPropNNF a = true := by simp [isPropNNF, isQuantFreeNNF] at hand_prop; exact hand_prop.1
      have hb_prop : isPropNNF b = true := by simp [isPropNNF, isQuantFreeNNF] at hand_prop; exact hand_prop.2
      have hpos_prop : isPropNNF (dualNNF negLit) = true :=
        rwIsPropositional_conclusion hpPos (dualNNF negLit) (by simp)
      have hr1 : rwCutRank p1 = 0 := by simp only [rwCutRank] at hr; omega
      have hr2 : rwCutRank p2 = 0 := by simp only [rwCutRank] at hr; omega
      let pPosA : RWProof (dualNNF negLit :: a :: Δ) :=
        .wk (fun f hf => by
          cases hf with
          | head => exact List.mem_cons_self
          | tail _ htail => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem a htail)) pPos
      let pPosB : RWProof (dualNNF negLit :: b :: Δ) :=
        .wk (fun f hf => by
          cases hf with
          | head => exact List.mem_cons_self
          | tail _ htail => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem b htail)) pPos
      have hprem1 : ∀ f ∈ a :: side, f = negLit ∨ f ∈ a :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem a hmem)
      have hprem2 : ∀ f ∈ b :: side, f = negLit ∨ f ∈ b :: Δ := by
        intro f hf
        cases hf with
        | head => exact Or.inr (by simp)
        | tail _ htail =>
            rcases hsub f (List.mem_cons_of_mem _ htail) with heq | hmem
            · exact Or.inl heq
            · exact Or.inr (List.mem_cons_of_mem b hmem)
      let b1 := propElimNegLitCutAux negLit hneg p1 hp.2.1 hr1 (a :: Δ) (propSeq_cons ha_prop hΔ) hprem1
        pPosA ⟨propSeq_cons hpos_prop (propSeq_cons ha_prop hΔ), hpPos⟩ hrPos
      let b2 := propElimNegLitCutAux negLit hneg p2 hp.2.2 hr2 (b :: Δ) (propSeq_cons hb_prop hΔ) hprem2
        pPosB ⟨propSeq_cons hpos_prop (propSeq_cons hb_prop hΔ), hpPos⟩ hrPos
      ((PropBound.and hand_prop hΔ b1 b2).wk (fun f hf => by
        cases hf with
        | head => exact hand_mem
        | tail _ htail => exact htail) hΔ).weakenBounds
        (Nat.le_refl 0) (by simp only [pPosA, pPosB, rwHeight]; omega)
  | _, .cut _ _ _ _, _, hr, _, _, _, _, _, _ =>
      False.elim (by simp only [rwCutRank] at hr; omega)
  | _, .wk hsub' p1, hp, hr, Δ, hΔ, hsub, pPos, hpPos, hrPos =>
      propElimNegLitCutAux negLit hneg p1 hp.2 hr Δ hΔ (fun f hf => hsub f (hsub' f hf))
        pPos hpPos hrPos
  | _, .ax2Subst _ _ _ _ _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .ia _ _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .ca _ _ _ _ _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .addzero _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .addsucc _ _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .mulzero _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .mulsucc _ _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .succinj _ _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .succnonzero _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .allNum _ _ _ _ _ _ _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .allSet _ _ _ _ _ _ _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .exNum _ _ _ _ _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .exSet _ _ _ _ _ _, hp, _, _, _, _, _, _, _ => False.elim hp
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, hp, _, _, _, _, _, _, _ =>
      False.elim hp

/-- **Single Top-Cut Elimination (`propElimTopCut`)**:
    Given propositional proofs `p1 : RWProof (φ :: Γ)` and `p2 : RWProof (dualNNF φ :: Γ)`
    both having `rwCutRank ≤ k`, where `nnfComplexity φ ≤ k`, constructs a propositional
    proof of `Γ` with **`rwCutRank ≤ k`** (strictly eliminating the rank-`(k+1)` cut!),
    with height `≤ rwHeight p1 + rwHeight p2` (`k = 0`) or `≤ max (rwHeight p1) (rwHeight p2) + 2` (`k ≥ 1`)! -/
def propElimTopCut {Γ : List NNFForm} (k : Nat) (φ : NNFForm)
    (hφ : isPropNNF φ = true) (hcomp : nnfComplexity φ ≤ k)
    (p1 : RWProof (φ :: Γ)) (hp1 : rwIsPropositional p1) (hr1 : rwCutRank p1 ≤ k)
    (p2 : RWProof (dualNNF φ :: Γ)) (hp2 : rwIsPropositional p2) (hr2 : rwCutRank p2 ≤ k) :
    PropBound Γ k (if k = 0 then rwHeight p1 + rwHeight p2 else max (rwHeight p1) (rwHeight p2) + 2) :=
  have hΓ : ∀ g ∈ Γ, isPropNNF g = true :=
    fun g hg => rwIsPropositional_conclusion hp1 g (List.mem_cons_of_mem _ hg)
  if hk0 : k = 0 then
    have hcomp0 : nnfComplexity φ = 0 := by omega
    have hr10 : rwCutRank p1 = 0 := by omega
    have hr20 : rwCutRank p2 = 0 := by omega
    let res : PropBound Γ 0 (rwHeight p1 + rwHeight p2) :=
      match φ, hφ, hcomp0, p1, hp1, hr10, p2, hp2, hr20 with
      | .eq t1 t2, _, _, p1, hp1, hr10, p2, hp2, hr20 =>
          propElimNegLitCutAux (.neq t1 t2) rfl p2 hp2 hr20 Γ hΓ
            (fun f hf => by simp only [List.mem_cons] at hf; exact hf)
            p1 hp1 hr10
      | .mem t X, _, _, p1, hp1, hr10, p2, hp2, hr20 =>
          propElimNegLitCutAux (.nmem t X) rfl p2 hp2 hr20 Γ hΓ
            (fun f hf => by simp only [List.mem_cons] at hf; exact hf)
            p1 hp1 hr10
      | .neq t1 t2, _, _, p1, hp1, hr10, p2, hp2, hr20 =>
          (propElimNegLitCutAux (.neq t1 t2) rfl p1 hp1 hr10 Γ hΓ
            (fun f hf => by simp only [List.mem_cons] at hf; exact hf)
            p2 hp2 hr20).weakenBounds (Nat.le_refl 0) (by omega)
      | .nmem t X, _, _, p1, hp1, hr10, p2, hp2, hr20 =>
          (propElimNegLitCutAux (.nmem t X) rfl p1 hp1 hr10 Γ hΓ
            (fun f hf => by simp only [List.mem_cons] at hf; exact hf)
            p2 hp2 hr20).weakenBounds (Nat.le_refl 0) (by omega)
      | .and _ _, _, hcomp0, _, _, _, _, _, _ => False.elim (by simp [nnfComplexity] at hcomp0)
      | .or _ _, _, hcomp0, _, _, _, _, _, _ => False.elim (by simp [nnfComplexity] at hcomp0)
      | .all _ _, hφ, _, _, _, _, _, _, _ => False.elim (by cases hφ)
      | .ex _ _, hφ, _, _, _, _, _, _, _ => False.elim (by cases hφ)
      | .allSet _ _, hφ, _, _, _, _, _, _, _ => False.elim (by cases hφ)
      | .exSet _ _, hφ, _, _, _, _, _, _, _ => False.elim (by cases hφ)
    res.weakenBounds (by omega) (by rw [if_pos hk0]; exact Nat.le_refl _)
  else
    if hlt : nnfComplexity φ < k then
      let b1 : PropBound (φ :: Γ) k (rwHeight p1) := ⟨p1, hp1, hr1, Nat.le_refl _⟩
      let b2 : PropBound (dualNNF φ :: Γ) k (rwHeight p2) := ⟨p2, hp2, hr2, Nat.le_refl _⟩
      (PropBound.cut hφ hΓ b1 b2).weakenBounds (by omega) (by rw [if_neg hk0]; omega)
    else
      have hEq : nnfComplexity φ = k := by omega
      have hpos : 0 < nnfComplexity φ := by omega
      let res : PropBound Γ k (max (rwHeight p1) (rwHeight p2) + 2) :=
        match φ, hφ, hEq, hpos, p1, hp1, hr1, p2, hp2, hr2 with
        | .and A B, hφ, hEq, _, p1, hp1, hr1, p2, hp2, hr2 =>
            have hA : isPropNNF A = true := by simp [isPropNNF, isQuantFreeNNF] at hφ; exact hφ.1
            have hB : isPropNNF B = true := by simp [isPropNNF, isQuantFreeNNF] at hφ; exact hφ.2
            have hDB : isPropNNF (dualNNF B) = true := by rw [isPropNNF_dual]; exact hB
            have hr2' : @rwCutRank (.or (dualNNF A) (dualNNF B) :: Γ) p2 ≤ k := hr2
            have hh2' : @rwHeight (.or (dualNNF A) (dualNNF B) :: Γ) p2 = rwHeight p2 := rfl
            let bA := (propInvertAndL p1 hp1).wk (Δ := A :: dualNNF B :: Γ)
              (fun f hf => by
                cases hf with
                | head => exact List.mem_cons_self
                | tail _ htail => exact List.mem_cons_of_mem A (List.mem_cons_of_mem (dualNNF B) htail))
              (propSeq_cons hA (propSeq_cons hDB hΓ))
            let bB := propInvertAndR p1 hp1
            let bInv := propInvertOr p2 hp2
            let bCutA := PropBound.cut hA (propSeq_cons hDB hΓ) bA bInv
            let bFinal := PropBound.cut hB hΓ bB bCutA
            bFinal.weakenBounds
              (by simp only [nnfComplexity] at hEq; omega)
              (by rw [hh2']; omega)
        | .or A B, hφ, hEq, _, p1, hp1, hr1, p2, hp2, hr2 =>
            have hA : isPropNNF A = true := by simp [isPropNNF, isQuantFreeNNF] at hφ; exact hφ.1
            have hB : isPropNNF B = true := by simp [isPropNNF, isQuantFreeNNF] at hφ; exact hφ.2
            have hDA : isPropNNF (dualNNF A) = true := by rw [isPropNNF_dual]; exact hA
            have hDB : isPropNNF (dualNNF B) = true := by rw [isPropNNF_dual]; exact hB
            have hr2' : @rwCutRank (.and (dualNNF A) (dualNNF B) :: Γ) p2 ≤ k := hr2
            have hh2' : @rwHeight (.and (dualNNF A) (dualNNF B) :: Γ) p2 = rwHeight p2 := rfl
            let bInv := (propInvertOr p1 hp1).cast
              (show A :: B :: Γ = dualNNF (dualNNF A) :: B :: Γ by rw [dualNNF_invol])
            let bDA := (propInvertAndL p2 hp2).wk (Δ := dualNNF A :: B :: Γ)
              (fun f hf => by
                cases hf with
                | head => exact List.mem_cons_self
                | tail _ htail => exact List.mem_cons_of_mem (dualNNF A) (List.mem_cons_of_mem B htail))
              (propSeq_cons hDA (propSeq_cons hB hΓ))
            let bDB := propInvertAndR p2 hp2
            let bCutA := (PropBound.cut hDA (propSeq_cons hB hΓ) bDA bInv).cast
              (show B :: Γ = dualNNF (dualNNF B) :: Γ by rw [dualNNF_invol])
            let bFinal := PropBound.cut hDB hΓ bDB bCutA
            bFinal.weakenBounds
              (by
                simp only [nnfComplexity_dual]
                simp only [nnfComplexity] at hEq
                omega)
              (by rw [hh2']; omega)
        | .eq _ _, _, _, hpos, _, _, _, _, _, _ => False.elim (by simp [nnfComplexity] at hpos)
        | .neq _ _, _, _, hpos, _, _, _, _, _, _ => False.elim (by simp [nnfComplexity] at hpos)
        | .mem _ _, _, _, hpos, _, _, _, _, _, _ => False.elim (by simp [nnfComplexity] at hpos)
        | .nmem _ _, _, _, hpos, _, _, _, _, _, _ => False.elim (by simp [nnfComplexity] at hpos)
        | .all _ _, hφ, _, _, _, _, _, _, _, _ => False.elim (by cases hφ)
        | .ex _ _, hφ, _, _, _, _, _, _, _, _ => False.elim (by cases hφ)
        | .allSet _ _, hφ, _, _, _, _, _, _, _, _ => False.elim (by cases hφ)
        | .exSet _ _, hφ, _, _, _, _, _, _, _, _ => False.elim (by cases hφ)
      res.weakenBounds (Nat.le_refl k) (by rw [if_neg hk0]; exact Nat.le_refl _)

/-- Arithmetic helper: `2 ^ h + 2 ≤ 2 ^ (h + 1)` for all `h ≥ 1`. -/
private theorem pow2_add_two_le_succ {h : Nat} (hh : 1 ≤ h) :
    2 ^ h + 2 ≤ 2 ^ (h + 1) := by
  have h2 : 2 ≤ 2 ^ h := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  rw [Nat.pow_succ]
  omega

/-- Arithmetic helper: `2 ^ h1 + 2 ^ h2 ≤ 2 ^ (max h1 h2 + 1)`. -/
private theorem pow2_add_pow2_le_succ_max (h1 h2 : Nat) :
    2 ^ h1 + 2 ^ h2 ≤ 2 ^ (max h1 h2 + 1) := by
  have h1le : 2 ^ h1 ≤ 2 ^ max h1 h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left _ _)
  have h2le : 2 ^ h2 ≤ 2 ^ max h1 h2 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right _ _)
  rw [Nat.pow_succ]
  omega

/-- **Single-Rank Cut Reduction (`propLowerCutRank`)**:
    Given ANY propositional `RWProof p` with `rwCutRank p ≤ k + 1`, constructs a
    propositional `RWProof q` of the SAME sequent `Γ` with:
      - `rwCutRank q ≤ k` (strictly lowering cut rank by `1`!), AND
      - `rwHeight q ≤ 2 ^ (rwHeight p)` (exact Gentzen–Tait single-step height bound!). -/
def propLowerCutRank (k : Nat) :
    {Γ : List NNFForm} → (p : RWProof Γ) → rwIsPropositional p → rwCutRank p ≤ k + 1 →
    PropBound Γ k (2 ^ rwHeight p)
  | _, .ax1 side atom hatom, hp, _ =>
      ⟨.ax1 side atom hatom, hp, Nat.zero_le k, by simp only [rwHeight]; decide⟩
  | _, .reflex side t, hp, _ =>
      ⟨.reflex side t, hp, Nat.zero_le k, by simp only [rwHeight]; decide⟩
  | _, .or0 side a b p1, hp, hr =>
      let b1 := propLowerCutRank k p1 hp.2 hr
      ⟨.or0 side a b b1.proof, ⟨hp.1, b1.isProp⟩, b1.rank_le, by
        have hpos : 1 ≤ 2 ^ rwHeight p1 := Nat.pow_pos (by decide : 0 < 2)
        have hh := b1.height_le
        simp only [rwHeight, Nat.pow_succ]
        omega⟩
  | _, .or1 side a b p2, hp, hr =>
      let b2 := propLowerCutRank k p2 hp.2 hr
      ⟨.or1 side a b b2.proof, ⟨hp.1, b2.isProp⟩, b2.rank_le, by
        have hpos : 1 ≤ 2 ^ rwHeight p2 := Nat.pow_pos (by decide : 0 < 2)
        have hh := b2.height_le
        simp only [rwHeight, Nat.pow_succ]
        omega⟩
  | _, .and side a b p1 p2, hp, hr =>
      have hr1 : rwCutRank p1 ≤ k + 1 := by simp only [rwCutRank] at hr; omega
      have hr2 : rwCutRank p2 ≤ k + 1 := by simp only [rwCutRank] at hr; omega
      let b1 := propLowerCutRank k p1 hp.2.1 hr1
      let b2 := propLowerCutRank k p2 hp.2.2 hr2
      ⟨.and side a b b1.proof b2.proof, ⟨hp.1, b1.isProp, b2.isProp⟩,
       by simp only [rwCutRank]; have h1 := b1.rank_le; have h2 := b2.rank_le; omega,
       by
         have h1 : rwHeight b1.proof ≤ 2 ^ max (rwHeight p1) (rwHeight p2) :=
           Nat.le_trans b1.height_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left _ _))
         have h2 : rwHeight b2.proof ≤ 2 ^ max (rwHeight p1) (rwHeight p2) :=
           Nat.le_trans b2.height_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right _ _))
         have hpos : 1 ≤ 2 ^ max (rwHeight p1) (rwHeight p2) := Nat.pow_pos (by decide : 0 < 2)
         simp only [rwHeight, Nat.pow_succ]
         omega⟩
  | _, .cut side f p1 p2, hp, hr =>
      have hcomp : nnfComplexity f ≤ k := by simp only [rwCutRank] at hr; omega
      have hr1 : rwCutRank p1 ≤ k + 1 := by simp only [rwCutRank] at hr; omega
      have hr2 : rwCutRank p2 ≤ k + 1 := by simp only [rwCutRank] at hr; omega
      let b1 := propLowerCutRank k p1 hp.2.2.1 hr1
      let b2 := propLowerCutRank k p2 hp.2.2.2 hr2
      let bTop := propElimTopCut k f hp.1 hcomp b1.proof b1.isProp b1.rank_le b2.proof b2.isProp b2.rank_le
      bTop.weakenBounds (Nat.le_refl k) (by
        simp only [rwHeight]
        have hpos1 : 1 ≤ rwHeight p1 := rwHeight_pos p1
        have hMpos : 1 ≤ max (rwHeight p1) (rwHeight p2) := Nat.le_trans hpos1 (Nat.le_max_left _ _)
        split
        · exact Nat.le_trans (Nat.add_le_add b1.height_le b2.height_le)
            (pow2_add_pow2_le_succ_max (rwHeight p1) (rwHeight p2))
        · have h1 : rwHeight b1.proof ≤ 2 ^ max (rwHeight p1) (rwHeight p2) :=
            Nat.le_trans b1.height_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left _ _))
          have h2 : rwHeight b2.proof ≤ 2 ^ max (rwHeight p1) (rwHeight p2) :=
            Nat.le_trans b2.height_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right _ _))
          have hm : max (rwHeight b1.proof) (rwHeight b2.proof) + 2 ≤
              2 ^ max (rwHeight p1) (rwHeight p2) + 2 := by omega
          exact Nat.le_trans hm (pow2_add_two_le_succ hMpos))
  | _, .wk hsub p1, hp, hr =>
      (propLowerCutRank k p1 hp.2 hr).wk hsub hp.1
  | _, .ax2Subst _ _ _ _ _ _, hp, _ => False.elim hp
  | _, .ia _ _ _, hp, _ => False.elim hp
  | _, .ca _ _ _ _ _ _, hp, _ => False.elim hp
  | _, .addzero _ _, hp, _ => False.elim hp
  | _, .addsucc _ _ _, hp, _ => False.elim hp
  | _, .mulzero _ _, hp, _ => False.elim hp
  | _, .mulsucc _ _ _, hp, _ => False.elim hp
  | _, .succinj _ _ _, hp, _ => False.elim hp
  | _, .succnonzero _ _, hp, _ => False.elim hp
  | _, .allNum _ _ _ _ _ _ _ _, hp, _ => False.elim hp
  | _, .allSet _ _ _ _ _ _ _ _, hp, _ => False.elim hp
  | _, .exNum _ _ _ _ _ _, hp, _ => False.elim hp
  | _, .exSet _ _ _ _ _ _, hp, _ => False.elim hp
  | _, .bi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _, hp, _ =>
      False.elim hp

/-- Iterated cut-rank elimination over `r` layers matching `CutEliminationComplexity.elimAllCuts`! -/
def propElimCutsIter {Γ : List NNFForm} :
    (r : Nat) → (p : RWProof Γ) → rwIsPropositional p → rwCutRank p ≤ r →
    PropBound Γ 0 (elimAllCuts (rwHeight p) r)
  | 0, p, hp, hr =>
      ⟨p, hp, hr, Nat.le_refl _⟩
  | r + 1, p, hp, hr =>
      let b1 := propLowerCutRank r p hp hr
      let b2 := propElimCutsIter r b1.proof b1.isProp b1.rank_le
      b2.weakenBounds (Nat.le_refl 0) (by
        simp only [elimAllCuts]
        exact elimAllCuts_mono b1.height_le (Nat.le_refl r))

/-- **Complete Constructive Propositional Cut-Elimination (`propElimAllCuts`)**:
    Given ANY propositional `RWProof p` of `Γ`, produces an actual literal cut-free
    `TargetCalculus.RWProof` of `Γ`! -/
def propElimAllCuts {Γ : List NNFForm} (p : RWProof Γ) (hp : rwIsPropositional p) :
    RWProof Γ :=
  (propElimCutsIter (rwCutRank p) p hp (Nat.le_refl _)).proof

/-- **Master Propositional Cut-Elimination Theorem (`propElimAllCuts_spec`)**:
    For EVERY propositional `RWProof p` of `Γ`, `q := propElimAllCuts p hp` satisfies:
      1. `rwIsPropositional q`,
      2. `rwCutRank q = 0` (`rwIsCutFree q`),
      3. `rwCutCount q = 0`,
      4. `rwBICount q = 0`,
      5. `checkDomain q`,
      6. `rwHeight q ≤ elimAllCuts (rwHeight p) (rwCutRank p)` (exact Gentzen–Tait bound!). -/
theorem propElimAllCuts_spec {Γ : List NNFForm} (p : RWProof Γ) (hp : rwIsPropositional p) :
    let q := propElimAllCuts p hp
    rwIsPropositional q ∧
    rwCutRank q = 0 ∧
    rwIsCutFree q ∧
    rwCutCount q = 0 ∧
    rwBICount q = 0 ∧
    checkDomain q ∧
    rwHeight q ≤ elimAllCuts (rwHeight p) (rwCutRank p) := by
  let b := propElimCutsIter (rwCutRank p) p hp (Nat.le_refl _)
  have hr0 : rwCutRank b.proof = 0 := Nat.eq_zero_of_le_zero b.rank_le
  have hcc0 : rwCutCount b.proof = 0 :=
    (rwCutRank_eq_zero_iff_rwCutCount_eq_zero b.proof).mp hr0
  exact ⟨b.isProp, hr0, hr0, hcc0,
         rwIsPropositional_implies_biCount_zero b.isProp,
         rwIsPropositional_implies_checkDomain b.isProp,
         b.height_le⟩

/-- Tower height bound corollary directly matching `CutEliminationComplexity.elimAllCuts_tower_bound`. -/
theorem propElimAllCuts_height_tower_bound {Γ : List NNFForm}
    (p : RWProof Γ) (hp : rwIsPropositional p)
    {k : Nat} (hh : rwHeight p ≤ ProtocolC.CalculusConversion.tower k) :
    rwHeight (propElimAllCuts p hp) ≤
      ProtocolC.CalculusConversion.tower (k + rwCutRank p) :=
  Nat.le_trans (propElimAllCuts_spec p hp).2.2.2.2.2.2 (elimAllCuts_tower_bound (rwCutRank p) hh)


/-! =========================================================================
    PART 4. CONCRETE KERNEL-CHECKED MULTI-CUT WITNESSES
    ========================================================================= -/

private abbrev zEq : NNFForm := .eq .zero .zero
private abbrev zNeq : NNFForm := .neq .zero .zero

/-- Concrete multi-cut propositional `RWProof` combining a rank-3 nested conjunction cut
    and a rank-2 disjunction cut (cut-rank = `3`, cut-count = `2`). -/
def sampleMultiCutProof : RWProof [zEq] :=
  let conj : NNFForm := .and zEq zEq
  let disj : NNFForm := .or zEq zEq
  let p0 : RWProof [zEq, zEq] :=
    rwSubsetWeakening (fun f hf => by simp at hf ⊢; exact hf) (.reflex [] .zero)
  let pConj : RWProof [conj, zEq] := .and [zEq] zEq zEq p0 p0
  let pD0 : RWProof [zNeq, zEq] :=
    rwSubsetWeakening (fun f hf => by simp at hf ⊢; exact hf.symm) (.ax1 [] zEq rfl)
  let pDisj : RWProof [disj, zEq] := .or0 [zEq] zEq zEq p0
  let pDualDisj : RWProof [dualNNF disj, zEq] := .and [zEq] zNeq zNeq pD0 pD0
  let pRank2 : RWProof [zEq] := .cut [zEq] disj pDisj pDualDisj
  let pRank2W : RWProof [zEq, zEq] :=
    rwSubsetWeakening (fun f hf => by simp at hf ⊢; exact hf) pRank2
  let pDConj : RWProof [dualNNF conj, zEq] := .or0 [zEq] zNeq zNeq pD0
  let p1 : RWProof [.and conj zEq, zEq] := .and [zEq] conj zEq pConj pRank2W
  let p2 : RWProof [dualNNF (.and conj zEq), zEq] := .or0 [zEq] (dualNNF conj) zNeq pDConj
  .cut [zEq] (.and conj zEq) p1 p2

private theorem propSeq_zEq : ∀ f ∈ [zEq], isPropNNF f = true := by
  intro f hf; simp only [List.mem_singleton] at hf; subst hf; rfl

private theorem propSeq_pair_of {a b : NNFForm} (ha : isPropNNF a = true) (hb : isPropNNF b = true) :
    ∀ f ∈ [a, b], isPropNNF f = true := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact ha
  · exact hb

theorem sampleMultiCutProof_isProp : rwIsPropositional sampleMultiCutProof := by
  have hp0 : rwIsPropositional (rwSubsetWeakening (Δ := [zEq, zEq])
      (fun f hf => by simp at hf ⊢; exact hf) (.reflex [] .zero)) :=
    ⟨propSeq_pair_of rfl rfl, propSeq_zEq⟩
  have hpD0 : rwIsPropositional (rwSubsetWeakening (Δ := [zNeq, zEq])
      (fun f hf => by simp at hf ⊢; exact hf.symm) (.ax1 [] zEq rfl)) :=
    ⟨propSeq_pair_of rfl rfl, propSeq_pair_of rfl rfl⟩
  have hpR2 : rwIsPropositional (RWProof.cut [zEq] (.or zEq zEq)
      (.or0 [zEq] zEq zEq (rwSubsetWeakening (fun f hf => by simp at hf ⊢; exact hf) (.reflex [] .zero)))
      (.and [zEq] zNeq zNeq
        (rwSubsetWeakening (fun f hf => by simp at hf ⊢; exact hf.symm) (.ax1 [] zEq rfl))
        (rwSubsetWeakening (fun f hf => by simp at hf ⊢; exact hf.symm) (.ax1 [] zEq rfl)))) :=
    ⟨rfl, propSeq_zEq, ⟨propSeq_pair_of rfl rfl, hp0⟩, ⟨propSeq_pair_of rfl rfl, hpD0, hpD0⟩⟩
  refine ⟨rfl, propSeq_zEq,
          ⟨propSeq_pair_of rfl rfl, ⟨propSeq_pair_of rfl rfl, hp0, hp0⟩, ⟨propSeq_pair_of rfl rfl, hpR2⟩⟩,
          ⟨propSeq_pair_of rfl rfl, ⟨propSeq_pair_of rfl rfl, hpD0⟩⟩⟩

/-- **Concrete Kernel Verification of Full Multi-Cut Elimination (`sampleMultiCut_eliminated`)**:
    `sampleMultiCutProof` starts with `rwCutRank = 3` and `rwCutCount = 2`;
    `propElimAllCuts` transforms it into a literal cut-free `TargetCalculus.RWProof`
    with `rwCutRank = 0`, `rwCutCount = 0`, `rwBICount = 0`, and `checkDomain = true`! -/
theorem sampleMultiCut_eliminated :
    let q := propElimAllCuts sampleMultiCutProof sampleMultiCutProof_isProp
    rwCutRank sampleMultiCutProof = 3 ∧
    rwCutCount sampleMultiCutProof = 2 ∧
    rwCutRank q = 0 ∧
    rwIsCutFree q ∧
    rwCutCount q = 0 ∧
    rwBICount q = 0 ∧
    checkDomain q := by
  have hspec := propElimAllCuts_spec sampleMultiCutProof sampleMultiCutProof_isProp
  exact ⟨rfl, rfl, hspec.2.1, hspec.2.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩

/-- Concrete kernel verification on `sampleAndCutProof` (from `OneSidedTaitInversionAndContraction`):
    eliminates rank-2 cut completely to a literal cut-free `TargetCalculus.RWProof`! -/
theorem sampleAndCut_fully_eliminated :
    ∃ hp : rwIsPropositional sampleAndCutProof,
      let q := propElimAllCuts sampleAndCutProof hp
      rwCutRank sampleAndCutProof = 2 ∧
      rwCutRank q = 0 ∧
      rwCutCount q = 0 ∧
      rwBICount q = 0 ∧
      checkDomain q := by
  have hp : rwIsPropositional sampleAndCutProof := by
    refine ⟨rfl, propSeq_zEq,
            ⟨propSeq_pair_of rfl rfl,
              ⟨propSeq_pair_of rfl rfl, propSeq_zEq⟩,
              ⟨propSeq_pair_of rfl rfl, propSeq_zEq⟩⟩,
            ⟨propSeq_pair_of rfl rfl, ⟨propSeq_pair_of rfl rfl, propSeq_pair_of rfl rfl⟩⟩⟩
  have hspec := propElimAllCuts_spec sampleAndCutProof hp
  exact ⟨hp, rfl, hspec.2.1, hspec.2.2.2.1, hspec.2.2.2.2.1, hspec.2.2.2.2.2.1⟩

end ProtocolC.PropositionalCutEliminationRW
