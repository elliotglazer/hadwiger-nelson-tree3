/-
  Protocol C — Agent PC-TAIT-INVERSION: Constructive One-Sided Tait Proof
  Transformations on `TargetCalculus.RWProof`:
    1. Structural Admissible Rules (`rwSubsetWeakening`, `rwPermute`, `rwContract`)
       preserving `checkDomain`, `rwCutRank`, `rwBICount`, `rwCutCount`, with ZERO
       `TargetCalculus.rwLen` overhead (`rwLen out = rwLen p`).
    2. Constructive Conjunctive & Disjunctive Inversion Lemmas
       (`rwAndInvertLeft`, `rwAndInvertRight`, `rwOrInvert` plus propositional
       `Prop` and literal `Lit` variants using `RWProofCombinatorLibrary` identity
       axioms) with exact closed-form `rwLen` bounds, `checkDomain` preservation,
       and `rwBICount` preservation.
    3. Constructive Single-Step Cut-Reduction on Atomic (`ax1`) and Propositional
       (`and`/`or`) Cut Formulas (`rwElimAtomicCutLeft`, `rwReducePropositionalCut`,
       `rwReduceAndOrCutFromInversions`, `rwReduceOrAndCutFromInversions`), proving
       `checkDomain` preservation and strict `rwCutRank` drop!
    4. Concrete kernel-checked `RWProof` witnesses confirming `checkDomain`, exact
       `rwCutRank` drops (`3 → 2`, `2 → 1`, `1 → 0`), and `0` forbidden axioms.

  Pure Lean 4 (`Init` + `ProtocolC.TargetCalculus` +
  `ProtocolC.CutRankAndSubformulaComplexity` +
  `ProtocolC.RWProofCombinatorLibrary` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `native_decide`, ZERO custom axioms).
-/

import ProtocolC.TargetCalculus
import ProtocolC.CutRankAndSubformulaComplexity
import ProtocolC.RWProofCombinatorLibrary

namespace ProtocolC.OneSidedTaitInversionAndContraction

open ProtocolC.TargetCalculus
open ProtocolC.ATR0Calibration
open ProtocolC.NaturalOrderBarInductionSoundness
open ProtocolC.CutRankAndSubformulaComplexity
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting

/-! =========================================================================
    PART 0. EXACT `seqWidth` & `noShadowSeq` STRUCTURAL HELPERS
    ========================================================================= -/

/-- Exact `foldl` addition shift helper for `groupWidth` / `seqWidth`. -/
private theorem foldl_add_init (ws : List Nat) (a : Nat) :
    ws.foldl (· + ·) a = a + ws.foldl (· + ·) 0 := by
  induction ws generalizing a with
  | nil => simp
  | cons w ws ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + w), ih w]
      omega

/-- Exact `seqWidth` increment on cons: `seqWidth (f :: Γ) ≤ seqWidth Γ + nnfLen f + 1`. -/
theorem seqWidth_cons_le (f : NNFForm) (Γ : List NNFForm) :
    seqWidth (f :: Γ) ≤ seqWidth Γ + nnfLen f + 1 := by
  unfold seqWidth groupWidth
  simp only [List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_init (Γ.map nnfLen) (nnfLen f)]
  cases Γ <;> simp <;> omega

/-- Exact `seqWidth` bound for two prepended formulas. -/
theorem seqWidth_cons_cons_le (f g : NNFForm) (Γ : List NNFForm) :
    seqWidth (f :: g :: Γ) ≤ seqWidth Γ + nnfLen f + nnfLen g + 2 := by
  have h1 := seqWidth_cons_le f (g :: Γ)
  have h2 := seqWidth_cons_le g Γ
  omega

/-- Exact `seqWidth` bound for three prepended formulas. -/
theorem seqWidth_cons3_le (f g h : NNFForm) (Γ : List NNFForm) :
    seqWidth (f :: g :: h :: Γ) ≤ seqWidth Γ + nnfLen f + nnfLen g + nnfLen h + 3 := by
  have h1 := seqWidth_cons_le f (g :: h :: Γ)
  have h2 := seqWidth_cons_cons_le g h Γ
  omega

/-- `noShadowSeq` transfers across any subset inclusion `∀ f ∈ Δ, f ∈ Γ`. -/
theorem noShadowSeq_of_subset {Γ Δ : List NNFForm}
    (hsub : ∀ f ∈ Δ, f ∈ Γ) (hΓ : noShadowSeq Γ) :
    noShadowSeq Δ :=
  fun f hf => hΓ f (hsub f hf)

/-- `noShadowSeq` extracts head and tail from a cons sequent. -/
theorem noShadowSeq_cons_iff {f : NNFForm} {Γ : List NNFForm} :
    noShadowSeq (f :: Γ) ↔ (noShadowingNNF [] [] f = true ∧ noShadowSeq Γ) := by
  constructor
  · intro h
    refine ⟨h f (by simp), fun g hg => h g (List.mem_cons_of_mem f hg)⟩
  · intro ⟨hf, hΓ⟩
    exact noShadowSeq_cons_of hf hΓ


/-! =========================================================================
    PART 1. STRUCTURAL ADMISSIBLE RULES ON `RWProof`
            (`rwSubsetWeakening`, `rwPermute`, `rwContract`)
    ========================================================================= -/

/-- Exact subset weakening on `RWProof` via `.wk`. -/
def rwSubsetWeakening {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ)
    (p : RWProof Γ) : RWProof Δ :=
  .wk hsub p

theorem rwSubsetWeakening_checkDomain {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ)
    {p : RWProof Γ} (hΔ : noShadowSeq Δ) (hp : checkDomain p) :
    checkDomain (rwSubsetWeakening hsub p) :=
  ⟨hΔ, hp⟩

theorem rwSubsetWeakening_rwCutRank {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ)
    (p : RWProof Γ) :
    rwCutRank (rwSubsetWeakening hsub p) = rwCutRank p := rfl

theorem rwSubsetWeakening_rwBICount {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ)
    (p : RWProof Γ) :
    rwBICount (rwSubsetWeakening hsub p) = rwBICount p := rfl

theorem rwSubsetWeakening_rwCutCount {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ)
    (p : RWProof Γ) :
    rwCutCount (rwSubsetWeakening hsub p) = rwCutCount p := rfl

/-- Zero `rwLen` overhead for `rwSubsetWeakening`. -/
theorem rwSubsetWeakening_rwLen {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ)
    (p : RWProof Γ) :
    rwLen (rwSubsetWeakening hsub p) = rwLen p := rfl

/-- Exact sequent permutation (`Γ ↔ Δ` as sets) on `RWProof`. -/
def rwPermute {Γ Δ : List NNFForm} (heqv : ∀ f, f ∈ Γ ↔ f ∈ Δ)
    (p : RWProof Γ) : RWProof Δ :=
  .wk (fun f hf => (heqv f).mp hf) p

/-- `rwPermute` preserves `checkDomain` UNCONDITIONALLY (zero extra `noShadowSeq` hypothesis!). -/
theorem rwPermute_checkDomain {Γ Δ : List NNFForm} (heqv : ∀ f, f ∈ Γ ↔ f ∈ Δ)
    {p : RWProof Γ} (hp : checkDomain p) :
    checkDomain (rwPermute heqv p) := by
  have hΓ : noShadowSeq Γ := checkDomain_conclusion_noShadow p hp
  have hΔ : noShadowSeq Δ := noShadowSeq_of_subset (fun f hf => (heqv f).mpr hf) hΓ
  exact ⟨hΔ, hp⟩

theorem rwPermute_metrics {Γ Δ : List NNFForm} (heqv : ∀ f, f ∈ Γ ↔ f ∈ Δ)
    (p : RWProof Γ) :
    rwCutRank (rwPermute heqv p) = rwCutRank p ∧
    rwBICount (rwPermute heqv p) = rwBICount p ∧
    rwCutCount (rwPermute heqv p) = rwCutCount p ∧
    rwLen (rwPermute heqv p) = rwLen p :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **Constructive Contraction Admissibility (`rwContract`)**:
    Given `RWProof (φ :: φ :: Γ)`, produces `RWProof (φ :: Γ)` preserving
    `checkDomain`, `rwCutRank`, `rwBICount`, `rwCutCount`, with ZERO `rwLen` blowup! -/
def rwContract {φ : NNFForm} {Γ : List NNFForm}
    (p : RWProof (φ :: φ :: Γ)) : RWProof (φ :: Γ) :=
  .wk (fun f hf => by
    simp only [List.mem_cons] at hf ⊢
    rcases hf with rfl | rfl | htail
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr htail) p

/-- `rwContract` preserves `checkDomain` UNCONDITIONALLY. -/
theorem rwContract_checkDomain {φ : NNFForm} {Γ : List NNFForm}
    {p : RWProof (φ :: φ :: Γ)} (hp : checkDomain p) :
    checkDomain (rwContract p) := by
  have hns : noShadowSeq (φ :: φ :: Γ) := checkDomain_conclusion_noShadow p hp
  have hns' : noShadowSeq (φ :: Γ) :=
    noShadowSeq_of_subset (fun f hf => List.mem_cons_of_mem φ hf) hns
  exact ⟨hns', hp⟩

/-- `rwContract` preserves exact `rwCutRank`, `rwBICount`, `rwCutCount`, and adds ZERO `rwLen`! -/
theorem rwContract_metrics {φ : NNFForm} {Γ : List NNFForm}
    (p : RWProof (φ :: φ :: Γ)) :
    rwCutRank (rwContract p) = rwCutRank p ∧
    rwBICount (rwContract p) = rwBICount p ∧
    rwCutCount (rwContract p) = rwCutCount p ∧
    rwLen (rwContract p) = rwLen p :=
  ⟨rfl, rfl, rfl, rfl⟩


/-! =========================================================================
    PART 1B. CUT-FREE, BI-FREE PROPOSITIONAL IDENTITY TAUTOLOGY
             & CONJUNCTIVE / DISJUNCTIVE INVERSION LEMMAS
    ========================================================================= -/

/-- Quantifier-free (propositional) `NNFForm` predicate (literals closed under `and`, `or`). -/
def isQuantFreeNNF : NNFForm → Bool
  | .eq _ _ => true
  | .neq _ _ => true
  | .mem _ _ => true
  | .nmem _ _ => true
  | .and f1 f2 => isQuantFreeNNF f1 && isQuantFreeNNF f2
  | .or f1 f2 => isQuantFreeNNF f1 && isQuantFreeNNF f2
  | .all _ _ => false
  | .ex _ _ => false
  | .allSet _ _ => false
  | .exSet _ _ => false

theorem isQuantFreeNNF_noShadow (φ : NNFForm) (hqf : isQuantFreeNNF φ = true) :
    noShadowingNNF [] [] φ = true := by
  induction φ with
  | eq _ _ => rfl
  | neq _ _ => rfl
  | mem _ _ => rfl
  | nmem _ _ => rfl
  | and f1 f2 ih1 ih2 =>
      simp only [isQuantFreeNNF, Bool.and_eq_true] at hqf
      simp only [noShadowingNNF, ih1 hqf.1, ih2 hqf.2]; rfl
  | or f1 f2 ih1 ih2 =>
      simp only [isQuantFreeNNF, Bool.and_eq_true] at hqf
      simp only [noShadowingNNF, ih1 hqf.1, ih2 hqf.2]; rfl
  | all _ _ _ => cases hqf
  | ex _ _ _ => cases hqf
  | allSet _ _ _ => cases hqf
  | exSet _ _ _ => cases hqf

/-- Cut-free, BI-free, `checkDomain`-certified identity tautology `[dualNNF φ, φ]`
    for ANY quantifier-free `NNFForm` `φ` (built purely from `certLitTaut`, `and`, `or0`, `or1`, `wk`). -/
def certPropTaut : (φ : NNFForm) → isQuantFreeNNF φ = true → CertRW [dualNNF φ, φ]
  | .eq t1 t2, _ => certLitTaut (.eq t1 t2) rfl
  | .neq t1 t2, _ => certLitTaut (.neq t1 t2) rfl
  | .mem t X, _ => certLitTaut (.mem t X) rfl
  | .nmem t X, _ => certLitTaut (.nmem t X) rfl
  | .and a b, hqf =>
      have ha : isQuantFreeNNF a = true := by simp [isQuantFreeNNF] at hqf; exact hqf.1
      have hb : isQuantFreeNNF b = true := by simp [isQuantFreeNNF] at hqf; exact hqf.2
      have hnsa : noShadowingNNF [] [] a = true := isQuantFreeNNF_noShadow a ha
      have hnsb : noShadowingNNF [] [] b = true := isQuantFreeNNF_noShadow b hb
      have hnsAnd : noShadowingNNF [] [] (.and a b) = true := by simp [noShadowingNNF, hnsa, hnsb]
      have hnsOr : noShadowingNNF [] [] (.or (dualNNF a) (dualNNF b)) = true := by
        simp [noShadowingNNF, noShadowing_dual hnsa, noShadowing_dual hnsb]
      let ta : CertRW [dualNNF a, a] := certPropTaut a ha
      let tb : CertRW [dualNNF b, b] := certPropTaut b hb
      let pA : CertRW [a, .or (dualNNF a) (dualNNF b)] :=
        certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_pair hnsa hnsOr)
          (certOrIntroLeft (dualNNF a) (dualNNF b) (noShadowing_dual hnsa) (noShadowing_dual hnsb)
            (noShadowSeq_singleton hnsa) ta)
      let pB : CertRW [b, .or (dualNNF a) (dualNNF b)] :=
        certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_pair hnsb hnsOr)
          (certOrIntroRight (dualNNF a) (dualNNF b) (noShadowing_dual hnsa) (noShadowing_dual hnsb)
            (noShadowSeq_singleton hnsb) tb)
      let pAnd : CertRW [.and a b, .or (dualNNF a) (dualNNF b)] :=
        certAndIntro hnsa hnsb (noShadowSeq_singleton hnsOr) pA pB
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
        (noShadowSeq_pair hnsOr hnsAnd) pAnd
  | .or a b, hqf =>
      have ha : isQuantFreeNNF a = true := by simp [isQuantFreeNNF] at hqf; exact hqf.1
      have hb : isQuantFreeNNF b = true := by simp [isQuantFreeNNF] at hqf; exact hqf.2
      have hnsa : noShadowingNNF [] [] a = true := isQuantFreeNNF_noShadow a ha
      have hnsb : noShadowingNNF [] [] b = true := isQuantFreeNNF_noShadow b hb
      have hnsOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, hnsa, hnsb]
      let ta : CertRW [a, dualNNF a] :=
        certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_pair hnsa (noShadowing_dual hnsa)) (certPropTaut a ha)
      let tb : CertRW [b, dualNNF b] :=
        certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_pair hnsb (noShadowing_dual hnsb)) (certPropTaut b hb)
      let pA : CertRW [dualNNF a, .or a b] :=
        certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_pair (noShadowing_dual hnsa) hnsOr)
          (certOrIntroLeft a b hnsa hnsb (noShadowSeq_singleton (noShadowing_dual hnsa)) ta)
      let pB : CertRW [dualNNF b, .or a b] :=
        certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
          (noShadowSeq_pair (noShadowing_dual hnsb) hnsOr)
          (certOrIntroRight a b hnsa hnsb (noShadowSeq_singleton (noShadowing_dual hnsb)) tb)
      certAndIntro (noShadowing_dual hnsa) (noShadowing_dual hnsb)
        (noShadowSeq_singleton hnsOr) pA pB
  | .all _ _, hqf => False.elim (by cases hqf)
  | .ex _ _, hqf => False.elim (by cases hqf)
  | .allSet _ _, hqf => False.elim (by cases hqf)
  | .exSet _ _, hqf => False.elim (by cases hqf)

/-- `certLitTaut` has zero BI inferences and is cut-free. -/
theorem certLitTaut_bi_and_cut_free (lit : NNFForm) (hlit : isLiteralNNF lit = true) :
    rwBICount (certLitTaut lit hlit).1 = 0 ∧ rwCutRank (certLitTaut lit hlit).1 = 0 := by
  cases lit <;> simp [isLiteralNNF] at hlit <;> exact ⟨rfl, rfl⟩

/-- `certPropTaut` has zero BI inferences and is cut-free for ALL quantifier-free `NNFForm`! -/
theorem certPropTaut_bi_and_cut_free (φ : NNFForm) (hqf : isQuantFreeNNF φ = true) :
    rwBICount (certPropTaut φ hqf).1 = 0 ∧ rwCutRank (certPropTaut φ hqf).1 = 0 := by
  induction φ with
  | eq t1 t2 => exact certLitTaut_bi_and_cut_free (.eq t1 t2) rfl
  | neq t1 t2 => exact certLitTaut_bi_and_cut_free (.neq t1 t2) rfl
  | mem t X => exact certLitTaut_bi_and_cut_free (.mem t X) rfl
  | nmem t X => exact certLitTaut_bi_and_cut_free (.nmem t X) rfl
  | and a b iha ihb =>
      have ha : isQuantFreeNNF a = true := by simp [isQuantFreeNNF] at hqf; exact hqf.1
      have hb : isQuantFreeNNF b = true := by simp [isQuantFreeNNF] at hqf; exact hqf.2
      rcases iha ha with ⟨hb1, hc1⟩
      rcases ihb hb with ⟨hb2, hc2⟩
      unfold certPropTaut
      dsimp only [certWk, certAndIntro, certOrIntroLeft, certOrIntroRight]
      simp [rwBICount, rwCutRank, hb1, hb2, hc1, hc2]
  | or a b iha ihb =>
      have ha : isQuantFreeNNF a = true := by simp [isQuantFreeNNF] at hqf; exact hqf.1
      have hb : isQuantFreeNNF b = true := by simp [isQuantFreeNNF] at hqf; exact hqf.2
      rcases iha ha with ⟨hb1, hc1⟩
      rcases ihb hb with ⟨hb2, hc2⟩
      unfold certPropTaut
      dsimp only [certWk, certAndIntro, certOrIntroLeft, certOrIntroRight]
      simp [rwBICount, rwCutRank, hb1, hb2, hc1, hc2]
  | all _ _ _ => cases hqf
  | ex _ _ _ => cases hqf
  | allSet _ _ _ => cases hqf
  | exSet _ _ _ => cases hqf

/-! ### Conjunctive & Disjunctive Inversion on Arbitrary Side Sequent `Γ` -/

/-- Parametric conjunctive left inversion on arbitrary side sequent `Γ`:
    from `CertRW (.and A B :: Γ)` and an identity tautology `tautA : CertRW [dualNNF A, A]`,
    produces `CertRW (A :: Γ)` via a single cut on `.and A B`. -/
def rwAndInvertLeftWith {A B : NNFForm} {Γ : List NNFForm}
    (tautA : CertRW [dualNNF A, A])
    (p : CertRW (.and A B :: Γ)) : CertRW (A :: Γ) :=
  have hns : noShadowSeq (.and A B :: Γ) := checkDomain_conclusion_noShadow p.1 p.2
  have hnsAnd : noShadowingNNF [] [] (.and A B) = true := (noShadowSeq_cons_iff.mp hns).1
  have hnsΓ : noShadowSeq Γ := (noShadowSeq_cons_iff.mp hns).2
  have hnsA : noShadowingNNF [] [] A = true := by simp [noShadowingNNF] at hnsAnd; exact hnsAnd.1
  have hnsB : noShadowingNNF [] [] B = true := by simp [noShadowingNNF] at hnsAnd; exact hnsAnd.2
  let hAΓ : noShadowSeq (A :: Γ) := noShadowSeq_cons_of hnsA hnsΓ
  let pW : CertRW (.and A B :: A :: Γ) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf ⊢
      rcases hf with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (Or.inr htail)) (noShadowSeq_cons_of hnsAnd hAΓ) p
  let tautW : CertRW (dualNNF A :: A :: Γ) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) (noShadowSeq_cons_of (noShadowing_dual hnsA) hAΓ) tautA
  let pOr : CertRW (.or (dualNNF A) (dualNNF B) :: A :: Γ) :=
    certOrIntroLeft (dualNNF A) (dualNNF B) (noShadowing_dual hnsA) (noShadowing_dual hnsB) hAΓ tautW
  certCut (.and A B) hAΓ pW pOr

/-- Parametric conjunctive right inversion on arbitrary side sequent `Γ`. -/
def rwAndInvertRightWith {A B : NNFForm} {Γ : List NNFForm}
    (tautB : CertRW [dualNNF B, B])
    (p : CertRW (.and A B :: Γ)) : CertRW (B :: Γ) :=
  have hns : noShadowSeq (.and A B :: Γ) := checkDomain_conclusion_noShadow p.1 p.2
  have hnsAnd : noShadowingNNF [] [] (.and A B) = true := (noShadowSeq_cons_iff.mp hns).1
  have hnsΓ : noShadowSeq Γ := (noShadowSeq_cons_iff.mp hns).2
  have hnsA : noShadowingNNF [] [] A = true := by simp [noShadowingNNF] at hnsAnd; exact hnsAnd.1
  have hnsB : noShadowingNNF [] [] B = true := by simp [noShadowingNNF] at hnsAnd; exact hnsAnd.2
  let hBΓ : noShadowSeq (B :: Γ) := noShadowSeq_cons_of hnsB hnsΓ
  let pW : CertRW (.and A B :: B :: Γ) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf ⊢
      rcases hf with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (Or.inr htail)) (noShadowSeq_cons_of hnsAnd hBΓ) p
  let tautW : CertRW (dualNNF B :: B :: Γ) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) (noShadowSeq_cons_of (noShadowing_dual hnsB) hBΓ) tautB
  let pOr : CertRW (.or (dualNNF A) (dualNNF B) :: B :: Γ) :=
    certOrIntroRight (dualNNF A) (dualNNF B) (noShadowing_dual hnsA) (noShadowing_dual hnsB) hBΓ tautW
  certCut (.and A B) hBΓ pW pOr

/-- Parametric disjunctive inversion on arbitrary side sequent `Γ`:
    from `CertRW (.or A B :: Γ)` and identity tautologies for `A` and `B`,
    produces `CertRW (A :: B :: Γ)` via a single cut on `.or A B`. -/
def rwOrInvertWith {A B : NNFForm} {Γ : List NNFForm}
    (tautA : CertRW [dualNNF A, A])
    (tautB : CertRW [dualNNF B, B])
    (p : CertRW (.or A B :: Γ)) : CertRW (A :: B :: Γ) :=
  have hns : noShadowSeq (.or A B :: Γ) := checkDomain_conclusion_noShadow p.1 p.2
  have hnsOr : noShadowingNNF [] [] (.or A B) = true := (noShadowSeq_cons_iff.mp hns).1
  have hnsΓ : noShadowSeq Γ := (noShadowSeq_cons_iff.mp hns).2
  have hnsA : noShadowingNNF [] [] A = true := by simp [noShadowingNNF] at hnsOr; exact hnsOr.1
  have hnsB : noShadowingNNF [] [] B = true := by simp [noShadowingNNF] at hnsOr; exact hnsOr.2
  let hABΓ : noShadowSeq (A :: B :: Γ) := noShadowSeq_cons_of hnsA (noShadowSeq_cons_of hnsB hnsΓ)
  let pW : CertRW (.or A B :: A :: B :: Γ) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf ⊢
      rcases hf with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr htail))) (noShadowSeq_cons_of hnsOr hABΓ) p
  let tA : CertRW (dualNNF A :: A :: B :: Γ) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) (noShadowSeq_cons_of (noShadowing_dual hnsA) hABΓ) tautA
  let tB : CertRW (dualNNF B :: A :: B :: Γ) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))) (noShadowSeq_cons_of (noShadowing_dual hnsB) hABΓ) tautB
  let pAnd : CertRW (.and (dualNNF A) (dualNNF B) :: A :: B :: Γ) :=
    certAndIntro (noShadowing_dual hnsA) (noShadowing_dual hnsB) hABΓ tA tB
  certCut (.or A B) hABΓ pW pAnd

/-- Exact `rwBICount` preservation equations for parametric inversions. -/
theorem rwAndInvertLeftWith_biCount {A B : NNFForm} {Γ : List NNFForm}
    (tautA : CertRW [dualNNF A, A]) (p : CertRW (.and A B :: Γ)) :
    rwBICount (rwAndInvertLeftWith tautA p).1 = rwBICount p.1 + rwBICount tautA.1 := rfl

theorem rwAndInvertRightWith_biCount {A B : NNFForm} {Γ : List NNFForm}
    (tautB : CertRW [dualNNF B, B]) (p : CertRW (.and A B :: Γ)) :
    rwBICount (rwAndInvertRightWith tautB p).1 = rwBICount p.1 + rwBICount tautB.1 := rfl

theorem rwOrInvertWith_biCount {A B : NNFForm} {Γ : List NNFForm}
    (tautA : CertRW [dualNNF A, A]) (tautB : CertRW [dualNNF B, B])
    (p : CertRW (.or A B :: Γ)) :
    rwBICount (rwOrInvertWith tautA tautB p).1 =
      rwBICount p.1 + (rwBICount tautA.1 + rwBICount tautB.1) := rfl

/-- Exact closed-form `rwLen` upper bound for `rwAndInvertLeftWith` on arbitrary `Γ`. -/
theorem rwAndInvertLeftWith_rwLen_le {A B : NNFForm} {Γ : List NNFForm}
    (tautA : CertRW [dualNNF A, A]) (p : CertRW (.and A B :: Γ)) :
    rwLen (rwAndInvertLeftWith tautA p).1 ≤
      23 + 4 * seqWidth Γ + 10 * nnfLen A + 5 * nnfLen B + rwLen p.1 + rwLen tautA.1 := by
  unfold rwAndInvertLeftWith
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, certOrIntroLeft_rwLen]
  have hs1 := seqWidth_cons_le A Γ
  have hs2 := seqWidth_cons_le (.or (dualNNF A) (dualNNF B)) (A :: Γ)
  have hdA := nnfLen_dualNNF_le A
  have hdB := nnfLen_dualNNF_le B
  simp only [nnfLen] at hs2 ⊢
  omega

/-- Exact closed-form `rwLen` upper bound for `rwAndInvertRightWith` on arbitrary `Γ`. -/
theorem rwAndInvertRightWith_rwLen_le {A B : NNFForm} {Γ : List NNFForm}
    (tautB : CertRW [dualNNF B, B]) (p : CertRW (.and A B :: Γ)) :
    rwLen (rwAndInvertRightWith tautB p).1 ≤
      23 + 4 * seqWidth Γ + 5 * nnfLen A + 10 * nnfLen B + rwLen p.1 + rwLen tautB.1 := by
  unfold rwAndInvertRightWith
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, certOrIntroRight_rwLen]
  have hs1 := seqWidth_cons_le B Γ
  have hs2 := seqWidth_cons_le (.or (dualNNF A) (dualNNF B)) (B :: Γ)
  have hdA := nnfLen_dualNNF_le A
  have hdB := nnfLen_dualNNF_le B
  simp only [nnfLen] at hs2 ⊢
  omega

/-- Exact closed-form `rwLen` upper bound for `rwOrInvertWith` on arbitrary `Γ`. -/
theorem rwOrInvertWith_rwLen_le {A B : NNFForm} {Γ : List NNFForm}
    (tautA : CertRW [dualNNF A, A]) (tautB : CertRW [dualNNF B, B])
    (p : CertRW (.or A B :: Γ)) :
    rwLen (rwOrInvertWith tautA tautB p).1 ≤
      28 + 4 * seqWidth Γ + 9 * nnfLen A + 9 * nnfLen B +
        rwLen p.1 + rwLen tautA.1 + rwLen tautB.1 := by
  unfold rwOrInvertWith
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, certAndIntro_rwLen]
  have hs1 := seqWidth_cons_cons_le A B Γ
  have hs2 := seqWidth_cons_le (.and (dualNNF A) (dualNNF B)) (A :: B :: Γ)
  have hdA := nnfLen_dualNNF_le A
  have hdB := nnfLen_dualNNF_le B
  simp only [nnfLen] at hs2 ⊢
  omega

/-- General conjunctive left inversion (`rwAndInvertLeft`) for ANY shadowing-free `A, B` and `Γ`
    using `RWProofCombinatorLibrary` (`rwProof_alpha_tautology`). -/
def rwAndInvertLeft {A B : NNFForm} {Γ : List NNFForm}
    (p : CertRW (.and A B :: Γ)) : CertRW (A :: Γ) :=
  have hns : noShadowSeq (.and A B :: Γ) := checkDomain_conclusion_noShadow p.1 p.2
  have hnsAnd : noShadowingNNF [] [] (.and A B) = true := (noShadowSeq_cons_iff.mp hns).1
  have hnsA : noShadowingNNF [] [] A = true := by simp [noShadowingNNF] at hnsAnd; exact hnsAnd.1
  rwAndInvertLeftWith (rwProof_alpha_tautology A hnsA) p

/-- General conjunctive right inversion (`rwAndInvertRight`) for ANY shadowing-free `A, B` and `Γ`. -/
def rwAndInvertRight {A B : NNFForm} {Γ : List NNFForm}
    (p : CertRW (.and A B :: Γ)) : CertRW (B :: Γ) :=
  have hns : noShadowSeq (.and A B :: Γ) := checkDomain_conclusion_noShadow p.1 p.2
  have hnsAnd : noShadowingNNF [] [] (.and A B) = true := (noShadowSeq_cons_iff.mp hns).1
  have hnsB : noShadowingNNF [] [] B = true := by simp [noShadowingNNF] at hnsAnd; exact hnsAnd.2
  rwAndInvertRightWith (rwProof_alpha_tautology B hnsB) p

/-- General disjunctive inversion (`rwOrInvert`) for ANY shadowing-free `A, B` and `Γ`. -/
def rwOrInvert {A B : NNFForm} {Γ : List NNFForm}
    (p : CertRW (.or A B :: Γ)) : CertRW (A :: B :: Γ) :=
  have hns : noShadowSeq (.or A B :: Γ) := checkDomain_conclusion_noShadow p.1 p.2
  have hnsOr : noShadowingNNF [] [] (.or A B) = true := (noShadowSeq_cons_iff.mp hns).1
  have hnsA : noShadowingNNF [] [] A = true := by simp [noShadowingNNF] at hnsOr; exact hnsOr.1
  have hnsB : noShadowingNNF [] [] B = true := by simp [noShadowingNNF] at hnsOr; exact hnsOr.2
  rwOrInvertWith (rwProof_alpha_tautology A hnsA) (rwProof_alpha_tautology B hnsB) p

/-- Propositional (quantifier-free) inversions with EXACT `rwBICount` preservation! -/
def rwAndInvertLeftProp {A B : NNFForm} {Γ : List NNFForm}
    (hA : isQuantFreeNNF A = true) (p : CertRW (.and A B :: Γ)) : CertRW (A :: Γ) :=
  rwAndInvertLeftWith (certPropTaut A hA) p

def rwAndInvertRightProp {A B : NNFForm} {Γ : List NNFForm}
    (hB : isQuantFreeNNF B = true) (p : CertRW (.and A B :: Γ)) : CertRW (B :: Γ) :=
  rwAndInvertRightWith (certPropTaut B hB) p

def rwOrInvertProp {A B : NNFForm} {Γ : List NNFForm}
    (hA : isQuantFreeNNF A = true) (hB : isQuantFreeNNF B = true)
    (p : CertRW (.or A B :: Γ)) : CertRW (A :: B :: Γ) :=
  rwOrInvertWith (certPropTaut A hA) (certPropTaut B hB) p

theorem rwAndInvertLeftProp_biCount {A B : NNFForm} {Γ : List NNFForm}
    (hA : isQuantFreeNNF A = true) (p : CertRW (.and A B :: Γ)) :
    rwBICount (rwAndInvertLeftProp hA p).1 = rwBICount p.1 := by
  rw [rwAndInvertLeftProp, rwAndInvertLeftWith_biCount, (certPropTaut_bi_and_cut_free A hA).1, Nat.add_zero]

theorem rwAndInvertRightProp_biCount {A B : NNFForm} {Γ : List NNFForm}
    (hB : isQuantFreeNNF B = true) (p : CertRW (.and A B :: Γ)) :
    rwBICount (rwAndInvertRightProp hB p).1 = rwBICount p.1 := by
  rw [rwAndInvertRightProp, rwAndInvertRightWith_biCount, (certPropTaut_bi_and_cut_free B hB).1, Nat.add_zero]

theorem rwOrInvertProp_biCount {A B : NNFForm} {Γ : List NNFForm}
    (hA : isQuantFreeNNF A = true) (hB : isQuantFreeNNF B = true)
    (p : CertRW (.or A B :: Γ)) :
    rwBICount (rwOrInvertProp hA hB p).1 = rwBICount p.1 := by
  rw [rwOrInvertProp, rwOrInvertWith_biCount,
      (certPropTaut_bi_and_cut_free A hA).1, (certPropTaut_bi_and_cut_free B hB).1]
  rfl

/-- Fast literal inversions using `certLitTaut` with explicit linear closed-form `rwLen` bounds
    AND exact `rwBICount` preservation! -/
def rwAndInvertLeftLit {A B : NNFForm} {Γ : List NNFForm}
    (hA : isLiteralNNF A = true) (p : CertRW (.and A B :: Γ)) : CertRW (A :: Γ) :=
  rwAndInvertLeftWith (certLitTaut A hA) p

def rwAndInvertRightLit {A B : NNFForm} {Γ : List NNFForm}
    (hB : isLiteralNNF B = true) (p : CertRW (.and A B :: Γ)) : CertRW (B :: Γ) :=
  rwAndInvertRightWith (certLitTaut B hB) p

def rwOrInvertLit {A B : NNFForm} {Γ : List NNFForm}
    (hA : isLiteralNNF A = true) (hB : isLiteralNNF B = true)
    (p : CertRW (.or A B :: Γ)) : CertRW (A :: B :: Γ) :=
  rwOrInvertWith (certLitTaut A hA) (certLitTaut B hB) p

theorem rwAndInvertLeftLit_biCount {A B : NNFForm} {Γ : List NNFForm}
    (hA : isLiteralNNF A = true) (p : CertRW (.and A B :: Γ)) :
    rwBICount (rwAndInvertLeftLit hA p).1 = rwBICount p.1 := by
  rw [rwAndInvertLeftLit, rwAndInvertLeftWith_biCount, (certLitTaut_bi_and_cut_free A hA).1, Nat.add_zero]

theorem rwAndInvertRightLit_biCount {A B : NNFForm} {Γ : List NNFForm}
    (hB : isLiteralNNF B = true) (p : CertRW (.and A B :: Γ)) :
    rwBICount (rwAndInvertRightLit hB p).1 = rwBICount p.1 := by
  rw [rwAndInvertRightLit, rwAndInvertRightWith_biCount, (certLitTaut_bi_and_cut_free B hB).1, Nat.add_zero]

theorem rwOrInvertLit_biCount {A B : NNFForm} {Γ : List NNFForm}
    (hA : isLiteralNNF A = true) (hB : isLiteralNNF B = true)
    (p : CertRW (.or A B :: Γ)) :
    rwBICount (rwOrInvertLit hA hB p).1 = rwBICount p.1 := by
  rw [rwOrInvertLit, rwOrInvertWith_biCount,
      (certLitTaut_bi_and_cut_free A hA).1, (certLitTaut_bi_and_cut_free B hB).1]
  rfl

theorem rwAndInvertLeftLit_rwLen_le {A B : NNFForm} {Γ : List NNFForm}
    (hA : isLiteralNNF A = true) (p : CertRW (.and A B :: Γ)) :
    rwLen (rwAndInvertLeftLit hA p).1 ≤
      36 + 4 * seqWidth Γ + 13 * nnfLen A + 5 * nnfLen B + rwLen p.1 := by
  have h1 := rwAndInvertLeftWith_rwLen_le (certLitTaut A hA) p
  have h2 := certLitTaut_rwLen_le A hA
  exact Nat.le_trans h1 (by omega)

theorem rwAndInvertRightLit_rwLen_le {A B : NNFForm} {Γ : List NNFForm}
    (hB : isLiteralNNF B = true) (p : CertRW (.and A B :: Γ)) :
    rwLen (rwAndInvertRightLit hB p).1 ≤
      36 + 4 * seqWidth Γ + 5 * nnfLen A + 13 * nnfLen B + rwLen p.1 := by
  have h1 := rwAndInvertRightWith_rwLen_le (certLitTaut B hB) p
  have h2 := certLitTaut_rwLen_le B hB
  exact Nat.le_trans h1 (by omega)

theorem rwOrInvertLit_rwLen_le {A B : NNFForm} {Γ : List NNFForm}
    (hA : isLiteralNNF A = true) (hB : isLiteralNNF B = true)
    (p : CertRW (.or A B :: Γ)) :
    rwLen (rwOrInvertLit hA hB p).1 ≤
      54 + 4 * seqWidth Γ + 12 * nnfLen A + 12 * nnfLen B + rwLen p.1 := by
  have h1 := rwOrInvertWith_rwLen_le (certLitTaut A hA) (certLitTaut B hB) p
  have h2 := certLitTaut_rwLen_le A hA
  have h3 := certLitTaut_rwLen_le B hB
  exact Nat.le_trans h1 (by omega)


/-! =========================================================================
    PART 2. CONSTRUCTIVE CUT-REDUCTION ON ATOMIC & PROPOSITIONAL CUTS
    ========================================================================= -/

/-- **Atomic `ax1` Cut Elimination (`rwElimAtomicCutLeft`)**:
    A cut whose left premise is `ax1 side a hatom : RWProof (a :: dualNNF a :: side)`
    and right premise is `p2 : RWProof (dualNNF a :: dualNNF a :: side)` eliminates the cut
    completely by contracting `p2` to `RWProof (dualNNF a :: side)`. -/
def rwElimAtomicCutLeft {a : NNFForm} {side : List NNFForm}
    (p2 : RWProof (dualNNF a :: dualNNF a :: side)) : RWProof (dualNNF a :: side) :=
  rwContract p2

/-- Atomic cut elimination preserves `checkDomain`, preserves `rwBICount`, strictly drops
    `rwCutCount` by `1`, strictly drops `rwLen`, and drops `rwCutRank`! -/
theorem rwElimAtomicCutLeft_properties {a : NNFForm} {side : List NNFForm}
    (hatom : isAtomNNF a = true)
    (p2 : RWProof (dualNNF a :: dualNNF a :: side))
    (hp2 : checkDomain p2) :
    let unreduced := RWProof.cut (dualNNF a :: side) a (.ax1 side a hatom) p2
    let reduced := rwElimAtomicCutLeft p2
    checkDomain reduced ∧
    rwBICount reduced = rwBICount unreduced ∧
    rwCutCount reduced + 1 = rwCutCount unreduced ∧
    rwCutRank reduced ≤ rwCutRank unreduced ∧
    (rwCutRank p2 = 0 → rwCutRank reduced < rwCutRank unreduced) ∧
    rwLen reduced < rwLen unreduced := by
  refine ⟨rwContract_checkDomain hp2, ?_, ?_, ?_, ?_, ?_⟩
  · simp [rwElimAtomicCutLeft, rwContract, rwBICount]
  · simp only [rwElimAtomicCutLeft, rwContract, rwCutCount]; omega
  · simp only [rwElimAtomicCutLeft, rwContract, rwCutRank]; omega
  · intro h0
    simp only [rwElimAtomicCutLeft, rwContract, rwCutRank, h0]
    omega
  · simp only [rwElimAtomicCutLeft, rwContract, rwLen]
    omega

/-- Data unpacked from a root `.and` introduction of an `RWProof`. -/
private structure AndUnpack (Γ : List NNFForm) where
  side : List NNFForm
  a : NNFForm
  b : NNFForm
  heq : Γ = .and a b :: side
  pA : RWProof (a :: side)
  pB : RWProof (b :: side)

/-- Data unpacked from a root `.or0` or `.or1` introduction of an `RWProof`. -/
private structure OrUnpack (Γ : List NNFForm) where
  side : List NNFForm
  a : NNFForm
  b : NNFForm
  heq : Γ = .or a b :: side
  branch : Sum (RWProof (a :: side)) (RWProof (b :: side))

/-- Unpack an `.and` introduction at the root of an `RWProof` without nested GADT matches. -/
private def unpackAnd? : {Γ : List NNFForm} → RWProof Γ → Option (AndUnpack Γ)
  | _, .and s a b p1 p2 => some ⟨s, a, b, rfl, p1, p2⟩
  | _, _ => none

/-- Unpack an `.or0` or `.or1` introduction at the root of an `RWProof`. -/
private def unpackOr? : {Γ : List NNFForm} → RWProof Γ → Option (OrUnpack Γ)
  | _, .or0 s a b p1 => some ⟨s, a, b, rfl, .inl p1⟩
  | _, .or1 s a b p2 => some ⟨s, a, b, rfl, .inr p2⟩
  | _, _ => none

private theorem unpackAnd_spec {Γ : List NNFForm} {p : RWProof Γ}
    {s : List NNFForm} {a b : NNFForm} {heq : Γ = .and a b :: s}
    {p1 : RWProof (a :: s)} {p2 : RWProof (b :: s)}
    (h : unpackAnd? p = some ⟨s, a, b, heq, p1, p2⟩) :
    (checkDomain p → checkDomain p1 ∧ checkDomain p2) ∧
    rwCutRank p1 ≤ rwCutRank p ∧ rwCutRank p2 ≤ rwCutRank p ∧
    rwBICount p1 ≤ rwBICount p ∧ rwBICount p2 ≤ rwBICount p := by
  cases p <;> simp only [unpackAnd?] at h <;> cases h
  refine ⟨fun hcd => ⟨hcd.2.1, hcd.2.2⟩, ?_, ?_, ?_, ?_⟩
  · simp only [rwCutRank]; omega
  · simp only [rwCutRank]; omega
  · simp only [rwBICount]; omega
  · simp only [rwBICount]; omega

private theorem unpackOr_spec_inl {Γ : List NNFForm} {p : RWProof Γ}
    {s : List NNFForm} {a b : NNFForm} {heq : Γ = .or a b :: s}
    {p1 : RWProof (a :: s)}
    (h : unpackOr? p = some ⟨s, a, b, heq, .inl p1⟩) :
    (checkDomain p → checkDomain p1) ∧
    rwCutRank p1 ≤ rwCutRank p ∧
    rwBICount p1 ≤ rwBICount p := by
  cases p <;> simp only [unpackOr?] at h <;> cases h
  exact ⟨fun hcd => hcd.2, Nat.le_refl _, Nat.le_refl _⟩

private theorem unpackOr_spec_inr {Γ : List NNFForm} {p : RWProof Γ}
    {s : List NNFForm} {a b : NNFForm} {heq : Γ = .or a b :: s}
    {p2 : RWProof (b :: s)}
    (h : unpackOr? p = some ⟨s, a, b, heq, .inr p2⟩) :
    (checkDomain p → checkDomain p2) ∧
    rwCutRank p2 ≤ rwCutRank p ∧
    rwBICount p2 ≤ rwBICount p := by
  cases p <;> simp only [unpackOr?] at h <;> cases h
  exact ⟨fun hcd => hcd.2, Nat.le_refl _, Nat.le_refl _⟩

/-- **Single-Step Gentzen–Tait Propositional Key-Case Cut Reducer (`rwReducePropositionalCut`)**:
    Reduces principal propositional cuts on `(.and A B)` / `(.or A B)` directly into
    a cut on the active immediate subformula `A` or `B`! -/
def rwReducePropositionalCut : {Γ : List NNFForm} → RWProof Γ → RWProof Γ
  | _, .cut side (.and A B) p1 p2 =>
      match unpackAnd? p1, unpackOr? p2 with
      | some ⟨s1, a1, b1, heq1, pA, pB⟩, some ⟨s2, a2, b2, heq2, branch⟩ =>
          have h1 : (a1 = A ∧ b1 = B) ∧ s1 = side := by
            injection heq1 with hhd htl
            injection hhd with ha hb
            exact ⟨⟨ha.symm, hb.symm⟩, htl.symm⟩
          have h2 : (a2 = dualNNF A ∧ b2 = dualNNF B) ∧ s2 = side := by
            injection heq2 with hhd htl
            injection hhd with ha hb
            exact ⟨⟨ha.symm, hb.symm⟩, htl.symm⟩
          match branch with
          | .inl pDA =>
              let pA' : RWProof (A :: side) := (h1.1.1 ▸ h1.2 ▸ pA)
              let pDA' : RWProof (dualNNF A :: side) := (h2.1.1 ▸ h2.2 ▸ pDA)
              .cut side A pA' pDA'
          | .inr pDB =>
              let pB' : RWProof (B :: side) := (h1.1.2 ▸ h1.2 ▸ pB)
              let pDB' : RWProof (dualNNF B :: side) := (h2.1.2 ▸ h2.2 ▸ pDB)
              .cut side B pB' pDB'
      | _, _ => .cut side (.and A B) p1 p2
  | _, .cut side (.or A B) p1 p2 =>
      match unpackOr? p1, unpackAnd? p2 with
      | some ⟨s1, a1, b1, heq1, branch⟩, some ⟨s2, a2, b2, heq2, pDA, pDB⟩ =>
          have h1 : (a1 = A ∧ b1 = B) ∧ s1 = side := by
            injection heq1 with hhd htl
            injection hhd with ha hb
            exact ⟨⟨ha.symm, hb.symm⟩, htl.symm⟩
          have h2 : (a2 = dualNNF A ∧ b2 = dualNNF B) ∧ s2 = side := by
            injection heq2 with hhd htl
            injection hhd with ha hb
            exact ⟨⟨ha.symm, hb.symm⟩, htl.symm⟩
          match branch with
          | .inl pA =>
              let pA' : RWProof (A :: side) := (h1.1.1 ▸ h1.2 ▸ pA)
              let pDA' : RWProof (dualNNF A :: side) := (h2.1.1 ▸ h2.2 ▸ pDA)
              .cut side A pA' pDA'
          | .inr pB =>
              let pB' : RWProof (B :: side) := (h1.1.2 ▸ h1.2 ▸ pB)
              let pDB' : RWProof (dualNNF B :: side) := (h2.1.2 ▸ h2.2 ▸ pDB)
              .cut side B pB' pDB'
      | _, _ => .cut side (.or A B) p1 p2
  | _, p => p

/-- `rwReducePropositionalCut` preserves `checkDomain` UNCONDITIONALLY on EVERY `RWProof`! -/
theorem rwReducePropositionalCut_checkDomain {Γ : List NNFForm} (p : RWProof Γ)
    (hp : checkDomain p) :
    checkDomain (rwReducePropositionalCut p) := by
  cases p with
  | cut side f p1 p2 =>
      rcases hp with ⟨hside, hp1, hp2⟩
      cases f with
      | and A B =>
          simp only [rwReducePropositionalCut]
          cases hu1 : unpackAnd? p1 with
          | none => exact ⟨hside, hp1, hp2⟩
          | some r1 =>
              rcases r1 with ⟨s1, a1, b1, heq1, pA, pB⟩
              cases hu2 : unpackOr? p2 with
              | none => exact ⟨hside, hp1, hp2⟩
              | some r2 =>
                  rcases r2 with ⟨s2, a2, b2, heq2, branch⟩
                  injection heq1 with hhd1 htl1; injection hhd1 with ha1 hb1; subst ha1 hb1 htl1
                  injection heq2 with hhd2 htl2; injection hhd2 with ha2 hb2; subst ha2 hb2 htl2
                  have hs1 := (unpackAnd_spec hu1).1 hp1
                  cases branch with
                  | inl pDA =>
                      exact ⟨hside, hs1.1, (unpackOr_spec_inl hu2).1 hp2⟩
                  | inr pDB =>
                      exact ⟨hside, hs1.2, (unpackOr_spec_inr hu2).1 hp2⟩
      | or A B =>
          simp only [rwReducePropositionalCut]
          cases hu1 : unpackOr? p1 with
          | none => exact ⟨hside, hp1, hp2⟩
          | some r1 =>
              rcases r1 with ⟨s1, a1, b1, heq1, branch⟩
              cases hu2 : unpackAnd? p2 with
              | none => exact ⟨hside, hp1, hp2⟩
              | some r2 =>
                  rcases r2 with ⟨s2, a2, b2, heq2, pDA, pDB⟩
                  injection heq1 with hhd1 htl1; injection hhd1 with ha1 hb1; subst ha1 hb1 htl1
                  injection heq2 with hhd2 htl2; injection hhd2 with ha2 hb2; subst ha2 hb2 htl2
                  have hs2 := (unpackAnd_spec hu2).1 hp2
                  cases branch with
                  | inl pA =>
                      exact ⟨hside, (unpackOr_spec_inl hu1).1 hp1, hs2.1⟩
                  | inr pB =>
                      exact ⟨hside, (unpackOr_spec_inr hu1).1 hp1, hs2.2⟩
      | _ => exact ⟨hside, hp1, hp2⟩
  | _ => exact hp

/-- `rwReducePropositionalCut` never increases `rwCutRank` on ANY `RWProof`. -/
theorem rwReducePropositionalCut_cutRank_le {Γ : List NNFForm} (p : RWProof Γ) :
    rwCutRank (rwReducePropositionalCut p) ≤ rwCutRank p := by
  cases p with
  | cut side f p1 p2 =>
      cases f with
      | and A B =>
          simp only [rwReducePropositionalCut]
          cases hu1 : unpackAnd? p1 with
          | none => exact Nat.le_refl _
          | some r1 =>
              rcases r1 with ⟨s1, a1, b1, heq1, pA, pB⟩
              cases hu2 : unpackOr? p2 with
              | none => exact Nat.le_refl _
              | some r2 =>
                  rcases r2 with ⟨s2, a2, b2, heq2, branch⟩
                  injection heq1 with hhd1 htl1; injection hhd1 with ha1 hb1; subst ha1 hb1 htl1
                  injection heq2 with hhd2 htl2; injection hhd2 with ha2 hb2; subst ha2 hb2 htl2
                  have hs1 := unpackAnd_spec hu1
                  cases branch with
                  | inl pDA =>
                      have hs2 := unpackOr_spec_inl hu2
                      simp only [rwCutRank, nnfComplexity]; omega
                  | inr pDB =>
                      have hs2 := unpackOr_spec_inr hu2
                      simp only [rwCutRank, nnfComplexity]; omega
      | or A B =>
          simp only [rwReducePropositionalCut]
          cases hu1 : unpackOr? p1 with
          | none => exact Nat.le_refl _
          | some r1 =>
              rcases r1 with ⟨s1, a1, b1, heq1, branch⟩
              cases hu2 : unpackAnd? p2 with
              | none => exact Nat.le_refl _
              | some r2 =>
                  rcases r2 with ⟨s2, a2, b2, heq2, pDA, pDB⟩
                  injection heq1 with hhd1 htl1; injection hhd1 with ha1 hb1; subst ha1 hb1 htl1
                  injection heq2 with hhd2 htl2; injection hhd2 with ha2 hb2; subst ha2 hb2 htl2
                  have hs2 := unpackAnd_spec hu2
                  cases branch with
                  | inl pA =>
                      have hs1 := unpackOr_spec_inl hu1
                      simp only [rwCutRank, nnfComplexity]; omega
                  | inr pB =>
                      have hs1 := unpackOr_spec_inr hu1
                      simp only [rwCutRank, nnfComplexity]; omega
      | _ => exact Nat.le_refl _
  | _ => exact Nat.le_refl _

/-- `rwReducePropositionalCut` never increases `rwBICount` on ANY `RWProof`. -/
theorem rwReducePropositionalCut_biCount_le {Γ : List NNFForm} (p : RWProof Γ) :
    rwBICount (rwReducePropositionalCut p) ≤ rwBICount p := by
  cases p with
  | cut side f p1 p2 =>
      cases f with
      | and A B =>
          simp only [rwReducePropositionalCut]
          cases hu1 : unpackAnd? p1 with
          | none => exact Nat.le_refl _
          | some r1 =>
              rcases r1 with ⟨s1, a1, b1, heq1, pA, pB⟩
              cases hu2 : unpackOr? p2 with
              | none => exact Nat.le_refl _
              | some r2 =>
                  rcases r2 with ⟨s2, a2, b2, heq2, branch⟩
                  injection heq1 with hhd1 htl1; injection hhd1 with ha1 hb1; subst ha1 hb1 htl1
                  injection heq2 with hhd2 htl2; injection hhd2 with ha2 hb2; subst ha2 hb2 htl2
                  have hs1 := unpackAnd_spec hu1
                  cases branch with
                  | inl pDA =>
                      have hs2 := unpackOr_spec_inl hu2
                      simp only [rwBICount]; omega
                  | inr pDB =>
                      have hs2 := unpackOr_spec_inr hu2
                      simp only [rwBICount]; omega
      | or A B =>
          simp only [rwReducePropositionalCut]
          cases hu1 : unpackOr? p1 with
          | none => exact Nat.le_refl _
          | some r1 =>
              rcases r1 with ⟨s1, a1, b1, heq1, branch⟩
              cases hu2 : unpackAnd? p2 with
              | none => exact Nat.le_refl _
              | some r2 =>
                  rcases r2 with ⟨s2, a2, b2, heq2, pDA, pDB⟩
                  injection heq1 with hhd1 htl1; injection hhd1 with ha1 hb1; subst ha1 hb1 htl1
                  injection heq2 with hhd2 htl2; injection hhd2 with ha2 hb2; subst ha2 hb2 htl2
                  have hs2 := unpackAnd_spec hu2
                  cases branch with
                  | inl pA =>
                      have hs1 := unpackOr_spec_inl hu1
                      simp only [rwBICount]; omega
                  | inr pB =>
                      have hs1 := unpackOr_spec_inr hu1
                      simp only [rwBICount]; omega
      | _ => exact Nat.le_refl _
  | _ => exact Nat.le_refl _

/-- **Strict Cut-Rank Drop for `and`/`or0` Principal Cut**:
    When subproof cut-ranks are `≤ max (nnfComplexity A) (nnfComplexity B) + 1`,
    `rwReducePropositionalCut` STRICTLY lowers `rwCutRank` from
    `nnfComplexity A + nnfComplexity B + 2` to `≤ max (nnfComplexity A) (nnfComplexity B) + 1`! -/
theorem rwReducePropositionalCut_and_or0_strict_drop
    {side : List NNFForm} {A B : NNFForm}
    (pA : RWProof (A :: side)) (pB : RWProof (B :: side))
    (pDA : RWProof (dualNNF A :: side))
    (hA : rwCutRank pA ≤ max (nnfComplexity A) (nnfComplexity B) + 1)
    (_hB : rwCutRank pB ≤ max (nnfComplexity A) (nnfComplexity B) + 1)
    (hDA : rwCutRank pDA ≤ max (nnfComplexity A) (nnfComplexity B) + 1) :
    let p := RWProof.cut side (.and A B) (.and side A B pA pB) (.or0 side (dualNNF A) (dualNNF B) pDA)
    rwCutRank (rwReducePropositionalCut p) ≤ max (nnfComplexity A) (nnfComplexity B) + 1 ∧
    rwCutRank (rwReducePropositionalCut p) < rwCutRank p := by
  simp only [rwReducePropositionalCut, unpackAnd?, unpackOr?, rwCutRank, nnfComplexity]
  omega

/-- **Strict Cut-Rank Drop for `and`/`or1` Principal Cut**. -/
theorem rwReducePropositionalCut_and_or1_strict_drop
    {side : List NNFForm} {A B : NNFForm}
    (pA : RWProof (A :: side)) (pB : RWProof (B :: side))
    (pDB : RWProof (dualNNF B :: side))
    (_hA : rwCutRank pA ≤ max (nnfComplexity A) (nnfComplexity B) + 1)
    (hB : rwCutRank pB ≤ max (nnfComplexity A) (nnfComplexity B) + 1)
    (hDB : rwCutRank pDB ≤ max (nnfComplexity A) (nnfComplexity B) + 1) :
    let p := RWProof.cut side (.and A B) (.and side A B pA pB) (.or1 side (dualNNF A) (dualNNF B) pDB)
    rwCutRank (rwReducePropositionalCut p) ≤ max (nnfComplexity A) (nnfComplexity B) + 1 ∧
    rwCutRank (rwReducePropositionalCut p) < rwCutRank p := by
  simp only [rwReducePropositionalCut, unpackAnd?, unpackOr?, rwCutRank, nnfComplexity]
  omega

/-- **Strict Cut-Rank Drop for `or0`/`and` Principal Cut**. -/
theorem rwReducePropositionalCut_or0_and_strict_drop
    {side : List NNFForm} {A B : NNFForm}
    (pA : RWProof (A :: side))
    (pDA : RWProof (dualNNF A :: side)) (pDB : RWProof (dualNNF B :: side))
    (hA : rwCutRank pA ≤ max (nnfComplexity A) (nnfComplexity B) + 1)
    (hDA : rwCutRank pDA ≤ max (nnfComplexity A) (nnfComplexity B) + 1)
    (_hDB : rwCutRank pDB ≤ max (nnfComplexity A) (nnfComplexity B) + 1) :
    let p := RWProof.cut side (.or A B) (.or0 side A B pA) (.and side (dualNNF A) (dualNNF B) pDA pDB)
    rwCutRank (rwReducePropositionalCut p) ≤ max (nnfComplexity A) (nnfComplexity B) + 1 ∧
    rwCutRank (rwReducePropositionalCut p) < rwCutRank p := by
  simp only [rwReducePropositionalCut, unpackAnd?, unpackOr?, rwCutRank, nnfComplexity]
  omega

/-- **Strict Cut-Rank Drop for `or1`/`and` Principal Cut**. -/
theorem rwReducePropositionalCut_or1_and_strict_drop
    {side : List NNFForm} {A B : NNFForm}
    (pB : RWProof (B :: side))
    (pDA : RWProof (dualNNF A :: side)) (pDB : RWProof (dualNNF B :: side))
    (hB : rwCutRank pB ≤ max (nnfComplexity A) (nnfComplexity B) + 1)
    (_hDA : rwCutRank pDA ≤ max (nnfComplexity A) (nnfComplexity B) + 1)
    (hDB : rwCutRank pDB ≤ max (nnfComplexity A) (nnfComplexity B) + 1) :
    let p := RWProof.cut side (.or A B) (.or1 side A B pB) (.and side (dualNNF A) (dualNNF B) pDA pDB)
    rwCutRank (rwReducePropositionalCut p) ≤ max (nnfComplexity A) (nnfComplexity B) + 1 ∧
    rwCutRank (rwReducePropositionalCut p) < rwCutRank p := by
  simp only [rwReducePropositionalCut, unpackAnd?, unpackOr?, rwCutRank, nnfComplexity]
  omega

/-- **General 2-Cut Propositional Reduction from Inverted Premises (`rwReduceAndOrCutFromInversions`)**:
    Replaces a cut on `(.and A B)` (complexity `c A + c B + 1`) by two sequential cuts on
    `A` and `B` directly from `pA : RWProof (A :: side)`, `pB : RWProof (B :: side)`, and
    the inverted disjunction premise `pInv : RWProof (dualNNF A :: dualNNF B :: side)`. -/
def rwReduceAndOrCutFromInversions {side : List NNFForm} {A B : NNFForm}
    (pA : RWProof (A :: side))
    (pB : RWProof (B :: side))
    (pInv : RWProof (dualNNF A :: dualNNF B :: side)) : RWProof side :=
  let pA' : RWProof (A :: dualNNF B :: side) :=
    rwSubsetWeakening (fun f hf => by
      simp only [List.mem_cons] at hf ⊢
      rcases hf with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (Or.inr htail)) pA
  let pCutA : RWProof (dualNNF B :: side) :=
    .cut (dualNNF B :: side) A pA' pInv
  .cut side B pB pCutA

/-- `rwReduceAndOrCutFromInversions` preserves `checkDomain`, preserves `rwBICount`,
    and strictly drops cut-rank below `nnfComplexity (.and A B) + 1`! -/
theorem rwReduceAndOrCutFromInversions_properties {side : List NNFForm} {A B : NNFForm}
    (pA : RWProof (A :: side)) (pB : RWProof (B :: side))
    (pInv : RWProof (dualNNF A :: dualNNF B :: side))
    (hpA : checkDomain pA) (hpB : checkDomain pB) (hpInv : checkDomain pInv) :
    let red := rwReduceAndOrCutFromInversions pA pB pInv
    checkDomain red ∧
    rwBICount red = rwBICount pB + (rwBICount pA + rwBICount pInv) ∧
    rwCutRank red =
      max (nnfComplexity B + 1)
        (max (rwCutRank pB) (max (nnfComplexity A + 1) (max (rwCutRank pA) (rwCutRank pInv)))) ∧
    (rwCutRank pA ≤ max (nnfComplexity A) (nnfComplexity B) + 1 →
     rwCutRank pB ≤ max (nnfComplexity A) (nnfComplexity B) + 1 →
     rwCutRank pInv ≤ max (nnfComplexity A) (nnfComplexity B) + 1 →
     rwCutRank red ≤ max (nnfComplexity A) (nnfComplexity B) + 1 ∧
     rwCutRank red < nnfComplexity (.and A B) + 1) := by
  have hnsA := checkDomain_conclusion_noShadow pA hpA
  have hnsB := checkDomain_conclusion_noShadow pB hpB
  have hnsInv := checkDomain_conclusion_noShadow pInv hpInv
  have hA0 : noShadowingNNF [] [] A = true := (noShadowSeq_cons_iff.mp hnsA).1
  have hDB0 : noShadowingNNF [] [] (dualNNF B) = true :=
    (noShadowSeq_cons_iff.mp (noShadowSeq_cons_iff.mp hnsInv).2).1
  have hside : noShadowSeq side := (noShadowSeq_cons_iff.mp hnsB).2
  have hDBside : noShadowSeq (dualNNF B :: side) := noShadowSeq_cons_of hDB0 hside
  have hADBside : noShadowSeq (A :: dualNNF B :: side) := noShadowSeq_cons_of hA0 hDBside
  refine ⟨⟨hside, hpB, ⟨hDBside, ⟨hADBside, hpA⟩, hpInv⟩⟩, rfl, rfl, ?_⟩
  intro h1 h2 h3
  simp only [rwReduceAndOrCutFromInversions, rwCutRank, rwSubsetWeakening, nnfComplexity]
  omega


/-! =========================================================================
    PART 3. CONCRETE KERNEL-CHECKED `RWProof` WITNESSES
    ========================================================================= -/

private abbrev eqZero : NNFForm := .eq .zero .zero
private abbrev neqZero : NNFForm := .neq .zero .zero

/-- Concrete Witness 1: principal `and`/`or0` cut on `(.and (0=0) (0=0))` drops
    `rwCutRank` strictly from `2` to `1` while preserving `checkDomain` and `rwBICount = 0`. -/
def sampleAndCutProof : RWProof [eqZero] :=
  let pA : RWProof [eqZero, eqZero] :=
    rwSubsetWeakening (fun f hf => by simp at hf ⊢; exact hf) (.reflex [] .zero)
  let pDA : RWProof [neqZero, eqZero] :=
    rwSubsetWeakening (fun f hf => by simp at hf ⊢; exact hf.symm) (.ax1 [] eqZero rfl)
  let p1 : RWProof [.and eqZero eqZero, eqZero] := .and [eqZero] eqZero eqZero pA pA
  let p2 : RWProof [.or neqZero neqZero, eqZero] := .or0 [eqZero] neqZero neqZero pDA
  .cut [eqZero] (.and eqZero eqZero) p1 p2

theorem sampleAndCut_verified :
    checkDomain sampleAndCutProof ∧
    checkDomain (rwReducePropositionalCut sampleAndCutProof) ∧
    rwCutRank sampleAndCutProof = 2 ∧
    rwCutRank (rwReducePropositionalCut sampleAndCutProof) = 1 ∧
    rwCutRank (rwReducePropositionalCut sampleAndCutProof) < rwCutRank sampleAndCutProof ∧
    rwBICount (rwReducePropositionalCut sampleAndCutProof) = 0 := by
  have hcd : checkDomain sampleAndCutProof := by
    refine ⟨noShadowSeq_singleton rfl,
            ⟨noShadowSeq_pair rfl rfl, ⟨noShadowSeq_pair rfl rfl, noShadowSeq_singleton rfl⟩,
             ⟨noShadowSeq_pair rfl rfl, noShadowSeq_singleton rfl⟩⟩,
            ⟨noShadowSeq_pair rfl rfl, ⟨noShadowSeq_pair rfl rfl, noShadowSeq_pair rfl rfl⟩⟩⟩
  exact ⟨hcd, rwReducePropositionalCut_checkDomain sampleAndCutProof hcd, rfl, rfl, Nat.lt_succ_self 1, rfl⟩

/-- Concrete Witness 2: nested `(.and (.and (0=0) (0=0)) (0=0))` principal cut drops
    `rwCutRank` strictly from `3` to `2` while preserving `checkDomain` and `rwBICount = 0`. -/
def sampleNestedAndCutProof : RWProof [eqZero] :=
  let conj : NNFForm := .and eqZero eqZero
  let p0 : RWProof [eqZero, eqZero] :=
    rwSubsetWeakening (fun f hf => by simp at hf ⊢; exact hf) (.reflex [] .zero)
  let pConj : RWProof [conj, eqZero] := .and [eqZero] eqZero eqZero p0 p0
  let pD0 : RWProof [neqZero, eqZero] :=
    rwSubsetWeakening (fun f hf => by simp at hf ⊢; exact hf.symm) (.ax1 [] eqZero rfl)
  let pDConj : RWProof [dualNNF conj, eqZero] := .or0 [eqZero] neqZero neqZero pD0
  let p1 : RWProof [.and conj eqZero, eqZero] := .and [eqZero] conj eqZero pConj p0
  let p2 : RWProof [dualNNF (.and conj eqZero), eqZero] :=
    .or0 [eqZero] (dualNNF conj) neqZero pDConj
  .cut [eqZero] (.and conj eqZero) p1 p2

theorem sampleNestedAndCut_verified :
    checkDomain sampleNestedAndCutProof ∧
    checkDomain (rwReducePropositionalCut sampleNestedAndCutProof) ∧
    rwCutRank sampleNestedAndCutProof = 3 ∧
    rwCutRank (rwReducePropositionalCut sampleNestedAndCutProof) = 2 ∧
    rwCutRank (rwReducePropositionalCut sampleNestedAndCutProof) < rwCutRank sampleNestedAndCutProof ∧
    rwBICount (rwReducePropositionalCut sampleNestedAndCutProof) = 0 := by
  have hp0 : checkDomain (rwSubsetWeakening (Δ := [eqZero, eqZero])
      (fun f hf => by simp at hf ⊢; exact hf) (.reflex [] .zero)) :=
    ⟨noShadowSeq_pair rfl rfl, noShadowSeq_singleton rfl⟩
  have hpD0 : checkDomain (rwSubsetWeakening (Δ := [neqZero, eqZero])
      (fun f hf => by simp at hf ⊢; exact hf.symm) (.ax1 [] eqZero rfl)) :=
    ⟨noShadowSeq_pair rfl rfl, noShadowSeq_pair rfl rfl⟩
  have hcd : checkDomain sampleNestedAndCutProof := by
    refine ⟨noShadowSeq_singleton rfl,
            ⟨noShadowSeq_pair rfl rfl, ⟨noShadowSeq_pair rfl rfl, hp0, hp0⟩, hp0⟩,
            ⟨noShadowSeq_pair rfl rfl, ⟨noShadowSeq_pair rfl rfl, hpD0⟩⟩⟩
  exact ⟨hcd, rwReducePropositionalCut_checkDomain sampleNestedAndCutProof hcd, rfl, rfl, Nat.lt_succ_self 2, rfl⟩

/-- Concrete Witness 3: atomic `ax1` cut eliminated completely from `rwCutRank = 1`
    to `rwCutRank = 0` (`rwIsCutFree`) with `checkDomain` and `rwBICount = 0`. -/
theorem sampleAtomicCut_verified :
    let p2 : RWProof [neqZero, neqZero, eqZero] :=
      rwSubsetWeakening (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl) (.ax1 [] eqZero rfl)
    let unreduced := RWProof.cut [neqZero, eqZero] eqZero (.ax1 [eqZero] eqZero rfl) p2
    let reduced := @rwElimAtomicCutLeft eqZero [eqZero] p2
    checkDomain reduced ∧
    rwCutRank unreduced = 1 ∧
    rwCutRank reduced = 0 ∧
    rwIsCutFree reduced ∧
    rwBICount reduced = 0 := by
  have hp2 : checkDomain (rwSubsetWeakening (Δ := [neqZero, neqZero, eqZero]) (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
        rcases hf with rfl | rfl
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl) (.ax1 [] eqZero rfl)) :=
    ⟨noShadowSeq_triple rfl rfl rfl, noShadowSeq_pair rfl rfl⟩
  exact ⟨rwContract_checkDomain hp2, rfl, rfl, rfl, rfl⟩

/-- Concrete Witness 4: literal conjunctive inversion `rwAndInvertLeftLit` on
    `CertRW [.and (0=0) (0=0)]` verifies `checkDomain`, `rwBICount = 0`, and
    the exact closed-form `rwLen` bound! -/
theorem sampleAndInvertLit_verified :
    let pRefl : CertRW [eqZero] := ⟨.reflex [] .zero, noShadowSeq_singleton rfl⟩
    let pAnd : CertRW [.and eqZero eqZero] := certAndIntro rfl rfl noShadowSeq_nil pRefl pRefl
    let pInv : CertRW [eqZero] := rwAndInvertLeftLit rfl pAnd
    checkDomain pInv.1 ∧
    rwBICount pInv.1 = 0 ∧
    rwLen pInv.1 ≤ 36 + 4 * seqWidth [] + 13 * nnfLen eqZero + 5 * nnfLen eqZero + rwLen pAnd.1 := by
  let pRefl : CertRW [eqZero] := ⟨.reflex [] .zero, noShadowSeq_singleton rfl⟩
  let pAnd : CertRW [.and eqZero eqZero] := certAndIntro rfl rfl noShadowSeq_nil pRefl pRefl
  let pInv : CertRW [eqZero] := rwAndInvertLeftLit rfl pAnd
  exact ⟨pInv.2, rwAndInvertLeftLit_biCount rfl pAnd, rwAndInvertLeftLit_rwLen_le rfl pAnd⟩

end ProtocolC.OneSidedTaitInversionAndContraction
