/-
  Protocol C — Agent PC-R2-NE45:
  Actual, Literal, `checkDomain`-Certified `TargetCalculus.RWProof` Constructions with
  Proved Explicit `rwLen` Upper Bounds (Zero Proxy Gap):

  1. ALL 45 / 45 R2 Phase-19 column-index numeral distinctness guards for
     `[62, 84, 106, 107, 110, 139, 156, 177, 187, 195]` conjoined into ONE single closed
     `CertRW [phase19Distinct45Form]` (`certPhase19Distinct45`), with proved
     `noShadowingNNF [] [] = true`, proved `rwLen < 2 ^ 30`, and standard-model soundness,
  2. Computable first-order equality induction combinator `certEqInd` built directly from
     `RWProof.ca` (ACA₀ comprehension) + `certIndWrap` (`RWProof.ia` set induction),
     yielding literal `checkDomain`-certified `TargetCalculus.RWProof` terms for 6
     universal Peano Arithmetic laws (`certAddZeroRight`, `certAddZeroLeft`,
     `certAddSuccLeft`, `certAddComm`, `certAddAssoc`, `certMulZeroLeft`), conjoined into
     `certPAArithCore6` with proved `noShadowingNNF [] [] = true`, proved `rwLen < 2 ^ 25`,
     and standard-model soundness.

  Pure Lean 4 (`Init` + `ProtocolC.{TargetCalculus, AlphaNormalizationNoShadow,
  AlphaNormProofLifting, RWProofCombinatorLibrary}` ONLY — ZERO Mathlib, ZERO custom
  axioms, 100% computable).
-/
import ProtocolC.TargetCalculus
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting
import ProtocolC.RWProofCombinatorLibrary

namespace ProtocolC.Phase19DistinctnessAndPAAxiomsRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary

private theorem strLen_All : "All".length = 3 := rfl
private theorem strLen_Exists : "Exists".length = 6 := rfl
private theorem strLen_CA : "CA".length = 2 := rfl
private theorem strLen_addzero : "addzero".length = 7 := rfl

/-! ## Part 1: Tight Quadratic Bound & All 45/45 R2 Phase-19 Numeral Distinctness Guards -/

/-- Tighter quadratic `rwLen` bound for `certNumeralNe` separating the additive constant from
    the `(a + b + 1)` slope: `(1650 + 200 * (a + b + 1)) * (min a b + 1)`. -/
theorem certNumeralNe_rwLen_tight : ∀ (a b : Nat) (h : a ≠ b),
    rwLen (certNumeralNe a b h).1 ≤ (1650 + 200 * (a + b + 1)) * (min a b + 1)
  | 0, 0, h => False.elim (h rfl)
  | a + 1, 0, _ => by
    have h0 := certSuccNonZero_rwLen_le (numeral a)
    simp only [termLen_numeral] at h0
    change rwLen (certSuccNonZero (numeral a)).1 ≤
      (1650 + 200 * (a + 1 + 0 + 1)) * (min (a + 1) 0 + 1)
    simp only [Nat.min_zero]
    omega
  | 0, b + 1, _ => by
    simp only [certNumeralNe, Nat.zero_min, Nat.zero_add, Nat.mul_one]
    simp only [certCut_rwLen, dualNNF, numeral, certWk_rwLen, seqWidth_one]
    have h1 := certSuccNonZero_rwLen_le (numeral b)
    have h2 := certEqSymm_rwLen_le .zero (.succ (numeral b))
    simp only [nnfLen, termLen, termLen_numeral] at h1 h2 ⊢
    omega
  | a + 1, b + 1, h => by
    have hab : a ≠ b := fun heq => h (congrArg Nat.succ heq)
    have ih := certNumeralNe_rwLen_tight a b hab
    simp only [certNumeralNe]
    simp only [certCut_rwLen, dualNNF, numeral, certWk_rwLen, seqWidth_one]
    have hinj := certSuccInj_numeral_rwLen_le a b
    simp only [nnfLen, termLen, termLen_numeral] at hinj ⊢
    have hmin : min (a + 1) (b + 1) = min a b + 1 := by omega
    rw [hmin]
    have hmono : (1650 + 200 * (a + b + 1)) * (min a b + 1) ≤
        (1650 + 200 * (a + 1 + (b + 1) + 1)) * (min a b + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hsplit : (1650 + 200 * (a + 1 + (b + 1) + 1)) * (min a b + 1 + 1) =
        (1650 + 200 * (a + 1 + (b + 1) + 1)) * (min a b + 1) +
        (1650 + 200 * (a + 1 + (b + 1) + 1)) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Exact 10 R2 Phase-19 column indices. -/
def phase19Cols : List Nat :=
  [62, 84, 106, 107, 110, 139, 156, 177, 187, 195]

/-- All strictly ordered pairs `(a, b)` with `a` appearing before `b` in `xs`. -/
def orderedPairs : List Nat → List (Nat × Nat)
  | [] => []
  | a :: rest => rest.map (fun b => (a, b)) ++ orderedPairs rest

/-- Exact list of all 45 ordered column-distinctness pairs `(a, b)` for R2 Phase 19. -/
def phase19Pairs : List (Nat × Nat) :=
  orderedPairs phase19Cols

theorem phase19Pairs_length : phase19Pairs.length = 45 := rfl

theorem phase19Pairs_ne : ∀ p ∈ phase19Pairs, p.1 ≠ p.2 := by
  decide

/-- Conjunction of numeral inequalities `numeral a ≠ numeral b` over a list of pairs. -/
def neConjForm : List (Nat × Nat) → NNFForm
  | [] => .eq .zero .zero
  | [(a, b)] => .neq (numeral a) (numeral b)
  | (a, b) :: rest => .and (.neq (numeral a) (numeral b)) (neConjForm rest)

theorem neConjForm_noShadowing (ps : List (Nat × Nat)) :
    noShadowingNNF [] [] (neConjForm ps) = true := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q qs => simp [neConjForm, noShadowingNNF, ih]

/-- Closed NNF formula conjoining all 45 R2 Phase-19 numeral distinctness guards. -/
def phase19Distinct45Form : NNFForm :=
  neConjForm phase19Pairs

theorem certPhase19Distinct45_noShadowing :
    noShadowingNNF [] [] phase19Distinct45Form = true :=
  neConjForm_noShadowing phase19Pairs

/-- Computable `CertRW` generator conjoining `numeral a ≠ numeral b` over any list of
    distinct pairs `ps`. -/
def certNeConj : (ps : List (Nat × Nat)) → (∀ p ∈ ps, p.1 ≠ p.2) → CertRW [neConjForm ps]
  | [], _ => certEqRefl .zero
  | [(a, b)], h => certNumeralNe a b (h (a, b) List.mem_cons_self)
  | (a, b) :: q :: qs, h =>
    let pHead : CertRW [.neq (numeral a) (numeral b)] :=
      certNumeralNe a b (h (a, b) List.mem_cons_self)
    let pTail : CertRW [neConjForm (q :: qs)] :=
      certNeConj (q :: qs) (fun p hp => h p (List.mem_cons_of_mem (a, b) hp))
    certAndIntro rfl (neConjForm_noShadowing (q :: qs)) noShadowSeq_nil pHead pTail

/-- **Literal `checkDomain`-Certified `TargetCalculus.RWProof` of All 45/45 R2 Phase-19
    Numeral Distinctness Guards Conjoined into ONE Closed Proof Term!** -/
def certPhase19Distinct45 : CertRW [phase19Distinct45Form] :=
  certNeConj phase19Pairs phase19Pairs_ne

theorem certPhase19Distinct45_checkDomain : checkDomain certPhase19Distinct45.1 :=
  certPhase19Distinct45.2

/-- Pure `Nat` upper-bound function matching `certNeConj` step-by-step (evaluates in `< 1ms`!). -/
def neConjRwLenBound : List (Nat × Nat) → Nat
  | [] => 18
  | [(a, b)] => (1650 + 200 * (a + b + 1)) * (min a b + 1)
  | (a, b) :: q :: qs =>
    12 + 2 * nnfLen (neConjForm ((a, b) :: q :: qs)) +
      (1650 + 200 * (a + b + 1)) * (min a b + 1) +
      neConjRwLenBound (q :: qs)

theorem certNeConj_rwLen_le : ∀ (ps : List (Nat × Nat)) (h : ∀ p ∈ ps, p.1 ≠ p.2),
    rwLen (certNeConj ps h).1 ≤ neConjRwLenBound ps
  | [], _ => by
    change rwLen (certEqRefl .zero).1 ≤ 18
    rw [certEqRefl_rwLen]
    simp [termLen]
  | [(a, b)], h => certNumeralNe_rwLen_tight a b (h (a, b) List.mem_cons_self)
  | (a, b) :: q :: qs, h => by
    change rwLen (certAndIntro rfl (neConjForm_noShadowing (q :: qs)) noShadowSeq_nil
      (certNumeralNe a b (h (a, b) List.mem_cons_self))
      (certNeConj (q :: qs) (fun p hp => h p (List.mem_cons_of_mem (a, b) hp)))).1 ≤
      neConjRwLenBound ((a, b) :: q :: qs)
    rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
    have h1 := certNumeralNe_rwLen_tight a b (h (a, b) List.mem_cons_self)
    have h2 := certNeConj_rwLen_le (q :: qs) (fun p hp => h p (List.mem_cons_of_mem (a, b) hp))
    simp only [neConjRwLenBound, neConjForm] at *
    omega

/-- **Proved Explicit Upper Bound:** `rwLen certPhase19Distinct45.1 < 2 ^ 30`! -/
theorem certPhase19Distinct45_rwLen_bound :
    rwLen certPhase19Distinct45.1 < 2 ^ 30 :=
  Nat.lt_of_le_of_lt (certNeConj_rwLen_le phase19Pairs phase19Pairs_ne) (by decide)

/-- Standard-model soundness of `certPhase19Distinct45` in `(ℕ, 𝒫(ℕ))`. -/
theorem certPhase19Distinct45_sound (env : Env) :
    holdsNNF env phase19Distinct45Form := by
  have h := rwProof_sound_sequent certPhase19Distinct45.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-! ## Part 2: Closed-Form Tautologies & Computable First-Order Equality Induction (`certEqInd`) -/

/-- Closed-form certified universal set instantiation with supplied tautology (linear `rwLen`). -/
def certAllSetInstWithTaut {X : Nat} {φ : NNFForm} (Y : Nat)
    (hns : noShadowingNNF [] [] (.allSet X φ) = true)
    (hfree : freeForSetNNF X Y φ = true)
    (taut : CertRW [dualNNF (substSetNNF X Y φ), substSetNNF X Y φ])
    (p : CertRW [.allSet X φ]) : CertRW [substSetNNF X Y φ] :=
  have hns_body : noShadowingNNF [] [] φ = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hns
    exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns.2
  have hns_sub : noShadowingNNF [] [] (substSetNNF X Y φ) = true := by
    rw [noShadowingNNF_substSetNNF]; exact hns_body
  let taut' : CertRW [substSetNNF X Y (dualNNF φ), substSetNNF X Y φ] :=
    certCast (by rw [substSetNNF_dualNNF]) taut
  have hfree_d : freeForSetNNF X Y (dualNNF φ) = true := by
    rw [freeForSetNNF_dualNNF]; exact hfree
  let pEx : CertRW [.exSet X (dualNNF φ), substSetNNF X Y φ] :=
    ⟨.exSet [substSetNNF X Y φ] X (dualNNF φ) Y hfree_d taut'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair (noShadowing_dual hns) hns_sub, taut'.2⟩⟩
  certMP hns hns_sub pEx p

theorem certAllSetInstWithTaut_rwLen {X : Nat} {φ : NNFForm} (Y : Nat)
    (hns : noShadowingNNF [] [] (.allSet X φ) = true)
    (hfree : freeForSetNNF X Y φ = true)
    (taut : CertRW [dualNNF (substSetNNF X Y φ), substSetNNF X Y φ])
    (p : CertRW [.allSet X φ]) :
    rwLen (certAllSetInstWithTaut Y hns hfree taut p).1 =
      30 + Y + nnfLen (.allSet X φ) + 2 * nnfLen (.exSet X (dualNNF φ)) +
        4 * nnfLen (substSetNNF X Y φ) + rwLen p.1 + rwLen taut.1 := by
  unfold certAllSetInstWithTaut
  dsimp only
  rw [certMP_rwLen]
  simp only [rwLen, strLen_Exists, certCast_rwLen, seqWidth_one, seqWidth_two, groupWidth_two]
  omega

/-- Closed-form disjunction unpacking with supplied left/right tautologies on arbitrary `side`. -/
def certOrElimWithTaut {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side)
    (ta : CertRW [dualNNF a, a]) (tb : CertRW [dualNNF b, b])
    (p : CertRW (.or a b :: side)) : CertRW (a :: b :: side) :=
  have hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  have hOut : noShadowSeq (a :: b :: side) := noShadowSeq_cons_of ha (noShadowSeq_cons_of hb hside)
  let ta' : CertRW (dualNNF a :: a :: b :: side) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (noShadowSeq_cons_of (noShadowing_dual ha) hOut) ta
  let tb' : CertRW (dualNNF b :: a :: b :: side) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)))
      (noShadowSeq_cons_of (noShadowing_dual hb) hOut) tb
  let pDual : CertRW (.and (dualNNF a) (dualNNF b) :: a :: b :: side) :=
    certAndIntro (noShadowing_dual ha) (noShadowing_dual hb) hOut ta' tb'
  let pW : CertRW (.or a b :: a :: b :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf ⊢
      rcases hf with rfl | htail
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr htail)))
      (noShadowSeq_cons_of hOr hOut) p
  certCut (.or a b) hOut pW pDual

theorem certOrElimWithTaut_rwLen {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side)
    (ta : CertRW [dualNNF a, a]) (tb : CertRW [dualNNF b, b])
    (p : CertRW (.or a b :: side)) :
    rwLen (certOrElimWithTaut ha hb hside ta tb p).1 =
      16 + 3 * seqWidth (a :: b :: side) + nnfLen (.or a b) +
        nnfLen (.and (dualNNF a) (dualNNF b)) +
        seqWidth (.and (dualNNF a) (dualNNF b) :: a :: b :: side) +
        rwLen p.1 + rwLen ta.1 + rwLen tb.1 := by
  unfold certOrElimWithTaut
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, certAndIntro_rwLen]
  omega

/-- Closed-form tautology for `f1 ∧ f2` given tautologies for `f1` and `f2`. -/
private def certAndTaut {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ta : CertRW [dualNNF a, a]) (tb : CertRW [dualNNF b, b]) :
    CertRW [dualNNF (.and a b), .and a b] :=
  have hAnd : noShadowingNNF [] [] (.and a b) = true := by simp [noShadowingNNF, ha, hb]
  have hOr : noShadowingNNF [] [] (.or (dualNNF a) (dualNNF b)) = true := by
    simp [noShadowingNNF, noShadowing_dual ha, noShadowing_dual hb]
  let q1 : CertRW [.or (dualNNF a) (dualNNF b), a] :=
    certOrIntroLeft (dualNNF a) (dualNNF b) (noShadowing_dual ha) (noShadowing_dual hb)
      (noShadowSeq_singleton ha) ta
  let q1' : CertRW [a, .or (dualNNF a) (dualNNF b)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair ha hOr) q1
  let q2 : CertRW [.or (dualNNF a) (dualNNF b), b] :=
    certOrIntroRight (dualNNF a) (dualNNF b) (noShadowing_dual ha) (noShadowing_dual hb)
      (noShadowSeq_singleton hb) tb
  let q2' : CertRW [b, .or (dualNNF a) (dualNNF b)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hb hOr) q2
  let qAnd : CertRW [.and a b, .or (dualNNF a) (dualNNF b)] :=
    certAndIntro ha hb (noShadowSeq_singleton hOr) q1' q2'
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hOr hAnd) qAnd

private theorem certAndTaut_rwLen_le {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ta : CertRW [dualNNF a, a]) (tb : CertRW [dualNNF b, b]) :
    rwLen (certAndTaut ha hb ta tb).1 ≤
      48 + 22 * nnfLen a + 22 * nnfLen b + rwLen ta.1 + rwLen tb.1 := by
  unfold certAndTaut
  dsimp only
  simp only [dualNNF, certWk_rwLen, certAndIntro_rwLen, certOrIntroLeft_rwLen,
    certOrIntroRight_rwLen, seqWidth_one, seqWidth_two]
  have hd1 := nnfLen_dualNNF_le a
  have hd2 := nnfLen_dualNNF_le b
  simp only [nnfLen] at *
  omega

/-- Closed-form tautology for `f1 ∨ f2` given tautologies for `f1` and `f2`. -/
private def certOrTaut {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ta : CertRW [dualNNF a, a]) (tb : CertRW [dualNNF b, b]) :
    CertRW [dualNNF (.or a b), .or a b] :=
  have hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let ta' : CertRW [a, dualNNF a] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair ha (noShadowing_dual ha)) ta
  let q1 : CertRW [.or a b, dualNNF a] :=
    certOrIntroLeft a b ha hb (noShadowSeq_singleton (noShadowing_dual ha)) ta'
  let q1' : CertRW [dualNNF a, .or a b] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair (noShadowing_dual ha) hOr) q1
  let tb' : CertRW [b, dualNNF b] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair hb (noShadowing_dual hb)) tb
  let q2 : CertRW [.or a b, dualNNF b] :=
    certOrIntroRight a b ha hb (noShadowSeq_singleton (noShadowing_dual hb)) tb'
  let q2' : CertRW [dualNNF b, .or a b] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair (noShadowing_dual hb) hOr) q2
  certAndIntro (noShadowing_dual ha) (noShadowing_dual hb) (noShadowSeq_singleton hOr) q1' q2'

private theorem certOrTaut_rwLen_le {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ta : CertRW [dualNNF a, a]) (tb : CertRW [dualNNF b, b]) :
    rwLen (certOrTaut ha hb ta tb).1 ≤
      48 + 22 * nnfLen a + 22 * nnfLen b + rwLen ta.1 + rwLen tb.1 := by
  unfold certOrTaut
  dsimp only
  simp only [dualNNF, certAndIntro_rwLen, certWk_rwLen, certOrIntroLeft_rwLen,
    certOrIntroRight_rwLen, seqWidth_one, seqWidth_two]
  have hd1 := nnfLen_dualNNF_le a
  have hd2 := nnfLen_dualNNF_le b
  simp only [nnfLen] at *
  omega

/-- Closed-form tautology for `∀x (x ∈ V0)`. -/
private def certTautAllMem (x : Nat) :
    CertRW [.ex x (.nmem (.var x) 0), .all x (.mem (.var x) 0)] :=
  let e := x + 1
  let t0 : CertRW [.nmem (.var e) 0, .mem (.var e) 0] := certLitTaut (.mem (.var e) 0) rfl
  let t1 : CertRW [substNNF x (.var e) (.nmem (.var x) 0), .mem (.var e) 0] :=
    certCast (by simp [substNNF, substTerm]) t0
  let pEx : CertRW [.ex x (.nmem (.var x) 0), .mem (.var e) 0] :=
    ⟨.exNum [.mem (.var e) 0] x (.nmem (.var x) 0) (.var e) rfl t1.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t1.2⟩⟩
  let pExSw : CertRW [.mem (.var e) 0, .ex x (.nmem (.var x) 0)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEx
  let pEx' : CertRW [substNNF x (.var e) (.mem (.var x) 0), .ex x (.nmem (.var x) 0)] :=
    certCast (by simp [substNNF, substTerm]) pExSw
  have he_side : ∀ q ∈ [.ex x (.nmem (.var x) 0)], e ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp [freeVarsNNF, termVars]
  have he_f : e ∉ freeVarsNNF (.all x (.mem (.var x) 0)) := by simp [freeVarsNNF, termVars]
  let pAll : CertRW [.all x (.mem (.var x) 0), .ex x (.nmem (.var x) 0)] :=
    ⟨.allNum [.ex x (.nmem (.var x) 0)] x (.mem (.var x) 0) e rfl he_side he_f pEx'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pEx'.2⟩⟩
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pAll

private theorem certTautAllMem_rwLen_le (x : Nat) :
    rwLen (certTautAllMem x).1 ≤ 220 + 25 * x := by
  unfold certTautAllMem
  dsimp only
  simp only [rwLen, strLen_All, strLen_Exists, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have ht := certLitTaut_rwLen_le (.mem (.var (x + 1)) 0) rfl
  simp only [dualNNF, nnfLen, termLen] at ht ⊢
  omega

/-- Closed-form tautology for `∃x (x ∈ V0 ∧ S(x) ∉ V0)`. -/
private def certTautIndStep (x : Nat) :
    CertRW [dualNNF (.ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))),
            .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))] :=
  let e := x + 1
  let body : NNFForm := .and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)
  let subBody : NNFForm := .and (.mem (.var e) 0) (.nmem (.succ (.var e)) 0)
  let t0 : CertRW [dualNNF subBody, subBody] :=
    certAndTaut rfl rfl (certLitTaut (.mem (.var e) 0) rfl)
      (certLitTaut (.nmem (.succ (.var e)) 0) rfl)
  let t0Sw : CertRW [subBody, dualNNF subBody] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) t0
  let t1 : CertRW [substNNF x (.var e) body, dualNNF subBody] :=
    certCast (by simp [body, subBody, substNNF, substTerm]) t0Sw
  let pEx : CertRW [.ex x body, dualNNF subBody] :=
    ⟨.exNum [dualNNF subBody] x body (.var e) rfl t1.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t1.2⟩⟩
  let pExSw : CertRW [dualNNF subBody, .ex x body] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEx
  let pEx' : CertRW [substNNF x (.var e) (dualNNF body), .ex x body] :=
    certCast (by simp [body, subBody, dualNNF, substNNF, substTerm]) pExSw
  have he_side : ∀ q ∈ [.ex x body], e ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp [body, freeVarsNNF, termVars]
  have he_f : e ∉ freeVarsNNF (.all x (dualNNF body)) := by
    intro hmem
    simp only [body, dualNNF, freeVarsNNF, termVars, List.mem_filter, List.mem_append,
      List.mem_singleton, bne_iff_ne, ne_eq, e] at hmem
    omega
  ⟨.allNum [.ex x body] x (dualNNF body) e rfl he_side he_f pEx'.1,
   ⟨noShadowSeq_pair rfl rfl, pEx'.2⟩⟩

private theorem certTautIndStep_rwLen_le (x : Nat) :
    rwLen (certTautIndStep x).1 ≤ 850 + 90 * x := by
  unfold certTautIndStep
  dsimp only
  simp only [rwLen, strLen_All, strLen_Exists, dualNNF, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have ha := certAndTaut_rwLen_le (a := .mem (.var (x + 1)) 0)
    (b := .nmem (.succ (.var (x + 1))) 0) rfl rfl
    (certLitTaut (.mem (.var (x + 1)) 0) rfl)
    (certLitTaut (.nmem (.succ (.var (x + 1))) 0) rfl)
  have h1 := certLitTaut_rwLen_le (.mem (.var (x + 1)) 0) rfl
  have h2 := certLitTaut_rwLen_le (.nmem (.succ (.var (x + 1))) 0) rfl
  simp only [dualNNF, nnfLen, termLen] at ha h1 h2 ⊢
  omega

/-- Closed-form tautology for `∀y, eq l r` (linear `rwLen`). -/
private def certTautAllEq (y : Nat) (l r : Term) :
    CertRW [.ex y (.neq l r), .all y (.eq l r)] :=
  let e := max y (max (maxVarTerm l) (maxVarTerm r)) + 1
  let ls := substTerm y (.var e) l
  let rs := substTerm y (.var e) r
  let t0 : CertRW [.neq ls rs, .eq ls rs] := certLitTaut (.eq ls rs) rfl
  let t1 : CertRW [substNNF y (.var e) (.neq l r), .eq ls rs] :=
    certCast (by simp [substNNF, ls, rs]) t0
  let pEx : CertRW [.ex y (.neq l r), .eq ls rs] :=
    ⟨.exNum [.eq ls rs] y (.neq l r) (.var e) rfl t1.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t1.2⟩⟩
  let pExSw : CertRW [.eq ls rs, .ex y (.neq l r)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEx
  let pEx' : CertRW [substNNF y (.var e) (.eq l r), .ex y (.neq l r)] :=
    certCast (by simp [substNNF, ls, rs]) pExSw
  have he_side : ∀ q ∈ [.ex y (.neq l r)], e ∉ freeVarsNNF q := by
    intro q hq hmem
    simp only [List.mem_singleton] at hq; subst hq
    have hle := freeVarsNNF_le_maxNumVarNNF hmem
    simp only [maxNumVarNNF, e] at hle; omega
  have he_f : e ∉ freeVarsNNF (.all y (.eq l r)) := by
    intro hmem
    have hle := freeVarsNNF_le_maxNumVarNNF hmem
    simp only [maxNumVarNNF, e] at hle; omega
  let pAll : CertRW [.all y (.eq l r), .ex y (.neq l r)] :=
    ⟨.allNum [.ex y (.neq l r)] y (.eq l r) e rfl he_side he_f pEx'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pEx'.2⟩⟩
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pAll

private theorem certTautAllEq_rwLen_le (y : Nat) (l r : Term) :
    rwLen (certTautAllEq y l r).1 ≤
      200 + 25 * y + 25 * termLen l + 25 * termLen r +
        10 * termLen (substTerm y (.var (max y (max (maxVarTerm l) (maxVarTerm r)) + 1)) l) +
        10 * termLen (substTerm y (.var (max y (max (maxVarTerm l) (maxVarTerm r)) + 1)) r) := by
  unfold certTautAllEq
  dsimp only
  simp only [rwLen, strLen_All, strLen_Exists, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have ht := certLitTaut_rwLen_le
    (.eq (substTerm y (.var (max y (max (maxVarTerm l) (maxVarTerm r)) + 1)) l)
         (substTerm y (.var (max y (max (maxVarTerm l) (maxVarTerm r)) + 1)) r)) rfl
  have hml := maxVarTerm_le_termLen l
  have hmr := maxVarTerm_le_termLen r
  simp only [dualNNF, nnfLen, termLen] at ht ⊢
  omega

/-- Comprehension matrix body for `x ∈ V0 ↔ lhs = rhs`. -/
def eqCompBody (x : Nat) (lhs rhs : Term) : NNFForm :=
  .and (.or (.neq lhs rhs) (.mem (.var x) 0)) (.or (.nmem (.var x) 0) (.eq lhs rhs))

/-- Universal comprehension equivalence `∀x ((lhs ≠ rhs ∨ x ∈ V0) ∧ (x ∉ V0 ∨ lhs = rhs))`. -/
def eqCompAll (x : Nat) (lhs rhs : Term) : NNFForm :=
  .all x (eqCompBody x lhs rhs)

theorem eqCompAll_noShadowing (x : Nat) (lhs rhs : Term) :
    noShadowingNNF [] [] (eqCompAll x lhs rhs) = true := rfl

theorem eqCompEx_noShadowing (x : Nat) (lhs rhs : Term) :
    noShadowingNNF [] [] (.exSet 0 (eqCompAll x lhs rhs)) = true := rfl

/-- Certified ACA₀ comprehension axiom for `lhs = rhs`: `⊢ ∃V0, eqCompAll x lhs rhs`. -/
def certEqComp (x : Nat) (lhs rhs : Term) : CertRW [.exSet 0 (eqCompAll x lhs rhs)] :=
  have heq : [nnf (compForm x (.eq lhs rhs) 0) .pos] = [.exSet 0 (eqCompAll x lhs rhs)] := rfl
  certCast heq ⟨.ca [] x (.eq lhs rhs) 0 rfl (by simp [allSetVars]),
    by simp only [checkDomain]; exact noShadowSeq_singleton rfl⟩

private theorem certEqComp_rwLen_le (x : Nat) (lhs rhs : Term) :
    rwLen (certEqComp x lhs rhs).1 ≤ 60 + 5 * x + 4 * termLen lhs + 4 * termLen rhs := by
  unfold certEqComp
  dsimp only
  rw [certCast_rwLen]
  simp only [rwLen, strLen_CA, seqWidth_nil, seqWidth_one, groupWidth_three,
    compForm, nnf, asciiLen, nnfLen, termLen]
  omega

/-- Forward comprehension direction at any term `t`:
    `⊢ dualNNF (eqCompAll x lhs rhs), lhs[x:=t] ≠ rhs[x:=t], t ∈ V0`. -/
def certCompFwd (x : Nat) (lhs rhs t : Term) :
    CertRW [dualNNF (eqCompAll x lhs rhs), .neq (substTerm x t lhs) (substTerm x t rhs), .mem t 0] :=
  let ls := substTerm x t lhs
  let rs := substTerm x t rhs
  let side : List NNFForm := [.neq ls rs, .mem t 0]
  have hside : noShadowSeq side := noShadowSeq_pair rfl rfl
  let p1 : CertRW [.eq ls rs, .neq ls rs, .mem t 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (noShadowSeq_cons_of rfl hside) (certLitTaut (.neq ls rs) rfl)
  let p2 : CertRW [.nmem t 0, .neq ls rs, .mem t 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_cons_of rfl hside) (certLitTaut (.mem t 0) rfl)
  let pAnd : CertRW [.and (.eq ls rs) (.nmem t 0), .neq ls rs, .mem t 0] :=
    certAndIntro rfl rfl hside p1 p2
  let pOr : CertRW [.or (.and (.eq ls rs) (.nmem t 0)) (.and (.mem t 0) (.neq ls rs)),
                    .neq ls rs, .mem t 0] :=
    certOrIntroLeft (.and (.eq ls rs) (.nmem t 0)) (.and (.mem t 0) (.neq ls rs))
      rfl rfl hside pAnd
  have hsub : substNNF x t (dualNNF (eqCompBody x lhs rhs)) =
      .or (.and (.eq ls rs) (.nmem t 0)) (.and (.mem t 0) (.neq ls rs)) := by
    change substNNF x t (.or (.and (.eq lhs rhs) (.nmem (.var x) 0))
                             (.and (.mem (.var x) 0) (.neq lhs rhs))) =
      .or (.and (.eq (substTerm x t lhs) (substTerm x t rhs)) (.nmem t 0))
          (.and (.mem t 0) (.neq (substTerm x t lhs) (substTerm x t rhs)))
    simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte]
  let pOr' : CertRW (substNNF x t (dualNNF (eqCompBody x lhs rhs)) :: side) :=
    certCast (by rw [hsub]) pOr
  ⟨.exNum side x (dualNNF (eqCompBody x lhs rhs)) t rfl pOr'.1,
   ⟨noShadowSeq_cons_of rfl hside, pOr'.2⟩⟩

private theorem certCompFwd_rwLen_le (x : Nat) (lhs rhs t : Term) :
    rwLen (certCompFwd x lhs rhs t).1 ≤
      200 + 8 * x + 15 * termLen lhs + 15 * termLen rhs +
        25 * termLen (substTerm x t lhs) + 25 * termLen (substTerm x t rhs) + 25 * termLen t := by
  unfold certCompFwd
  dsimp only
  simp only [rwLen, strLen_Exists, certCast_rwLen, certOrIntroLeft_rwLen, certAndIntro_rwLen,
    certWk_rwLen, seqWidth_two, seqWidth_three, groupWidth_two]
  have h1 := certLitTaut_rwLen_le (.neq (substTerm x t lhs) (substTerm x t rhs)) rfl
  have h2 := certLitTaut_rwLen_le (.mem t 0) rfl
  simp only [eqCompBody, dualNNF, nnfLen, termLen] at h1 h2 ⊢
  omega

/-- Backward comprehension direction at any term `t`:
    `⊢ dualNNF (eqCompAll x lhs rhs), t ∉ V0, lhs[x:=t] = rhs[x:=t]`. -/
def certCompBwd (x : Nat) (lhs rhs t : Term) :
    CertRW [dualNNF (eqCompAll x lhs rhs), .nmem t 0, .eq (substTerm x t lhs) (substTerm x t rhs)] :=
  let ls := substTerm x t lhs
  let rs := substTerm x t rhs
  let side : List NNFForm := [.nmem t 0, .eq ls rs]
  have hside : noShadowSeq side := noShadowSeq_pair rfl rfl
  let p1 : CertRW [.mem t 0, .nmem t 0, .eq ls rs] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (noShadowSeq_cons_of rfl hside) (certLitTaut (.nmem t 0) rfl)
  let p2 : CertRW [.neq ls rs, .nmem t 0, .eq ls rs] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_cons_of rfl hside) (certLitTaut (.eq ls rs) rfl)
  let pAnd : CertRW [.and (.mem t 0) (.neq ls rs), .nmem t 0, .eq ls rs] :=
    certAndIntro rfl rfl hside p1 p2
  let pOr : CertRW [.or (.and (.eq ls rs) (.nmem t 0)) (.and (.mem t 0) (.neq ls rs)),
                    .nmem t 0, .eq ls rs] :=
    certOrIntroRight (.and (.eq ls rs) (.nmem t 0)) (.and (.mem t 0) (.neq ls rs))
      rfl rfl hside pAnd
  have hsub : substNNF x t (dualNNF (eqCompBody x lhs rhs)) =
      .or (.and (.eq ls rs) (.nmem t 0)) (.and (.mem t 0) (.neq ls rs)) := by
    change substNNF x t (.or (.and (.eq lhs rhs) (.nmem (.var x) 0))
                             (.and (.mem (.var x) 0) (.neq lhs rhs))) =
      .or (.and (.eq (substTerm x t lhs) (substTerm x t rhs)) (.nmem t 0))
          (.and (.mem t 0) (.neq (substTerm x t lhs) (substTerm x t rhs)))
    simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte]
  let pOr' : CertRW (substNNF x t (dualNNF (eqCompBody x lhs rhs)) :: side) :=
    certCast (by rw [hsub]) pOr
  ⟨.exNum side x (dualNNF (eqCompBody x lhs rhs)) t rfl pOr'.1,
   ⟨noShadowSeq_cons_of rfl hside, pOr'.2⟩⟩

private theorem certCompBwd_rwLen_le (x : Nat) (lhs rhs t : Term) :
    rwLen (certCompBwd x lhs rhs t).1 ≤
      200 + 8 * x + 15 * termLen lhs + 15 * termLen rhs +
        25 * termLen (substTerm x t lhs) + 25 * termLen (substTerm x t rhs) + 25 * termLen t := by
  unfold certCompBwd
  dsimp only
  simp only [rwLen, strLen_Exists, certCast_rwLen, certOrIntroRight_rwLen, certAndIntro_rwLen,
    certWk_rwLen, seqWidth_two, seqWidth_three, groupWidth_two]
  have h1 := certLitTaut_rwLen_le (.nmem t 0) rfl
  have h2 := certLitTaut_rwLen_le (.eq (substTerm x t lhs) (substTerm x t rhs)) rfl
  simp only [eqCompBody, dualNNF, nnfLen, termLen] at h1 h2 ⊢
  omega

/-- Closed-form unpacking of the second-order set-induction axiom `inductionForm x 0` at `V0`:
    `⊢ 0 ∉ V0, ∃x (x ∈ V0 ∧ S(x) ∉ V0), ∀x (x ∈ V0)`. -/
def certIndUnpack (x : Nat) :
    CertRW [.nmem .zero 0,
            .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
            .all x (.mem (.var x) 0)] :=
  let f0 : NNFForm := .nmem .zero 0
  let fStep : NNFForm := .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))
  let fAll : NNFForm := .all x (.mem (.var x) 0)
  let indBody : NNFForm := .or (.or f0 fStep) fAll
  let pIA : CertRW [.allSet 0 indBody] :=
    certCast (by rfl) (certIndWrap [] x 0 noShadowSeq_nil)
  have hfree : freeForSetNNF 0 0 indBody = true := by
    simp [indBody, f0, fStep, fAll, freeForSetNNF]
  have hsub : substSetNNF 0 0 indBody = indBody := by
    simp [indBody, f0, fStep, fAll, substSetNNF]
  let t0 : CertRW [dualNNF f0, f0] := certLitTaut f0 rfl
  let tStep : CertRW [dualNNF fStep, fStep] := certTautIndStep x
  let tAll : CertRW [dualNNF fAll, fAll] := certTautAllMem x
  let tOr1 : CertRW [dualNNF (.or f0 fStep), .or f0 fStep] := certOrTaut rfl rfl t0 tStep
  let tBody : CertRW [dualNNF indBody, indBody] := certOrTaut rfl rfl tOr1 tAll
  let tBody' : CertRW [dualNNF (substSetNNF 0 0 indBody), substSetNNF 0 0 indBody] :=
    certCast (by rw [hsub]) tBody
  let pInst : CertRW [indBody] :=
    certCast (congrArg (· :: []) hsub)
      (certAllSetInstWithTaut 0 (inductionForm_noShadowing x 0) hfree tBody' pIA)
  let pU1 : CertRW [.or f0 fStep, fAll] :=
    certOrElimWithTaut rfl rfl noShadowSeq_nil tOr1 tAll pInst
  certOrElimWithTaut rfl rfl (noShadowSeq_singleton rfl) t0 tStep pU1

private theorem certIndUnpack_rwLen_le (x : Nat) :
    rwLen (certIndUnpack x).1 ≤ 8000 + 850 * x := by
  unfold certIndUnpack
  dsimp only
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllSetInstWithTaut_rwLen,
    certIndWrap_nil_rwLen, seqWidth_two, seqWidth_three]
  have h_all := certTautAllMem_rwLen_le x
  have h_step := certTautIndStep_rwLen_le x
  have h_f0 := certLitTaut_rwLen_le (.nmem .zero 0) rfl
  have h_or1 := certOrTaut_rwLen_le (a := .nmem .zero 0)
    (b := .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))) rfl rfl
    (certLitTaut (.nmem .zero 0) rfl) (certTautIndStep x)
  have h_body := certOrTaut_rwLen_le
    (a := .or (.nmem .zero 0) (.ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))))
    (b := .all x (.mem (.var x) 0)) rfl rfl
    (certOrTaut rfl rfl (certLitTaut (.nmem .zero 0) rfl) (certTautIndStep x))
    (certTautAllMem x)
  have hsub : substSetNNF 0 0
      (.or (.or (.nmem .zero 0) (.ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))))
           (.all x (.mem (.var x) 0))) =
      (.or (.or (.nmem .zero 0) (.ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))))
           (.all x (.mem (.var x) 0))) := by
    simp [substSetNNF]
  have hseq4 : ∀ a b c d : NNFForm,
      seqWidth [a, b, c, d] = 5 + nnfLen a + nnfLen b + nnfLen c + nnfLen d := by
    intro a b c d; simp [seqWidth, groupWidth]; omega
  simp only [hsub, hseq4, inductionForm, nnf, dualNNF, nnfLen, termLen] at h_all h_step h_f0 h_or1 h_body ⊢
  omega

/-- **Computable First-Order Equality Induction Combinator (`certEqInd`):**
    From a base proof `⊢ lhs[x:=0] = rhs[x:=0]` and an inductive step
    `⊢ lhs ≠ rhs, lhs[x:=S(x)] = rhs[x:=S(x)]`, derives `⊢ ∀x (lhs = rhs)` directly inside
    `TargetCalculus.RWProof` preserving `checkDomain`! -/
def certEqInd (x : Nat) (lhs rhs : Term)
    (pBase : CertRW [.eq (substTerm x .zero lhs) (substTerm x .zero rhs)])
    (pStep : CertRW [.neq lhs rhs, .eq (substTerm x (.succ (.var x)) lhs)
                                       (substTerm x (.succ (.var x)) rhs)]) :
    CertRW [.all x (.eq lhs rhs)] :=
  let φd : NNFForm := dualNNF (eqCompAll x lhs rhs)
  have hns_φd : noShadowingNNF [] [] φd = true := rfl
  let l0 := substTerm x .zero lhs
  let r0 := substTerm x .zero rhs
  let ls := substTerm x (.succ (.var x)) lhs
  let rs := substTerm x (.succ (.var x)) rhs
  -- 1. Base in V0: `⊢ 0 ∈ V0, φd`
  let pFwd0 : CertRW [.neq l0 r0, .mem .zero 0, φd] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
                           rcases hf with rfl | rfl | rfl <;> simp [φd, l0, r0])
      (noShadowSeq_triple rfl rfl hns_φd) (certCompFwd x lhs rhs .zero)
  let pBaseW : CertRW [.eq l0 r0, .mem .zero 0, φd] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
      (noShadowSeq_triple rfl rfl hns_φd) pBase
  let pU0 : CertRW [.mem .zero 0, φd] :=
    certCut (.eq l0 r0) (noShadowSeq_pair rfl hns_φd) pBaseW pFwd0
  -- 2. Step in V0: `⊢ ∀x (x ∉ V0 ∨ S(x) ∈ V0), φd`
  have hsub_id_l : substTerm x (.var x) lhs = lhs := substTerm_self x lhs
  have hsub_id_r : substTerm x (.var x) rhs = rhs := substTerm_self x rhs
  let pBwdX_raw : CertRW [φd, .nmem (.var x) 0, .eq lhs rhs] :=
    certCast (by simp only [φd, hsub_id_l, hsub_id_r]) (certCompBwd x lhs rhs (.var x))
  let pBwdX : CertRW [.eq lhs rhs, .nmem (.var x) 0, φd] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
                           rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hns_φd) pBwdX_raw
  let pStepW : CertRW [.neq lhs rhs, .eq ls rs, .nmem (.var x) 0, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl hns_φd)) pStep
  let pBwdXW : CertRW [.eq lhs rhs, .eq ls rs, .nmem (.var x) 0, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl hns_φd)) pBwdX
  let pMid : CertRW [.eq ls rs, .nmem (.var x) 0, φd] :=
    certCut (.eq lhs rhs) (noShadowSeq_triple rfl rfl hns_φd) pBwdXW pStepW
  let pFwdS : CertRW [.neq ls rs, .nmem (.var x) 0, .mem (.succ (.var x)) 0, φd] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
                           rcases hf with rfl | rfl | rfl <;> simp [φd, ls, rs])
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl hns_φd))
      (certCompFwd x lhs rhs (.succ (.var x)))
  let pMidW : CertRW [.eq ls rs, .nmem (.var x) 0, .mem (.succ (.var x)) 0, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl hns_φd)) pMid
  let pUStep0 : CertRW [.nmem (.var x) 0, .mem (.succ (.var x)) 0, φd] :=
    certCut (.eq ls rs) (noShadowSeq_triple rfl rfl hns_φd) pMidW pFwdS
  let stepDisj : NNFForm := .or (.nmem (.var x) 0) (.mem (.succ (.var x)) 0)
  let pUStep1 : CertRW [stepDisj, .mem (.succ (.var x)) 0, φd] :=
    certOrIntroLeft (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl
      (noShadowSeq_pair rfl hns_φd) pUStep0
  let pUStep2 : CertRW [.mem (.succ (.var x)) 0, stepDisj, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hns_φd) pUStep1
  let pUStep3 : CertRW [stepDisj, stepDisj, φd] :=
    certOrIntroRight (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl
      (noShadowSeq_pair rfl hns_φd) pUStep2
  let pUStep4 : CertRW [stepDisj, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_pair rfl hns_φd) pUStep3
  have hx_not_φd : ∀ q ∈ [φd], x ∉ freeVarsNNF q := by
    intro q hq
    simp only [List.mem_singleton] at hq; subst hq
    simp [φd, eqCompAll, dualNNF, freeVarsNNF]
  have hx_not_step : x ∉ freeVarsNNF (.all x stepDisj) := by simp [freeVarsNNF]
  let pUStep4' : CertRW [substNNF x (.var x) stepDisj, φd] :=
    certCast (by rw [substNNF_self]) pUStep4
  let pUStep : CertRW [.all x stepDisj, φd] :=
    ⟨.allNum [φd] x stepDisj x (freeForTermNNF_self x stepDisj) hx_not_φd hx_not_step pUStep4'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl hns_φd, pUStep4'.2⟩⟩
  -- 3. Combine with `certIndUnpack x` to obtain `⊢ ∀x (x ∈ V0), φd`
  let fStepEx : NNFForm := .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))
  let fAllU : NNFForm := .all x (.mem (.var x) 0)
  let pIndW : CertRW [.nmem .zero 0, fStepEx, fAllU, φd] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
                           rcases hf with rfl | rfl | rfl <;> simp [fStepEx, fAllU])
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl hns_φd)) (certIndUnpack x)
  let pU0W : CertRW [.mem .zero 0, fStepEx, fAllU, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl hns_φd)) pU0
  let pInd1 : CertRW [fStepEx, fAllU, φd] :=
    certCut (.mem .zero 0) (noShadowSeq_triple rfl rfl hns_φd) pU0W pIndW
  let pUStepW : CertRW [.all x stepDisj, fAllU, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hns_φd) pUStep
  let pUAll : CertRW [fAllU, φd] :=
    certCut (.all x stepDisj) (noShadowSeq_pair rfl hns_φd) pUStepW pInd1
  -- 4. Transfer `∀x (x ∈ V0)` back to `∀x (lhs = rhs)` via `certCompBwd`
  let pBwdX2 : CertRW [.nmem (.var x) 0, .eq lhs rhs, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hns_φd) pBwdX
  let pBwdX2' : CertRW [substNNF x (.var x) (.nmem (.var x) 0), .eq lhs rhs, φd] :=
    certCast (by rw [substNNF_self]) pBwdX2
  let pExU : CertRW [.ex x (.nmem (.var x) 0), .eq lhs rhs, φd] :=
    ⟨.exNum [.eq lhs rhs, φd] x (.nmem (.var x) 0) (.var x) rfl pBwdX2'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl rfl hns_φd, pBwdX2'.2⟩⟩
  let pExU' : CertRW [.eq lhs rhs, .ex x (.nmem (.var x) 0), φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hns_φd) pExU
  have hx_not_side : ∀ q ∈ [.ex x (.nmem (.var x) 0), φd], x ∉ freeVarsNNF q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp [freeVarsNNF]
    · simp [φd, eqCompAll, dualNNF, freeVarsNNF]
  have hx_not_goal : x ∉ freeVarsNNF (.all x (.eq lhs rhs)) := by simp [freeVarsNNF]
  let pExU'' : CertRW [substNNF x (.var x) (.eq lhs rhs), .ex x (.nmem (.var x) 0), φd] :=
    certCast (by rw [substNNF_self]) pExU'
  let pTrans : CertRW [.all x (.eq lhs rhs), .ex x (.nmem (.var x) 0), φd] :=
    ⟨.allNum [.ex x (.nmem (.var x) 0), φd] x (.eq lhs rhs) x rfl hx_not_side hx_not_goal pExU''.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl rfl hns_φd, pExU''.2⟩⟩
  let pTrans' : CertRW [.ex x (.nmem (.var x) 0), .all x (.eq lhs rhs), φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hns_φd) pTrans
  let pUAllW : CertRW [fAllU, .all x (.eq lhs rhs), φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hns_φd) pUAll
  let pAlmost : CertRW [.all x (.eq lhs rhs), φd] :=
    certCut fAllU (noShadowSeq_pair rfl hns_φd) pUAllW pTrans'
  -- 5. Close set variable `V0` via `allSet` and cut against `certEqComp` (`RWProof.ca`)!
  let pAlmost' : CertRW [φd, .all x (.eq lhs rhs)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hns_φd rfl) pAlmost
  have hsubS : substSetNNF 0 0 φd = φd := by
    simp [φd, eqCompAll, eqCompBody, dualNNF, substSetNNF]
  have hfreeS : freeForSetNNF 0 0 φd = true := by
    simp [φd, eqCompAll, eqCompBody, dualNNF, freeForSetNNF]
  have h0_side : ∀ q ∈ [.all x (.eq lhs rhs)], 0 ∉ freeSetVarsNNF q := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp [freeSetVarsNNF]
  have h0_f : 0 ∉ freeSetVarsNNF (.allSet 0 φd) := by simp [freeSetVarsNNF]
  let pAlmost'' : CertRW [substSetNNF 0 0 φd, .all x (.eq lhs rhs)] :=
    certCast (by rw [hsubS]) pAlmost'
  let pAllSet : CertRW [.allSet 0 φd, .all x (.eq lhs rhs)] :=
    ⟨.allSet [.all x (.eq lhs rhs)] 0 φd 0 hfreeS h0_side h0_f pAlmost''.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pAlmost''.2⟩⟩
  certMP (A := .exSet 0 (eqCompAll x lhs rhs)) rfl rfl pAllSet (certEqComp x lhs rhs)

/-- Closed-form linear `rwLen` bound for `certEqInd`! -/
theorem certEqInd_rwLen_le (x : Nat) (lhs rhs : Term)
    (pBase : CertRW [.eq (substTerm x .zero lhs) (substTerm x .zero rhs)])
    (pStep : CertRW [.neq lhs rhs, .eq (substTerm x (.succ (.var x)) lhs)
                                       (substTerm x (.succ (.var x)) rhs)]) :
    rwLen (certEqInd x lhs rhs pBase pStep).1 ≤
      10500 + 1150 * x + 180 * termLen lhs + 180 * termLen rhs +
        60 * termLen (substTerm x .zero lhs) + 60 * termLen (substTerm x .zero rhs) +
        60 * termLen (substTerm x (.succ (.var x)) lhs) +
        60 * termLen (substTerm x (.succ (.var x)) rhs) +
        rwLen pBase.1 + rwLen pStep.1 := by
  unfold certEqInd
  dsimp only
  simp only [certMP_rwLen, certCut_rwLen, dualNNF, certWk_rwLen, certCast_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen, rwLen, strLen_All, strLen_Exists,
    seqWidth_one, seqWidth_two, seqWidth_three, groupWidth_two]
  have h_ca := certEqComp_rwLen_le x lhs rhs
  have h_ind := certIndUnpack_rwLen_le x
  have h_f0 := certCompFwd_rwLen_le x lhs rhs .zero
  have h_bx := certCompBwd_rwLen_le x lhs rhs (.var x)
  have h_fs := certCompFwd_rwLen_le x lhs rhs (.succ (.var x))
  have h_id_l := substTerm_self x lhs
  have h_id_r := substTerm_self x rhs
  simp only [h_id_l, h_id_r] at h_bx
  simp only [eqCompAll, eqCompBody, dualNNF, nnfLen, termLen] at h_ca h_ind h_f0 h_bx h_fs ⊢
  omega

/-! ### Helper Combinators for Chaining Implication Equalities & 2-Variable Instantiation -/

/-- Chain `⊢ r = s` with `⊢ A → s = t` to obtain `⊢ A → r = t`. -/
def certEqStepPre {r s t : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (pEq : CertRW [.eq r s]) (pImp : CertRW [A, .eq s t]) : CertRW [A, .eq r t] :=
  let htr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let pEqW : CertRW [.eq r s, .neq s t, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq
  let hst : CertRW [.neq s t, .eq r t] :=
    certCut (.eq r s) (noShadowSeq_pair rfl rfl) pEqW htr
  let pImp' : CertRW [.eq s t, A, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl hA rfl) pImp
  let hst' : CertRW [.neq s t, A, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl hA rfl) hst
  certCut (.eq s t) (noShadowSeq_pair hA rfl) pImp' hst'

private theorem certEqStepPre_rwLen_le {r s t : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (pEq : CertRW [.eq r s]) (pImp : CertRW [A, .eq s t]) :
    rwLen (certEqStepPre hA pEq pImp).1 ≤
      75 + 2 * nnfLen A + 10 * termLen r + 10 * termLen s + 10 * termLen t +
        rwLen pEq.1 + rwLen pImp.1 := by
  unfold certEqStepPre
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at *
  omega

/-- Chain `⊢ A → r = s` with `⊢ s = t` to obtain `⊢ A → r = t`. -/
def certEqStepPost {r s t : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (pImp : CertRW [A, .eq r s]) (pEq : CertRW [.eq s t]) : CertRW [A, .eq r t] :=
  let htr : CertRW [.neq s t, .neq r s, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) (certEqTrans r s t)
  let pEqW : CertRW [.eq s t, .neq r s, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pEq
  let hrs : CertRW [.neq r s, .eq r t] :=
    certCut (.eq s t) (noShadowSeq_pair rfl rfl) pEqW htr
  let pImp' : CertRW [.eq r s, A, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl hA rfl) pImp
  let hrs' : CertRW [.neq r s, A, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl hA rfl) hrs
  certCut (.eq r s) (noShadowSeq_pair hA rfl) pImp' hrs'

private theorem certEqStepPost_rwLen_le {r s t : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (pImp : CertRW [A, .eq r s]) (pEq : CertRW [.eq s t]) :
    rwLen (certEqStepPost hA pImp pEq).1 ≤
      85 + 2 * nnfLen A + 12 * termLen r + 12 * termLen s + 12 * termLen t +
        rwLen pImp.1 + rwLen pEq.1 := by
  unfold certEqStepPost
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at *
  omega

/-- Fast closed-form instantiation of `∀x (eq l r)` at term `t` (linear `rwLen`). -/
def certAllEqInst {x : Nat} {l r : Term} (p : CertRW [.all x (.eq l r)]) (t : Term) :
    CertRW [.eq (substTerm x t l) (substTerm x t r)] :=
  let taut : CertRW [dualNNF (substNNF x t (.eq l r)), substNNF x t (.eq l r)] :=
    certLitTaut (.eq (substTerm x t l) (substTerm x t r)) rfl
  certCast (by simp [substNNF]) (certAllNumInstWithTaut t rfl rfl taut p)

private theorem certAllEqInst_rwLen_le {x : Nat} {l r : Term} (p : CertRW [.all x (.eq l r)]) (t : Term) :
    rwLen (certAllEqInst p t).1 ≤
      80 + 5 * x + 4 * termLen l + 4 * termLen r +
        8 * termLen (substTerm x t l) + 8 * termLen (substTerm x t r) + termLen t + rwLen p.1 := by
  unfold certAllEqInst
  dsimp only
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen]
  have ht := certLitTaut_rwLen_le (.eq (substTerm x t l) (substTerm x t r)) rfl
  simp only [substNNF, dualNNF, nnfLen] at ht ⊢
  omega

/-- Local closed-form PA `addsucc` using `certTautAllEq` for arbitrary terms `s, t`
    (yielding a direct algebraic `rwLen` bound for non-closed terms with free variables!). -/
def certAddSuccPA (s t : Term) : CertRW [.eq (.add s (.succ t)) (.succ (.add s t))] :=
  let y := maxVarTerm s + 1
  have hy0 : (y == 0) = false := beq_false_of_ne (by omega)
  have hy_not_s : y ∉ termVars s := fun h => by have := termVars_le_maxVarTerm h; omega
  have hsub_ys : substTerm y t s = s := substTerm_of_not_mem hy_not_s
  let body : NNFForm := .eq (.add (.var 0) (.succ (.var y))) (.succ (.add (.var 0) (.var y)))
  let p0 : CertRW [body] := ⟨.addsucc [] 0 y, noShadowSeq_singleton rfl⟩
  let pY : CertRW [.all y body] := certAllNumIntro y rfl p0
  have hnsXY : noShadowingNNF [] [] (.all 0 (.all y body)) = true := by simp [body, noShadowingNNF]
  let pXY : CertRW [.all 0 (.all y body)] := certAllNumIntro 0 hnsXY pY
  have hfree0 : freeForTermNNF 0 s (.all y body) = true := by simp [body, freeForTermNNF, hy0, hy_not_s]
  have heq1 : substNNF 0 s (.all y body) =
      .all y (.eq (.add s (.succ (.var y))) (.succ (.add s (.var y)))) := by
    simp [body, substNNF, substTerm, hy0]
  let taut1 : CertRW [dualNNF (substNNF 0 s (.all y body)), substNNF 0 s (.all y body)] :=
    certCast (by rw [heq1]; rfl)
      (certTautAllEq y (.add s (.succ (.var y))) (.succ (.add s (.var y))))
  let p1 : CertRW [.all y (.eq (.add s (.succ (.var y))) (.succ (.add s (.var y))))] :=
    certCast (congrArg (· :: []) heq1) (certAllNumInstWithTaut s hnsXY hfree0 taut1 pXY)
  certCast (by simp [substTerm, hsub_ys]) (certAllEqInst p1 t)

/-- Local closed-form PA `mulsucc` using `certTautAllEq` for arbitrary terms `s, t`. -/
def certMulSuccPA (s t : Term) : CertRW [.eq (.mul s (.succ t)) (.add (.mul s t) s)] :=
  let y := maxVarTerm s + 1
  have hy0 : (y == 0) = false := beq_false_of_ne (by omega)
  have hy_not_s : y ∉ termVars s := fun h => by have := termVars_le_maxVarTerm h; omega
  have hsub_ys : substTerm y t s = s := substTerm_of_not_mem hy_not_s
  let body : NNFForm := .eq (.mul (.var 0) (.succ (.var y))) (.add (.mul (.var 0) (.var y)) (.var 0))
  let p0 : CertRW [body] := ⟨.mulsucc [] 0 y, noShadowSeq_singleton rfl⟩
  let pY : CertRW [.all y body] := certAllNumIntro y rfl p0
  have hnsXY : noShadowingNNF [] [] (.all 0 (.all y body)) = true := by simp [body, noShadowingNNF]
  let pXY : CertRW [.all 0 (.all y body)] := certAllNumIntro 0 hnsXY pY
  have hfree0 : freeForTermNNF 0 s (.all y body) = true := by simp [body, freeForTermNNF, hy0, hy_not_s]
  have heq1 : substNNF 0 s (.all y body) =
      .all y (.eq (.mul s (.succ (.var y))) (.add (.mul s (.var y)) s)) := by
    simp [body, substNNF, substTerm, hy0]
  let taut1 : CertRW [dualNNF (substNNF 0 s (.all y body)), substNNF 0 s (.all y body)] :=
    certCast (by rw [heq1]; rfl)
      (certTautAllEq y (.mul s (.succ (.var y))) (.add (.mul s (.var y)) s))
  let p1 : CertRW [.all y (.eq (.mul s (.succ (.var y))) (.add (.mul s (.var y)) s))] :=
    certCast (congrArg (· :: []) heq1) (certAllNumInstWithTaut s hnsXY hfree0 taut1 pXY)
  certCast (by simp [substTerm, hsub_ys]) (certAllEqInst p1 t)

private theorem substTerm_of_gt_maxVar_local {x : Nat} {s t : Term} (h : maxVarTerm t < x) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hmem => by have := termVars_le_maxVarTerm hmem; omega)

private theorem certAddSuccPA_rwLen_le (s t : Term) :
    rwLen (certAddSuccPA s t).1 ≤ 1200 + 280 * termLen s + 40 * termLen t := by
  unfold certAddSuccPA
  dsimp only
  rw [certCast_rwLen]
  refine Nat.le_trans (certAllEqInst_rwLen_le _ t) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  have ht1 := certTautAllEq_rwLen_le (maxVarTerm s + 1)
    (.add s (.succ (.var (maxVarTerm s + 1)))) (.succ (.add s (.var (maxVarTerm s + 1))))
  have hms := maxVarTerm_le_termLen s
  have hsub1 : substTerm (maxVarTerm s + 1) t s = s := substTerm_of_gt_maxVar_local (by omega)
  have hsub2 : ∀ z, substTerm (maxVarTerm s + 1) (.var z) s = s :=
    fun _ => substTerm_of_gt_maxVar_local (by omega)
  have hne : (maxVarTerm s + 1 == 0) = false := beq_false_of_ne (by omega)
  have hlen_addsucc : "addsucc".length = 7 := rfl
  simp only [rwLen, hlen_addsucc, seqWidth_nil, seqWidth_one, groupWidth_two, substNNF, substTerm,
    dualNNF, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hsub1, hsub2,
    maxVarTerm, nnfLen, termLen] at ht1 ⊢
  omega

private theorem certMulSuccPA_rwLen_le (s t : Term) :
    rwLen (certMulSuccPA s t).1 ≤ 1200 + 380 * termLen s + 40 * termLen t := by
  unfold certMulSuccPA
  dsimp only
  rw [certCast_rwLen]
  refine Nat.le_trans (certAllEqInst_rwLen_le _ t) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  have ht1 := certTautAllEq_rwLen_le (maxVarTerm s + 1)
    (.mul s (.succ (.var (maxVarTerm s + 1)))) (.add (.mul s (.var (maxVarTerm s + 1))) s)
  have hms := maxVarTerm_le_termLen s
  have hsub1 : substTerm (maxVarTerm s + 1) t s = s := substTerm_of_gt_maxVar_local (by omega)
  have hsub2 : ∀ z, substTerm (maxVarTerm s + 1) (.var z) s = s :=
    fun _ => substTerm_of_gt_maxVar_local (by omega)
  have hne : (maxVarTerm s + 1 == 0) = false := beq_false_of_ne (by omega)
  have hlen_mulsucc : "mulsucc".length = 7 := rfl
  simp only [rwLen, hlen_mulsucc, seqWidth_nil, seqWidth_one, groupWidth_two, substNNF, substTerm,
    dualNNF, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hsub1, hsub2,
    maxVarTerm, nnfLen, termLen] at ht1 ⊢
  omega

/-- Fast closed-form instantiation of `∀0 ∀1 (eq l r)` at `(s, t)` when `1 ∉ termVars s`. -/
def certAll01EqInst {l r : Term} (p : CertRW [.all 0 (.all 1 (.eq l r))]) (s t : Term)
    (h1_not_s : 1 ∉ termVars s) :
    CertRW [.eq (substTerm 1 t (substTerm 0 s l)) (substTerm 1 t (substTerm 0 s r))] :=
  have hfree0 : freeForTermNNF 0 s (.all 1 (.eq l r)) = true := by
    simp [freeForTermNNF, h1_not_s]
  have hsub0 : substNNF 0 s (.all 1 (.eq l r)) = .all 1 (.eq (substTerm 0 s l) (substTerm 0 s r)) := by
    simp [substNNF]
  let taut0 : CertRW [dualNNF (substNNF 0 s (.all 1 (.eq l r))), substNNF 0 s (.all 1 (.eq l r))] :=
    certCast (by rw [hsub0]; rfl) (certTautAllEq 1 (substTerm 0 s l) (substTerm 0 s r))
  let p1 : CertRW [.all 1 (.eq (substTerm 0 s l) (substTerm 0 s r))] :=
    certCast (congrArg (· :: []) hsub0) (certAllNumInstWithTaut s rfl hfree0 taut0 p)
  certAllEqInst p1 t

private theorem certAll01EqInst_rwLen_le {l r : Term}
    (p : CertRW [.all 0 (.all 1 (.eq l r))]) (s t : Term) (h1_not_s : 1 ∉ termVars s) :
    rwLen (certAll01EqInst p s t h1_not_s).1 ≤
      460 + 6 * termLen l + 6 * termLen r + 42 * termLen (substTerm 0 s l) +
        42 * termLen (substTerm 0 s r) +
        10 * termLen (substTerm 1 (.var (max 1 (max (maxVarTerm (substTerm 0 s l)) (maxVarTerm (substTerm 0 s r))) + 1)) (substTerm 0 s l)) +
        10 * termLen (substTerm 1 (.var (max 1 (max (maxVarTerm (substTerm 0 s l)) (maxVarTerm (substTerm 0 s r))) + 1)) (substTerm 0 s r)) +
        10 * termLen (substTerm 1 t (substTerm 0 s l)) +
        10 * termLen (substTerm 1 t (substTerm 0 s r)) +
        termLen s + termLen t + rwLen p.1 := by
  unfold certAll01EqInst
  dsimp only
  refine Nat.le_trans (certAllEqInst_rwLen_le _ t) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen]
  have ht0 := certTautAllEq_rwLen_le 1 (substTerm 0 s l) (substTerm 0 s r)
  simp only [substNNF, dualNNF, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    nnfLen] at ht0 ⊢
  omega

/-! ## Part 3: Six Literal `checkDomain`-Certified Universal PA Arithmetic Laws (`certPAArithCore6`) -/

/-- **PA Law 1 (`certAddZeroRight`):** `⊢ ∀ v0, v0 + 0 = v0`. -/
def addZeroRightForm : NNFForm :=
  .all 0 (.eq (.add (.var 0) .zero) (.var 0))

def certAddZeroRight : CertRW [addZeroRightForm] :=
  certAllNumIntro 0 rfl ⟨.addzero [] 0, noShadowSeq_singleton rfl⟩

/-- **PA Law 2 (`certAddZeroLeft`):** `⊢ ∀ v0, 0 + v0 = v0` (by `certEqInd`!). -/
def addZeroLeftForm : NNFForm :=
  .all 0 (.eq (.add .zero (.var 0)) (.var 0))

def certAddZeroLeft : CertRW [addZeroLeftForm] :=
  let pBase : CertRW [.eq (.add .zero .zero) .zero] := certAddZero .zero
  let pStep1 : CertRW [.eq (.add .zero (.succ (.var 0))) (.succ (.add .zero (.var 0)))] :=
    certAddSuccPA .zero (.var 0)
  let pStep2 : CertRW [.neq (.add .zero (.var 0)) (.var 0),
                       .eq (.succ (.add .zero (.var 0))) (.succ (.var 0))] :=
    certSuccCong (.add .zero (.var 0)) (.var 0)
  let pStep : CertRW [.neq (.add .zero (.var 0)) (.var 0),
                      .eq (.add .zero (.succ (.var 0))) (.succ (.var 0))] :=
    certEqStepPre rfl pStep1 pStep2
  certEqInd 0 (.add .zero (.var 0)) (.var 0) pBase pStep

/-- **PA Law 3 (`certAddSuccLeft`):** `⊢ ∀ v0 ∀ v1, S(v0) + v1 = S(v0 + v1)` (by `certEqInd`!). -/
def addSuccLeftForm : NNFForm :=
  .all 0 (.all 1 (.eq (.add (.succ (.var 0)) (.var 1)) (.succ (.add (.var 0) (.var 1)))))

def certAddSuccLeft : CertRW [addSuccLeftForm] :=
  let lhs : Term := .add (.succ (.var 0)) (.var 1)
  let rhs : Term := .succ (.add (.var 0) (.var 1))
  -- Base (`v1 := 0`): `S(v0) + 0 = S(v0 + 0)`
  let b1 : CertRW [.eq (.add (.succ (.var 0)) .zero) (.succ (.var 0))] :=
    certAddZero (.succ (.var 0))
  let b2 : CertRW [.eq (.var 0) (.add (.var 0) .zero)] :=
    certEqSymmApply (certAddZero (.var 0))
  let b3 : CertRW [.eq (.succ (.var 0)) (.succ (.add (.var 0) .zero))] :=
    certMP (A := .eq (.var 0) (.add (.var 0) .zero)) rfl rfl
      (certSuccCong (.var 0) (.add (.var 0) .zero)) b2
  let pBase : CertRW [.eq (substTerm 1 .zero lhs) (substTerm 1 .zero rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) (certEqTransApply b1 b3)
  -- Step (`S(v0) + v1 = S(v0 + v1) → S(v0) + S(v1) = S(v0 + S(v1))`)
  let s1 : CertRW [.eq (.add (.succ (.var 0)) (.succ (.var 1))) (.succ lhs)] :=
    certAddSuccPA (.succ (.var 0)) (.var 1)
  let s2 : CertRW [.neq lhs rhs, .eq (.succ lhs) (.succ rhs)] :=
    certSuccCong lhs rhs
  let s3 : CertRW [.eq (.succ (.add (.var 0) (.var 1))) (.add (.var 0) (.succ (.var 1)))] :=
    certEqSymmApply (certAddSuccPA (.var 0) (.var 1))
  let s4 : CertRW [.eq (.succ rhs) (.succ (.add (.var 0) (.succ (.var 1))))] :=
    certMP (A := .eq (.succ (.add (.var 0) (.var 1))) (.add (.var 0) (.succ (.var 1)))) rfl rfl
      (certSuccCong (.succ (.add (.var 0) (.var 1))) (.add (.var 0) (.succ (.var 1)))) s3
  let pStep0 : CertRW [.neq lhs rhs, .eq (.add (.succ (.var 0)) (.succ (.var 1)))
                                         (.succ (.add (.var 0) (.succ (.var 1))))] :=
    certEqStepPost rfl (certEqStepPre rfl s1 s2) s4
  let pStep : CertRW [.neq lhs rhs,
                      .eq (substTerm 1 (.succ (.var 1)) lhs) (substTerm 1 (.succ (.var 1)) rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) pStep0
  certAllNumIntro 0 rfl (certEqInd 1 lhs rhs pBase pStep)

/-- **PA Law 4 (`certAddComm`):** `⊢ ∀ v0 ∀ v1, v0 + v1 = v1 + v0` (by `certEqInd`!). -/
def addCommForm : NNFForm :=
  .all 0 (.all 1 (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))))

def certAddComm : CertRW [addCommForm] :=
  let lhs : Term := .add (.var 0) (.var 1)
  let rhs : Term := .add (.var 1) (.var 0)
  -- Base (`v1 := 0`): `v0 + 0 = 0 + v0`
  let b1 : CertRW [.eq (.add (.var 0) .zero) (.var 0)] := certAddZero (.var 0)
  let b2 : CertRW [.eq (.add .zero (.var 0)) (.var 0)] :=
    certCast (by simp [substTerm]) (certAllEqInst certAddZeroLeft (.var 0))
  let pBase : CertRW [.eq (substTerm 1 .zero lhs) (substTerm 1 .zero rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) (certEqTransApply b1 (certEqSymmApply b2))
  -- Step (`v0 + v1 = v1 + v0 → v0 + S(v1) = S(v1) + v0`)
  let s1 : CertRW [.eq (.add (.var 0) (.succ (.var 1))) (.succ lhs)] :=
    certAddSuccPA (.var 0) (.var 1)
  let s2 : CertRW [.neq lhs rhs, .eq (.succ lhs) (.succ rhs)] :=
    certSuccCong lhs rhs
  -- Instantiate `certAddSuccLeft` at `(v1, v0)` via capture-free pivot `v2`:
  let pASL_20 : CertRW [.eq (.add (.succ (.var 2)) (.var 0)) (.succ (.add (.var 2) (.var 0)))] :=
    certCast (by simp [substTerm])
      (certAll01EqInst certAddSuccLeft (.var 2) (.var 0) (by simp [termVars]))
  let pASL_all2 : CertRW [.all 2 (.eq (.add (.succ (.var 2)) (.var 0))
                                      (.succ (.add (.var 2) (.var 0))))] :=
    certAllNumIntro 2 rfl pASL_20
  let pASL_10 : CertRW [.eq (.add (.succ (.var 1)) (.var 0)) (.succ rhs)] :=
    certCast (by simp [rhs, substTerm]) (certAllEqInst pASL_all2 (.var 1))
  let pStep0 : CertRW [.neq lhs rhs, .eq (.add (.var 0) (.succ (.var 1)))
                                         (.add (.succ (.var 1)) (.var 0))] :=
    certEqStepPost rfl (certEqStepPre rfl s1 s2) (certEqSymmApply pASL_10)
  let pStep : CertRW [.neq lhs rhs,
                      .eq (substTerm 1 (.succ (.var 1)) lhs) (substTerm 1 (.succ (.var 1)) rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) pStep0
  certAllNumIntro 0 rfl (certEqInd 1 lhs rhs pBase pStep)

/-- **PA Law 5 (`certAddAssoc`):** `⊢ ∀ v0 ∀ v1 ∀ v2, (v0 + v1) + v2 = v0 + (v1 + v2)`
    (by `certEqInd` on `v2`!). -/
def addAssocForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.eq (.add (.add (.var 0) (.var 1)) (.var 2))
                              (.add (.var 0) (.add (.var 1) (.var 2))))))

def certAddAssoc : CertRW [addAssocForm] :=
  let lhs : Term := .add (.add (.var 0) (.var 1)) (.var 2)
  let rhs : Term := .add (.var 0) (.add (.var 1) (.var 2))
  -- Base (`v2 := 0`): `(v0 + v1) + 0 = v0 + (v1 + 0)`
  let b1 : CertRW [.eq (.add (.add (.var 0) (.var 1)) .zero) (.add (.var 0) (.var 1))] :=
    certAddZero (.add (.var 0) (.var 1))
  let b2 : CertRW [.eq (.var 1) (.add (.var 1) .zero)] :=
    certEqSymmApply (certAddZero (.var 1))
  let b3 : CertRW [.eq (.add (.var 0) (.var 1)) (.add (.var 0) (.add (.var 1) .zero))] :=
    certMP (A := .eq (.var 1) (.add (.var 1) .zero)) rfl rfl
      (certAddCongRight (.var 0) (.var 1) (.add (.var 1) .zero)) b2
  let pBase : CertRW [.eq (substTerm 2 .zero lhs) (substTerm 2 .zero rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) (certEqTransApply b1 b3)
  -- Step (`lhs = rhs → (v0 + v1) + S(v2) = v0 + (v1 + S(v2))`)
  let s1 : CertRW [.eq (.add (.add (.var 0) (.var 1)) (.succ (.var 2))) (.succ lhs)] :=
    certAddSuccPA (.add (.var 0) (.var 1)) (.var 2)
  let s2 : CertRW [.neq lhs rhs, .eq (.succ lhs) (.succ rhs)] :=
    certSuccCong lhs rhs
  let s3 : CertRW [.eq (.succ rhs) (.add (.var 0) (.succ (.add (.var 1) (.var 2))))] :=
    certEqSymmApply (certAddSuccPA (.var 0) (.add (.var 1) (.var 2)))
  let s4a : CertRW [.eq (.succ (.add (.var 1) (.var 2))) (.add (.var 1) (.succ (.var 2)))] :=
    certEqSymmApply (certAddSuccPA (.var 1) (.var 2))
  let s4 : CertRW [.eq (.add (.var 0) (.succ (.add (.var 1) (.var 2))))
                       (.add (.var 0) (.add (.var 1) (.succ (.var 2))))] :=
    certMP (A := .eq (.succ (.add (.var 1) (.var 2))) (.add (.var 1) (.succ (.var 2)))) rfl rfl
      (certAddCongRight (.var 0) (.succ (.add (.var 1) (.var 2))) (.add (.var 1) (.succ (.var 2)))) s4a
  let pStep0 : CertRW [.neq lhs rhs,
                       .eq (.add (.add (.var 0) (.var 1)) (.succ (.var 2)))
                           (.add (.var 0) (.add (.var 1) (.succ (.var 2))))] :=
    certEqStepPost rfl (certEqStepPost rfl (certEqStepPre rfl s1 s2) s3) s4
  let pStep : CertRW [.neq lhs rhs,
                      .eq (substTerm 2 (.succ (.var 2)) lhs) (substTerm 2 (.succ (.var 2)) rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) pStep0
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certEqInd 2 lhs rhs pBase pStep))

/-- **PA Law 6 (`certMulZeroLeft`):** `⊢ ∀ v0, 0 * v0 = 0` (by `certEqInd`!). -/
def mulZeroLeftForm : NNFForm :=
  .all 0 (.eq (.mul .zero (.var 0)) .zero)

def certMulZeroLeft : CertRW [mulZeroLeftForm] :=
  let lhs : Term := .mul .zero (.var 0)
  let pBase : CertRW [.eq (.mul .zero .zero) .zero] := certMulZero .zero
  let s1 : CertRW [.eq (.mul .zero (.succ (.var 0))) (.add lhs .zero)] :=
    certMulSuccPA .zero (.var 0)
  let s2 : CertRW [.eq (.add lhs .zero) lhs] := certAddZero lhs
  let s12 : CertRW [.eq (.mul .zero (.succ (.var 0))) lhs] := certEqTransApply s1 s2
  let pStep : CertRW [.neq lhs .zero, .eq (.mul .zero (.succ (.var 0))) .zero] :=
    certEqStepPre rfl s12 (certLitTaut (.eq lhs .zero) rfl)
  certEqInd 0 lhs .zero pBase pStep

/-- Conjunction of all 6 universal PA arithmetic laws (`addZeroRight`, `addZeroLeft`,
    `addSuccLeft`, `addComm`, `addAssoc`, `mulZeroLeft`). -/
def paArithCore6Form : NNFForm :=
  .and addZeroRightForm
    (.and addZeroLeftForm
      (.and addSuccLeftForm
        (.and addCommForm
          (.and addAssocForm mulZeroLeftForm))))

theorem certPAArithCore6_noShadowing :
    noShadowingNNF [] [] paArithCore6Form = true := rfl

/-- **Literal `checkDomain`-Certified `TargetCalculus.RWProof` Conjoining All 6 Universal PA
    Arithmetic Laws!** -/
def certPAArithCore6 : CertRW [paArithCore6Form] :=
  let c56 := certAndIntro rfl rfl noShadowSeq_nil certAddAssoc certMulZeroLeft
  let c456 := certAndIntro rfl rfl noShadowSeq_nil certAddComm c56
  let c3456 := certAndIntro rfl rfl noShadowSeq_nil certAddSuccLeft c456
  let c23456 := certAndIntro rfl rfl noShadowSeq_nil certAddZeroLeft c3456
  certAndIntro rfl rfl noShadowSeq_nil certAddZeroRight c23456

theorem certPAArithCore6_checkDomain : checkDomain certPAArithCore6.1 :=
  certPAArithCore6.2

/-! ### Closed-Form Algebraic `rwLen` Upper Bounds for All 6 PA Laws & `certPAArithCore6` (`< 2 ^ 25`) -/

private theorem certEqSymmApply_rwLen_le {s t : Term} (p : CertRW [.eq s t]) :
    rwLen (certEqSymmApply p).1 ≤ 110 + 20 * termLen s + 12 * termLen t + rwLen p.1 := by
  unfold certEqSymmApply
  rw [certMP_rwLen]
  have hs := certEqSymm_rwLen_le s t
  simp only [dualNNF, nnfLen] at *
  omega

theorem certAddZeroRight_rwLen_lt : rwLen certAddZeroRight.1 < 2 ^ 10 := by
  change rwLen (certAllNumIntro 0 rfl ⟨.addzero [] 0, noShadowSeq_singleton rfl⟩).1 < 2 ^ 10
  rw [certAllNumIntro_rwLen]
  simp only [rwLen, strLen_addzero, seqWidth_nil, seqWidth_one, groupWidth_one, nnfLen, termLen]
  omega

theorem certAddZeroLeft_rwLen_lt : rwLen certAddZeroLeft.1 < 2 ^ 16 := by
  unfold certAddZeroLeft
  dsimp only
  have hbase := certAddZero_rwLen_le .zero
  have hstep := certEqStepPre_rwLen_le (A := .neq (.add .zero (.var 0)) (.var 0)) rfl
    (certAddSuccPA .zero (.var 0)) (certSuccCong (.add .zero (.var 0)) (.var 0))
  have has := certAddSuccPA_rwLen_le .zero (.var 0)
  have hcg := certSuccCong_rwLen_le (.add .zero (.var 0)) (.var 0)
  refine Nat.lt_of_le_of_lt (certEqInd_rwLen_le _ _ _ _ _) ?_
  refine Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hbase _) hstep) ?_
  simp only [substTerm, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at has hcg ⊢
  omega

theorem certAddSuccLeft_rwLen_lt : rwLen certAddSuccLeft.1 < 2 ^ 16 := by
  unfold certAddSuccLeft
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certEqInd 1 _ _ _ _)).1 < 2 ^ 16
  rw [certAllNumIntro_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (certEqInd_rwLen_le _ _ _ _ _) _) ?_
  simp only [certCast_rwLen, substTerm, beq_self_eq_true,
    show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hbase_tr := certEqTransApply_rwLen_le (certAddZero (.succ (.var 0)))
    (certMP (A := .eq (.var 0) (.add (.var 0) .zero)) rfl rfl
      (certSuccCong (.var 0) (.add (.var 0) .zero)) (certEqSymmApply (certAddZero (.var 0))))
  have hb1 := certAddZero_rwLen_le (.succ (.var 0))
  have hb2 := certEqSymmApply_rwLen_le (certAddZero (.var 0))
  have hb2a := certAddZero_rwLen_le (.var 0)
  have hb3mp := certMP_rwLen (A := .eq (.var 0) (.add (.var 0) .zero))
    (B := .eq (.succ (.var 0)) (.succ (.add (.var 0) .zero))) rfl rfl
    (certSuccCong (.var 0) (.add (.var 0) .zero)) (certEqSymmApply (certAddZero (.var 0)))
  have hb3cg := certSuccCong_rwLen_le (.var 0) (.add (.var 0) .zero)
  have hs_post := certEqStepPost_rwLen_le
    (A := .neq (.add (.succ (.var 0)) (.var 1)) (.succ (.add (.var 0) (.var 1)))) rfl
    (certEqStepPre rfl (certAddSuccPA (.succ (.var 0)) (.var 1))
      (certSuccCong (.add (.succ (.var 0)) (.var 1)) (.succ (.add (.var 0) (.var 1)))))
    (certMP (A := .eq (.succ (.add (.var 0) (.var 1))) (.add (.var 0) (.succ (.var 1)))) rfl rfl
      (certSuccCong (.succ (.add (.var 0) (.var 1))) (.add (.var 0) (.succ (.var 1))))
      (certEqSymmApply (certAddSuccPA (.var 0) (.var 1))))
  have hs_pre := certEqStepPre_rwLen_le
    (A := .neq (.add (.succ (.var 0)) (.var 1)) (.succ (.add (.var 0) (.var 1)))) rfl
    (certAddSuccPA (.succ (.var 0)) (.var 1))
    (certSuccCong (.add (.succ (.var 0)) (.var 1)) (.succ (.add (.var 0) (.var 1))))
  have hs1 := certAddSuccPA_rwLen_le (.succ (.var 0)) (.var 1)
  have hs2 := certSuccCong_rwLen_le (.add (.succ (.var 0)) (.var 1)) (.succ (.add (.var 0) (.var 1)))
  have hs3 := certEqSymmApply_rwLen_le (certAddSuccPA (.var 0) (.var 1))
  have hs3a := certAddSuccPA_rwLen_le (.var 0) (.var 1)
  have hs4mp := certMP_rwLen (A := .eq (.succ (.add (.var 0) (.var 1))) (.add (.var 0) (.succ (.var 1))))
    (B := .eq (.succ (.succ (.add (.var 0) (.var 1)))) (.succ (.add (.var 0) (.succ (.var 1))))) rfl rfl
    (certSuccCong (.succ (.add (.var 0) (.var 1))) (.add (.var 0) (.succ (.var 1))))
    (certEqSymmApply (certAddSuccPA (.var 0) (.var 1)))
  have hs4cg := certSuccCong_rwLen_le (.succ (.add (.var 0) (.var 1))) (.add (.var 0) (.succ (.var 1)))
  simp only [dualNNF, nnfLen, termLen] at hbase_tr hb1 hb2 hb2a hb3mp hb3cg hs_post hs_pre hs1 hs2 hs3 hs3a hs4mp hs4cg ⊢
  omega

theorem certAddComm_rwLen_lt : rwLen certAddComm.1 < 2 ^ 18 := by
  unfold certAddComm
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certEqInd 1 _ _ _ _)).1 < 2 ^ 18
  rw [certAllNumIntro_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (certEqInd_rwLen_le _ _ _ _ _) _) ?_
  simp only [certCast_rwLen, substTerm, beq_self_eq_true,
    show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  let b2 : CertRW [.eq (.add .zero (.var 0)) (.var 0)] :=
    certCast (by simp [substTerm]) (certAllEqInst certAddZeroLeft (.var 0))
  let pASL_20 : CertRW [.eq (.add (.succ (.var 2)) (.var 0)) (.succ (.add (.var 2) (.var 0)))] :=
    certCast (by simp [substTerm])
      (certAll01EqInst certAddSuccLeft (.var 2) (.var 0) (by simp [termVars]))
  let pASL_all2 : CertRW [.all 2 (.eq (.add (.succ (.var 2)) (.var 0))
                                      (.succ (.add (.var 2) (.var 0))))] :=
    certAllNumIntro 2 rfl pASL_20
  let pASL_10 : CertRW [.eq (.add (.succ (.var 1)) (.var 0)) (.succ (.add (.var 1) (.var 0)))] :=
    certCast (by simp [substTerm]) (certAllEqInst pASL_all2 (.var 1))
  have hb_tr := certEqTransApply_rwLen_le (certAddZero (.var 0)) (certEqSymmApply b2)
  have hb1 := certAddZero_rwLen_le (.var 0)
  have hb2s := certEqSymmApply_rwLen_le b2
  have hb2c : rwLen b2.1 = rwLen (certAllEqInst certAddZeroLeft (.var 0)).1 := certCast_rwLen _ _
  have hb2i := Nat.lt_of_le_of_lt (certAllEqInst_rwLen_le certAddZeroLeft (.var 0))
    (Nat.add_lt_add_left certAddZeroLeft_rwLen_lt _)
  have hs_post := certEqStepPost_rwLen_le
    (A := .neq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))) rfl
    (certEqStepPre rfl (certAddSuccPA (.var 0) (.var 1))
      (certSuccCong (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))))
    (certEqSymmApply pASL_10)
  have hs_pre := certEqStepPre_rwLen_le
    (A := .neq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))) rfl
    (certAddSuccPA (.var 0) (.var 1))
    (certSuccCong (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0)))
  have hs1 := certAddSuccPA_rwLen_le (.var 0) (.var 1)
  have hs2 := certSuccCong_rwLen_le (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))
  have hs3s := certEqSymmApply_rwLen_le pASL_10
  have hs3c : rwLen pASL_10.1 = rwLen (certAllEqInst pASL_all2 (.var 1)).1 := certCast_rwLen _ _
  have hs3i := certAllEqInst_rwLen_le pASL_all2 (.var 1)
  have hs3all : rwLen pASL_all2.1 = 14 + 2 + 2 * nnfLen (.all 2 (.eq (.add (.succ (.var 2)) (.var 0))
      (.succ (.add (.var 2) (.var 0))))) + rwLen pASL_20.1 := certAllNumIntro_rwLen 2 rfl pASL_20
  have hs320c : rwLen pASL_20.1 =
      rwLen (certAll01EqInst certAddSuccLeft (.var 2) (.var 0) (by simp [termVars])).1 := certCast_rwLen _ _
  have hs301 := Nat.lt_of_le_of_lt (certAll01EqInst_rwLen_le certAddSuccLeft (.var 2) (.var 0) (by simp [termVars]))
    (Nat.add_lt_add_left certAddSuccLeft_rwLen_lt _)
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hb_tr _) hs_post) _) ?_
  simp only [substTerm, maxVarTerm, beq_self_eq_true,
    show (1 == 0) = false from rfl, show (0 == 2) = false from rfl,
    show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    nnfLen, termLen] at hb1 hb2s hb2c hb2i hs_pre hs1 hs2 hs3s hs3c hs3i hs3all hs320c hs301 ⊢
  omega

theorem certAddAssoc_rwLen_lt : rwLen certAddAssoc.1 < 2 ^ 16 := by
  unfold certAddAssoc
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certEqInd 2 _ _ _ _))).1 < 2 ^ 16
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left (certEqInd_rwLen_le _ _ _ _ _) _) _) ?_
  simp only [certCast_rwLen, substTerm, beq_self_eq_true,
    show (0 == 2) = false from rfl, show (1 == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  have hb_tr := certEqTransApply_rwLen_le (certAddZero (.add (.var 0) (.var 1)))
    (certMP (A := .eq (.var 1) (.add (.var 1) .zero)) rfl rfl
      (certAddCongRight (.var 0) (.var 1) (.add (.var 1) .zero)) (certEqSymmApply (certAddZero (.var 1))))
  have hb1 := certAddZero_rwLen_le (.add (.var 0) (.var 1))
  have hb2 := certEqSymmApply_rwLen_le (certAddZero (.var 1))
  have hb2a := certAddZero_rwLen_le (.var 1)
  have hb3mp := certMP_rwLen (A := .eq (.var 1) (.add (.var 1) .zero))
    (B := .eq (.add (.var 0) (.var 1)) (.add (.var 0) (.add (.var 1) .zero))) rfl rfl
    (certAddCongRight (.var 0) (.var 1) (.add (.var 1) .zero)) (certEqSymmApply (certAddZero (.var 1)))
  have hb3cg := certAddCongRight_rwLen_le (.var 0) (.var 1) (.add (.var 1) .zero)
  have hsp2 := certEqStepPost_rwLen_le
    (A := .neq (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2)))) rfl
    (certEqStepPost rfl
      (certEqStepPre rfl (certAddSuccPA (.add (.var 0) (.var 1)) (.var 2))
        (certSuccCong (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2)))))
      (certEqSymmApply (certAddSuccPA (.var 0) (.add (.var 1) (.var 2)))))
    (certMP (A := .eq (.succ (.add (.var 1) (.var 2))) (.add (.var 1) (.succ (.var 2)))) rfl rfl
      (certAddCongRight (.var 0) (.succ (.add (.var 1) (.var 2))) (.add (.var 1) (.succ (.var 2))))
      (certEqSymmApply (certAddSuccPA (.var 1) (.var 2))))
  have hsp1 := certEqStepPost_rwLen_le
    (A := .neq (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2)))) rfl
    (certEqStepPre rfl (certAddSuccPA (.add (.var 0) (.var 1)) (.var 2))
      (certSuccCong (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2)))))
    (certEqSymmApply (certAddSuccPA (.var 0) (.add (.var 1) (.var 2))))
  have hspre := certEqStepPre_rwLen_le
    (A := .neq (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2)))) rfl
    (certAddSuccPA (.add (.var 0) (.var 1)) (.var 2))
    (certSuccCong (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2))))
  have hs1 := certAddSuccPA_rwLen_le (.add (.var 0) (.var 1)) (.var 2)
  have hs2 := certSuccCong_rwLen_le (.add (.add (.var 0) (.var 1)) (.var 2)) (.add (.var 0) (.add (.var 1) (.var 2)))
  have hs3 := certEqSymmApply_rwLen_le (certAddSuccPA (.var 0) (.add (.var 1) (.var 2)))
  have hs3a := certAddSuccPA_rwLen_le (.var 0) (.add (.var 1) (.var 2))
  have hs4mp := certMP_rwLen (A := .eq (.succ (.add (.var 1) (.var 2))) (.add (.var 1) (.succ (.var 2))))
    (B := .eq (.add (.var 0) (.succ (.add (.var 1) (.var 2)))) (.add (.var 0) (.add (.var 1) (.succ (.var 2))))) rfl rfl
    (certAddCongRight (.var 0) (.succ (.add (.var 1) (.var 2))) (.add (.var 1) (.succ (.var 2))))
    (certEqSymmApply (certAddSuccPA (.var 1) (.var 2)))
  have hs4cg := certAddCongRight_rwLen_le (.var 0) (.succ (.add (.var 1) (.var 2))) (.add (.var 1) (.succ (.var 2)))
  have hs4as := certEqSymmApply_rwLen_le (certAddSuccPA (.var 1) (.var 2))
  have hs4aa := certAddSuccPA_rwLen_le (.var 1) (.var 2)
  simp only [dualNNF, nnfLen, termLen] at hb_tr hb1 hb2 hb2a hb3mp hb3cg hsp2 hsp1 hspre hs1 hs2 hs3 hs3a hs4mp hs4cg hs4as hs4aa ⊢
  omega

theorem certMulZeroLeft_rwLen_lt : rwLen certMulZeroLeft.1 < 2 ^ 16 := by
  unfold certMulZeroLeft
  dsimp only
  have hbase := certMulZero_rwLen_le .zero
  have hstep := certEqStepPre_rwLen_le (A := .neq (.mul .zero (.var 0)) .zero) rfl
    (certEqTransApply (certMulSuccPA .zero (.var 0)) (certAddZero (.mul .zero (.var 0))))
    (certLitTaut (.eq (.mul .zero (.var 0)) .zero) rfl)
  have htr := certEqTransApply_rwLen_le (certMulSuccPA .zero (.var 0)) (certAddZero (.mul .zero (.var 0)))
  have hms := certMulSuccPA_rwLen_le .zero (.var 0)
  have haz := certAddZero_rwLen_le (.mul .zero (.var 0))
  have hlt := certLitTaut_rwLen_le (.eq (.mul .zero (.var 0)) .zero) rfl
  refine Nat.lt_of_le_of_lt (certEqInd_rwLen_le _ _ _ _ _) ?_
  refine Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left hbase _) hstep) ?_
  simp only [substTerm, beq_self_eq_true, ↓reduceIte, dualNNF, nnfLen, termLen] at htr hms haz hlt ⊢
  omega

/-- **Proved Explicit Upper Bound:** `rwLen certPAArithCore6.1 < 2 ^ 25`! -/
theorem certPAArithCore6_rwLen_bound : rwLen certPAArithCore6.1 < 2 ^ 25 := by
  unfold certPAArithCore6
  dsimp only
  change rwLen (certAndIntro rfl rfl noShadowSeq_nil certAddZeroRight
    (certAndIntro rfl rfl noShadowSeq_nil certAddZeroLeft
      (certAndIntro rfl rfl noShadowSeq_nil certAddSuccLeft
        (certAndIntro rfl rfl noShadowSeq_nil certAddComm
          (certAndIntro rfl rfl noShadowSeq_nil certAddAssoc certMulZeroLeft))))).1 < 2 ^ 25
  simp only [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  have h1 := certAddZeroRight_rwLen_lt
  have h2 := certAddZeroLeft_rwLen_lt
  have h3 := certAddSuccLeft_rwLen_lt
  have h4 := certAddComm_rwLen_lt
  have h5 := certAddAssoc_rwLen_lt
  have h6 := certMulZeroLeft_rwLen_lt
  have hl1 : nnfLen (.and addZeroRightForm (.and addZeroLeftForm (.and addSuccLeftForm (.and addCommForm (.and addAssocForm mulZeroLeftForm))))) < 500 := by decide
  have hl2 : nnfLen (.and addZeroLeftForm (.and addSuccLeftForm (.and addCommForm (.and addAssocForm mulZeroLeftForm)))) < 500 := by decide
  have hl3 : nnfLen (.and addSuccLeftForm (.and addCommForm (.and addAssocForm mulZeroLeftForm))) < 500 := by decide
  have hl4 : nnfLen (.and addCommForm (.and addAssocForm mulZeroLeftForm)) < 500 := by decide
  have hl5 : nnfLen (.and addAssocForm mulZeroLeftForm) < 500 := by decide
  omega

/-- Standard-model soundness of `certPAArithCore6` in `(ℕ, 𝒫(ℕ))`. -/
theorem certPAArithCore6_sound (env : Env) :
    holdsNNF env paArithCore6Form := by
  have h := rwProof_sound_sequent certPAArithCore6.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- Concrete standard-model arithmetic corollaries extracted directly from `certPAArithCore6`! -/
theorem certPAArithCore6_extract_laws (env : Env) :
    (∀ n : Nat, n + 0 = n) ∧
    (∀ n : Nat, 0 + n = n) ∧
    (∀ n m : Nat, (n + 1) + m = (n + m) + 1) ∧
    (∀ n m : Nat, n + m = m + n) ∧
    (∀ n m k : Nat, (n + m) + k = n + (m + k)) ∧
    (∀ n : Nat, 0 * n = 0) := by
  have h := certPAArithCore6_sound env
  simp only [paArithCore6Form, addZeroRightForm, addZeroLeftForm, addSuccLeftForm,
    addCommForm, addAssocForm, mulZeroLeftForm, holdsNNF, evalTerm, envUpdateNum, updateNum,
    ↓reduceIte, show (0 : Nat) ≠ 1 by decide,
    show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide] at h
  exact h

end ProtocolC.Phase19DistinctnessAndPAAxiomsRW
