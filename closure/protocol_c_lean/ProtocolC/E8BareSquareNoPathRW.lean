import ProtocolC.TargetCalculus
import ProtocolC.VerifiedReplay
import ProtocolC.ReceiptComposition
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.Phase19DistinctnessAndPAAxiomsRW
import ProtocolC.PASemiringLawsRW

/-!
# Protocol C (`CP-E8-NO-PATH-RW`): Finite-Arithmetic Translation & Literal `TargetCalculus.RWProof` of `E8BareSquareObstruction.no_path`

Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{TargetCalculus, VerifiedReplay,
ReceiptComposition, RWProofCombinatorLibrary, Phase19DistinctnessAndPAAxiomsRW,
PASemiringLawsRW}` ONLY — zero external libraries, zero unproven placeholders,
zero compiler-trusted evaluation, zero custom axioms, zero hardcoded paths).

Directly translates the finite-arithmetic combinatorial and algebraic obstruction chain of
`E8BareSquareObstruction.no_path` into BOTH:
1. **Five kernel-checked, closed, zero-assumption `VerifiedReplay.DedDAG` shards**
   (`e8BareSquareTableDed`, `e8DiagonalCoverAndCompanionDed`, `mulCancelFromSemiringDed`,
   `cramerFromMulCancelDed`, `e8NoPathClosureDed`), each verified inside Lean 4's kernel by `rfl`
   via `VerifiedReplay.checkDed`;
2. **Literal `checkDomain`-certified `TargetCalculus.RWProof` (`CertRW`) proofs** for all four
   pillars, built directly using `RWProofCombinatorLibrary` + `PASemiringLawsRW`:
   - `certE8BareSquareTable` (`E8BareSquareDiagonals.table`: 5-color bare-square dichotomy),
   - `certE8DiagonalCoverAndCompanion` (`E8BareSquareDiagonals.cover` + `actual_endpoints`
     60-degree opposite-diagonal companion certification),
   - `certMulCancelRight` & `certCramerTransversal` (`E8EndpointCompanions.endpoint_choice`:
     full PA multiplicative cancellation + 2D Cramer linear independence proved from Peano's axioms),
   - `certE8NoPathMaster` (`E8BareSquareSelection.selected` + `actual_endpoints` +
     `E8SquareEndpointCriterion.criterion` + `no_square_recurrence` → `no_path`);
3. **Master Closed Certificate (`certE8BareSquareNoPath : CertRW [e8BareSquareNoPathForm]`):**
   conjoins all four zero-hypothesis pillars into ONE literal `TargetCalculus.RWProof` with
   kernel-proved `checkDomain`, `noShadowingNNF [] [] = true`, standard-model soundness
   (`holdsNNF`), and proved explicit unshared `TargetCalculus.rwLen < 2 ^ 27 ≤ tower 5 < tower 1000`;
4. **Exact Semantic Extraction Theorems:** recovers the `Fin 5` bare-square diagonal dichotomy,
   `Fin 5` diagonal cover, 60-degree companion certification, 2D `Nat`/`Int` Cramer transversality,
   and the end-to-end `no_path` contradiction directly from `certE8BareSquareNoPath_sound`.
-/

namespace ProtocolC.E8BareSquareNoPathRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW

/-! ## Section 1: Exact AST Translation (`VerifiedReplay` → `TargetCalculus`) & `DedM` Builder -/

/-- Exact structural translation from `VerifiedReplay.Term` to `TargetCalculus.Term`. -/
def vrTermToTC : VerifiedReplay.Term → TargetCalculus.Term
  | .zero    => .zero
  | .var i   => .var i
  | .succ t  => .succ (vrTermToTC t)
  | .add a b => .add (vrTermToTC a) (vrTermToTC b)
  | .mul a b => .mul (vrTermToTC a) (vrTermToTC b)

/-- Exact structural translation from `VerifiedReplay.Formula` to `TargetCalculus.Form`. -/
def vrFormToTC : VerifiedReplay.Formula → TargetCalculus.Form
  | .eq a b    => .eq (vrTermToTC a) (vrTermToTC b)
  | .mem t X   => .mem (vrTermToTC t) X
  | .not p     => .neg (vrFormToTC p)
  | .and p q   => .and (vrFormToTC p) (vrFormToTC q)
  | .or p q    => .or (vrFormToTC p) (vrFormToTC q)
  | .imp p q   => .imp (vrFormToTC p) (vrFormToTC q)
  | .allN x p  => .all x (vrFormToTC p)
  | .exN x p   => .ex x (vrFormToTC p)
  | .allS X p  => .allSet X (vrFormToTC p)
  | .exS X p   => .exSet X (vrFormToTC p)

private structure DedSt where
  rev  : List VerifiedReplay.DedStep
  next : Nat

private abbrev DedM (α : Type) := DedSt → α × DedSt

private instance : Monad DedM where
  pure a := fun st => (a, st)
  bind m f := fun st => let (a, st') := m st; f a st'

private def emit (s : VerifiedReplay.DedStep) : DedM Nat := fun st =>
  (st.next, { rev := s :: st.rev, next := st.next + 1 })

private def runDed (m : DedM Nat) : VerifiedReplay.DedDAG :=
  (m { rev := [], next := 0 }).2.rev.reverse

/-- Concrete numerals in `VerifiedReplay.Term`. -/
def vrNum : Nat → VerifiedReplay.Term
  | 0     => .zero
  | n + 1 => .succ (vrNum n)

/-- Canonical falsity `0 = 1` in `VerifiedReplay.Formula`. -/
def vrBot : VerifiedReplay.Formula := .eq .zero (.succ .zero)

private def emitNotZeroEqOne : DedM Nat := do
  let hNz ← emit .succnonzero
  let h1ne0 ← emit (.specN hNz .zero)
  let h0eq1 ← emit (.hyp vrBot)
  let h1eq0 ← emit (.sym h0eq1)
  emit (.notintro h0eq1 h1eq0 h1ne0)

private def emitFromBot (pBot pNotBot : Nat) (target : VerifiedReplay.Formula) : DedM Nat :=
  emit (.explode pBot pNotBot target)

/-! ## Section 2: Certified `CertRW` Combinators (`certAllSetIntro`, `certArithInd`, Helpers) -/

private theorem strLen_All : "All".length = 3 := rfl
private theorem strLen_Exists : "Exists".length = 6 := rfl
private theorem strLen_CA : "CA".length = 2 := rfl

private theorem certWk_rwLen_eq {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (hΔ : noShadowSeq Δ)
    (p : CertRW Γ) :
    rwLen (certWk hsub hΔ p).1 = rwLen p.1 :=
  Eq.symm (Eq.symm (certWk_rwLen hsub hΔ p))

private theorem rwLen_allNum_eq {side : List NNFForm} (x : Nat) (body : NNFForm) (e : Nat)
    (hf : freeForTermNNF x (.var e) body = true) (hs : ∀ q ∈ side, e ∉ freeVarsNNF q)
    (hb : e ∉ freeVarsNNF (.all x body)) (p : RWProof (substNNF x (.var e) body :: side)) :
    rwLen (.allNum side x body e hf hs hb p) =
      3 + seqWidth side + groupWidth [nnfLen (.all x body), e + 2] +
        seqWidth (.all x body :: side) + 2 + rwLen p :=
  Eq.symm (Eq.symm (by simp only [rwLen, strLen_All]))

private theorem rwLen_exNum_eq {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hf : freeForTermNNF x t body = true) (p : RWProof (substNNF x t body :: side)) :
    rwLen (.exNum side x body t hf p) =
      6 + seqWidth side + groupWidth [nnfLen (.ex x body), termLen t] +
        seqWidth (.ex x body :: side) + 2 + rwLen p :=
  Eq.symm (Eq.symm (by simp only [rwLen, strLen_Exists]))

theorem substSetNNF_self (X : Nat) (φ : NNFForm) : substSetNNF X X φ = φ := by
  induction φ with
  | eq _ _ | neq _ _ => rfl
  | mem t Y | nmem t Y =>
    simp only [substSetNNF]
    split
    · rename_i h; have : Y = X := beq_iff_eq.mp h; subst this; rfl
    · rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [substSetNNF, ih]
  | allSet Z f ih | exSet Z f ih =>
    simp only [substSetNNF]
    split
    · rfl
    · simp [ih]

theorem freeForSetNNF_self (X : Nat) (φ : NNFForm) : freeForSetNNF X X φ = true := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [freeForSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => simp [freeForSetNNF, ih]
  | allSet Z f ih | exSet Z f ih =>
    simp only [freeForSetNNF]
    by_cases h : (Z == X || !decide (X ∈ freeSetVarsNNF f)) = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, ih, and_true]
      exact bne_iff_ne.mpr (fun heq => h (by simp [heq]))

/-- Certified second-order universal introduction: from `CertRW [φ]`, derive `CertRW [.allSet X φ]`. -/
def certAllSetIntro (X : Nat) {φ : NNFForm}
    (hns : noShadowingNNF [] [] (.allSet X φ) = true)
    (p : CertRW [φ]) : CertRW [.allSet X φ] :=
  have he_f : X ∉ freeSetVarsNNF (.allSet X φ) := by simp [freeSetVarsNNF]
  let p' : CertRW [substSetNNF X X φ] := certCast (by rw [substSetNNF_self]) p
  ⟨.allSet [] X φ X (freeForSetNNF_self X φ) (fun _ h => by cases h) he_f p'.1,
   by simp only [checkDomain]; exact ⟨noShadowSeq_singleton hns, p'.2⟩⟩

theorem certAllSetIntro_rwLen (X : Nat) {φ : NNFForm}
    (hns : noShadowingNNF [] [] (.allSet X φ) = true)
    (p : CertRW [φ]) :
    rwLen (certAllSetIntro X hns p).1 =
      20 + 3 * X + 2 * nnfLen φ + rwLen p.1 := by
  unfold certAllSetIntro
  dsimp only
  simp only [rwLen, certCast_rwLen, strLen_All, seqWidth_nil, seqWidth_one, groupWidth_two,
    nnfLen]
  omega

/-- Helper: pack 3-formula sequent `[a, b, c]` into `[.or a (.or b c)]`. -/
def certPackOr3 {a b c : NNFForm}
    (ha : noShadowingNNF [] [] a = true)
    (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true)
    (p : CertRW [a, b, c]) : CertRW [.or a (.or b c)] :=
  have hbc : noShadowingNNF [] [] (.or b c) = true := by simp [noShadowingNNF, hb, hc]
  let p1 : CertRW [b, a, c] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple hb ha hc) p
  let p2 : CertRW [.or b c, a, c] :=
    certOrIntroLeft b c hb hc (noShadowSeq_pair ha hc) p1
  let p3 : CertRW [c, a, .or b c] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple hc ha hbc) p2
  let p4 : CertRW [.or b c, a, .or b c] :=
    certOrIntroRight b c hb hc (noShadowSeq_pair ha hbc) p3
  let p5 : CertRW [a, .or b c] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_pair ha hbc) p4
  certPackOr ha hbc p5

theorem certPackOr3_rwLen_le {a b c : NNFForm}
    (ha : noShadowingNNF [] [] a = true)
    (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true)
    (p : CertRW [a, b, c]) :
    rwLen (certPackOr3 ha hb hc p).1 ≤
      80 + 16 * nnfLen a + 16 * nnfLen b + 16 * nnfLen c + rwLen p.1 := by
  unfold certPackOr3
  dsimp only
  simp only [certPackOr_rwLen, certWk_rwLen_eq, certOrIntroRight_rwLen, certOrIntroLeft_rwLen,
    seqWidth_two, seqWidth_three, nnfLen]
  omega

/-- Helper: unpack `[.or a (.or b c)]` into `[a, b, c]` given literal/tautology proofs for `a, b, c`. -/
def certUnpackOr3 {a b c : NNFForm}
    (ha : noShadowingNNF [] [] a = true)
    (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true)
    (ta : CertRW [dualNNF a, a])
    (tb : CertRW [dualNNF b, b])
    (tc : CertRW [dualNNF c, c])
    (p : CertRW [.or a (.or b c)]) : CertRW [a, b, c] :=
  have habc : noShadowingNNF [] [] (.or a (.or b c)) = true := by simp [noShadowingNNF, ha, hb, hc]
  let ta' : CertRW [dualNNF a, a, b, c] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of (noShadowing_dual ha) (noShadowSeq_triple ha hb hc)) ta
  let tb' : CertRW [dualNNF b, a, b, c] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of (noShadowing_dual hb) (noShadowSeq_triple ha hb hc)) tb
  let tc' : CertRW [dualNNF c, a, b, c] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of (noShadowing_dual hc) (noShadowSeq_triple ha hb hc)) tc
  let tbc : CertRW [.and (dualNNF b) (dualNNF c), a, b, c] :=
    certAndIntro (noShadowing_dual hb) (noShadowing_dual hc) (noShadowSeq_triple ha hb hc) tb' tc'
  let tabc : CertRW [.and (dualNNF a) (.and (dualNNF b) (dualNNF c)), a, b, c] :=
    certAndIntro (noShadowing_dual ha)
      (by simp [noShadowingNNF, noShadowing_dual hb, noShadowing_dual hc])
      (noShadowSeq_triple ha hb hc) ta' tbc
  let pW : CertRW [.or a (.or b c), a, b, c] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
      (noShadowSeq_cons_of habc (noShadowSeq_triple ha hb hc)) p
  certCut (.or a (.or b c)) (noShadowSeq_triple ha hb hc) pW tabc

theorem certUnpackOr3_rwLen_le {a b c : NNFForm}
    (ha : noShadowingNNF [] [] a = true)
    (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true)
    (ta : CertRW [dualNNF a, a])
    (tb : CertRW [dualNNF b, b])
    (tc : CertRW [dualNNF c, c])
    (p : CertRW [.or a (.or b c)]) :
    rwLen (certUnpackOr3 ha hb hc ta tb tc p).1 ≤
      120 + 16 * nnfLen a + 16 * nnfLen b + 16 * nnfLen c +
        10 * nnfLen (dualNNF a) + 10 * nnfLen (dualNNF b) + 10 * nnfLen (dualNNF c) +
        rwLen ta.1 + rwLen tb.1 + rwLen tc.1 + rwLen p.1 := by
  unfold certUnpackOr3
  dsimp only
  have hseq4 : ∀ w x y z : NNFForm,
      seqWidth [w, x, y, z] = 5 + nnfLen w + nnfLen x + nnfLen y + nnfLen z := by
    intro w x y z; simp [seqWidth, groupWidth]; omega
  simp only [certCut_rwLen, certAndIntro_rwLen, certWk_rwLen_eq, seqWidth_three, hseq4,
    dualNNF, nnfLen]
  omega

/-- Certified cut specialized to an equality `.eq s t` / `.neq s t` (explicit `s, t` for fast unification). -/
private def certCutEq (s t : Term) {side : List NNFForm} (hside : noShadowSeq side)
    (p1 : CertRW (.eq s t :: side)) (p2 : CertRW (.neq s t :: side)) : CertRW side :=
  certCut (.eq s t) hside p1 p2

private theorem certCutEq_rwLen (s t : Term) {side : List NNFForm} (hside : noShadowSeq side)
    (p1 : CertRW (.eq s t :: side)) (p2 : CertRW (.neq s t :: side)) :
    rwLen (certCutEq s t hside p1 p2).1 =
      3 + seqWidth side + (2 + nnfLen (.eq s t)) + seqWidth side + 3 + rwLen p1.1 + rwLen p2.1 :=
  certCut_rwLen (.eq s t) hside p1 p2

private theorem dualNNF_inv_local (f : NNFForm) : dualNNF (dualNNF f) = f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ i1 i2 | or _ _ i1 i2 => simp [dualNNF, i1, i2]
  | all _ _ i1 | ex _ _ i1 | allSet _ _ i1 | exSet _ _ i1 => simp [dualNNF, i1]

private theorem noShadowingNNF_arith_set_indep (f : Form) (p : Polarity)
    (harith : isArithmetic f = true) (bN bS1 bS2 : List Nat) :
    noShadowingNNF bN bS1 (nnf f p) = noShadowingNNF bN bS2 (nnf f p) := by
  induction f generalizing p bN with
  | eq _ _ | mem _ _ => cases p <;> rfl
  | neg g ih => exact ih p.flip harith bN
  | and a b iha ihb | or a b iha ihb | imp a b iha ihb =>
    simp only [isArithmetic, Bool.and_eq_true] at harith
    cases p <;> simp only [nnf, noShadowingNNF] <;>
      rw [iha _ harith.1, ihb _ harith.2]
  | all y g ih | ex y g ih =>
    cases p <;> simp only [nnf, noShadowingNNF] <;> rw [ih _ harith]
  | allSet _ _ | exSet _ _ => simp [isArithmetic] at harith

private theorem freeSetVarsNNF_nnf_eq (f : Form) (p : Polarity) :
    freeSetVarsNNF (nnf f p) = freeSetVars f := by
  induction f generalizing p with
  | eq _ _ | mem _ _ => cases p <;> rfl
  | neg g ih => exact ih p.flip
  | and a b iha ihb | or a b iha ihb => cases p <;> simp [nnf, freeSetVarsNNF, freeSetVars, iha, ihb]
  | imp a b iha ihb => cases p <;> simp [nnf, freeSetVarsNNF, freeSetVars, iha, ihb]
  | all _ _ ih | ex _ _ ih => cases p <;> simp [nnf, freeSetVarsNNF, freeSetVars, ih]
  | allSet _ _ ih | exSet _ _ ih => cases p <;> simp [nnf, freeSetVarsNNF, freeSetVars, ih]

/-- General arithmetic induction combinator (`certArithInd`):
    for ANY arithmetic formula `matrix : Form` with `0 ∉ allSetVars matrix` whose NNF
    `φ := nnf matrix .pos` has no binder shadowing (including universally quantified formulas
    such as `∀ v7, v8 = 0 ∨ (v6 * v8 ≠ v7 * v8 ∨ v6 = v7)`!), derives `CertRW [.all x φ]`
    from `pBase : CertRW [substNNF x .zero φ]` and `pStep : CertRW [dualNNF φ, substNNF x (.succ (.var x)) φ]`
    via `RWProof.ca` (ACA0 comprehension) + `certIndUnpackS` (`RWProof.ia` set induction)! -/
def certArithInd (x : Nat) (matrix : Form)
    (harith : isArithmetic matrix = true)
    (h0fresh : 0 ∉ allSetVars matrix)
    (hnsAll : noShadowingNNF [] [] (.all x (nnf matrix .pos)) = true)
    (hfree0 : freeForTermNNF x .zero (nnf matrix .pos) = true)
    (hfreeS : freeForTermNNF x (.succ (.var x)) (nnf matrix .pos) = true)
    (pBase : CertRW [substNNF x .zero (nnf matrix .pos)])
    (pStep : CertRW [dualNNF (nnf matrix .pos), substNNF x (.succ (.var x)) (nnf matrix .pos)]) :
    CertRW [.all x (nnf matrix .pos)] :=
  let φ := nnf matrix .pos
  have hns_φ : noShadowingNNF [] [] φ = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hnsAll
    exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hnsAll.2
  have hns_dφ : noShadowingNNF [] [] (dualNNF φ) = true := noShadowing_dual hns_φ
  have hns_φ0 : noShadowingNNF [] [] (substNNF x .zero φ) = true := by
    rw [noShadowingNNF_substNNF]; exact hns_φ
  have hns_φS : noShadowingNNF [] [] (substNNF x (.succ (.var x)) φ) = true := by
    rw [noShadowingNNF_substNNF]; exact hns_φ
  let bodyC : NNFForm := .and (.or (dualNNF φ) (.mem (.var x) 0)) (.or (.nmem (.var x) 0) φ)
  let compAll : NNFForm := .all x bodyC
  let dC : NNFForm := dualNNF compAll
  have hns_bodyC : noShadowingNNF [x] [0] bodyC = true := by
    have h1 : noShadowingNNF [x] [] φ = true := by
      simp only [noShadowingNNF, Bool.and_eq_true] at hnsAll; exact hnsAll.2
    have h2 : noShadowingNNF [x] [0] φ = true := by
      rw [noShadowingNNF_arith_set_indep matrix .pos harith [x] [0] []]; exact h1
    have h3 : noShadowingNNF [x] [0] (dualNNF φ) = true := by
      rw [noShadowingNNF_dualNNF]; exact h2
    simp only [bodyC, noShadowingNNF, h2, h3, Bool.and_self]
  have hns_compEx : noShadowingNNF [] [] (.exSet 0 compAll) = true := by
    simp only [compAll, noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
      Bool.true_and, hns_bodyC]
  have hns_compAll : noShadowingNNF [] [] compAll = true := by
    have h1 : noShadowingNNF [x] [] φ = true := by
      simp only [noShadowingNNF, Bool.and_eq_true] at hnsAll; exact hnsAll.2
    have h2 : noShadowingNNF [x] [] (dualNNF φ) = true := by
      rw [noShadowingNNF_dualNNF]; exact h1
    simp only [compAll, bodyC, noShadowingNNF, List.not_mem_nil, decide_false, Bool.not_false,
      h1, h2, Bool.and_self]
  have hns_dC : noShadowingNNF [] [] dC = true := noShadowing_dual hns_compAll
  have hcomp_eq : nnf (compForm x matrix 0) .pos = .exSet 0 compAll := by
    simp [compForm, nnf, compAll, bodyC, φ, dualNNF_nnf, Polarity.flip]
  let pCA : CertRW [.exSet 0 compAll] :=
    certCast (by rw [hcomp_eq])
      ⟨.ca [] x matrix 0 harith h0fresh,
       by simp only [checkDomain]; exact noShadowSeq_singleton (by rw [hcomp_eq]; exact hns_compEx)⟩
  let mkFwd (t : Term) (hft : freeForTermNNF x t φ = true) :
      CertRW [dC, dualNNF (substNNF x t φ), .mem t 0] :=
    have hns_t : noShadowingNNF [] [] (substNNF x t φ) = true := by
      rw [noShadowingNNF_substNNF]; exact hns_φ
    have hns_dt : noShadowingNNF [] [] (dualNNF (substNNF x t φ)) = true := noShadowing_dual hns_t
    let tPhi : CertRW [substNNF x t φ, dualNNF (substNNF x t φ)] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
        (noShadowSeq_pair hns_t hns_dt) (rwProof_alpha_tautology (substNNF x t φ) hns_t)
    let tPhi' : CertRW [substNNF x t φ, dualNNF (substNNF x t φ), .mem t 0] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple hns_t hns_dt rfl) tPhi
    let tMem : CertRW [.nmem t 0, dualNNF (substNNF x t φ), .mem t 0] :=
      certWk (fun f hf => by simp only [dualNNF, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl hns_dt rfl) (certLitTaut (.mem t 0) rfl)
    let pAnd : CertRW [.and (substNNF x t φ) (.nmem t 0), dualNNF (substNNF x t φ), .mem t 0] :=
      certAndIntro hns_t rfl (noShadowSeq_pair hns_dt rfl) tPhi' tMem
    let pOr0 :=
      certOrIntroLeft (.and (substNNF x t φ) (.nmem t 0))
        (.and (.mem t 0) (dualNNF (substNNF x t φ)))
        (by simp [noShadowingNNF, hns_t]) (by simp [noShadowingNNF, hns_dt])
        (noShadowSeq_pair hns_dt rfl) pAnd
    have hsub_eq : .or (.and (substNNF x t φ) (.nmem t 0)) (.and (.mem t 0) (dualNNF (substNNF x t φ))) =
        substNNF x t (dualNNF bodyC) := by
      simp [bodyC, dualNNF, dualNNF_inv_local, substNNF, substTerm, substNNF_dualNNF]
    let pOr' : CertRW [substNNF x t (dualNNF bodyC), dualNNF (substNNF x t φ), .mem t 0] :=
      certCast (by rw [hsub_eq]) pOr0
    have hft_d : freeForTermNNF x t (dualNNF bodyC) = true := by
      rw [freeForTermNNF_dualNNF]
      simp [bodyC, freeForTermNNF, freeForTermNNF_dualNNF, hft]
    ⟨.exNum [dualNNF (substNNF x t φ), .mem t 0] x (dualNNF bodyC) t hft_d pOr'.1,
     ⟨noShadowSeq_triple hns_dC hns_dt rfl, pOr'.2⟩⟩
  let mkBwd (t : Term) (hft : freeForTermNNF x t φ = true) :
      CertRW [dC, .nmem t 0, substNNF x t φ] :=
    have hns_t : noShadowingNNF [] [] (substNNF x t φ) = true := by
      rw [noShadowingNNF_substNNF]; exact hns_φ
    have hns_dt : noShadowingNNF [] [] (dualNNF (substNNF x t φ)) = true := noShadowing_dual hns_t
    let tMem : CertRW [.mem t 0, .nmem t 0, substNNF x t φ] :=
      certWk (fun f hf => by simp only [dualNNF, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl hns_t) (certLitTaut (.nmem t 0) rfl)
    let tPhi : CertRW [dualNNF (substNNF x t φ), .nmem t 0, substNNF x t φ] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple hns_dt rfl hns_t) (rwProof_alpha_tautology (substNNF x t φ) hns_t)
    let pAnd : CertRW [.and (.mem t 0) (dualNNF (substNNF x t φ)), .nmem t 0, substNNF x t φ] :=
      certAndIntro rfl hns_dt (noShadowSeq_pair rfl hns_t) tMem tPhi
    let pOr0 :=
      certOrIntroRight (.and (substNNF x t φ) (.nmem t 0))
        (.and (.mem t 0) (dualNNF (substNNF x t φ)))
        (by simp [noShadowingNNF, hns_t]) (by simp [noShadowingNNF, hns_dt])
        (noShadowSeq_pair rfl hns_t) pAnd
    have hsub_eq : .or (.and (substNNF x t φ) (.nmem t 0)) (.and (.mem t 0) (dualNNF (substNNF x t φ))) =
        substNNF x t (dualNNF bodyC) := by
      simp [bodyC, dualNNF, dualNNF_inv_local, substNNF, substTerm, substNNF_dualNNF]
    let pOr' : CertRW [substNNF x t (dualNNF bodyC), .nmem t 0, substNNF x t φ] :=
      certCast (by rw [hsub_eq]) pOr0
    have hft_d : freeForTermNNF x t (dualNNF bodyC) = true := by
      rw [freeForTermNNF_dualNNF]
      simp [bodyC, freeForTermNNF, freeForTermNNF_dualNNF, hft]
    ⟨.exNum [.nmem t 0, substNNF x t φ] x (dualNNF bodyC) t hft_d pOr'.1,
     ⟨noShadowSeq_triple hns_dC rfl hns_t, pOr'.2⟩⟩
  let pInd : CertRW [.nmem .zero 0,
                     .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                     .all x (.mem (.var x) 0)] := certIndUnpackS x
  let pF0 : CertRW [dualNNF (substNNF x .zero φ), dC, .mem .zero 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple (noShadowing_dual hns_φ0) hns_dC rfl) (mkFwd .zero hfree0)
  let pBaseW : CertRW [substNNF x .zero φ, dC, .mem .zero 0] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
      (noShadowSeq_triple hns_φ0 hns_dC rfl) pBase
  let pMem0 : CertRW [dC, .mem .zero 0] :=
    certCut (substNNF x .zero φ) (noShadowSeq_pair hns_dC rfl) pBaseW pF0
  let pBx : CertRW [dC, .nmem (.var x) 0, φ] :=
    certCast (by simp only [substNNF_self]) (mkBwd (.var x) (freeForTermNNF_self x φ))
  let pBx' : CertRW [φ, dC, .nmem (.var x) 0, substNNF x (.succ (.var x)) φ] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of hns_φ (noShadowSeq_triple hns_dC rfl hns_φS)) pBx
  let pStepW : CertRW [dualNNF φ, dC, .nmem (.var x) 0, substNNF x (.succ (.var x)) φ] :=
    certWk (fun f hf => by simp only [φ, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of hns_dφ (noShadowSeq_triple hns_dC rfl hns_φS)) pStep
  let pToS : CertRW [dC, .nmem (.var x) 0, substNNF x (.succ (.var x)) φ] :=
    certCut φ (noShadowSeq_triple hns_dC rfl hns_φS) pBx' pStepW
  let pToS' : CertRW [substNNF x (.succ (.var x)) φ, dC, .nmem (.var x) 0, .mem (.succ (.var x)) 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of hns_φS (noShadowSeq_triple hns_dC rfl rfl)) pToS
  let pFS : CertRW [dualNNF (substNNF x (.succ (.var x)) φ), dC, .nmem (.var x) 0, .mem (.succ (.var x)) 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of (noShadowing_dual hns_φS) (noShadowSeq_triple hns_dC rfl rfl))
      (mkFwd (.succ (.var x)) hfreeS)
  let pMemStep : CertRW [dC, .nmem (.var x) 0, .mem (.succ (.var x)) 0] :=
    certCut (substNNF x (.succ (.var x)) φ) (noShadowSeq_triple hns_dC rfl rfl) pToS' pFS
  let stepBody : NNFForm := .or (.nmem (.var x) 0) (.mem (.succ (.var x)) 0)
  let pStepOr1 : CertRW [stepBody, dC, .mem (.succ (.var x)) 0] :=
    certOrIntroLeft (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl (noShadowSeq_pair hns_dC rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl hns_dC rfl) pMemStep)
  let pStepOr2 : CertRW [stepBody, stepBody, dC] :=
    certOrIntroRight (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl (noShadowSeq_pair rfl hns_dC)
      (certWk (fun f hf => by simp only [stepBody, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl hns_dC) pStepOr1)
  let pStepOr0 : CertRW [stepBody, dC] :=
    certWk (fun f hf => by simp only [stepBody, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_pair rfl hns_dC) pStepOr2
  let pStepOr : CertRW [substNNF x (.var x) stepBody, dC] :=
    certCast (by rw [substNNF_self]) pStepOr0
  have hx_dC : ∀ q ∈ [dC], x ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq
    simp [dC, compAll, dualNNF, freeVarsNNF]
  have hx_sb : x ∉ freeVarsNNF (.all x stepBody) := by simp [freeVarsNNF]
  let pAllStep : CertRW [.all x stepBody, dC] :=
    ⟨.allNum [dC] x stepBody x (freeForTermNNF_self x stepBody) hx_dC hx_sb pStepOr.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl hns_dC, pStepOr.2⟩⟩
  let pMem0W : CertRW [.mem .zero 0, dC, .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                       .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hns_dC rfl rfl)) pMem0
  let pIndW : CertRW [dualNNF (.mem .zero 0), dC, .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                      .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp only [dualNNF, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hns_dC rfl rfl)) pInd
  let pAfter0 : CertRW [dC, .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                        .all x (.mem (.var x) 0)] :=
    certCut (.mem .zero 0) (noShadowSeq_triple hns_dC rfl rfl) pMem0W pIndW
  let pAllStepW : CertRW [.all x stepBody, dC, .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hns_dC rfl) pAllStep
  let pAfter0' : CertRW [dualNNF (.all x stepBody), dC, .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp only [stepBody, dualNNF, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hns_dC rfl) pAfter0
  let pAllMem : CertRW [dC, .all x (.mem (.var x) 0)] :=
    certCut (.all x stepBody) (noShadowSeq_pair hns_dC rfl) pAllStepW pAfter0'
  let pBxNmem0 : CertRW [.nmem (.var x) 0, dC, φ] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hns_dC hns_φ) pBx
  let pBxNmem : CertRW [substNNF x (.var x) (.nmem (.var x) 0), dC, φ] :=
    certCast (by rw [substNNF_self]) pBxNmem0
  let pExNmem : CertRW [dualNNF (.all x (.mem (.var x) 0)), dC, φ] :=
    ⟨.exNum [dC, φ] x (.nmem (.var x) 0) (.var x) (freeForTermNNF_self x (.nmem (.var x) 0)) pBxNmem.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl hns_dC hns_φ, pBxNmem.2⟩⟩
  let pAllMemW : CertRW [.all x (.mem (.var x) 0), dC, φ] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hns_dC hns_φ) pAllMem
  let pPhiDC : CertRW [dC, φ] :=
    certCut (.all x (.mem (.var x) 0)) (noShadowSeq_pair hns_dC hns_φ) pAllMemW pExNmem
  let pPhiDC' : CertRW [substNNF x (.var x) φ, dC] :=
    certCast (by simp [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hns_φ hns_dC) pPhiDC)
  let pAllPhiDC : CertRW [.all x φ, dC] :=
    ⟨.allNum [dC] x φ x (freeForTermNNF_self x φ) hx_dC (by simp [freeVarsNNF]) pPhiDC'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair hnsAll hns_dC, pPhiDC'.2⟩⟩
  let pDCAll : CertRW [substSetNNF 0 0 dC, .all x φ] :=
    certCast (by rw [substSetNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hns_dC hnsAll) pAllPhiDC)
  have h0_not_free_all : 0 ∉ freeSetVarsNNF (.all x φ) := by
    intro hmem
    have h1 : 0 ∈ freeSetVarsNNF φ := by simpa [freeSetVarsNNF] using hmem
    rw [freeSetVarsNNF_nnf_eq] at h1
    exact h0fresh (freeSetVars_subset_allSetVars h1)
  have h0_side : ∀ q ∈ [.all x φ], 0 ∉ freeSetVarsNNF q := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact h0_not_free_all
  have h0_ex : 0 ∉ freeSetVarsNNF (.allSet 0 dC) := by simp [freeSetVarsNNF]
  let pAllSetDC : CertRW [dualNNF (.exSet 0 compAll), .all x φ] :=
    ⟨.allSet [.all x φ] 0 dC 0 (freeForSetNNF_self 0 dC) h0_side h0_ex pDCAll.1,
     ⟨noShadowSeq_pair (noShadowing_dual hns_compEx) hnsAll, pDCAll.2⟩⟩
  let pCAW : CertRW [.exSet 0 compAll, .all x φ] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair hns_compEx hnsAll) pCA
  certCut (.exSet 0 compAll) (noShadowSeq_singleton hnsAll) pCAW pAllSetDC

private theorem foldl_add_acc (xs : List Nat) (acc : Nat) :
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0 := by
  induction xs generalizing acc with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (acc + y), ih y]
    omega

private theorem seqWidth_cons_le (f : NNFForm) (Γ : List NNFForm) :
    seqWidth (f :: Γ) ≤ 1 + nnfLen f + seqWidth Γ := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_acc]
  omega

private theorem alpha_taut_rwLen_eq {f g : NNFForm} (h : f = g)
    (hf : noShadowingNNF [] [] f = true) (hg : noShadowingNNF [] [] g = true) :
    rwLen (rwProof_alpha_tautology f hf).1 = rwLen (rwProof_alpha_tautology g hg).1 := by
  subst h; rfl

private theorem certAndNil_rwLen_lt {φ ψ : NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (p : CertRW [φ]) (q : CertRW [ψ]) {bp bq bl : Nat}
    (hp : rwLen p.1 < bp) (hq : rwLen q.1 < bq) (hl : nnfLen (.and φ ψ) < bl) :
    rwLen (certAndIntro hφ hψ noShadowSeq_nil p q).1 < 20 + 2 * bl + bp + bq := by
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  omega

/-- Exact `rwLen` bound for `certArithInd` in terms of `pBase`, `pStep`, and the three
    alpha-tautology sizes at `0`, `x`, and `S(x)`. -/
theorem certArithInd_rwLen_le (x : Nat) (matrix : Form)
    (harith : isArithmetic matrix = true)
    (h0fresh : 0 ∉ allSetVars matrix)
    (hnsAll : noShadowingNNF [] [] (.all x (nnf matrix .pos)) = true)
    (hfree0 : freeForTermNNF x .zero (nnf matrix .pos) = true)
    (hfreeS : freeForTermNNF x (.succ (.var x)) (nnf matrix .pos) = true)
    (pBase : CertRW [substNNF x .zero (nnf matrix .pos)])
    (pStep : CertRW [dualNNF (nnf matrix .pos), substNNF x (.succ (.var x)) (nnf matrix .pos)]) :
    let φ := nnf matrix .pos
    let hns_φ : noShadowingNNF [] [] φ = true := by
      simp only [noShadowingNNF, Bool.and_eq_true] at hnsAll
      exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hnsAll.2
    let hns_φ0 : noShadowingNNF [] [] (substNNF x .zero φ) = true := by
      rw [noShadowingNNF_substNNF]; exact hns_φ
    let hns_φS : noShadowingNNF [] [] (substNNF x (.succ (.var x)) φ) = true := by
      rw [noShadowingNNF_substNNF]; exact hns_φ
    rwLen (certArithInd x matrix harith h0fresh hnsAll hfree0 hfreeS pBase pStep).1 ≤
      20000 + 1500 * x + asciiLen matrix +
      100 * nnfLen φ + 100 * nnfLen (dualNNF φ) +
      100 * nnfLen (substNNF x .zero φ) + 100 * nnfLen (dualNNF (substNNF x .zero φ)) +
      100 * nnfLen (substNNF x (.succ (.var x)) φ) + 100 * nnfLen (dualNNF (substNNF x (.succ (.var x)) φ)) +
      rwLen pBase.1 + rwLen pStep.1 +
      rwLen (rwProof_alpha_tautology (substNNF x .zero φ) hns_φ0).1 +
      2 * rwLen (rwProof_alpha_tautology (substNNF x (.var x) φ) (by rw [noShadowingNNF_substNNF]; exact hns_φ)).1 +
      rwLen (rwProof_alpha_tautology (substNNF x (.succ (.var x)) φ) hns_φS).1 := by
  intro φ hns_φ hns_φ0 hns_φS
  unfold certArithInd
  have hInd := certIndUnpackS_rwLen_le x
  have hLit0 := certLitTaut_rwLen_le (.mem .zero 0) rfl
  have hLitX := certLitTaut_rwLen_le (.nmem (.var x) 0) rfl
  have hLitS := certLitTaut_rwLen_le (.mem (.succ (.var x)) 0) rfl
  simp only [φ, certCut_rwLen, certWk_rwLen_eq, certCast_rwLen, certAndIntro_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen,
    rwLen, strLen_All, strLen_Exists, strLen_CA,
    seqWidth_nil, seqWidth_one, seqWidth_two, seqWidth_three,
    groupWidth_two, groupWidth_three,
    dualNNF, nnf, compForm, dualNNF_nnf, Polarity.flip, substNNF_self,
    nnfLen, termLen] at hLit0 hLitX hLitS ⊢
  omega

/-! ## Section 3: Exact Finite-Arithmetic Sentences for `E8BareSquareObstruction.no_path` -/

/-- **Pillar 1 (`E8BareSquareDiagonals.table`):**
    Any 5-color mask `V0` avoiding all 4 bare-square edges `(0,1), (1,2), (2,3), (3,0)`
    must satisfy `4 ∈ V0 ∨ (0 ∈ V0 ∧ 2 ∈ V0) ∨ (1 ∈ V0 ∧ 3 ∈ V0)` (`O ∨ U ∨ V`). -/
def e8BareSquareTableVRForm : VerifiedReplay.Formula :=
  let m (k : Nat) : VerifiedReplay.Formula := .mem (vrNum k) 0
  let av01 : VerifiedReplay.Formula := .or (m 2) (.or (m 3) (m 4))
  let av12 : VerifiedReplay.Formula := .or (m 0) (.or (m 3) (m 4))
  let av23 : VerifiedReplay.Formula := .or (m 0) (.or (m 1) (m 4))
  let av30 : VerifiedReplay.Formula := .or (m 1) (.or (m 2) (m 4))
  let concl : VerifiedReplay.Formula := .or (m 4) (.or (.and (m 0) (m 2)) (.and (m 1) (m 3)))
  .allS 0 (.imp av01 (.imp av12 (.imp av23 (.imp av30 concl))))

def e8BareSquareTableForm : NNFForm := nnf (vrFormToTC e8BareSquareTableVRForm) .pos

theorem e8BareSquareTableVRForm_closed : e8BareSquareTableVRForm.isClosed = true := rfl
theorem e8BareSquareTableForm_noShadowing : noShadowingNNF [] [] e8BareSquareTableForm = true := rfl

/-- **Pillar 2a (`E8BareSquareDiagonals.cover`):**
    Whenever `V1` realizes diagonal `{0, 2}` and `V2` realizes diagonal `{1, 3}`,
    every non-outside color `k ∈ {0, 1, 2, 3}` belongs to `V1 ∪ V2`. -/
def e8DiagonalCoverVRForm : VerifiedReplay.Formula :=
  let u (k : Nat) : VerifiedReplay.Formula := .mem (vrNum k) 1
  let v (k : Nat) : VerifiedReplay.Formula := .mem (vrNum k) 2
  .allS 1 (.allS 2
    (.imp (.and (u 0) (u 2))
      (.imp (.and (v 1) (v 3))
        (.and (.or (u 0) (v 0))
          (.and (.or (u 1) (v 1))
            (.and (.or (u 2) (v 2))
                  (.or (u 3) (v 3))))))))

/-- **Pillar 2b (`E8BareSquareObstruction.actual_endpoints` 60-degree companion certification):**
    If neither `V3` (`U`) nor `V4` (`V`) contains an internal 60-degree chord `(v10, v11)`,
    and both `v10` (gap endpoint) and `v11` (its `+1/6`-turn shift) lie in `V3 ∪ V4`,
    then `(v10, v11)` is certified as an opposite-diagonal companion pair. -/
def e8CompanionCertVRForm : VerifiedReplay.Formula :=
  let pU : VerifiedReplay.Formula := .mem (.var 10) 3
  let pV : VerifiedReplay.Formula := .mem (.var 10) 4
  let rU : VerifiedReplay.Formula := .mem (.var 11) 3
  let rV : VerifiedReplay.Formula := .mem (.var 11) 4
  .allS 3 (.allS 4 (.allN 10 (.allN 11
    (.imp (.imp pU (.imp rU vrBot))
      (.imp (.imp pV (.imp rV vrBot))
        (.imp (.or pU pV)
          (.imp (.or rU rV)
            (.or (.and pU rV) (.and pV rU)))))))))

def e8DiagonalCoverAndCompanionVRForm : VerifiedReplay.Formula :=
  .and e8DiagonalCoverVRForm e8CompanionCertVRForm

def e8DiagonalCoverAndCompanionForm : NNFForm :=
  nnf (vrFormToTC e8DiagonalCoverAndCompanionVRForm) .pos

theorem e8DiagonalCoverAndCompanionVRForm_closed :
    e8DiagonalCoverAndCompanionVRForm.isClosed = true := rfl
theorem e8DiagonalCoverAndCompanionForm_noShadowing :
    noShadowingNNF [] [] e8DiagonalCoverAndCompanionForm = true := rfl

/-- **Pillar 3 (`E8EndpointCompanions.endpoint_choice` — 2D Cramer Transversal Choice in PA):**
    For all `(hx, hy, px, py, qx, qy) = (v0, v1, v2, v3, v4, v5)`:
    if `h = (hx, hy) ≠ (0, 0)`, `hx * px = hy * py` (`dot(h, p) = 0`), and
    `hx * qx = hy * qy` (`dot(h, q) = 0`), then `px * qy = qx * py` (`det(p, q) = 0`). -/
def cramerTransversalVRForm : VerifiedReplay.Formula :=
  .allN 0 (.allN 1 (.allN 2 (.allN 3 (.allN 4 (.allN 5
    (.imp (.not (.and (.eq (.var 0) .zero) (.eq (.var 1) .zero)))
      (.imp (.eq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
        (.imp (.eq (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
              (.eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3)))))))))))

def cramerTransversalForm : NNFForm :=
  nnf (vrFormToTC cramerTransversalVRForm) .pos

theorem cramerTransversalVRForm_closed : cramerTransversalVRForm.isClosed = true := rfl
theorem cramerTransversalForm_noShadowing : noShadowingNNF [] [] cramerTransversalForm = true := rfl

/-- Helper building the 10-variable existential witness body inside `e8NoPathMasterVRForm`.
    Variables: `v40=p, v41=p', v42=q, v43=q', v44=hx, v45=hy, v46=px, v47=py, v48=qx, v49=qy`. -/
def e8NoPathWitnessBody : VerifiedReplay.Formula :=
  let pU : VerifiedReplay.Formula := .mem (.var 40) 13
  let pV : VerifiedReplay.Formula := .mem (.var 40) 14
  let rU : VerifiedReplay.Formula := .mem (.var 41) 13
  let rV : VerifiedReplay.Formula := .mem (.var 41) 14
  let qU : VerifiedReplay.Formula := .mem (.var 42) 13
  let qV : VerifiedReplay.Formula := .mem (.var 42) 14
  let sU : VerifiedReplay.Formula := .mem (.var 43) 13
  let sV : VerifiedReplay.Formula := .mem (.var 43) 14
  let epP : VerifiedReplay.Formula := .or (.and pU rV) (.and pV rU)
  let epQ : VerifiedReplay.Formula := .or (.and qU sV) (.and qV sU)
  let gapP : VerifiedReplay.Formula :=
    .and (.and (.imp pU (.imp rU vrBot)) (.imp pV (.imp rV vrBot)))
         (.and (.or pU pV) (.or rU rV))
  let gapQ : VerifiedReplay.Formula :=
    .and (.and (.imp qU (.imp sU vrBot)) (.imp qV (.imp sV vrBot)))
         (.and (.or qU qV) (.or sU sV))
  let geom : VerifiedReplay.Formula :=
    .and (.and (.not (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero)))
               (.not (.eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47)))))
         (.and (.imp epP (.eq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47))))
               (.imp epQ (.eq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49)))))
  .and gapP (.and gapQ geom)

/-- **Pillar 4 (`E8BareSquareObstruction.no_path` End-to-End Obstruction):**
    From `Step → Pentagon ∨ Square` (`E8HubIsolation.selected`), `¬ Pentagon`
    (`E8BareSquareSelection.pentagon_isolated`), and the bare-square gap/diagonal/obstructs
    hypotheses (`E8GapRotation.endpoints` + `E8BareSquareDiagonals.constraints` +
    `E8SquareEndpointCriterion.obstructs`), derives `¬ Step` unconditionally! -/
def e8NoPathMasterVRForm : VerifiedReplay.Formula :=
  let stepF : VerifiedReplay.Formula := .mem .zero 10
  let pentF : VerifiedReplay.Formula := .mem .zero 11
  let sqF   : VerifiedReplay.Formula := .mem .zero 12
  let ex10  : VerifiedReplay.Formula :=
    .exN 40 (.exN 41 (.exN 42 (.exN 43 (.exN 44
      (.exN 45 (.exN 46 (.exN 47 (.exN 48 (.exN 49 e8NoPathWitnessBody)))))))))
  .allS 10 (.allS 11 (.allS 12 (.allS 13 (.allS 14
    (.imp (.imp stepF (.or pentF sqF))
      (.imp (.imp pentF vrBot)
        (.imp (.imp sqF ex10)
          (.not stepF))))))))

def e8NoPathMasterForm : NNFForm :=
  nnf (vrFormToTC e8NoPathMasterVRForm) .pos

theorem e8NoPathMasterVRForm_closed : e8NoPathMasterVRForm.isClosed = true := rfl
theorem e8NoPathMasterForm_noShadowing : noShadowingNNF [] [] e8NoPathMasterForm = true := rfl

/-- **Master Conjoined Sentence (`e8BareSquareNoPathForm`):**
    Conjoins all four exact finite-arithmetic pillars of `E8BareSquareObstruction.no_path`. -/
def e8BareSquareNoPathForm : NNFForm :=
  .and e8BareSquareTableForm
    (.and e8DiagonalCoverAndCompanionForm
      (.and cramerTransversalForm e8NoPathMasterForm))

theorem e8BareSquareNoPathForm_noShadowing :
    noShadowingNNF [] [] e8BareSquareNoPathForm = true := rfl

/-! ## Section 4: Four Kernel-Checked `VerifiedReplay.DedDAG` Shards (`by rfl`) -/

def vrAddComm : VerifiedReplay.Formula :=
  .allN 0 (.allN 1 (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))))

def vrMulZeroLeft : VerifiedReplay.Formula :=
  .allN 0 (.eq (.mul .zero (.var 0)) .zero)

def vrMulSuccLeft : VerifiedReplay.Formula :=
  .allN 0 (.allN 1 (.eq (.mul (.succ (.var 0)) (.var 1))
                        (.add (.mul (.var 0) (.var 1)) (.var 1))))

def vrMulComm : VerifiedReplay.Formula :=
  .allN 0 (.allN 1 (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))

def vrMulAssoc : VerifiedReplay.Formula :=
  .allN 0 (.allN 1 (.allN 2 (.eq (.mul (.mul (.var 0) (.var 1)) (.var 2))
                                 (.mul (.var 0) (.mul (.var 1) (.var 2))))))

def vrAddCancelRight : VerifiedReplay.Formula :=
  .allN 0 (.allN 1 (.allN 2 (.imp (.eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)))
                                  (.eq (.var 0) (.var 1)))))

def vrAddEqZeroLeft : VerifiedReplay.Formula :=
  .allN 0 (.allN 1 (.imp (.eq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero)))

def pa5CancelVRForm : VerifiedReplay.Formula :=
  .and vrAddComm
    (.and vrMulZeroLeft
      (.and vrMulSuccLeft
        (.and vrAddCancelRight vrAddEqZeroLeft)))

def vrMulCancelRight : VerifiedReplay.Formula :=
  .allN 12 (.imp (.not (.eq (.var 12) .zero))
    (.allN 10 (.allN 11 (.imp (.eq (.mul (.var 10) (.var 12)) (.mul (.var 11) (.var 12)))
                              (.eq (.var 10) (.var 11))))))

def pa3CramerVRForm : VerifiedReplay.Formula :=
  .and vrMulComm (.and vrMulAssoc vrMulCancelRight)

/-- Shard 1 (`VerifiedReplay.DedDAG`): zero-assumption proof of `e8BareSquareTableVRForm`. -/
def e8BareSquareTableDed : VerifiedReplay.DedDAG := runDed do
  let m (k : Nat) : VerifiedReplay.Formula := .mem (vrNum k) 0
  let av01 : VerifiedReplay.Formula := .or (m 2) (.or (m 3) (m 4))
  let av12 : VerifiedReplay.Formula := .or (m 0) (.or (m 3) (m 4))
  let av23 : VerifiedReplay.Formula := .or (m 0) (.or (m 1) (m 4))
  let av30 : VerifiedReplay.Formula := .or (m 1) (.or (m 2) (m 4))
  let uPair : VerifiedReplay.Formula := .and (m 0) (m 2)
  let vPair : VerifiedReplay.Formula := .and (m 1) (m 3)
  let uvOr  : VerifiedReplay.Formula := .or uPair vPair
  let h01 ← emit (.hyp av01)
  let h12 ← emit (.hyp av12)
  let h23 ← emit (.hyp av23)
  let h30 ← emit (.hyp av30)
  let from4 (h4 : Nat) : DedM Nat := emit (.orleft h4 uvOr)
  let from02 (h0 h2 : Nat) : DedM Nat := do
    let b ← emit (.both h0 h2)
    let o ← emit (.orleft b vPair)
    emit (.orright o (m 4))
  let from13 (h1 h3 : Nat) : DedM Nat := do
    let b ← emit (.both h1 h3)
    let o ← emit (.orright b uPair)
    emit (.orright o (m 4))
  let h0 ← emit (.hyp (m 0))
  let h2a ← emit (.hyp (m 2))
  let r0_2 ← from02 h0 h2a
  let h34a ← emit (.hyp (.or (m 3) (m 4)))
  let h3a ← emit (.hyp (m 3))
  let h1a ← emit (.hyp (m 1))
  let r0_3_1 ← from13 h1a h3a
  let h24a ← emit (.hyp (.or (m 2) (m 4)))
  let h2b ← emit (.hyp (m 2))
  let r0_3_2 ← from02 h0 h2b
  let h4a ← emit (.hyp (m 4))
  let r0_3_4 ← from4 h4a
  let r0_3_24 ← emit (.cases h24a h2b r0_3_2 h4a r0_3_4)
  let r0_3 ← emit (.cases h30 h1a r0_3_1 h24a r0_3_24)
  let h4b ← emit (.hyp (m 4))
  let r0_4 ← from4 h4b
  let r0_34 ← emit (.cases h34a h3a r0_3 h4b r0_4)
  let r0 ← emit (.cases h01 h2a r0_2 h34a r0_34)
  let h34b ← emit (.hyp (.or (m 3) (m 4)))
  let h3b ← emit (.hyp (m 3))
  let h0c ← emit (.hyp (m 0))
  let h1c ← emit (.hyp (m 1))
  let r3_0_1 ← from13 h1c h3b
  let h24c ← emit (.hyp (.or (m 2) (m 4)))
  let h2c ← emit (.hyp (m 2))
  let r3_0_2 ← from02 h0c h2c
  let h4c ← emit (.hyp (m 4))
  let r3_0_4 ← from4 h4c
  let r3_0_24 ← emit (.cases h24c h2c r3_0_2 h4c r3_0_4)
  let r3_0 ← emit (.cases h30 h1c r3_0_1 h24c r3_0_24)
  let h14c ← emit (.hyp (.or (m 1) (m 4)))
  let h1d ← emit (.hyp (m 1))
  let r3_1 ← from13 h1d h3b
  let h4d ← emit (.hyp (m 4))
  let r3_4 ← from4 h4d
  let r3_14 ← emit (.cases h14c h1d r3_1 h4d r3_4)
  let r3 ← emit (.cases h23 h0c r3_0 h14c r3_14)
  let h4e ← emit (.hyp (m 4))
  let r4 ← from4 h4e
  let r34 ← emit (.cases h34b h3b r3 h4e r4)
  let rAll ← emit (.cases h12 h0 r0 h34b r34)
  let i4 ← emit (.intro h30 rAll)
  let i3 ← emit (.intro h23 i4)
  let i2 ← emit (.intro h12 i3)
  let i1 ← emit (.intro h01 i2)
  emit (.genS i1 0)

theorem e8BareSquareTableDed_check :
    VerifiedReplay.checkDed e8BareSquareTableDed = some e8BareSquareTableVRForm := rfl

/-- Shard 2 (`VerifiedReplay.DedDAG`): zero-assumption proof of `e8DiagonalCoverAndCompanionVRForm`. -/
def e8DiagonalCoverAndCompanionDed : VerifiedReplay.DedDAG := runDed do
  let u (k : Nat) : VerifiedReplay.Formula := .mem (vrNum k) 1
  let v (k : Nat) : VerifiedReplay.Formula := .mem (vrNum k) 2
  let hU02 ← emit (.hyp (.and (u 0) (u 2)))
  let hV13 ← emit (.hyp (.and (v 1) (v 3)))
  let u0 ← emit (.left hU02)
  let u2 ← emit (.right hU02)
  let v1 ← emit (.left hV13)
  let v3 ← emit (.right hV13)
  let c0 ← emit (.orleft u0 (v 0))
  let c1 ← emit (.orright v1 (u 1))
  let c2 ← emit (.orleft u2 (v 2))
  let c3 ← emit (.orright v3 (u 3))
  let b23 ← emit (.both c2 c3)
  let b123 ← emit (.both c1 b23)
  let b0123 ← emit (.both c0 b123)
  let ci2 ← emit (.intro hV13 b0123)
  let ci1 ← emit (.intro hU02 ci2)
  let cg2 ← emit (.genS ci1 2)
  let partA ← emit (.genS cg2 1)
  let pU : VerifiedReplay.Formula := .mem (.var 10) 3
  let pV : VerifiedReplay.Formula := .mem (.var 10) 4
  let rU : VerifiedReplay.Formula := .mem (.var 11) 3
  let rV : VerifiedReplay.Formula := .mem (.var 11) 4
  let goal : VerifiedReplay.Formula := .or (.and pU rV) (.and pV rU)
  let hNotBot ← emitNotZeroEqOne
  let hNU ← emit (.hyp (.imp pU (.imp rU vrBot)))
  let hNV ← emit (.hyp (.imp pV (.imp rV vrBot)))
  let hHitP ← emit (.hyp (.or pU pV))
  let hHitR ← emit (.hyp (.or rU rV))
  let hpU ← emit (.hyp pU)
  let hrU1 ← emit (.hyp rU)
  let impU ← emit (.apply hNU hpU)
  let botU ← emit (.apply impU hrU1)
  let resU1 ← emitFromBot botU hNotBot goal
  let hrV1 ← emit (.hyp rV)
  let pairUV ← emit (.both hpU hrV1)
  let resU2 ← emit (.orleft pairUV (.and pV rU))
  let resU ← emit (.cases hHitR hrU1 resU1 hrV1 resU2)
  let hpV ← emit (.hyp pV)
  let hrU2 ← emit (.hyp rU)
  let pairVU ← emit (.both hpV hrU2)
  let resV1 ← emit (.orright pairVU (.and pU rV))
  let hrV2 ← emit (.hyp rV)
  let impV ← emit (.apply hNV hpV)
  let botV ← emit (.apply impV hrV2)
  let resV2 ← emitFromBot botV hNotBot goal
  let resV ← emit (.cases hHitR hrU2 resV1 hrV2 resV2)
  let resB ← emit (.cases hHitP hpU resU hpV resV)
  let bi4 ← emit (.intro hHitR resB)
  let bi3 ← emit (.intro hHitP bi4)
  let bi2 ← emit (.intro hNV bi3)
  let bi1 ← emit (.intro hNU bi2)
  let bg11 ← emit (.genN bi1 11)
  let bg10 ← emit (.genN bg11 10)
  let bg4 ← emit (.genS bg10 4)
  let partB ← emit (.genS bg4 3)
  emit (.both partA partB)

theorem e8DiagonalCoverAndCompanionDed_check :
    VerifiedReplay.checkDed e8DiagonalCoverAndCompanionDed =
      some e8DiagonalCoverAndCompanionVRForm := rfl

private def spec2 (pAll : Nat) (s t : VerifiedReplay.Term) : DedM Nat := do
  let p1 ← emit (.specN pAll s)
  emit (.specN p1 t)

private def spec3 (pAll : Nat) (a b c : VerifiedReplay.Term) : DedM Nat := do
  let p1 ← emit (.specN pAll a)
  let p2 ← emit (.specN p1 b)
  emit (.specN p2 c)

/-- Shard 3a (`VerifiedReplay.DedDAG`): proves `pa5CancelVRForm → vrMulCancelRight`
    (multiplicative right-cancellation in PA by nested double induction `.ind`). -/
def mulCancelFromSemiringDed : VerifiedReplay.DedDAG := runDed do
  let hPA ← emit (.hyp pa5CancelVRForm)
  let hAddComm ← emit (.left hPA)
  let r1 ← emit (.right hPA)
  let hMulZeroL ← emit (.left r1)
  let r2 ← emit (.right r1)
  let hMulSuccL ← emit (.left r2)
  let r3 ← emit (.right r2)
  let hAddCancelR ← emit (.left r3)
  let hAddEqZeroL ← emit (.right r3)
  let succMulZeroExplode (a c : VerifiedReplay.Term) (pEq0 pCne0 : Nat)
      (target : VerifiedReplay.Formula) : DedM Nat := do
    let e1 ← spec2 hMulSuccL a c
    let e1s ← emit (.sym e1)
    let e2 ← emit (.trans e1s pEq0)
    let e3 ← spec2 hAddComm c (.mul a c)
    let e4 ← emit (.trans e3 e2)
    let imp0 ← spec2 hAddEqZeroL c (.mul a c)
    let hc0 ← emit (.apply imp0 e4)
    emit (.explode hc0 pCne0 target)
  let tc : VerifiedReplay.Term := .var 12
  let ta : VerifiedReplay.Term := .var 10
  let tb : VerifiedReplay.Term := .var 11
  let hCne0 ← emit (.hyp (.not (.eq tc .zero)))
  let matOuter : VerifiedReplay.Formula :=
    .allN 11 (.imp (.eq (.mul ta tc) (.mul tb tc)) (.eq ta tb))
  let matBaseInner : VerifiedReplay.Formula :=
    .imp (.eq (.mul .zero tc) (.mul tb tc)) (.eq .zero tb)
  let hB0_hyp ← emit (.hyp (.eq (.mul .zero tc) (.mul .zero tc)))
  let hB0_rfl ← emit (.reflex .zero)
  let hB0 ← emit (.intro hB0_hyp hB0_rfl)
  let hBS_ih ← emit (.hyp matBaseInner)
  let hBS_hyp ← emit (.hyp (.eq (.mul .zero tc) (.mul (.succ tb) tc)))
  let h0c ← emit (.specN hMulZeroL tc)
  let h0c_sym ← emit (.sym h0c)
  let hBSeq0_rev ← emit (.trans h0c_sym hBS_hyp)
  let hBSeq0 ← emit (.sym hBSeq0_rev)
  let hBS_concl ← succMulZeroExplode tb tc hBSeq0 hCne0 (.eq .zero (.succ tb))
  let hBS_imp ← emit (.intro hBS_hyp hBS_concl)
  let hBS_step ← emit (.intro hBS_ih hBS_imp)
  let hBS_all ← emit (.genN hBS_step 11)
  let hOuterBase ← emit (.ind hB0 hBS_all 11 matBaseInner)
  let hIH ← emit (.hyp matOuter)
  let matStepInner : VerifiedReplay.Formula :=
    .imp (.eq (.mul (.succ ta) tc) (.mul tb tc)) (.eq (.succ ta) tb)
  let hS0_hyp ← emit (.hyp (.eq (.mul (.succ ta) tc) (.mul .zero tc)))
  let h0c2 ← emit (.specN hMulZeroL tc)
  let hSa0 ← emit (.trans hS0_hyp h0c2)
  let hS0_concl ← succMulZeroExplode ta tc hSa0 hCne0 (.eq (.succ ta) .zero)
  let hS0 ← emit (.intro hS0_hyp hS0_concl)
  let hSS_ih ← emit (.hyp matStepInner)
  let hSS_hyp ← emit (.hyp (.eq (.mul (.succ ta) tc) (.mul (.succ tb) tc)))
  let eSa ← spec2 hMulSuccL ta tc
  let eSb ← spec2 hMulSuccL tb tc
  let eSaS ← emit (.sym eSa)
  let eMid ← emit (.trans eSaS hSS_hyp)
  let eAddEq ← emit (.trans eMid eSb)
  let impCan ← spec3 hAddCancelR (.mul ta tc) (.mul tb tc) tc
  let eMulEq ← emit (.apply impCan eAddEq)
  let ihB ← emit (.specN hIH tb)
  let eAB ← emit (.apply ihB eMulEq)
  let eSASB ← emit (.cong eAB 13 (.succ (.var 13)))
  let hSS_imp ← emit (.intro hSS_hyp eSASB)
  let hSS_step ← emit (.intro hSS_ih hSS_imp)
  let hSS_all ← emit (.genN hSS_step 11)
  let hOuterStepBody ← emit (.ind hS0 hSS_all 11 matStepInner)
  let hOuterStepImp ← emit (.intro hIH hOuterStepBody)
  let hOuterStep ← emit (.genN hOuterStepImp 10)
  let hMulCancelBody ← emit (.ind hOuterBase hOuterStep 10 matOuter)
  let hMulCancelImp ← emit (.intro hCne0 hMulCancelBody)
  let hMulCancel ← emit (.genN hMulCancelImp 12)
  emit (.intro hPA hMulCancel)

theorem mulCancelFromSemiringDed_check :
    VerifiedReplay.checkDed mulCancelFromSemiringDed =
      some (.imp pa5CancelVRForm vrMulCancelRight) := rfl

/-- Shard 3b (`VerifiedReplay.DedDAG`): proves `pa3CramerVRForm → cramerTransversalVRForm`
    (2D Cramer transversal choice via algebraic cross-cancellation + multiplicative cancellation). -/
def cramerFromMulCancelDed : VerifiedReplay.DedDAG := runDed do
  let hPA ← emit (.hyp pa3CramerVRForm)
  let hMulComm ← emit (.left hPA)
  let r1 ← emit (.right hPA)
  let hMulAssoc ← emit (.left r1)
  let hMulCancel ← emit (.right r1)
  let hx : VerifiedReplay.Term := .var 14
  let hy : VerifiedReplay.Term := .var 15
  let px : VerifiedReplay.Term := .var 16
  let py : VerifiedReplay.Term := .var 17
  let qx : VerifiedReplay.Term := .var 18
  let qy : VerifiedReplay.Term := .var 19
  let hNonZero ← emit (.hyp (.not (.and (.eq hx .zero) (.eq hy .zero))))
  let hDotP ← emit (.hyp (.eq (.mul hx px) (.mul hy py)))
  let hDotQ ← emit (.hyp (.eq (.mul hx qx) (.mul hy qy)))
  let crossCancel (u v a b c d : VerifiedReplay.Term) (hUV1 hUV2 : Nat) : DedM Nat := do
    let l1 ← emit (.cong hUV1 13 (.mul (.var 13) d))
    let l2 ← spec3 hMulAssoc v b d
    let l3a ← spec2 hMulComm b d
    let l3 ← emit (.cong l3a 13 (.mul v (.var 13)))
    let l4a ← spec3 hMulAssoc v d b
    let l4 ← emit (.sym l4a)
    let hUV2s ← emit (.sym hUV2)
    let l5 ← emit (.cong hUV2s 13 (.mul (.var 13) b))
    let t12 ← emit (.trans l1 l2)
    let t13 ← emit (.trans t12 l3)
    let t14 ← emit (.trans t13 l4)
    let t15 ← emit (.trans t14 l5)
    let rL1 ← spec2 hMulComm (.mul a d) u
    let rL2a ← spec3 hMulAssoc u a d
    let rL2 ← emit (.sym rL2a)
    let rL ← emit (.trans rL1 rL2)
    let rR1 ← spec3 hMulAssoc u c b
    let rR2 ← spec2 hMulComm u (.mul c b)
    let rR ← emit (.trans rR1 rR2)
    let m1 ← emit (.trans rL t15)
    emit (.trans m1 rR)
  let hEmHx ← emit (.em (.eq hx .zero))
  let hHx0 ← emit (.hyp (.eq hx .zero))
  let hHy0 ← emit (.hyp (.eq hy .zero))
  let hBoth0 ← emit (.both hHx0 hHy0)
  let hHyNe0 ← emit (.notintro hHy0 hBoth0 hNonZero)
  let hDotPs ← emit (.sym hDotP)
  let hDotQs ← emit (.sym hDotQ)
  let eqYraw ← crossCancel hy hx py px qy qx hDotPs hDotQs
  let mcY1 ← emit (.specN hMulCancel hy)
  let mcY2 ← emit (.apply mcY1 hHyNe0)
  let mcY3 ← spec2 mcY2 (.mul py qx) (.mul qy px)
  let eqY_flipped ← emit (.apply mcY3 eqYraw)
  let c1 ← spec2 hMulComm px qy
  let c2 ← emit (.sym eqY_flipped)
  let c3 ← spec2 hMulComm py qx
  let c12 ← emit (.trans c1 c2)
  let resA ← emit (.trans c12 c3)
  let hHxNe0 ← emit (.hyp (.not (.eq hx .zero)))
  let eqX ← crossCancel hx hy px py qx qy hDotP hDotQ
  let mcX1 ← emit (.specN hMulCancel hx)
  let mcX2 ← emit (.apply mcX1 hHxNe0)
  let mcX3 ← spec2 mcX2 (.mul px qy) (.mul qx py)
  let resB ← emit (.apply mcX3 eqX)
  let resAll ← emit (.cases hEmHx hHx0 resA hHxNe0 resB)
  let ci3 ← emit (.intro hDotQ resAll)
  let ci2 ← emit (.intro hDotP ci3)
  let ci1 ← emit (.intro hNonZero ci2)
  let ga5 ← emit (.genN ci1 19)
  let ga4 ← emit (.genN ga5 18)
  let ga3 ← emit (.genN ga4 17)
  let ga2 ← emit (.genN ga3 16)
  let ga1 ← emit (.genN ga2 15)
  let ga0 ← emit (.genN ga1 14)
  let sp0 ← emit (.specN ga0 (.var 0))
  let sp1 ← emit (.specN sp0 (.var 1))
  let sp2 ← emit (.specN sp1 (.var 2))
  let sp3 ← emit (.specN sp2 (.var 3))
  let sp4 ← emit (.specN sp3 (.var 4))
  let sp5 ← emit (.specN sp4 (.var 5))
  let g5 ← emit (.genN sp5 5)
  let g4 ← emit (.genN g5 4)
  let g3 ← emit (.genN g4 3)
  let g2 ← emit (.genN g3 2)
  let g1 ← emit (.genN g2 1)
  let g0 ← emit (.genN g1 0)
  emit (.intro hPA g0)

theorem cramerFromMulCancelDed_check :
    VerifiedReplay.checkDed cramerFromMulCancelDed =
      some (.imp pa3CramerVRForm cramerTransversalVRForm) := rfl

/-- Shard 4 (`VerifiedReplay.DedDAG`): proves `cramerTransversalVRForm → e8NoPathMasterVRForm`. -/
def e8NoPathClosureDed : VerifiedReplay.DedDAG := runDed do
  let hCramer ← emit (.hyp cramerTransversalVRForm)
  let hNotBot ← emitNotZeroEqOne
  let stepF : VerifiedReplay.Formula := .mem .zero 10
  let pentF : VerifiedReplay.Formula := .mem .zero 11
  let sqF   : VerifiedReplay.Formula := .mem .zero 12
  let ex10  : VerifiedReplay.Formula :=
    .exN 40 (.exN 41 (.exN 42 (.exN 43 (.exN 44
      (.exN 45 (.exN 46 (.exN 47 (.exN 48 (.exN 49 e8NoPathWitnessBody)))))))))
  let hSel ← emit (.hyp (.imp stepF (.or pentF sqF)))
  let hNoPent ← emit (.hyp (.imp pentF vrBot))
  let hSq ← emit (.hyp (.imp sqF ex10))
  let hStep ← emit (.hyp stepF)
  let hPorS ← emit (.apply hSel hStep)
  let hPent ← emit (.hyp pentF)
  let botPent ← emit (.apply hNoPent hPent)
  let hSqH ← emit (.hyp sqF)
  let hEx0 ← emit (.apply hSq hSqH)
  let fAt (k : Nat) (body : VerifiedReplay.Formula) : VerifiedReplay.Formula :=
    match k with
    | 0 => .exN 41 (.exN 42 (.exN 43 (.exN 44 (.exN 45 (.exN 46 (.exN 47 (.exN 48 (.exN 49 body))))))))
    | 1 => .exN 42 (.exN 43 (.exN 44 (.exN 45 (.exN 46 (.exN 47 (.exN 48 (.exN 49 body)))))))
    | 2 => .exN 43 (.exN 44 (.exN 45 (.exN 46 (.exN 47 (.exN 48 (.exN 49 body))))))
    | 3 => .exN 44 (.exN 45 (.exN 46 (.exN 47 (.exN 48 (.exN 49 body)))))
    | 4 => .exN 45 (.exN 46 (.exN 47 (.exN 48 (.exN 49 body))))
    | 5 => .exN 46 (.exN 47 (.exN 48 (.exN 49 body)))
    | 6 => .exN 47 (.exN 48 (.exN 49 body))
    | 7 => .exN 48 (.exN 49 body)
    | 8 => .exN 49 body
    | _ => body
  let subBody (n : Nat) : VerifiedReplay.Formula :=
    let rec go (i : Nat) (acc : VerifiedReplay.Formula) : VerifiedReplay.Formula :=
      match i with
      | 0 => acc
      | j + 1 =>
          let prev := go j acc
          (prev.substN (40 + j) (.var (50 + j))).getD prev
    go n e8NoPathWitnessBody
  let o0 ← emit (.hyp (fAt 0 (subBody 1)))
  let o1 ← emit (.hyp (fAt 1 (subBody 2)))
  let o2 ← emit (.hyp (fAt 2 (subBody 3)))
  let o3 ← emit (.hyp (fAt 3 (subBody 4)))
  let o4 ← emit (.hyp (fAt 4 (subBody 5)))
  let o5 ← emit (.hyp (fAt 5 (subBody 6)))
  let o6 ← emit (.hyp (fAt 6 (subBody 7)))
  let o7 ← emit (.hyp (fAt 7 (subBody 8)))
  let o8 ← emit (.hyp (fAt 8 (subBody 9)))
  let o9 ← emit (.hyp (fAt 9 (subBody 10)))
  let hGapP ← emit (.left o9)
  let hRest1 ← emit (.right o9)
  let hGapQ ← emit (.left hRest1)
  let hGeom ← emit (.right hRest1)
  let certEndpoint (vA vB : Nat) (hGap : Nat) : DedM Nat := do
    let aU : VerifiedReplay.Formula := .mem (.var vA) 13
    let aV : VerifiedReplay.Formula := .mem (.var vA) 14
    let bU : VerifiedReplay.Formula := .mem (.var vB) 13
    let bV : VerifiedReplay.Formula := .mem (.var vB) 14
    let ep : VerifiedReplay.Formula := .or (.and aU bV) (.and aV bU)
    let hExcl ← emit (.left hGap)
    let hHits ← emit (.right hGap)
    let hNU ← emit (.left hExcl)
    let hNV ← emit (.right hExcl)
    let hHitA ← emit (.left hHits)
    let hHitB ← emit (.right hHits)
    let haU ← emit (.hyp aU)
    let hbU1 ← emit (.hyp bU)
    let iU ← emit (.apply hNU haU)
    let bU1 ← emit (.apply iU hbU1)
    let rU1 ← emitFromBot bU1 hNotBot ep
    let hbV1 ← emit (.hyp bV)
    let pUV ← emit (.both haU hbV1)
    let rU2 ← emit (.orleft pUV (.and aV bU))
    let rU ← emit (.cases hHitB hbU1 rU1 hbV1 rU2)
    let haV ← emit (.hyp aV)
    let hbU2 ← emit (.hyp bU)
    let pVU ← emit (.both haV hbU2)
    let rV1 ← emit (.orright pVU (.and aU bV))
    let hbV2 ← emit (.hyp bV)
    let iV ← emit (.apply hNV haV)
    let bV2 ← emit (.apply iV hbV2)
    let rV2 ← emitFromBot bV2 hNotBot ep
    let rV ← emit (.cases hHitB hbU2 rV1 hbV2 rV2)
    emit (.cases hHitA haU rU haV rV)
  let hEpP ← certEndpoint 50 51 hGapP
  let hEpQ ← certEndpoint 52 53 hGapQ
  let hDirDet ← emit (.left hGeom)
  let hObsPQ ← emit (.right hGeom)
  let hNonZero ← emit (.left hDirDet)
  let hDetNe0 ← emit (.right hDirDet)
  let hObsP ← emit (.left hObsPQ)
  let hObsQ ← emit (.right hObsPQ)
  let hDotP ← emit (.apply hObsP hEpP)
  let hDotQ ← emit (.apply hObsQ hEpQ)
  let c1 ← emit (.specN hCramer (.var 54))
  let c2 ← emit (.specN c1 (.var 55))
  let c3 ← emit (.specN c2 (.var 56))
  let c4 ← emit (.specN c3 (.var 57))
  let c5 ← emit (.specN c4 (.var 58))
  let c6 ← emit (.specN c5 (.var 59))
  let c7 ← emit (.apply c6 hNonZero)
  let c8 ← emit (.apply c7 hDotP)
  let hDetEq0 ← emit (.apply c8 hDotQ)
  let botInner ← emit (.explode hDetEq0 hDetNe0 vrBot)
  let cl9 ← emit (.openN o8 o9 botInner 59)
  let cl8 ← emit (.openN o7 o8 cl9 58)
  let cl7 ← emit (.openN o6 o7 cl8 57)
  let cl6 ← emit (.openN o5 o6 cl7 56)
  let cl5 ← emit (.openN o4 o5 cl6 55)
  let cl4 ← emit (.openN o3 o4 cl5 54)
  let cl3 ← emit (.openN o2 o3 cl4 53)
  let cl2 ← emit (.openN o1 o2 cl3 52)
  let cl1 ← emit (.openN o0 o1 cl2 51)
  let botSq ← emit (.openN hEx0 o0 cl1 50)
  let botAll ← emit (.cases hPorS hPent botPent hSqH botSq)
  let notStep ← emit (.notintro hStep botAll hNotBot)
  let i3 ← emit (.intro hSq notStep)
  let i2 ← emit (.intro hNoPent i3)
  let i1 ← emit (.intro hSel i2)
  let g14 ← emit (.genS i1 14)
  let g13 ← emit (.genS g14 13)
  let g12 ← emit (.genS g13 12)
  let g11 ← emit (.genS g12 11)
  let g10 ← emit (.genS g11 10)
  emit (.intro hCramer g10)

theorem e8NoPathClosureDed_check :
    VerifiedReplay.checkDed e8NoPathClosureDed =
      some (.imp cramerTransversalVRForm e8NoPathMasterVRForm) := rfl

/-! ## Section 5: Direct Literal `CertRW` Proofs of Pillars 1 & 2 (Cut-Free Tait Proofs!) -/

/-- Helper: pack a list of disjuncts right-associatively (`a ∨ (b ∨ (c ∨ ...))`) from a sequent. -/
private def packOrLeft {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side)
    (p : CertRW (a :: b :: side)) : CertRW (.or a b :: side) :=
  have hab : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let p1 : CertRW (.or a b :: b :: side) :=
    certOrIntroLeft a b ha hb (noShadowSeq_cons_of hb hside) p
  let p2 : CertRW (b :: .or a b :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf ⊢
      rcases hf with h1 | h2 | h3
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr h3))
      (noShadowSeq_cons_of hb (noShadowSeq_cons_of hab hside)) p1
  let p3 : CertRW (.or a b :: .or a b :: side) :=
    certOrIntroRight a b ha hb (noShadowSeq_cons_of hab hside) p2
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf ⊢
    rcases hf with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr h3)
    (noShadowSeq_cons_of hab hside) p3

private theorem packOrLeft_rwLen {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : CertRW (a :: b :: side)) :
    rwLen (packOrLeft ha hb hside p).1 =
      3 + seqWidth (.or a b :: side) + (2 + nnfLen (.or a b)) + seqWidth (.or a b :: .or a b :: side) + 2 +
      (3 + seqWidth (b :: side) + (2 + nnfLen (.or a b)) + seqWidth (.or a b :: b :: side) + 2 + rwLen p.1) := by
  unfold packOrLeft; dsimp only
  rw [certWk_rwLen_eq, certOrIntroRight_rwLen, certWk_rwLen_eq, certOrIntroLeft_rwLen]

private theorem packOrLeft_rwLen_le {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : CertRW (a :: b :: side)) :
    rwLen (packOrLeft ha hb hside p).1 ≤
      60 + 20 * nnfLen a + 20 * nnfLen b + 10 * seqWidth side + rwLen p.1 := by
  unfold packOrLeft
  dsimp only
  rw [certWk_rwLen_eq, certOrIntroRight_rwLen, certWk_rwLen_eq, certOrIntroLeft_rwLen]
  have h1 := seqWidth_cons_le (.or a b) side
  have h2 := seqWidth_cons_le b side
  have h3 := seqWidth_cons_le b (.or a b :: side)
  have h4 := seqWidth_cons_le (.or a b) (.or a b :: side)
  have h5 := seqWidth_cons_le (.or a b) (b :: side)
  simp only [nnfLen] at h1 h2 h3 h4 h5 ⊢
  omega

/-- **Pillar 1 (`certE8BareSquareTable`):**
    100% cut-free literal `TargetCalculus.RWProof` of `e8BareSquareTableForm`
    (`E8BareSquareDiagonals.table`)! -/
def certE8BareSquareTable : CertRW [e8BareSquareTableForm] :=
  let m (k : Nat) : NNFForm := .mem (numeral k) 0
  let nm (k : Nat) : NNFForm := .nmem (numeral k) 0
  let A01 : NNFForm := .and (nm 2) (.and (nm 3) (nm 4))
  let A12 : NNFForm := .and (nm 0) (.and (nm 3) (nm 4))
  let A23 : NNFForm := .and (nm 0) (.and (nm 1) (nm 4))
  let A30 : NNFForm := .and (nm 1) (.and (nm 2) (nm 4))
  let U : NNFForm := .and (m 0) (m 2)
  let V : NNFForm := .and (m 1) (m 3)
  let mkHit (k : Nat) {side : List NNFForm} (hmem : m k ∈ side) (hside : noShadowSeq side) :
      CertRW (nm k :: side) :=
    certWk (fun f hf => by
      simp only [dualNNF, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl
      · exact Or.inr hmem
      · exact Or.inl rfl)
      (noShadowSeq_cons_of rfl hside) (certLitTaut (.nmem (numeral k) 0) rfl)
  let mkTriple (i j : Nat) {side : List NNFForm}
      (hi : m i ∈ side) (hj : m j ∈ side) (h4 : m 4 ∈ side) (hside : noShadowSeq side) :
      CertRW (.and (nm i) (.and (nm j) (nm 4)) :: side) :=
    let p4 := mkHit 4 h4 hside
    let pj := mkHit j hj hside
    let pi := mkHit i hi hside
    let pj4 := certAndIntro rfl rfl hside pj p4
    certAndIntro rfl rfl hside pi pj4
  let side0 : List NNFForm := [A01, A12, A23, A30, m 4]
  have hside0 : noShadowSeq side0 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
  -- Branch `m 0, V, side0`
  let b01 : CertRW (m 1 :: m 0 :: side0) :=
    certWk (fun f hf => by
      simp only [side0, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [A23])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside0))
      (mkTriple 0 1 (side := m 1 :: m 0 :: side0) (by simp) (by simp) (by simp [side0])
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside0)))
  let b03 : CertRW (m 3 :: m 0 :: side0) :=
    certWk (fun f hf => by
      simp only [side0, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [A12])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside0))
      (mkTriple 0 3 (side := m 3 :: m 0 :: side0) (by simp) (by simp) (by simp [side0])
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside0)))
  let b0V : CertRW (V :: m 0 :: side0) :=
    certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside0) b01 b03
  let b0V' : CertRW (m 0 :: V :: side0) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | hs <;> simp [*])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside0)) b0V
  -- Branch `m 2, V, side0`
  let b21 : CertRW (m 1 :: m 2 :: side0) :=
    certWk (fun f hf => by
      simp only [side0, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [A30])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside0))
      (mkTriple 1 2 (side := m 1 :: m 2 :: side0) (by simp) (by simp) (by simp [side0])
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside0)))
  let b23 : CertRW (m 3 :: m 2 :: side0) :=
    certWk (fun f hf => by
      simp only [side0, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [A01])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside0))
      (mkTriple 2 3 (side := m 3 :: m 2 :: side0) (by simp) (by simp) (by simp [side0])
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside0)))
  let b2V : CertRW (V :: m 2 :: side0) :=
    certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside0) b21 b23
  let b2V' : CertRW (m 2 :: V :: side0) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | hs <;> simp [*])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside0)) b2V
  let bUV : CertRW (U :: V :: side0) :=
    certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside0) b0V' b2V'
  let p1 : CertRW (.or U V :: side0) := packOrLeft rfl rfl hside0 bUV
  let p2 : CertRW (m 4 :: .or U V :: [A01, A12, A23, A30]) :=
    certWk (fun f hf => by simp only [side0, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)))) p1
  let p3 : CertRW (.or (m 4) (.or U V) :: [A01, A12, A23, A30]) :=
    packOrLeft rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p2
  let p4 : CertRW (A30 :: .or (m 4) (.or U V) :: [A01, A12, A23]) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) p3
  let p5 : CertRW (.or A30 (.or (m 4) (.or U V)) :: [A01, A12, A23]) :=
    packOrLeft rfl rfl (noShadowSeq_triple rfl rfl rfl) p4
  let p6 : CertRW (A23 :: .or A30 (.or (m 4) (.or U V)) :: [A01, A12]) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p5
  let p7 : CertRW (.or A23 (.or A30 (.or (m 4) (.or U V))) :: [A01, A12]) :=
    packOrLeft rfl rfl (noShadowSeq_pair rfl rfl) p6
  let p8 : CertRW (A12 :: .or A23 (.or A30 (.or (m 4) (.or U V))) :: [A01]) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) p7
  let p9 : CertRW (.or A12 (.or A23 (.or A30 (.or (m 4) (.or U V)))) :: [A01]) :=
    packOrLeft rfl rfl (noShadowSeq_singleton rfl) p8
  let p10 : CertRW [A01, .or A12 (.or A23 (.or A30 (.or (m 4) (.or U V))))] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) p9
  let pBody : CertRW [.or A01 (.or A12 (.or A23 (.or A30 (.or (m 4) (.or U V)))))] :=
    certPackOr rfl rfl p10
  certCast (by rfl) (certAllSetIntro 0 rfl pBody)

theorem certE8BareSquareTable_rwLen_lt : rwLen certE8BareSquareTable.1 < 2 ^ 15 := by
  unfold certE8BareSquareTable
  dsimp only
  rw [certCast_rwLen, certAllSetIntro_rwLen, certPackOr_rwLen, certWk_rwLen_eq]
  have hL0 := certLitTaut_rwLen_le (.nmem (numeral 0) 0) rfl
  have hL1 := certLitTaut_rwLen_le (.nmem (numeral 1) 0) rfl
  have hL2 := certLitTaut_rwLen_le (.nmem (numeral 2) 0) rfl
  have hL3 := certLitTaut_rwLen_le (.nmem (numeral 3) 0) rfl
  have hL4 := certLitTaut_rwLen_le (.nmem (numeral 4) 0) rfl
  simp only [packOrLeft, certWk_rwLen_eq, certOrIntroRight_rwLen, certOrIntroLeft_rwLen,
    certAndIntro_rwLen, seqWidth, groupWidth, numeral, nnfLen, termLen,
    List.map, List.length, List.foldl] at hL0 hL1 hL2 hL3 hL4 ⊢
  omega

private theorem zero_ne_one_proof : (0 : Nat) ≠ 1 := by decide

/-- Reusable certified 60-degree opposite-diagonal companion proof for ANY set variables `U, V`
    and ANY terms `tP, tR`:
    derives the NNF sequent of
    `(tP ∈ U → tR ∈ U → 0=1) → (tP ∈ V → tR ∈ V → 0=1) → (tP ∈ U ∨ tP ∈ V) → (tR ∈ U ∨ tR ∈ V) → (tP ∈ U ∧ tR ∈ V) ∨ (tP ∈ V ∧ tR ∈ U)`! -/
def certCompanionCore (U V : Nat) (tP tR : Term) :
    CertRW [.and (.mem tP U) (.and (.mem tR U) (.neq .zero (.succ .zero))),
            .and (.mem tP V) (.and (.mem tR V) (.neq .zero (.succ .zero))),
            .and (.nmem tP U) (.nmem tP V),
            .and (.nmem tR U) (.nmem tR V),
            .or (.and (.mem tP U) (.mem tR V)) (.and (.mem tP V) (.mem tR U))] :=
  let pU : NNFForm := .mem tP U
  let pV : NNFForm := .mem tP V
  let rU : NNFForm := .mem tR U
  let rV : NNFForm := .mem tR V
  let npU : NNFForm := .nmem tP U
  let npV : NNFForm := .nmem tP V
  let nrU : NNFForm := .nmem tR U
  let nrV : NNFForm := .nmem tR V
  let ne01 : NNFForm := .neq .zero (.succ .zero)
  let cU : NNFForm := .and pU (.and rU ne01)
  let cV : NNFForm := .and pV (.and rV ne01)
  let ep : NNFForm := .or (.and pU rV) (.and pV rU)
  let pNe01 : CertRW [ne01] := certNumeralNe 0 1 zero_ne_one_proof
  let side : List NNFForm := [cU, cV, ep]
  have hside : noShadowSeq side := noShadowSeq_triple rfl rfl rfl
  -- Branch `(npU, nrU)` → hits `cU = pU ∧ (rU ∧ 0≠1)`
  let bUU_p : CertRW (pU :: npU :: nrU :: side) :=
    certWk (fun f hf => by simp only [dualNNF, pU, npU, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)))
      (certLitTaut pU rfl)
  let bUU_r : CertRW (rU :: npU :: nrU :: side) :=
    certWk (fun f hf => by simp only [dualNNF, rU, nrU, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)))
      (certLitTaut rU rfl)
  let bUU_01 : CertRW (ne01 :: npU :: nrU :: side) :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))) pNe01
  let bUU_cU : CertRW (cU :: npU :: nrU :: side) :=
    certAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      bUU_p (certAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) bUU_r bUU_01)
  let bUU : CertRW (nrU :: npU :: side) :=
    certWk (fun f hf => by simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) bUU_cU
  -- Branch `(npU, nrV)` → hits `ep = (pU ∧ rV) ∨ (pV ∧ rU)` via `or0`
  let bUV_p : CertRW (pU :: npU :: nrV :: side) :=
    certWk (fun f hf => by simp only [dualNNF, pU, npU, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)))
      (certLitTaut pU rfl)
  let bUV_r : CertRW (rV :: npU :: nrV :: side) :=
    certWk (fun f hf => by simp only [dualNNF, rV, nrV, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)))
      (certLitTaut rV rfl)
  let bUV_ep : CertRW (ep :: npU :: nrV :: side) :=
    certOrIntroLeft (.and pU rV) (.and pV rU) rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) bUV_p bUV_r)
  let bUV : CertRW (nrV :: npU :: side) :=
    certWk (fun f hf => by simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) bUV_ep
  let bU : CertRW (npU :: .and nrU nrV :: side) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | hs <;> simp [*])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) bUU bUV)
  -- Branch `(npV, nrU)` → hits `ep` via `or1`
  let bVU_p : CertRW (pV :: npV :: nrU :: side) :=
    certWk (fun f hf => by simp only [dualNNF, pV, npV, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)))
      (certLitTaut pV rfl)
  let bVU_r : CertRW (rU :: npV :: nrU :: side) :=
    certWk (fun f hf => by simp only [dualNNF, rU, nrU, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)))
      (certLitTaut rU rfl)
  let bVU_ep : CertRW (ep :: npV :: nrU :: side) :=
    certOrIntroRight (.and pU rV) (.and pV rU) rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) bVU_p bVU_r)
  let bVU : CertRW (nrU :: npV :: side) :=
    certWk (fun f hf => by simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) bVU_ep
  -- Branch `(npV, nrV)` → hits `cV = pV ∧ (rV ∧ 0≠1)`
  let bVV_p : CertRW (pV :: npV :: nrV :: side) :=
    certWk (fun f hf => by simp only [dualNNF, pV, npV, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)))
      (certLitTaut pV rfl)
  let bVV_r : CertRW (rV :: npV :: nrV :: side) :=
    certWk (fun f hf => by simp only [dualNNF, rV, nrV, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)))
      (certLitTaut rV rfl)
  let bVV_01 : CertRW (ne01 :: npV :: nrV :: side) :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))) pNe01
  let bVV_cV : CertRW (cV :: npV :: nrV :: side) :=
    certAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      bVV_p (certAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) bVV_r bVV_01)
  let bVV : CertRW (nrV :: npV :: side) :=
    certWk (fun f hf => by simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) bVV_cV
  let bV : CertRW (npV :: .and nrU nrV :: side) :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | hs <;> simp [*])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
      (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) bVU bVV)
  let bAll : CertRW (.and npU npV :: .and nrU nrV :: side) :=
    certAndIntro rfl rfl (noShadowSeq_cons_of rfl hside) bU bV
  certWk (fun f hf => by simp only [side, cU, cV, ep, npU, npV, nrU, nrV, pU, pV, rU, rV, ne01, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) bAll

theorem certCompanionCore_rwLen_le (U V : Nat) (tP tR : Term) :
    rwLen (certCompanionCore U V tP tR).1 ≤
      6000 + 300 * U + 300 * V + 300 * termLen tP + 300 * termLen tR := by
  unfold certCompanionCore
  dsimp only
  have h01 : @rwLen [.neq .zero (.succ .zero)] (certNumeralNe 0 1 zero_ne_one_proof).1 ≤ 2050 :=
    certNumeralNe_rwLen_tight 0 1 zero_ne_one_proof
  have hpU := certLitTaut_rwLen_le (.mem tP U) rfl
  have hpV := certLitTaut_rwLen_le (.mem tP V) rfl
  have hrU := certLitTaut_rwLen_le (.mem tR U) rfl
  have hrV := certLitTaut_rwLen_le (.mem tR V) rfl
  simp only [certWk_rwLen_eq, certAndIntro_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen,
    seqWidth, groupWidth, nnfLen, termLen, List.map, List.length, List.foldl] at hpU hpV hrU hrV ⊢
  omega

attribute [irreducible] certCompanionCore

/-- **Pillar 2 (`certE8DiagonalCoverAndCompanion`):**
    Literal `TargetCalculus.RWProof` of `e8DiagonalCoverAndCompanionForm`
    (`E8BareSquareDiagonals.cover` ∧ `E8BareSquareObstruction.actual_endpoints`)! -/
def certE8DiagonalCoverAndCompanion : CertRW [e8DiagonalCoverAndCompanionForm] :=
  -- Part A: `e8DiagonalCoverForm`
  let u (k : Nat) : NNFForm := .mem (numeral k) 1
  let nu (k : Nat) : NNFForm := .nmem (numeral k) 1
  let v (k : Nat) : NNFForm := .mem (numeral k) 2
  let nv (k : Nat) : NNFForm := .nmem (numeral k) 2
  let dU : NNFForm := .or (nu 0) (nu 2)
  let dV : NNFForm := .or (nv 1) (nv 3)
  let sideA : List NNFForm := [dU, dV]
  have hsideA : noShadowSeq sideA := noShadowSeq_pair rfl rfl
  let c0 : CertRW (.or (u 0) (v 0) :: sideA) :=
    let t : CertRW (nu 0 :: u 0 :: sideA) :=
      certWk (fun f hf => by simp only [dualNNF, u, nu, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideA)) (certLitTaut (u 0) rfl)
    let t1 := certOrIntroLeft (nu 0) (nu 2) rfl rfl (noShadowSeq_cons_of rfl hsideA) t
    let t2 : CertRW (u 0 :: sideA) :=
      certWk (fun f hf => by simp only [sideA, dU, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl hsideA) t1
    certOrIntroLeft (u 0) (v 0) rfl rfl hsideA t2
  let c1 : CertRW (.or (u 1) (v 1) :: sideA) :=
    let t : CertRW (nv 1 :: v 1 :: sideA) :=
      certWk (fun f hf => by simp only [dualNNF, v, nv, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideA)) (certLitTaut (v 1) rfl)
    let t1 := certOrIntroLeft (nv 1) (nv 3) rfl rfl (noShadowSeq_cons_of rfl hsideA) t
    let t2 : CertRW (v 1 :: sideA) :=
      certWk (fun f hf => by simp only [sideA, dV, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl hsideA) t1
    certOrIntroRight (u 1) (v 1) rfl rfl hsideA t2
  let c2 : CertRW (.or (u 2) (v 2) :: sideA) :=
    let t : CertRW (nu 2 :: u 2 :: sideA) :=
      certWk (fun f hf => by simp only [dualNNF, u, nu, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideA)) (certLitTaut (u 2) rfl)
    let t1 := certOrIntroRight (nu 0) (nu 2) rfl rfl (noShadowSeq_cons_of rfl hsideA) t
    let t2 : CertRW (u 2 :: sideA) :=
      certWk (fun f hf => by simp only [sideA, dU, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl hsideA) t1
    certOrIntroLeft (u 2) (v 2) rfl rfl hsideA t2
  let c3 : CertRW (.or (u 3) (v 3) :: sideA) :=
    let t : CertRW (nv 3 :: v 3 :: sideA) :=
      certWk (fun f hf => by simp only [dualNNF, v, nv, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideA)) (certLitTaut (v 3) rfl)
    let t1 := certOrIntroRight (nv 1) (nv 3) rfl rfl (noShadowSeq_cons_of rfl hsideA) t
    let t2 : CertRW (v 3 :: sideA) :=
      certWk (fun f hf => by simp only [sideA, dV, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl hsideA) t1
    certOrIntroRight (u 3) (v 3) rfl rfl hsideA t2
  let covConj : NNFForm :=
    .and (.or (u 0) (v 0)) (.and (.or (u 1) (v 1)) (.and (.or (u 2) (v 2)) (.or (u 3) (v 3))))
  let cAll : CertRW (covConj :: sideA) := certAndIntro rfl rfl hsideA c0
    (certAndIntro rfl rfl hsideA c1 (certAndIntro rfl rfl hsideA c2 c3))
  let pA0 : CertRW [dU, dV, covConj] :=
    certWk (fun f hf => by simp only [sideA, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) cAll
  let pA := certAllSetIntro 1 rfl (certAllSetIntro 2 rfl (certPackOr3 rfl rfl rfl pA0))
  -- Part B: `e8CompanionCertForm`
  let coreB := certCompanionCore 3 4 (.var 10) (.var 11)
  let cU3 : NNFForm := .and (.mem (.var 10) 3) (.and (.mem (.var 11) 3) (.neq .zero (.succ .zero)))
  let cV4 : NNFForm := .and (.mem (.var 10) 4) (.and (.mem (.var 11) 4) (.neq .zero (.succ .zero)))
  let nP : NNFForm := .and (.nmem (.var 10) 3) (.nmem (.var 10) 4)
  let nR : NNFForm := .and (.nmem (.var 11) 3) (.nmem (.var 11) 4)
  let epB : NNFForm := .or (.and (.mem (.var 10) 3) (.mem (.var 11) 4)) (.and (.mem (.var 10) 4) (.mem (.var 11) 3))
  let pB0 : CertRW [nR, epB, cU3, cV4, nP] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp [cU3, cV4, nP, nR, epB])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) coreB
  let pB1 := packOrLeft rfl rfl (noShadowSeq_triple rfl rfl rfl) pB0
  let pB1' : CertRW [nP, .or nR epB, cU3, cV4] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pB1
  let pB2 := packOrLeft rfl rfl (noShadowSeq_pair rfl rfl) pB1'
  let pB2' : CertRW [cV4, .or nP (.or nR epB), cU3] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pB2
  let pB3 := packOrLeft rfl rfl (noShadowSeq_singleton rfl) pB2'
  let pB4 := certPackOr rfl rfl
    (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pB3)
  let pB := certAllSetIntro 3 rfl (certAllSetIntro 4 rfl
    (certAllNumIntro 10 rfl (certAllNumIntro 11 rfl pB4)))
  certCast (by rfl) (certAndIntro rfl rfl noShadowSeq_nil pA pB)

theorem certE8DiagonalCoverAndCompanion_rwLen_lt :
    rwLen certE8DiagonalCoverAndCompanion.1 < 2 ^ 16 := by
  unfold certE8DiagonalCoverAndCompanion
  dsimp only
  have hCore := certCompanionCore_rwLen_le 3 4 (.var 10) (.var 11)
  have hu0 := certLitTaut_rwLen_le (.mem (numeral 0) 1) rfl
  have hv1 := certLitTaut_rwLen_le (.mem (numeral 1) 2) rfl
  have hu2 := certLitTaut_rwLen_le (.mem (numeral 2) 1) rfl
  have hv3 := certLitTaut_rwLen_le (.mem (numeral 3) 2) rfl
  simp only [certCast_rwLen, certAndIntro_rwLen, certAllSetIntro_rwLen, certAllNumIntro_rwLen,
    certPackOr, certPackOr3, packOrLeft, certWk_rwLen_eq, certOrIntroLeft_rwLen, certOrIntroRight_rwLen,
    seqWidth, groupWidth, numeral, nnfLen, termLen,
    List.map, List.length, List.foldl] at hCore hu0 hv1 hu2 hv3 ⊢
  omega

/-! ## Section 6: Literal PA Proof of Multiplicative Cancellation & 2D Cramer Transversality (`certCramerTransversal`) -/

/-- Capture-free instantiation of `certMulAssoc` at ANY terms `a, b, c`:
    `⊢ (a * b) * c = a * (b * c)`. -/
def certMulAssocAt (a b c : Term) :
    CertRW [.eq (.mul (.mul a b) c) (.mul a (.mul b c))] :=
  let w1 := max 3 (max (maxVarTerm a) (max (maxVarTerm b) (maxVarTerm c))) + 1
  let w2 := w1 + 1
  have h1w1 : 1 ∉ termVars (.var w1) := by simp [termVars]; omega
  have h2w1 : 2 ∉ termVars (.var w1) := by simp [termVars]; omega
  have h2w2 : 2 ∉ termVars (.var w2) := by simp [termVars]; omega
  have hw11 : (w1 == 1) = false := beq_false_of_ne (by omega)
  have hw12 : (w1 == 2) = false := beq_false_of_ne (by omega)
  have hw22 : (w2 == 2) = false := beq_false_of_ne (by omega)
  have hw1w2 : (w1 == w2) = false := beq_false_of_ne (by omega)
  have hsub_w2c : substTerm w2 b c = c :=
    substTerm_of_not_mem (fun hmem => by have := termVars_le_maxVarTerm hmem; omega)
  have hsub_w1b : substTerm w1 a b = b :=
    substTerm_of_not_mem (fun hmem => by have := termVars_le_maxVarTerm hmem; omega)
  have hsub_w1c : substTerm w1 a c = c :=
    substTerm_of_not_mem (fun hmem => by have := termVars_le_maxVarTerm hmem; omega)
  let p_w1w2c : CertRW [.eq (.mul (.mul (.var w1) (.var w2)) c) (.mul (.var w1) (.mul (.var w2) c))] :=
    certCast (by simp [substTerm, hw11, hw12, hw22])
      (certInst012Eq certMulAssoc (.var w1) (.var w2) c h1w1 h2w1 h2w2)
  let p_allw2 : CertRW [.all w2 (.eq (.mul (.mul (.var w1) (.var w2)) c)
                                     (.mul (.var w1) (.mul (.var w2) c)))] :=
    certAllNumIntro w2 rfl p_w1w2c
  let p_w1bc : CertRW [.eq (.mul (.mul (.var w1) b) c) (.mul (.var w1) (.mul b c))] :=
    certCast (by simp [substTerm, hw1w2, hsub_w2c]) (certAllEqInst p_allw2 b)
  let p_allw1 : CertRW [.all w1 (.eq (.mul (.mul (.var w1) b) c) (.mul (.var w1) (.mul b c)))] :=
    certAllNumIntro w1 rfl p_w1bc
  certCast (by simp [substTerm, hsub_w1b, hsub_w1c]) (certAllEqInst p_allw1 a)

theorem certMulAssocAt_rwLen_le (a b c : Term) :
    rwLen (certMulAssocAt a b c).1 ≤
      5500 + 600 * termLen a + 600 * termLen b + 600 * termLen c + rwLen certMulAssoc.1 := by
  unfold certMulAssocAt
  dsimp only
  rw [certCast_rwLen]
  refine Nat.le_trans (certAllEqInst_rwLen_le_s _ a) ?_
  rw [certAllNumIntro_rwLen, certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (certAllEqInst_rwLen_le_s _ b) _) _) ?_
  rw [certAllNumIntro_rwLen, certCast_rwLen]
  unfold certInst012Eq
  dsimp only
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
    (certAllEqInst_rwLen_le_s _ c) _) _) _) _) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen]
  let w1 := max 3 (max (maxVarTerm a) (max (maxVarTerm b) (maxVarTerm c))) + 1
  let w2 := w1 + 1
  have hw11 : (w1 == 1) = false := beq_false_of_ne (by omega)
  have hw12 : (w1 == 2) = false := beq_false_of_ne (by omega)
  have hw22 : (w2 == 2) = false := beq_false_of_ne (by omega)
  have hw1w2 : (w1 == w2) = false := beq_false_of_ne (by omega)
  have hsub_w2c : substTerm w2 b c = c :=
    substTerm_of_not_mem (fun hmem => by have := termVars_le_maxVarTerm hmem; omega)
  have hsub_w1b : substTerm w1 a b = b :=
    substTerm_of_not_mem (fun hmem => by have := termVars_le_maxVarTerm hmem; omega)
  have hsub_w1c : substTerm w1 a c = c :=
    substTerm_of_not_mem (fun hmem => by have := termVars_le_maxVarTerm hmem; omega)
  have hma := maxVarTerm_le_termLen a
  have hmb := maxVarTerm_le_termLen b
  have hmc := maxVarTerm_le_termLen c
  have ht0 := certTautAll2EqS_rwLen_le 1 2 rfl
    (substTerm 0 (.var w1) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
    (substTerm 0 (.var w1) (.mul (.var 0) (.mul (.var 1) (.var 2))))
  have ht1 := certTautAllEqS_rwLen_le 2
    (substTerm 1 (.var w2) (substTerm 0 (.var w1) (.mul (.mul (.var 0) (.var 1)) (.var 2))))
    (substTerm 1 (.var w2) (substTerm 0 (.var w1) (.mul (.var 0) (.mul (.var 1) (.var 2)))))
  have hmax1 : max (max (max w1 1) 2) (max w1 (max 1 2)) = w1 := by omega
  have hmax2 : max 2 w1 = w1 := by omega
  have hmax3 : max 1 w1 = w1 := by omega
  have heq_rw : @rwLen [.all 0 (.all 1 (.all 2 (.eq (.mul (.mul (.var 0) (.var 1)) (.var 2))
      (.mul (.var 0) (.mul (.var 1) (.var 2))))))] certMulAssoc.1 = rwLen certMulAssoc.1 := rfl
  rw [heq_rw]
  dsimp only [w2] at ht0 ht1 hw22 hw1w2 hsub_w2c
  dsimp only [w1] at ht0 ht1 hw11 hw12 hw22 hw1w2 hsub_w2c hsub_w1b hsub_w1c hmax1 hmax2 hmax3
  simp only [substNNF, substTerm, dualNNF, hw11, hw12, hw22, hw1w2, hsub_w2c, hsub_w1b, hsub_w1c,
    show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, maxNumVarNNF, maxVarTerm,
    hmax1, hmax2, hmax3, nnfLen, termLen] at ht0 ht1 ⊢
  simp only [← Nat.add_assoc] at ht0 ht1 ⊢
  omega

attribute [irreducible] certMulAssocAt

/-- Helper: instantiate `certMulZeroLeft` (`∀ v0, 0 * v0 = 0`) at any term `t`. -/
def certMulZeroLeftAt (t : Term) : CertRW [.eq (.mul .zero t) .zero] :=
  let body : NNFForm := .eq (.mul .zero (.var 0)) .zero
  have heq : substNNF 0 t body = .eq (.mul .zero t) .zero := by simp [body, substNNF, substTerm]
  let taut := certCast (by rw [heq]) (certLitTaut (.eq (.mul .zero t) .zero) rfl)
  certCast (congrArg (· :: []) heq) (certAllNumInstWithTaut t rfl rfl taut certMulZeroLeft)

theorem certMulZeroLeftAt_rwLen_le (t : Term) :
    rwLen (certMulZeroLeftAt t).1 ≤ 2 ^ 18 + 40 * termLen t := by
  unfold certMulZeroLeftAt
  dsimp only
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen, certCast_rwLen]
  have h1 := certMulZeroLeft_rwLen_lt
  have heq_rw : @rwLen [.all 0 (.eq (.mul .zero (.var 0)) .zero)] certMulZeroLeft.1 =
      rwLen certMulZeroLeft.1 := rfl
  rw [heq_rw]
  have h2 := certLitTaut_rwLen_le (.eq (.mul .zero t) .zero) rfl
  simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, dualNNF, nnfLen, termLen] at h2 ⊢
  omega

attribute [irreducible] certMulZeroLeftAt

/-- Helper: instantiate `certAddEqZeroLeft` (`∀ v0 v1, v0 + v1 ≠ 0 ∨ v0 = 0`) at `(s, t)`
    when `1 ∉ termVars s`. -/
def certAddEqZeroLeftAt (s t : Term) (h1s : 1 ∉ termVars s) :
    CertRW [.neq (.add s t) .zero, .eq s .zero] :=
  let body1 : NNFForm := .all 1 (.or (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero))
  let body1s : NNFForm := .all 1 (.or (.neq (.add s (.var 1)) .zero) (.eq s .zero))
  have hfree1 : freeForTermNNF 0 s body1 = true := by
    simp [body1, freeForTermNNF, h1s]
  have heq1 : substNNF 0 s body1 = body1s := by
    simp [body1, body1s, substNNF, substTerm]
  let taut1 := certCast (by rw [heq1])
    (certTautAllOrLitS 1 (.neq (.add s (.var 1)) .zero) (.eq s .zero) rfl rfl)
  let p1 : CertRW [body1s] :=
    certCast (congrArg (· :: []) heq1)
      (certAllNumInstWithTaut s rfl hfree1 taut1 certAddEqZeroLeft)
  have h1_not_s : substTerm 1 t s = s := substTerm_of_not_mem h1s
  have heq2 : substNNF 1 t (.or (.neq (.add s (.var 1)) .zero) (.eq s .zero)) =
      .or (.neq (.add s t) .zero) (.eq s .zero) := by
    simp [substNNF, substTerm, h1_not_s]
  let taut2 := certCast (by rw [heq2])
    (certTautOrLit (.neq (.add s t) .zero) (.eq s .zero) rfl rfl)
  let pOr : CertRW [.or (.neq (.add s t) .zero) (.eq s .zero)] :=
    certCast (congrArg (· :: []) heq2)
      (certAllNumInstWithTaut t rfl rfl taut2 p1)
  certOrElimLit rfl rfl pOr

theorem certAddEqZeroLeftAt_rwLen_le (s t : Term) (h1s : 1 ∉ termVars s) :
    rwLen (certAddEqZeroLeftAt s t h1s).1 ≤
      2 ^ 17 + 400 * termLen s + 400 * termLen t := by
  unfold certAddEqZeroLeftAt
  dsimp only
  refine Nat.le_trans (certOrElimLit_rwLen_le rfl rfl _) ?_
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen, certCast_rwLen, certCast_rwLen,
    certAllNumInstWithTaut_rwLen, certCast_rwLen]
  have hBase := certAddEqZeroLeft_rwLen_lt
  have heq_rw : @rwLen [.all 0 (.all 1 (.or (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero)))]
      certAddEqZeroLeft.1 = rwLen certAddEqZeroLeft.1 := rfl
  rw [heq_rw]
  have ht1 := certTautAllOrLitS_rwLen_le 1 (.neq (.add s (.var 1)) .zero) (.eq s .zero) rfl rfl
  have ht2 := certTautOrLit_rwLen_le (.neq (.add s t) .zero) (.eq s .zero) rfl rfl
  have h1s_sub : ∀ u, substTerm 1 u s = s := fun u => substTerm_of_not_mem h1s
  have hms := maxVarTerm_le_termLen s
  simp only [substNNF, substTerm, h1s_sub, dualNNF, maxNumVarNNF, maxVarTerm,
    beq_self_eq_true, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    nnfLen, termLen] at ht1 ht2 ⊢
  omega

attribute [irreducible] certAddEqZeroLeftAt

/-- Helper: instantiate `certAddCancelRight` (`∀ v0 v1 v2, v0 + v2 ≠ v1 + v2 ∨ v0 = v1`) at `(a, b, c)`
    when `1 ∉ termVars a`, `2 ∉ termVars a`, `2 ∉ termVars b`. -/
def certAddCancelRightAt (a b c : Term)
    (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b) :
    CertRW [.neq (.add a c) (.add b c), .eq a b] :=
  let f2 := NNFForm.all 2 (.or (.neq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)))
                               (.eq (.var 0) (.var 1)))
  let f1 := NNFForm.all 1 f2
  have hfree0 : freeForTermNNF 0 a f1 = true := by
    simp [f1, f2, freeForTermNNF, h1a, h2a]
  have heq0 : substNNF 0 a f1 =
      .all 1 (.all 2 (.or (.neq (.add a (.var 2)) (.add (.var 1) (.var 2))) (.eq a (.var 1)))) := by
    simp [f1, f2, substNNF, substTerm]
  let taut0 := certCast (by rw [heq0])
    (certTautAll2OrLitS 1 2 rfl (.neq (.add a (.var 2)) (.add (.var 1) (.var 2))) (.eq a (.var 1)) rfl rfl)
  let p1 : CertRW [.all 1 (.all 2 (.or (.neq (.add a (.var 2)) (.add (.var 1) (.var 2))) (.eq a (.var 1))))] :=
    certCast (congrArg (· :: []) heq0)
      (certAllNumInstWithTaut a rfl hfree0 taut0 certAddCancelRight)
  have hfree1 : freeForTermNNF 1 b
      (.all 2 (.or (.neq (.add a (.var 2)) (.add (.var 1) (.var 2))) (.eq a (.var 1)))) = true := by
    simp [freeForTermNNF, h2b]
  have h1a_sub : substTerm 1 b a = a := substTerm_of_not_mem h1a
  have heq1 : substNNF 1 b (.all 2 (.or (.neq (.add a (.var 2)) (.add (.var 1) (.var 2))) (.eq a (.var 1)))) =
      .all 2 (.or (.neq (.add a (.var 2)) (.add b (.var 2))) (.eq a b)) := by
    simp [substNNF, substTerm, h1a_sub]
  let taut1 := certCast (by rw [heq1])
    (certTautAllOrLitS 2 (.neq (.add a (.var 2)) (.add b (.var 2))) (.eq a b) rfl rfl)
  let p2 : CertRW [.all 2 (.or (.neq (.add a (.var 2)) (.add b (.var 2))) (.eq a b))] :=
    certCast (congrArg (· :: []) heq1)
      (certAllNumInstWithTaut b rfl hfree1 taut1 p1)
  have h2a_sub : substTerm 2 c a = a := substTerm_of_not_mem h2a
  have h2b_sub : substTerm 2 c b = b := substTerm_of_not_mem h2b
  have heq2 : substNNF 2 c (.or (.neq (.add a (.var 2)) (.add b (.var 2))) (.eq a b)) =
      .or (.neq (.add a c) (.add b c)) (.eq a b) := by
    simp [substNNF, substTerm, h2a_sub, h2b_sub]
  let taut2 := certCast (by rw [heq2])
    (certTautOrLit (.neq (.add a c) (.add b c)) (.eq a b) rfl rfl)
  let pOr : CertRW [.or (.neq (.add a c) (.add b c)) (.eq a b)] :=
    certCast (congrArg (· :: []) heq2)
      (certAllNumInstWithTaut c rfl rfl taut2 p2)
  certOrElimLit rfl rfl pOr

theorem certAddCancelRightAt_rwLen_le (a b c : Term)
    (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b) :
    rwLen (certAddCancelRightAt a b c h1a h2a h2b).1 ≤
      2 ^ 18 + 2000 * termLen a + 2000 * termLen b + 2000 * termLen c := by
  unfold certAddCancelRightAt
  dsimp only
  refine Nat.le_trans (certOrElimLit_rwLen_le rfl rfl _) ?_
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen, certCast_rwLen, certCast_rwLen,
    certAllNumInstWithTaut_rwLen, certCast_rwLen, certCast_rwLen,
    certAllNumInstWithTaut_rwLen, certCast_rwLen]
  have hBase := certAddCancelRight_rwLen_lt
  have heq_rw : @rwLen [.all 0 (.all 1 (.all 2 (.or (.neq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)))
      (.eq (.var 0) (.var 1)))))] certAddCancelRight.1 = rwLen certAddCancelRight.1 := rfl
  rw [heq_rw]
  have ht0 := certTautAll2OrLitS_rwLen_le 1 2 rfl
    (.neq (.add a (.var 2)) (.add (.var 1) (.var 2))) (.eq a (.var 1)) rfl rfl
  have ht1 := certTautAllOrLitS_rwLen_le 2
    (.neq (.add a (.var 2)) (.add b (.var 2))) (.eq a b) rfl rfl
  have ht2 := certTautOrLit_rwLen_le (.neq (.add a c) (.add b c)) (.eq a b) rfl rfl
  have h1a_sub : ∀ u, substTerm 1 u a = a := fun u => substTerm_of_not_mem h1a
  have h2a_sub : ∀ u, substTerm 2 u a = a := fun u => substTerm_of_not_mem h2a
  have h2b_sub : ∀ u, substTerm 2 u b = b := fun u => substTerm_of_not_mem h2b
  have hma := maxVarTerm_le_termLen a
  have hmb := maxVarTerm_le_termLen b
  let e1 : Nat := maxNumVarNNF (.all 1 (.all 2 (.or (.neq (.add a (.var 2)) (.add (.var 1) (.var 2))) (.eq a (.var 1))))) + 1
  have he1_le : e1 ≤ 3 + termLen a := by
    simp only [e1, maxNumVarNNF, maxVarTerm]; omega
  have he1_ne2 : (e1 == 2) = false := beq_false_of_ne (by simp only [e1, maxNumVarNNF, maxVarTerm]; omega)
  have he1_eq : maxNumVarNNF (.all 1 (.all 2 (.or (.neq (.add a (.var 2)) (.add (.var 1) (.var 2))) (.eq a (.var 1))))) + 1 = e1 := rfl
  rw [he1_eq] at ht0
  let e2 : Nat := maxNumVarNNF (.all 2 (.or (.neq (.add a (.var 2)) (.add (.var e1) (.var 2))) (.eq a (.var e1)))) + 1
  have he2_le : e2 ≤ 4 + termLen a := by
    simp only [e2, maxNumVarNNF, maxVarTerm]; omega
  simp only [substNNF, substTerm, h1a_sub, h2a_sub, h2b_sub, dualNNF,
    beq_self_eq_true, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
    show (2 == 1) = false from rfl, he1_ne2, Bool.false_eq_true, ↓reduceIte] at ht0 ht1 ht2 ⊢
  have he2_eq : maxNumVarNNF (.all 2 (.or (.neq (.add a (.var 2)) (.add (.var e1) (.var 2))) (.eq a (.var e1)))) + 1 = e2 := rfl
  rw [he2_eq] at ht0
  have hmb2 : maxNumVarNNF (.all 2 (.or (.neq (.add a (.var 2)) (.add b (.var 2))) (.eq a b))) + 1 ≤
      3 + termLen a + termLen b := by
    simp only [maxNumVarNNF, maxVarTerm]; omega
  generalize maxNumVarNNF (.all 2 (.or (.neq (.add a (.var 2)) (.add b (.var 2))) (.eq a b))) + 1 = e3 at ht1 hmb2
  simp only [nnfLen, termLen] at ht0 ht1 ht2 ⊢
  omega

attribute [irreducible] certAddCancelRightAt

/-- Helper: from `CertRW [.eq s t]` and `CertRW [.neq t u, A]`, derive `CertRW [.neq s u, A]`
    (left equality substitution along a negated equality!). -/
private def certEqSubNeqLeft {s t u : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (pEq : CertRW [.eq s t]) (pRest : CertRW [.neq t u, A]) :
    CertRW [.neq s u, A] :=
  let hTr : CertRW [.neq t s, .neq s u, .eq t u] := certEqTrans t s u
  let hSym : CertRW [.eq t s] := certEqSymmApply pEq
  let hSymW : CertRW [.eq t s, .neq s u, .eq t u] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) hSym
  let h1 : CertRW [.neq s u, .eq t u] :=
    certCut (.eq t s) (noShadowSeq_pair rfl rfl) hSymW hTr
  let h1W : CertRW [.eq t u, .neq s u, A] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hA) h1
  let h2W : CertRW [.neq t u, .neq s u, A] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hA) pRest
  certCut (.eq t u) (noShadowSeq_pair rfl hA) h1W h2W

private theorem certEqSubNeqLeft_rwLen_le {s t u : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (pEq : CertRW [.eq s t]) (pRest : CertRW [.neq t u, A]) :
    rwLen (certEqSubNeqLeft hA pEq pRest).1 ≤
      400 + 80 * termLen s + 80 * termLen t + 80 * termLen u + 20 * nnfLen A +
      rwLen pEq.1 + rwLen pRest.1 := by
  unfold certEqSubNeqLeft
  dsimp only
  have hTr := certEqTrans_rwLen_le t s u
  have hSym := certEqSymmApply_rwLen_le_s pEq
  simp only [certCut_rwLen, certWk_rwLen_eq, seqWidth_two,
    dualNNF, nnfLen] at hTr hSym ⊢
  omega

/-- Helper: from `CertRW [.eq u v]` and `CertRW [.neq s u, A]`, derive `CertRW [.neq s v, A]`
    (right equality substitution along a negated equality!). -/
private def certEqSubNeqRight {s u v : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (pEq : CertRW [.eq u v]) (pRest : CertRW [.neq s u, A]) :
    CertRW [.neq s v, A] :=
  let hTr : CertRW [.neq s v, .neq v u, .eq s u] := certEqTrans s v u
  let hSym : CertRW [.eq v u] := certEqSymmApply pEq
  let hSymW : CertRW [.eq v u, .neq s v, .eq s u] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) hSym
  let hTr' : CertRW [.neq v u, .neq s v, .eq s u] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) hTr
  let h1 : CertRW [.neq s v, .eq s u] :=
    certCut (.eq v u) (noShadowSeq_pair rfl rfl) hSymW hTr'
  let h1W : CertRW [.eq s u, .neq s v, A] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hA) h1
  let h2W : CertRW [.neq s u, .neq s v, A] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hA) pRest
  certCut (.eq s u) (noShadowSeq_pair rfl hA) h1W h2W

private theorem certEqSubNeqRight_rwLen_le {s u v : Term} {A : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (pEq : CertRW [.eq u v]) (pRest : CertRW [.neq s u, A]) :
    rwLen (certEqSubNeqRight hA pEq pRest).1 ≤
      400 + 80 * termLen s + 80 * termLen u + 80 * termLen v + 20 * nnfLen A +
      rwLen pEq.1 + rwLen pRest.1 := by
  unfold certEqSubNeqRight
  dsimp only
  have hTr := certEqTrans_rwLen_le s v u
  have hSym := certEqSymmApply_rwLen_le_s pEq
  simp only [certCut_rwLen, certWk_rwLen_eq, seqWidth_two,
    dualNNF, nnfLen] at hTr hSym ⊢
  omega

/-- **Zero-Divisor Freedom for Successors (`certSuccMulNeZero`):**
    for any terms `a, c` with `1 ∉ termVars c`, proves `⊢ S(a) * c ≠ 0, c = 0`! -/
def certSuccMulNeZero (a c : Term) (h1c : 1 ∉ termVars c) :
    CertRW [.neq (.mul (.succ a) c) .zero, .eq c .zero] :=
  let e1 : CertRW [.eq (.mul (.succ a) c) (.add (.mul a c) c)] := certMulSuccLeftAt a c
  let e2 : CertRW [.eq (.add (.mul a c) c) (.add c (.mul a c))] := certAddCommAt (.mul a c) c
  let e12 : CertRW [.eq (.mul (.succ a) c) (.add c (.mul a c))] := certEqTransApply e1 e2
  let p0 : CertRW [.neq (.add c (.mul a c)) .zero, .eq c .zero] :=
    certAddEqZeroLeftAt c (.mul a c) h1c
  certEqSubNeqLeft rfl e12 p0

theorem certSuccMulNeZero_rwLen_le (a c : Term) (h1c : 1 ∉ termVars c) :
    rwLen (certSuccMulNeZero a c h1c).1 ≤
      2 ^ 20 + 2000 * termLen a + 2000 * termLen c := by
  unfold certSuccMulNeZero
  dsimp only
  refine Nat.le_trans (certEqSubNeqLeft_rwLen_le rfl _ _) ?_
  have he12 := certEqTransApply_rwLen_le (certMulSuccLeftAt a c) (certAddCommAt (.mul a c) c)
  have he1 := certMulSuccLeftAt_rwLen_le a c
  have he1b := certMulSuccLeft_rwLen_lt
  have he2 := certAddCommAt_rwLen_le (.mul a c) c
  have he2b := certAddComm_rwLen_lt
  have hp0 := certAddEqZeroLeftAt_rwLen_le c (.mul a c) h1c
  simp only [nnfLen, termLen] at he12 he1 he2 hp0 ⊢
  omega

attribute [irreducible] certSuccMulNeZero

/-- **Peano Case-Split Theorem on `v7` (`certNatZeroOrSuccV7`):**
    `⊢ ∀ v7, v7 = 0 ∨ ∃ v9, v7 = S(v9)` — proved in 1 `certArithInd` step! -/
def natZeroOrSuccV7Matrix : Form :=
  .or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9))))

def certNatZeroOrSuccV7 :
    CertRW [.all 7 (.or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9)))))] :=
  let pBase : CertRW [.or (.eq .zero .zero) (.ex 9 (.eq .zero (.succ (.var 9))))] :=
    certOrIntroLeft (.eq .zero .zero) (.ex 9 (.eq .zero (.succ (.var 9)))) rfl rfl noShadowSeq_nil
      (certEqRefl .zero)
  let pReflS : CertRW [substNNF 9 (.var 7) (.eq (.succ (.var 7)) (.succ (.var 9)))] :=
    certCast (by simp [substNNF, substTerm]) (certEqRefl (.succ (.var 7)))
  let pExS : CertRW [.ex 9 (.eq (.succ (.var 7)) (.succ (.var 9)))] :=
    ⟨.exNum [] 9 (.eq (.succ (.var 7)) (.succ (.var 9))) (.var 7) rfl pReflS.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_singleton rfl, pReflS.2⟩⟩
  let pStep0 : CertRW [.or (.eq (.succ (.var 7)) .zero) (.ex 9 (.eq (.succ (.var 7)) (.succ (.var 9))))] :=
    certOrIntroRight (.eq (.succ (.var 7)) .zero) (.ex 9 (.eq (.succ (.var 7)) (.succ (.var 9))))
      rfl rfl noShadowSeq_nil pExS
  let pStep : CertRW [dualNNF (nnf natZeroOrSuccV7Matrix .pos),
                      substNNF 7 (.succ (.var 7)) (nnf natZeroOrSuccV7Matrix .pos)] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inr hf) (noShadowSeq_pair rfl rfl) pStep0
  certArithInd 7 natZeroOrSuccV7Matrix rfl (by simp [natZeroOrSuccV7Matrix, allSetVars])
    rfl rfl rfl pBase pStep

theorem certNatZeroOrSuccV7_rwLen_lt : rwLen certNatZeroOrSuccV7.1 < 2 ^ 17 := by
  unfold certNatZeroOrSuccV7
  dsimp only
  refine Nat.lt_of_le_of_lt (certArithInd_rwLen_le 7 natZeroOrSuccV7Matrix rfl
    (by simp [natZeroOrSuccV7Matrix, allSetVars]) rfl rfl rfl _ _) ?_
  have ht0 : rwLen (rwProof_alpha_tautology
      (.or (.eq .zero .zero) (.ex 9 (.eq .zero (.succ (.var 9))))) rfl).1 < 2 ^ 13 := by decide
  have htX : rwLen (rwProof_alpha_tautology
      (.or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9))))) rfl).1 < 2 ^ 13 := by decide
  have htS : rwLen (rwProof_alpha_tautology
      (.or (.eq (.succ (.var 7)) .zero) (.ex 9 (.eq (.succ (.var 7)) (.succ (.var 9))))) rfl).1 < 2 ^ 13 := by decide
  rw [alpha_taut_rwLen_eq (show substNNF 7 .zero (nnf natZeroOrSuccV7Matrix .pos) =
        .or (.eq .zero .zero) (.ex 9 (.eq .zero (.succ (.var 9)))) by rfl) _ rfl]
  rw [alpha_taut_rwLen_eq (show substNNF 7 (.var 7) (nnf natZeroOrSuccV7Matrix .pos) =
        .or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9)))) by rfl) _ rfl]
  rw [alpha_taut_rwLen_eq (show substNNF 7 (.succ (.var 7)) (nnf natZeroOrSuccV7Matrix .pos) =
        .or (.eq (.succ (.var 7)) .zero) (.ex 9 (.eq (.succ (.var 7)) (.succ (.var 9)))) by rfl) _ rfl]
  generalize rwLen (rwProof_alpha_tautology (.or (.eq .zero .zero) (.ex 9 (.eq .zero (.succ (.var 9))))) rfl).1 = nt0 at ht0 ⊢
  generalize rwLen (rwProof_alpha_tautology (.or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9))))) rfl).1 = ntX at htX ⊢
  generalize rwLen (rwProof_alpha_tautology (.or (.eq (.succ (.var 7)) .zero) (.ex 9 (.eq (.succ (.var 7)) (.succ (.var 9))))) rfl).1 = ntS at htS ⊢
  have hBaseEq : @rwLen [substNNF 7 .zero (nnf natZeroOrSuccV7Matrix .pos)]
      (certOrIntroLeft (.eq .zero .zero) (.ex 9 (.eq .zero (.succ (.var 9)))) rfl rfl noShadowSeq_nil (certEqRefl .zero)).1 =
      rwLen (certOrIntroLeft (.eq .zero .zero) (.ex 9 (.eq .zero (.succ (.var 9)))) rfl rfl noShadowSeq_nil (certEqRefl .zero)).1 := rfl
  rw [hBaseEq, certOrIntroLeft_rwLen, certEqRefl_rwLen]
  simp only [certOrIntroRight_rwLen, certWk_rwLen_eq, certCast_rwLen, certEqRefl_rwLen,
    rwLen, strLen_Exists, seqWidth_nil, seqWidth_one, groupWidth_two,
    natZeroOrSuccV7Matrix, nnf, dualNNF, substNNF, substTerm, asciiLen, nnfLen, termLen,
    beq_self_eq_true, show (9 == 7) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp
  omega

attribute [irreducible] certNatZeroOrSuccV7

/-- Certified case-split combinator on `v7`: from `v7 ≠ 0, Γ` and `v7 ≠ S(v9), Γ`
    (with `9 ∉ freeVars Γ`), derive `Γ`. -/
private def certCaseSplitV7 {Γ : List NNFForm} (hΓ : noShadowSeq Γ)
    (h9Γ : ∀ q ∈ Γ, 9 ∉ freeVarsNNF q)
    (pZero : CertRW (.neq (.var 7) .zero :: Γ))
    (pSucc : CertRW (.neq (.var 7) (.succ (.var 9)) :: Γ)) : CertRW Γ :=
  let fBody : NNFForm := .or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9))))
  have hsub7 : substNNF 7 (.var 7) fBody = fBody := substNNF_self 7 fBody
  let pInst : CertRW [fBody] :=
    certCast (congrArg (· :: []) hsub7)
      (certAllNumInstWithTaut (.var 7) rfl (freeForTermNNF_self 7 fBody)
        (rwProof_alpha_tautology fBody rfl) certNatZeroOrSuccV7)
  let pSucc' : CertRW (substNNF 9 (.var 9) (.neq (.var 7) (.succ (.var 9))) :: Γ) :=
    certCast (by simp [substNNF, substTerm]) pSucc
  have h9_f : 9 ∉ freeVarsNNF (.all 9 (.neq (.var 7) (.succ (.var 9)))) := by simp [freeVarsNNF]
  let pAllSucc : CertRW (.all 9 (.neq (.var 7) (.succ (.var 9))) :: Γ) :=
    ⟨.allNum Γ 9 (.neq (.var 7) (.succ (.var 9))) 9 (freeForTermNNF_self 9 _) h9Γ h9_f pSucc'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl hΓ, pSucc'.2⟩⟩
  let pDual : CertRW (dualNNF fBody :: Γ) :=
    certAndIntro rfl rfl hΓ pZero pAllSucc
  let pInstW : CertRW (fBody :: Γ) :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_cons_of rfl hΓ) pInst
  certCut fBody hΓ pInstW pDual

private theorem certCaseSplitV7_rwLen_le {Γ : List NNFForm} (hΓ : noShadowSeq Γ)
    (h9Γ : ∀ q ∈ Γ, 9 ∉ freeVarsNNF q)
    (pZero : CertRW (.neq (.var 7) .zero :: Γ))
    (pSucc : CertRW (.neq (.var 7) (.succ (.var 9)) :: Γ)) :
    rwLen (certCaseSplitV7 hΓ h9Γ pZero pSucc).1 ≤
      2 ^ 18 + 16 * seqWidth Γ + rwLen pZero.1 + rwLen pSucc.1 := by
  unfold certCaseSplitV7
  dsimp only
  have hBase := certNatZeroOrSuccV7_rwLen_lt
  have hTaut : rwLen (rwProof_alpha_tautology
      (.or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9))))) rfl).1 < 2 ^ 13 := by decide
  rw [certCut_rwLen, certWk_rwLen_eq, certCast_rwLen, certAllNumInstWithTaut_rwLen]
  generalize rwLen certNatZeroOrSuccV7.1 = nZ at hBase ⊢
  rw [show @rwLen [dualNNF (substNNF 7 (.var 7) (.or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9)))))),
                    substNNF 7 (.var 7) (.or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9)))))]
        (rwProof_alpha_tautology (.or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9))))) rfl).1 =
      rwLen (rwProof_alpha_tautology (.or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9))))) rfl).1 from rfl]
  generalize rwLen (rwProof_alpha_tautology
      (.or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9))))) rfl).1 = nT at hTaut ⊢
  dsimp only [dualNNF]
  rw [certAndIntro_rwLen]
  have hs1 := seqWidth_cons_le (.or (.eq (.var 7) .zero) (.ex 9 (.eq (.var 7) (.succ (.var 9))))) Γ
  have hs2 := seqWidth_cons_le (.all 9 (.neq (.var 7) (.succ (.var 9)))) Γ
  have hs3 := seqWidth_cons_le (.neq (.var 7) .zero) Γ
  have hs4 := seqWidth_cons_le (.neq (.var 7) (.succ (.var 9))) Γ
  have hs5 := seqWidth_cons_le (.and (.neq (.var 7) .zero) (.all 9 (.neq (.var 7) (.succ (.var 9))))) Γ
  simp only [rwLen, strLen_All, certCast_rwLen, groupWidth_two,
    substNNF, substTerm, beq_self_eq_true, show (9 == 7) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, nnfLen, termLen] at hs1 hs2 hs3 hs4 hs5 ⊢
  omega

/-- **Multiplicative Cancellation in Peano Arithmetic (`certMulCancelRight`):**
    `⊢ ∀ v8 ∀ v6 ∀ v7, (v8 = 0) ∨ (v6 * v8 ≠ v7 * v8 ∨ v6 = v7)`
    (variables `{6, 7, 8}` are disjoint from `{0..5}` for capture-free instantiation). -/
def mulCancelRightBody : Form :=
  .all 7 (.or (.eq (.var 8) .zero)
    (.or (.neg (.eq (.mul (.var 6) (.var 8)) (.mul (.var 7) (.var 8)))) (.eq (.var 6) (.var 7))))

def mulCancelRightForm : NNFForm :=
  .all 8 (.all 6 (.all 7 (.or (.eq (.var 8) .zero)
    (.or (.neq (.mul (.var 6) (.var 8)) (.mul (.var 7) (.var 8))) (.eq (.var 6) (.var 7))))))

theorem mulCancelRightForm_noShadowing : noShadowingNNF [] [] mulCancelRightForm = true := rfl

private theorem h9_v8_nf : 1 ∉ termVars (.var 8) := by simp [termVars]
private theorem h6_v8_nf : 1 ∉ termVars (.var 8) := by simp [termVars]
private theorem h1_m68_nf : 1 ∉ termVars (.mul (.var 6) (.var 8)) := by simp [termVars]
private theorem h2_m68_nf : 2 ∉ termVars (.mul (.var 6) (.var 8)) := by simp [termVars]
private theorem h2_m98_nf : 2 ∉ termVars (.mul (.var 9) (.var 8)) := by simp [termVars]
private theorem hns_eq80 : noShadowingNNF [] [] (.eq (.var 8) .zero) = true := rfl
private theorem hns_eq6898 : noShadowingNNF [] [] (.eq (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8))) = true := rfl

private def certMulCancelBase : CertRW [substNNF 6 .zero (nnf mulCancelRightBody .pos)] :=
  let baseG : List NNFForm := [.eq (.var 8) .zero, .neq (.mul .zero (.var 8)) (.mul (.var 7) (.var 8)), .eq .zero (.var 7)]
  let bZero : CertRW (.neq (.var 7) .zero :: baseG) :=
    certWk (fun f hf => by simp only [baseG, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) (certEqSymm (.var 7) .zero)
  let bSucc : CertRW (.neq (.var 7) (.succ (.var 9)) :: baseG) :=
    let pSMZ : CertRW [.neq (.mul (.succ (.var 9)) (.var 8)) .zero, .eq (.var 8) .zero] :=
      certSuccMulNeZero (.var 9) (.var 8) h9_v8_nf
    let pM0 : CertRW [.eq (.mul .zero (.var 8)) .zero] := certMulZeroLeftAt (.var 8)
    let p1 : CertRW [.neq (.mul (.succ (.var 9)) (.var 8)) (.mul .zero (.var 8)), .eq (.var 8) .zero] :=
      certEqSubNeqRight hns_eq80 (certEqSymmApply pM0) pSMZ
    let p2 : CertRW [.neq (.mul .zero (.var 8)) (.mul (.succ (.var 9)) (.var 8)), .eq (.var 8) .zero] :=
      certCutEq (.mul (.succ (.var 9)) (.var 8)) (.mul .zero (.var 8)) (noShadowSeq_pair rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_triple rfl rfl rfl) (certEqSymm (.mul .zero (.var 8)) (.mul (.succ (.var 9)) (.var 8))))
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_triple rfl rfl rfl) p1)
    let pCong := certMulCongLeft (.var 7) (.succ (.var 9)) (.var 8)
    let pTr := certEqTrans (.mul .zero (.var 8)) (.mul (.var 7) (.var 8)) (.mul (.succ (.var 9)) (.var 8))
    let pCut1 : CertRW [.neq (.var 7) (.succ (.var 9)),
                        .neq (.mul .zero (.var 8)) (.mul (.var 7) (.var 8)),
                        .eq (.mul .zero (.var 8)) (.mul (.succ (.var 9)) (.var 8))] :=
      certCutEq (.mul (.var 7) (.var 8)) (.mul (.succ (.var 9)) (.var 8)) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pCong)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pTr)
    let pCut2 : CertRW [.neq (.var 7) (.succ (.var 9)),
                        .neq (.mul .zero (.var 8)) (.mul (.var 7) (.var 8)),
                        .eq (.var 8) .zero] :=
      certCutEq (.mul .zero (.var 8)) (.mul (.succ (.var 9)) (.var 8)) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pCut1)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p2)
    certWk (fun f hf => by simp only [baseG, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pCut2
  let pBaseBody := certCaseSplitV7 (noShadowSeq_triple rfl rfl rfl)
    (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> simp [freeVarsNNF, termVars])
    bZero bSucc
  certCast (by simp [mulCancelRightBody, nnf, Polarity.flip, substNNF, substTerm, show (7 == 6) = false from rfl])
    (certAllNumIntro 7 rfl (certPackOr3 rfl rfl rfl pBaseBody))

private theorem hideStep {P : Prop} (h : P) : P := h

private theorem certMulCancelBase_rwLen_lt : rwLen certMulCancelBase.1 < 2 ^ 21 := by
  unfold certMulCancelBase
  dsimp only
  rw [certCast_rwLen, certAllNumIntro_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (certPackOr3_rwLen_le _ _ _ _) _) ?_
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left (certCaseSplitV7_rwLen_le _ _ _ _) _) _) ?_
  have hSMZ := certSuccMulNeZero_rwLen_le (.var 9) (.var 8) h9_v8_nf
  have hM0 := certMulZeroLeftAt_rwLen_le (.var 8)
  have hSymM0 := certEqSymmApply_rwLen_le_s (certMulZeroLeftAt (.var 8))
  have hSubR := certEqSubNeqRight_rwLen_le (A := .eq (.var 8) .zero) hns_eq80
    (certEqSymmApply (certMulZeroLeftAt (.var 8)))
    (certSuccMulNeZero (.var 9) (.var 8) h9_v8_nf)
  have hSym70 := certEqSymm_rwLen_le (.var 7) .zero
  have hSym0S := certEqSymm_rwLen_le (.mul .zero (.var 8)) (.mul (.succ (.var 9)) (.var 8))
  have hCong := certMulCongLeft_rwLen_le (.var 7) (.succ (.var 9)) (.var 8)
  have hTr := certEqTrans_rwLen_le (.mul .zero (.var 8)) (.mul (.var 7) (.var 8)) (.mul (.succ (.var 9)) (.var 8))
  simp only [certCutEq_rwLen, certWk_rwLen_eq]
  revert hSMZ hM0 hSymM0 hSubR hSym70 hSym0S hCong hTr
  generalize rwLen (certEqSubNeqRight (A := .eq (.var 8) .zero) hns_eq80
    (certEqSymmApply (certMulZeroLeftAt (.var 8)))
    (certSuccMulNeZero (.var 9) (.var 8) h9_v8_nf)).1 = nSubR
  generalize rwLen (certEqSymmApply (certMulZeroLeftAt (.var 8))).1 = nSymM0
  generalize rwLen (certMulZeroLeftAt (.var 8)).1 = nM0
  generalize rwLen (certSuccMulNeZero (.var 9) (.var 8) h9_v8_nf).1 = nSMZ
  generalize rwLen (certEqSymm (.var 7) .zero).1 = nSym70
  generalize rwLen (certEqSymm (.mul .zero (.var 8)) (.mul (.succ (.var 9)) (.var 8))).1 = nSym0S
  generalize rwLen (certMulCongLeft (.var 7) (.succ (.var 9)) (.var 8)).1 = nCong
  generalize rwLen (certEqTrans (.mul .zero (.var 8)) (.mul (.var 7) (.var 8)) (.mul (.succ (.var 9)) (.var 8))).1 = nTr
  revert nSubR nSymM0 nM0 nSMZ nSym70 nSym0S nCong nTr
  apply hideStep
  intro nSubR nSymM0 nM0 nSMZ nSym70 nSym0S nCong nTr hSMZ hM0 hSymM0 hSubR hSym70 hSym0S hCong hTr
  simp only [seqWidth, groupWidth, nnfLen, termLen,
    List.map, List.length, List.foldl] at hSMZ hM0 hSymM0 hSubR hSym70 hSym0S hCong hTr ⊢
  simp only [← Nat.add_assoc, Nat.reduceAdd]
  omega

attribute [irreducible] certMulCancelBase

private def certMulCancelStepRaw :
    CertRW [dualNNF (nnf mulCancelRightBody .pos), .eq (.var 8) .zero,
            .neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)),
            .eq (.succ (.var 6)) (.var 7)] :=
  let φ0 : NNFForm := nnf mulCancelRightBody .pos
  let ihDual : NNFForm := dualNNF φ0
  let stepG : List NNFForm :=
    [ihDual, .eq (.var 8) .zero, .neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)),
     .eq (.succ (.var 6)) (.var 7)]
  have hStepG : noShadowSeq stepG := noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)
  let sZero : CertRW (.neq (.var 7) .zero :: stepG) :=
    let pSMZ := certSuccMulNeZero (.var 6) (.var 8) h6_v8_nf
    let pM0 := certMulZeroLeftAt (.var 8)
    let p1 := certEqSubNeqRight hns_eq80 (certEqSymmApply pM0) pSMZ
    let pCong := certMulCongLeft (.var 7) .zero (.var 8)
    let pTr := certEqTrans (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)) (.mul .zero (.var 8))
    let pCut1 : CertRW [.neq (.var 7) .zero,
                        .neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)),
                        .eq (.mul (.succ (.var 6)) (.var 8)) (.mul .zero (.var 8))] :=
      certCutEq (.mul (.var 7) (.var 8)) (.mul .zero (.var 8)) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pCong)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pTr)
    let pCut2 : CertRW [.neq (.var 7) .zero,
                        .neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)),
                        .eq (.var 8) .zero] :=
      certCutEq (.mul (.succ (.var 6)) (.var 8)) (.mul .zero (.var 8)) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pCut1)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p1)
    certWk (fun f hf => by simp only [stepG, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl hStepG) pCut2
  let sSucc : CertRW (.neq (.var 7) (.succ (.var 9)) :: stepG) :=
    let eSa := certMulSuccLeftAt (.var 6) (.var 8)
    let eSb := certMulSuccLeftAt (.var 9) (.var 8)
    let pAddCan : CertRW [.neq (.add (.mul (.var 6) (.var 8)) (.var 8)) (.add (.mul (.var 9) (.var 8)) (.var 8)),
                          .eq (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8))] :=
      certAddCancelRightAt (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8)) (.var 8)
        h1_m68_nf h2_m68_nf h2_m98_nf
    let pMul1 : CertRW [.neq (.mul (.succ (.var 6)) (.var 8)) (.add (.mul (.var 9) (.var 8)) (.var 8)),
                        .eq (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8))] :=
      certEqSubNeqLeft hns_eq6898 eSa pAddCan
    let pMul2 : CertRW [.neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.succ (.var 9)) (.var 8)),
                        .eq (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8))] :=
      certEqSubNeqRight hns_eq6898 (certEqSymmApply eSb) pMul1
    let pCongM := certMulCongLeft (.var 7) (.succ (.var 9)) (.var 8)
    let pTrM := certEqTrans (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)) (.mul (.succ (.var 9)) (.var 8))
    let pBridge1 : CertRW [.neq (.var 7) (.succ (.var 9)),
                           .neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)),
                           .eq (.mul (.succ (.var 6)) (.var 8)) (.mul (.succ (.var 9)) (.var 8))] :=
      certCutEq (.mul (.var 7) (.var 8)) (.mul (.succ (.var 9)) (.var 8)) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pCongM)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pTrM)
    let pEqMul : CertRW [.neq (.var 7) (.succ (.var 9)),
                         .neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)),
                         .eq (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8))] :=
      certCutEq (.mul (.succ (.var 6)) (.var 8)) (.mul (.succ (.var 9)) (.var 8)) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pBridge1)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pMul2)
    let pSC := certSuccCong (.var 6) (.var 9)
    let pSym7 := certEqSymm (.var 7) (.succ (.var 9))
    let pTr7 := certEqTrans (.succ (.var 6)) (.succ (.var 9)) (.var 7)
    let pS7_1 : CertRW [.neq (.var 6) (.var 9), .neq (.succ (.var 9)) (.var 7), .eq (.succ (.var 6)) (.var 7)] :=
      certCutEq (.succ (.var 6)) (.succ (.var 9)) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pSC)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pTr7)
    let pEqToGoal : CertRW [.neq (.var 6) (.var 9), .neq (.var 7) (.succ (.var 9)), .eq (.succ (.var 6)) (.var 7)] :=
      certCutEq (.succ (.var 9)) (.var 7) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pSym7)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pS7_1)
    let sideS : List NNFForm :=
      [.neq (.var 7) (.succ (.var 9)), .eq (.var 8) .zero,
       .neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)), .eq (.succ (.var 6)) (.var 7)]
    have hSideS : noShadowSeq sideS := noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)
    let w1 : CertRW (.neq (.var 8) .zero :: sideS) :=
      certWk (fun f hf => by simp only [dualNNF, sideS, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl hSideS) (certLitTaut (.eq (.var 8) .zero) rfl)
    let w2 : CertRW (.eq (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8)) :: sideS) :=
      certWk (fun f hf => by simp only [sideS, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl hSideS) pEqMul
    let w3 : CertRW (.neq (.var 6) (.var 9) :: sideS) :=
      certWk (fun f hf => by simp only [sideS, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl hSideS) pEqToGoal
    let wAnd : CertRW (.and (.neq (.var 8) .zero) (.and (.eq (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8))) (.neq (.var 6) (.var 9))) :: sideS) :=
      certAndIntro rfl rfl hSideS w1 (certAndIntro rfl rfl hSideS w2 w3)
    let ihBody : NNFForm :=
      .and (.neq (.var 8) .zero) (.and (.eq (.mul (.var 6) (.var 8)) (.mul (.var 7) (.var 8))) (.neq (.var 6) (.var 7)))
    let wAnd' : CertRW (substNNF 7 (.var 9) ihBody :: sideS) :=
      certCast (by simp [ihBody, substNNF, substTerm]) wAnd
    let pExIH : CertRW (.ex 7 ihBody :: sideS) :=
      ⟨.exNum sideS 7 ihBody (.var 9) rfl wAnd'.1,
       by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl hSideS, wAnd'.2⟩⟩
    certWk (fun f hf => by simp only [stepG, sideS, ihDual, ihBody, φ0, mulCancelRightBody, nnf, dualNNF, Polarity.flip, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl hStepG) pExIH
  certCaseSplitV7 hStepG
    (fun q hq => by simp only [mulCancelRightBody, nnf, dualNNF, Polarity.flip, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl | rfl <;> simp [freeVarsNNF, termVars])
    sZero sSucc

private theorem certMulCancelStepRaw_rwLen_lt : rwLen certMulCancelStepRaw.1 < 2 ^ 21 + 2 ^ 20 := by
  unfold certMulCancelStepRaw
  dsimp only
  refine Nat.lt_of_le_of_lt (certCaseSplitV7_rwLen_le _ _ _ _) ?_
  have hSMZ6 := certSuccMulNeZero_rwLen_le (.var 6) (.var 8) h6_v8_nf
  have hM0 := certMulZeroLeftAt_rwLen_le (.var 8)
  have hMSa := certMulSuccLeftAt_rwLen_le (.var 6) (.var 8)
  have hMSb := certMulSuccLeftAt_rwLen_le (.var 9) (.var 8)
  have hMSlt := certMulSuccLeft_rwLen_lt
  have hAddCan := certAddCancelRightAt_rwLen_le (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8)) (.var 8)
    h1_m68_nf h2_m68_nf h2_m98_nf
  have hSubL := certEqSubNeqLeft_rwLen_le (A := .eq (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8))) hns_eq6898
    (certMulSuccLeftAt (.var 6) (.var 8))
    (certAddCancelRightAt (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8)) (.var 8)
      h1_m68_nf h2_m68_nf h2_m98_nf)
  have hSubR2 := certEqSubNeqRight_rwLen_le (A := .eq (.var 8) .zero) hns_eq80
    (certEqSymmApply (certMulZeroLeftAt (.var 8)))
    (certSuccMulNeZero (.var 6) (.var 8) h6_v8_nf)
  have hSubR3 := certEqSubNeqRight_rwLen_le (A := .eq (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8))) hns_eq6898
    (certEqSymmApply (certMulSuccLeftAt (.var 9) (.var 8)))
    (certEqSubNeqLeft hns_eq6898 (certMulSuccLeftAt (.var 6) (.var 8))
      (certAddCancelRightAt (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8)) (.var 8)
        h1_m68_nf h2_m68_nf h2_m98_nf))
  have hSymM0 := certEqSymmApply_rwLen_le_s (certMulZeroLeftAt (.var 8))
  have hSymSb := certEqSymmApply_rwLen_le_s (certMulSuccLeftAt (.var 9) (.var 8))
  have hSym79 := certEqSymm_rwLen_le (.var 7) (.succ (.var 9))
  have hCong79 := certMulCongLeft_rwLen_le (.var 7) (.succ (.var 9)) (.var 8)
  have hCong70 := certMulCongLeft_rwLen_le (.var 7) .zero (.var 8)
  have hTr2 := certEqTrans_rwLen_le (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)) (.mul .zero (.var 8))
  have hTr3 := certEqTrans_rwLen_le (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)) (.mul (.succ (.var 9)) (.var 8))
  have hSC := certSuccCong_rwLen_le (.var 6) (.var 9)
  have hTr7 := certEqTrans_rwLen_le (.succ (.var 6)) (.succ (.var 9)) (.var 7)
  have hLit8 := certLitTaut_rwLen_le (.eq (.var 8) .zero) hns_eq80
  simp only [certCutEq_rwLen, certWk_rwLen_eq, certAndIntro_rwLen, certCast_rwLen, rwLen_exNum_eq]
  revert hSMZ6 hM0 hMSa hMSb hMSlt hAddCan hSubL hSubR2 hSubR3 hSymM0 hSymSb hSym79 hCong79 hCong70 hTr2 hTr3 hSC hTr7 hLit8
  generalize rwLen (certEqSubNeqRight (A := .eq (.var 8) .zero) hns_eq80
      (certEqSymmApply (certMulZeroLeftAt (.var 8)))
      (certSuccMulNeZero (.var 6) (.var 8) h6_v8_nf)).1 = nR2
  generalize rwLen (certEqSubNeqRight (A := .eq (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8))) hns_eq6898
      (certEqSymmApply (certMulSuccLeftAt (.var 9) (.var 8)))
      (certEqSubNeqLeft hns_eq6898 (certMulSuccLeftAt (.var 6) (.var 8))
        (certAddCancelRightAt (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8)) (.var 8)
          h1_m68_nf h2_m68_nf h2_m98_nf))).1 = nR3
  generalize rwLen (certEqSubNeqLeft (A := .eq (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8))) hns_eq6898
      (certMulSuccLeftAt (.var 6) (.var 8))
      (certAddCancelRightAt (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8)) (.var 8)
        h1_m68_nf h2_m68_nf h2_m98_nf)).1 = nSubL
  generalize rwLen (certAddCancelRightAt (.mul (.var 6) (.var 8)) (.mul (.var 9) (.var 8)) (.var 8)
        h1_m68_nf h2_m68_nf h2_m98_nf).1 = nAddCan
  generalize rwLen (certEqSymmApply (certMulZeroLeftAt (.var 8))).1 = nSymM0
  generalize rwLen (certEqSymmApply (certMulSuccLeftAt (.var 9) (.var 8))).1 = nSymSb
  generalize rwLen (certMulZeroLeftAt (.var 8)).1 = nM0
  generalize rwLen (certSuccMulNeZero (.var 6) (.var 8) h6_v8_nf).1 = nSMZ6
  generalize rwLen (certMulSuccLeftAt (.var 6) (.var 8)).1 = nMSa
  generalize rwLen (certMulSuccLeftAt (.var 9) (.var 8)).1 = nMSb
  generalize rwLen certMulSuccLeft.1 = nMSlt
  generalize rwLen (certEqSymm (.var 7) (.succ (.var 9))).1 = nS79
  generalize rwLen (certMulCongLeft (.var 7) (.succ (.var 9)) (.var 8)).1 = nC79
  generalize rwLen (certMulCongLeft (.var 7) .zero (.var 8)).1 = nC70
  generalize rwLen (certEqTrans (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)) (.mul .zero (.var 8))).1 = nT2
  generalize rwLen (certEqTrans (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8)) (.mul (.succ (.var 9)) (.var 8))).1 = nT3
  generalize rwLen (certSuccCong (.var 6) (.var 9)).1 = nSC
  generalize rwLen (certEqTrans (.succ (.var 6)) (.succ (.var 9)) (.var 7)).1 = nT7
  generalize rwLen (certLitTaut (.eq (.var 8) .zero) rfl).1 = nL8
  revert nR2 nR3 nSubL nAddCan nSymM0 nSymSb nM0 nSMZ6 nMSa nMSb nMSlt nS79 nC79 nC70 nT2 nT3 nSC nT7 nL8
  apply hideStep
  intro nR2 nR3 nSubL nAddCan nSymM0 nSymSb nM0 nSMZ6 nMSa nMSb nMSlt nS79 nC79 nC70 nT2 nT3 nSC nT7 nL8 hSMZ6 hM0 hMSa hMSb hMSlt hAddCan hSubL hSubR2 hSubR3 hSymM0 hSymSb hSym79 hCong79 hCong70 hTr2 hTr3 hSC hTr7 hLit8
  simp only [seqWidth, groupWidth, mulCancelRightBody, nnf, dualNNF, Polarity.flip,
    nnfLen, termLen, List.map, List.length, List.foldl] at hSMZ6 hM0 hMSa hMSb hAddCan hSubL hSubR2 hSubR3 hSymM0 hSymSb hSym79 hCong79 hCong70 hTr2 hTr3 hSC hTr7 hLit8 ⊢
  simp [← Nat.add_assoc]
  omega

attribute [irreducible] certMulCancelStepRaw

private def certMulCancelStep :
    CertRW [dualNNF (nnf mulCancelRightBody .pos),
            substNNF 6 (.succ (.var 6)) (nnf mulCancelRightBody .pos)] :=
  let φ0 : NNFForm := nnf mulCancelRightBody .pos
  let ihDual : NNFForm := dualNNF φ0
  let fNeM : NNFForm := .neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8))
  let fEq67 : NNFForm := .eq (.succ (.var 6)) (.var 7)
  let pStepPacked : CertRW [substNNF 7 (.var 7) (.or (.eq (.var 8) .zero) (.or fNeM fEq67)), ihDual] :=
    let p0 : CertRW [fNeM, ihDual, .eq (.var 8) .zero, fEq67] :=
      certWk (fun f hf => by simp only [ihDual, φ0, fNeM, fEq67, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) certMulCancelStepRaw
    let p1 : CertRW [.or fNeM fEq67, ihDual, .eq (.var 8) .zero, fEq67] :=
      certOrIntroLeft fNeM fEq67 rfl rfl (noShadowSeq_triple rfl rfl rfl) p0
    let p1' : CertRW [fEq67, ihDual, .eq (.var 8) .zero, .or fNeM fEq67] :=
      certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p1
    let p2 : CertRW [.or fNeM fEq67, ihDual, .eq (.var 8) .zero, .or fNeM fEq67] :=
      certOrIntroRight fNeM fEq67 rfl rfl (noShadowSeq_triple rfl rfl rfl) p1'
    let p3 : CertRW [.eq (.var 8) .zero, .or fNeM fEq67, ihDual] :=
      certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) p2
    let p4 := packOrLeft rfl rfl (noShadowSeq_singleton rfl) p3
    certCast (by simp [fNeM, fEq67, substNNF, substTerm]) p4
  have h7_ihDual : ∀ q ∈ [ihDual], 7 ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq
    simp [ihDual, φ0, mulCancelRightBody, nnf, dualNNF, Polarity.flip, freeVarsNNF]
  have h7_f : 7 ∉ freeVarsNNF (.all 7 (.or (.eq (.var 8) .zero) (.or fNeM fEq67))) := by simp [freeVarsNNF]
  let pStepAll7 : CertRW [substNNF 6 (.succ (.var 6)) φ0, ihDual] :=
    certCast (by simp [φ0, mulCancelRightBody, fNeM, fEq67, nnf, Polarity.flip, substNNF, substTerm, show (7 == 6) = false from rfl])
      ⟨.allNum [ihDual] 7 (.or (.eq (.var 8) .zero) (.or fNeM fEq67)) 7 (freeForTermNNF_self 7 _) h7_ihDual h7_f pStepPacked.1,
       by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pStepPacked.2⟩⟩
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pStepAll7

private theorem certMulCancelStep_rwLen_lt : rwLen certMulCancelStep.1 < 2 ^ 22 := by
  unfold certMulCancelStep
  dsimp only
  have hRaw := certMulCancelStepRaw_rwLen_lt
  rw [certWk_rwLen_eq, certCast_rwLen]
  simp only [rwLen_allNum_eq, certCast_rwLen, packOrLeft_rwLen, certWk_rwLen_eq,
    certOrIntroRight_rwLen, certOrIntroLeft_rwLen]
  revert hRaw
  generalize rwLen certMulCancelStepRaw.1 = nRaw
  revert nRaw
  apply hideStep
  intro nRaw hRaw
  simp only [seqWidth, groupWidth, mulCancelRightBody, nnf, dualNNF, Polarity.flip,
    nnfLen, termLen, List.map, List.length, List.foldl]
  simp [← Nat.add_assoc]
  omega

attribute [irreducible] certMulCancelStep

private theorem h_mcr_arith : isArithmetic mulCancelRightBody = true := rfl
private theorem h_mcr_0fresh : 0 ∉ allSetVars mulCancelRightBody := by simp [mulCancelRightBody, allSetVars]
private theorem h_mcr_ns : noShadowingNNF [] [] (.all 6 (nnf mulCancelRightBody .pos)) = true := rfl
private theorem h_mcr_f0 : freeForTermNNF 6 .zero (nnf mulCancelRightBody .pos) = true := rfl
private theorem h_mcr_fS : freeForTermNNF 6 (.succ (.var 6)) (nnf mulCancelRightBody .pos) = true := rfl
private theorem h_mcr_free8 : noShadowingNNF [] [] (.all 8 (.all 6 (nnf mulCancelRightBody .pos))) = true := rfl

def certMulCancelRight : CertRW [mulCancelRightForm] :=
  let pAll6 : CertRW [.all 6 (nnf mulCancelRightBody .pos)] :=
    certArithInd 6 mulCancelRightBody h_mcr_arith h_mcr_0fresh
      h_mcr_ns h_mcr_f0 h_mcr_fS certMulCancelBase certMulCancelStep
  certAllNumIntro 8 h_mcr_free8 pAll6

theorem certMulCancelRight_rwLen_lt : rwLen certMulCancelRight.1 < 2 ^ 23 := by
  have h1 : rwLen certMulCancelRight.1 =
      14 + 8 + 2 * nnfLen (.all 8 (.all 6 (nnf mulCancelRightBody .pos))) +
        rwLen (certArithInd 6 mulCancelRightBody h_mcr_arith h_mcr_0fresh
          h_mcr_ns h_mcr_f0 h_mcr_fS certMulCancelBase certMulCancelStep).1 :=
    certAllNumIntro_rwLen 8 h_mcr_free8 _
  rw [h1]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (certArithInd_rwLen_le 6 mulCancelRightBody
    h_mcr_arith h_mcr_0fresh h_mcr_ns h_mcr_f0 h_mcr_fS certMulCancelBase certMulCancelStep) _) ?_
  have hBase := certMulCancelBase_rwLen_lt
  have hStep := certMulCancelStep_rwLen_lt
  revert hBase hStep
  generalize rwLen certMulCancelBase.1 = nBase
  generalize rwLen certMulCancelStep.1 = nStep
  revert nBase nStep
  apply hideStep
  intro nBase nStep hBase hStep
  have ht0 : rwLen (rwProof_alpha_tautology
      (.all 7 (.or (.eq (.var 8) .zero) (.or (.neq (.mul .zero (.var 8)) (.mul (.var 7) (.var 8))) (.eq .zero (.var 7))))) rfl).1 < 2 ^ 15 := by decide
  have htX : rwLen (rwProof_alpha_tautology
      (.all 7 (.or (.eq (.var 8) .zero) (.or (.neq (.mul (.var 6) (.var 8)) (.mul (.var 7) (.var 8))) (.eq (.var 6) (.var 7))))) rfl).1 < 2 ^ 15 := by decide
  have htS : rwLen (rwProof_alpha_tautology
      (.all 7 (.or (.eq (.var 8) .zero) (.or (.neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8))) (.eq (.succ (.var 6)) (.var 7))))) rfl).1 < 2 ^ 15 := by decide
  rw [alpha_taut_rwLen_eq (show substNNF 6 .zero (nnf mulCancelRightBody .pos) =
        .all 7 (.or (.eq (.var 8) .zero) (.or (.neq (.mul .zero (.var 8)) (.mul (.var 7) (.var 8))) (.eq .zero (.var 7)))) by rfl) _ rfl]
  rw [alpha_taut_rwLen_eq (show substNNF 6 (.var 6) (nnf mulCancelRightBody .pos) =
        .all 7 (.or (.eq (.var 8) .zero) (.or (.neq (.mul (.var 6) (.var 8)) (.mul (.var 7) (.var 8))) (.eq (.var 6) (.var 7)))) by rfl) _ rfl]
  rw [alpha_taut_rwLen_eq (show substNNF 6 (.succ (.var 6)) (nnf mulCancelRightBody .pos) =
        .all 7 (.or (.eq (.var 8) .zero) (.or (.neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8))) (.eq (.succ (.var 6)) (.var 7)))) by rfl) _ rfl]
  revert ht0 htX htS
  generalize rwLen (rwProof_alpha_tautology
      (.all 7 (.or (.eq (.var 8) .zero) (.or (.neq (.mul .zero (.var 8)) (.mul (.var 7) (.var 8))) (.eq .zero (.var 7))))) rfl).1 = nt0
  generalize rwLen (rwProof_alpha_tautology
      (.all 7 (.or (.eq (.var 8) .zero) (.or (.neq (.mul (.var 6) (.var 8)) (.mul (.var 7) (.var 8))) (.eq (.var 6) (.var 7))))) rfl).1 = ntX
  generalize rwLen (rwProof_alpha_tautology
      (.all 7 (.or (.eq (.var 8) .zero) (.or (.neq (.mul (.succ (.var 6)) (.var 8)) (.mul (.var 7) (.var 8))) (.eq (.succ (.var 6)) (.var 7))))) rfl).1 = ntS
  revert nt0 ntX ntS
  apply hideStep
  intro nt0 ntX ntS ht0 htX htS
  simp only [mulCancelRightBody, nnf, dualNNF, Polarity.flip, substNNF, substTerm,
    asciiLen, nnfLen, termLen, beq_self_eq_true, show (7 == 6) = false from rfl,
    show (8 == 6) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Nat.reduceAdd, Nat.reduceMul]
  omega

attribute [irreducible] certMulCancelRight

/-- Helper: instantiate `certMulCancelRight` at ANY terms `(c, a, b)` whose variables are
    disjoint from `{6, 7}` (in particular, ANY terms over `{0..5}`!). -/
def certMulCancelRightAt (c a b : Term)
    (h6c : 6 ∉ termVars c) (h7c : 7 ∉ termVars c) (h7a : 7 ∉ termVars a) :
    CertRW [.eq c .zero, .neq (.mul a c) (.mul b c), .eq a b] :=
  let f7 : NNFForm := .all 7 (.or (.eq (.var 8) .zero) (.or (.neq (.mul (.var 6) (.var 8)) (.mul (.var 7) (.var 8))) (.eq (.var 6) (.var 7))))
  let f6 : NNFForm := .all 6 f7
  have hfree8 : freeForTermNNF 8 c f6 = true := by simp [f6, f7, freeForTermNNF, h6c, h7c]
  have heq8 : substNNF 8 c f6 =
      .all 6 (.all 7 (.or (.eq c .zero) (.or (.neq (.mul (.var 6) c) (.mul (.var 7) c)) (.eq (.var 6) (.var 7))))) := by
    simp [f6, f7, substNNF, substTerm]
  let taut8 := certCast (by rw [heq8]) (rwProof_alpha_tautology _ rfl)
  let p1 : CertRW [.all 6 (.all 7 (.or (.eq c .zero) (.or (.neq (.mul (.var 6) c) (.mul (.var 7) c)) (.eq (.var 6) (.var 7)))))] :=
    certCast (congrArg (· :: []) heq8)
      (certAllNumInstWithTaut c rfl hfree8 taut8 certMulCancelRight)
  have hfree6 : freeForTermNNF 6 a
      (.all 7 (.or (.eq c .zero) (.or (.neq (.mul (.var 6) c) (.mul (.var 7) c)) (.eq (.var 6) (.var 7))))) = true := by
    simp [freeForTermNNF, h7a]
  have h6c_sub : substTerm 6 a c = c := substTerm_of_not_mem h6c
  have heq6 : substNNF 6 a
      (.all 7 (.or (.eq c .zero) (.or (.neq (.mul (.var 6) c) (.mul (.var 7) c)) (.eq (.var 6) (.var 7))))) =
      .all 7 (.or (.eq c .zero) (.or (.neq (.mul a c) (.mul (.var 7) c)) (.eq a (.var 7)))) := by
    simp [substNNF, substTerm, h6c_sub]
  let taut6 := certCast (by rw [heq6]) (rwProof_alpha_tautology _ rfl)
  let p2 : CertRW [.all 7 (.or (.eq c .zero) (.or (.neq (.mul a c) (.mul (.var 7) c)) (.eq a (.var 7))))] :=
    certCast (congrArg (· :: []) heq6)
      (certAllNumInstWithTaut a rfl hfree6 taut6 p1)
  have h7c_sub : substTerm 7 b c = c := substTerm_of_not_mem h7c
  have h7a_sub : substTerm 7 b a = a := substTerm_of_not_mem h7a
  have heq7 : substNNF 7 b (.or (.eq c .zero) (.or (.neq (.mul a c) (.mul (.var 7) c)) (.eq a (.var 7)))) =
      .or (.eq c .zero) (.or (.neq (.mul a c) (.mul b c)) (.eq a b)) := by
    simp [substNNF, substTerm, h7c_sub, h7a_sub]
  let taut7 := certCast (by rw [heq7]) (rwProof_alpha_tautology _ rfl)
  let p3 : CertRW [.or (.eq c .zero) (.or (.neq (.mul a c) (.mul b c)) (.eq a b))] :=
    certCast (congrArg (· :: []) heq7)
      (certAllNumInstWithTaut b rfl rfl taut7 p2)
  certUnpackOr3 rfl rfl rfl (certLitTaut _ rfl) (certLitTaut _ rfl) (certLitTaut _ rfl) p3

theorem certMulCancelRightAt_rwLen_le (c a b : Term)
    (h6c : 6 ∉ termVars c) (h7c : 7 ∉ termVars c) (h7a : 7 ∉ termVars a) :
    let f8 := NNFForm.all 6 (.all 7 (.or (.eq c .zero)
      (.or (.neq (.mul (.var 6) c) (.mul (.var 7) c)) (.eq (.var 6) (.var 7)))))
    let f6 := NNFForm.all 7 (.or (.eq c .zero) (.or (.neq (.mul a c) (.mul (.var 7) c)) (.eq a (.var 7))))
    let f7 := NNFForm.or (.eq c .zero) (.or (.neq (.mul a c) (.mul b c)) (.eq a b))
    rwLen (certMulCancelRightAt c a b h6c h7c h7a).1 ≤
      2 ^ 23 + 2000 + 200 * termLen c + 200 * termLen a + 200 * termLen b +
      rwLen (rwProof_alpha_tautology f8 rfl).1 +
      rwLen (rwProof_alpha_tautology f6 rfl).1 +
      rwLen (rwProof_alpha_tautology f7 rfl).1 := by
  intro f8 f6 f7
  unfold certMulCancelRightAt
  dsimp only
  have hBase : @rwLen [.all 8 (.all 6 (.all 7 (.or (.eq (.var 8) .zero)
      (.or (.neq (.mul (.var 6) (.var 8)) (.mul (.var 7) (.var 8))) (.eq (.var 6) (.var 7))))))]
      certMulCancelRight.1 < 2 ^ 23 := certMulCancelRight_rwLen_lt
  refine Nat.le_trans (certUnpackOr3_rwLen_le rfl rfl rfl _ _ _ _) ?_
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen, certCast_rwLen, certCast_rwLen,
    certAllNumInstWithTaut_rwLen, certCast_rwLen, certCast_rwLen,
    certAllNumInstWithTaut_rwLen, certCast_rwLen]
  have hL1 := certLitTaut_rwLen_le (.eq c .zero) rfl
  have hL2 := certLitTaut_rwLen_le (.neq (.mul a c) (.mul b c)) rfl
  have hL3 := certLitTaut_rwLen_le (.eq a b) rfl
  have h6c_sub : substTerm 6 a c = c := substTerm_of_not_mem h6c
  have h7c_sub : substTerm 7 b c = c := substTerm_of_not_mem h7c
  have h7a_sub : substTerm 7 b a = a := substTerm_of_not_mem h7a
  have hsub8 : substNNF 8 c (.all 6 (.all 7 (.or (.eq (.var 8) .zero)
      (.or (.neq (.mul (.var 6) (.var 8)) (.mul (.var 7) (.var 8))) (.eq (.var 6) (.var 7)))))) = f8 := by
    simp [f8, substNNF, substTerm]
  have hsub6 : substNNF 6 a (.all 7 (.or (.eq c .zero)
      (.or (.neq (.mul (.var 6) c) (.mul (.var 7) c)) (.eq (.var 6) (.var 7))))) = f6 := by
    simp [f6, substNNF, substTerm, h6c_sub]
  have hsub7 : substNNF 7 b (.or (.eq c .zero) (.or (.neq (.mul a c) (.mul (.var 7) c)) (.eq a (.var 7)))) = f7 := by
    simp [f7, substNNF, substTerm, h7c_sub, h7a_sub]
  generalize rwLen (rwProof_alpha_tautology f8 rfl).1 = nT8
  generalize rwLen (rwProof_alpha_tautology f6 rfl).1 = nT6
  generalize rwLen (rwProof_alpha_tautology f7 rfl).1 = nT7
  simp only [hsub8, hsub6, hsub7]
  simp only [f8, f6, f7, dualNNF, nnfLen, termLen] at hL1 hL2 hL3 ⊢
  omega

attribute [irreducible] certMulCancelRightAt

/-- Helper: pure algebraic cross-cancellation in `CertRW`!
    From `u * a = v * b` and `u * c = v * d`, derives `(a * d) * u = (c * b) * u`! -/
def certCrossCancel (u v a b c d : Term) :
    CertRW [.neq (.mul u a) (.mul v b), .neq (.mul u c) (.mul v d),
            .eq (.mul (.mul a d) u) (.mul (.mul c b) u)] :=
  -- Step 1: `(a*d)*u = (u*a)*d`
  let rL : CertRW [.eq (.mul (.mul a d) u) (.mul (.mul u a) d)] :=
    certEqTransApply (certMulCommAt (.mul a d) u) (certEqSymmApply (certMulAssocAt u a d))
  -- Step 2: `(v*b)*d = (v*d)*b`
  let mid : CertRW [.eq (.mul (.mul v b) d) (.mul (.mul v d) b)] :=
    certEqTransApply (certMulAssocAt v b d)
      (certEqTransApply (certMulCongRightApply v (certMulCommAt b d))
        (certEqSymmApply (certMulAssocAt v d b)))
  -- Step 3: `(u*c)*b = (c*b)*u`
  let rR : CertRW [.eq (.mul (.mul u c) b) (.mul (.mul c b) u)] :=
    certEqTransApply (certMulAssocAt u c b) (certMulCommAt u (.mul c b))
  -- Step 4: `(u*a ≠ v*b) → (u*a)*d = (v*b)*d` → `(a*d)*u = (v*d)*b`
  let c1 : CertRW [.neq (.mul u a) (.mul v b), .eq (.mul (.mul u a) d) (.mul (.mul v b) d)] :=
    certMulCongLeft (.mul u a) (.mul v b) d
  let tr1 := certEqTrans (.mul (.mul a d) u) (.mul (.mul u a) d) (.mul (.mul v b) d)
  let p1 : CertRW [.neq (.mul u a) (.mul v b), .eq (.mul (.mul a d) u) (.mul (.mul v b) d)] :=
    certCutEq (.mul (.mul u a) d) (.mul (.mul v b) d) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp) (noShadowSeq_triple rfl rfl rfl) c1)
      (certCutEq (.mul (.mul a d) u) (.mul (.mul u a) d) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) rL)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) tr1))
  let tr2 := certEqTrans (.mul (.mul a d) u) (.mul (.mul v b) d) (.mul (.mul v d) b)
  let p2 : CertRW [.neq (.mul u a) (.mul v b), .eq (.mul (.mul a d) u) (.mul (.mul v d) b)] :=
    certCutEq (.mul (.mul a d) u) (.mul (.mul v b) d) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp) (noShadowSeq_triple rfl rfl rfl) p1)
      (certCutEq (.mul (.mul v b) d) (.mul (.mul v d) b) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) mid)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) tr2))
  let c2a : CertRW [.neq (.mul u c) (.mul v d), .eq (.mul v d) (.mul u c)] :=
    certEqSymm (.mul u c) (.mul v d)
  let c2b : CertRW [.neq (.mul v d) (.mul u c), .eq (.mul (.mul v d) b) (.mul (.mul u c) b)] :=
    certMulCongLeft (.mul v d) (.mul u c) b
  let c2 : CertRW [.neq (.mul u c) (.mul v d), .eq (.mul (.mul v d) b) (.mul (.mul u c) b)] :=
    certCutEq (.mul v d) (.mul u c) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp) (noShadowSeq_triple rfl rfl rfl) c2a)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp) (noShadowSeq_triple rfl rfl rfl) c2b)
  let tr3 := certEqTrans (.mul (.mul v d) b) (.mul (.mul u c) b) (.mul (.mul c b) u)
  let p3 : CertRW [.neq (.mul u c) (.mul v d), .eq (.mul (.mul v d) b) (.mul (.mul c b) u)] :=
    certCutEq (.mul (.mul v d) b) (.mul (.mul u c) b) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp) (noShadowSeq_triple rfl rfl rfl) c2)
      (certCutEq (.mul (.mul u c) b) (.mul (.mul c b) u) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) rR)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) tr3))
  let tr4 := certEqTrans (.mul (.mul a d) u) (.mul (.mul v d) b) (.mul (.mul c b) u)
  let p4 : CertRW [.neq (.mul u a) (.mul v b), .neq (.mul (.mul v d) b) (.mul (.mul c b) u),
                   .eq (.mul (.mul a d) u) (.mul (.mul c b) u)] :=
    certCutEq (.mul (.mul a d) u) (.mul (.mul v d) b) (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p2)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) tr4)
  certCutEq (.mul (.mul v d) b) (.mul (.mul c b) u) (noShadowSeq_triple rfl rfl rfl)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p3)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p4)

theorem certCrossCancel_rwLen_le (u v a b c d : Term) :
    rwLen (certCrossCancel u v a b c d).1 ≤
      6000000 + 8000 * (termLen u + termLen v + termLen a + termLen b + termLen c + termLen d) := by
  unfold certCrossCancel
  dsimp only
  have hmAssoc := certMulAssoc_rwLen_lt
  have hmComm := certMulComm_rwLen_lt
  have hComm1 := certMulCommAt_rwLen_le (.mul a d) u
  have hAssoc1 := certMulAssocAt_rwLen_le u a d
  have hSym1 := certEqSymmApply_rwLen_le_s (certMulAssocAt u a d)
  have hrL := certEqTransApply_rwLen_le (certMulCommAt (.mul a d) u) (certEqSymmApply (certMulAssocAt u a d))
  have hAssoc2 := certMulAssocAt_rwLen_le v b d
  have hComm2 := certMulCommAt_rwLen_le b d
  have hCongR := certMulCongRightApply_rwLen_le v (certMulCommAt b d)
  have hAssoc3 := certMulAssocAt_rwLen_le v d b
  have hSym3 := certEqSymmApply_rwLen_le_s (certMulAssocAt v d b)
  have hMid1 := certEqTransApply_rwLen_le (certMulCongRightApply v (certMulCommAt b d)) (certEqSymmApply (certMulAssocAt v d b))
  have hMid := certEqTransApply_rwLen_le (certMulAssocAt v b d)
    (certEqTransApply (certMulCongRightApply v (certMulCommAt b d)) (certEqSymmApply (certMulAssocAt v d b)))
  have hAssoc4 := certMulAssocAt_rwLen_le u c b
  have hComm3 := certMulCommAt_rwLen_le u (.mul c b)
  have hrR := certEqTransApply_rwLen_le (certMulAssocAt u c b) (certMulCommAt u (.mul c b))
  have hrL' : rwLen (certEqTransApply (certMulCommAt (.mul a d) u) (certEqSymmApply (certMulAssocAt u a d))).1 ≤
      1700000 + 2000 * (termLen u + termLen a + termLen d) := by
    simp only [termLen] at hComm1 hAssoc1 hSym1 hrL; omega
  have hMid' : rwLen (certEqTransApply (certMulAssocAt v b d)
      (certEqTransApply (certMulCongRightApply v (certMulCommAt b d)) (certEqSymmApply (certMulAssocAt v d b)))).1 ≤
      2200000 + 3000 * (termLen v + termLen b + termLen d) := by
    simp only [termLen] at hAssoc2 hComm2 hCongR hAssoc3 hSym3 hMid1 hMid; omega
  have hrR' : rwLen (certEqTransApply (certMulAssocAt u c b) (certMulCommAt u (.mul c b))).1 ≤
      1700000 + 2000 * (termLen u + termLen c + termLen b) := by
    simp only [termLen] at hAssoc4 hComm3 hrR; omega
  generalize certEqTransApply (certMulCommAt (.mul a d) u) (certEqSymmApply (certMulAssocAt u a d)) = pRL_abs at hrL' ⊢
  generalize certEqTransApply (certMulAssocAt v b d)
      (certEqTransApply (certMulCongRightApply v (certMulCommAt b d)) (certEqSymmApply (certMulAssocAt v d b))) = pMid_abs at hMid' ⊢
  generalize certEqTransApply (certMulAssocAt u c b) (certMulCommAt u (.mul c b)) = pRR_abs at hrR' ⊢
  have hc1 := certMulCongLeft_rwLen_le (.mul u a) (.mul v b) d
  have htr1 := certEqTrans_rwLen_le (.mul (.mul a d) u) (.mul (.mul u a) d) (.mul (.mul v b) d)
  have htr2 := certEqTrans_rwLen_le (.mul (.mul a d) u) (.mul (.mul v b) d) (.mul (.mul v d) b)
  have hc2a := certEqSymm_rwLen_le (.mul u c) (.mul v d)
  have hc2b := certMulCongLeft_rwLen_le (.mul v d) (.mul u c) b
  have htr3 := certEqTrans_rwLen_le (.mul (.mul v d) b) (.mul (.mul u c) b) (.mul (.mul c b) u)
  have htr4 := certEqTrans_rwLen_le (.mul (.mul a d) u) (.mul (.mul v d) b) (.mul (.mul c b) u)
  simp only [certCutEq_rwLen, certWk_rwLen_eq, seqWidth, groupWidth, nnfLen, termLen, List.map, List.length, List.foldl] at hc1 htr1 htr2 hc2a hc2b htr3 htr4 ⊢
  omega

attribute [irreducible] certCrossCancel

private theorem h6_v0 : 6 ∉ termVars (.var 0) := by decide
private theorem h7_v0 : 7 ∉ termVars (.var 0) := by decide
private theorem h7_p25 : 7 ∉ termVars (.mul (.var 2) (.var 5)) := by decide
private theorem h6_v1 : 6 ∉ termVars (.var 1) := by decide
private theorem h7_v1 : 7 ∉ termVars (.var 1) := by decide
private theorem h7_p34 : 7 ∉ termVars (.mul (.var 3) (.var 4)) := by decide

private def certCramerBranchX :
    CertRW [.eq (.var 0) .zero, .neq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)),
            .neq (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)),
            .eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))] :=
  let pCrossX := certCrossCancel (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  let pCanX := certMulCancelRightAt (.var 0) (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))
    h6_v0 h7_v0 h7_p25
  certCutEq (.mul (.mul (.var 2) (.var 5)) (.var 0)) (.mul (.mul (.var 4) (.var 3)) (.var 0))
    (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pCrossX)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pCanX)

private theorem certCramerBranchX_rwLen_lt : rwLen certCramerBranchX.1 < 15000000 := by
  unfold certCramerBranchX
  dsimp only
  have hCrossX := certCrossCancel_rwLen_le (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
  have hCanX := certMulCancelRightAt_rwLen_le (.var 0) (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))
    h6_v0 h7_v0 h7_p25
  have htX8 : rwLen (rwProof_alpha_tautology (.all 6 (.all 7 (.or (.eq (.var 0) .zero)
      (.or (.neq (.mul (.var 6) (.var 0)) (.mul (.var 7) (.var 0))) (.eq (.var 6) (.var 7)))))) rfl).1 < 2 ^ 15 := by decide
  have htX6 : rwLen (rwProof_alpha_tautology (.all 7 (.or (.eq (.var 0) .zero)
      (.or (.neq (.mul (.mul (.var 2) (.var 5)) (.var 0)) (.mul (.var 7) (.var 0)))
           (.eq (.mul (.var 2) (.var 5)) (.var 7))))) rfl).1 < 2 ^ 15 := by decide
  have htX7 : rwLen (rwProof_alpha_tautology (.or (.eq (.var 0) .zero)
      (.or (.neq (.mul (.mul (.var 2) (.var 5)) (.var 0)) (.mul (.mul (.var 4) (.var 3)) (.var 0)))
           (.eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))))) rfl).1 < 2 ^ 15 := by decide
  simp only [certCutEq_rwLen, certWk_rwLen_eq]
  revert hCrossX hCanX
  generalize rwLen (certCrossCancel (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).1 = nCrossX
  generalize rwLen (certMulCancelRightAt (.var 0) (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3)) h6_v0 h7_v0 h7_p25).1 = nCanX
  revert nCrossX nCanX
  apply hideStep
  intro nCrossX nCanX hCrossX hCanX
  simp only [seqWidth, groupWidth, nnfLen, termLen,
    List.map, List.length, List.foldl] at hCrossX hCanX ⊢
  omega

attribute [irreducible] certCramerBranchX

private def certCramerFlipDet :
    CertRW [.neq (.mul (.var 3) (.var 4)) (.mul (.var 5) (.var 2)),
            .eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))] :=
  let e1 := certMulCommAt (.var 2) (.var 5)
  let e2 := certEqSymm (.mul (.var 3) (.var 4)) (.mul (.var 5) (.var 2))
  let e3 := certMulCommAt (.var 3) (.var 4)
  let t1 := certEqTrans (.mul (.var 2) (.var 5)) (.mul (.var 5) (.var 2)) (.mul (.var 3) (.var 4))
  let p12 : CertRW [.neq (.mul (.var 3) (.var 4)) (.mul (.var 5) (.var 2)),
                    .eq (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))] :=
    certCutEq (.mul (.var 5) (.var 2)) (.mul (.var 3) (.var 4)) (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp) (noShadowSeq_triple rfl rfl rfl) e2)
      (certCutEq (.mul (.var 2) (.var 5)) (.mul (.var 5) (.var 2)) (noShadowSeq_triple rfl rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) e1)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) t1))
  let t2 := certEqTrans (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)) (.mul (.var 4) (.var 3))
  certCutEq (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)) (noShadowSeq_pair rfl rfl)
    (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp) (noShadowSeq_triple rfl rfl rfl) p12)
    (certCutEq (.mul (.var 3) (.var 4)) (.mul (.var 4) (.var 3)) (noShadowSeq_triple rfl rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) e3)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) t2))

private theorem certCramerFlipDet_rwLen_lt : rwLen certCramerFlipDet.1 < 2500000 := by
  unfold certCramerFlipDet
  dsimp only
  have hmComm := certMulComm_rwLen_lt
  have hC1 := certMulCommAt_rwLen_le (.var 2) (.var 5)
  have hC3 := certMulCommAt_rwLen_le (.var 3) (.var 4)
  have hS3 := certEqSymm_rwLen_le (.mul (.var 3) (.var 4)) (.mul (.var 5) (.var 2))
  have hT1 := certEqTrans_rwLen_le (.mul (.var 2) (.var 5)) (.mul (.var 5) (.var 2)) (.mul (.var 3) (.var 4))
  have hT2 := certEqTrans_rwLen_le (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)) (.mul (.var 4) (.var 3))
  simp only [certCutEq_rwLen, certWk_rwLen_eq]
  revert hmComm hC1 hC3 hS3 hT1 hT2
  generalize rwLen (certMulCommAt (.var 2) (.var 5)).1 = nC1
  generalize rwLen (certMulCommAt (.var 3) (.var 4)).1 = nC3
  generalize rwLen (certEqSymm (.mul (.var 3) (.var 4)) (.mul (.var 5) (.var 2))).1 = nS3
  generalize rwLen (certEqTrans (.mul (.var 2) (.var 5)) (.mul (.var 5) (.var 2)) (.mul (.var 3) (.var 4))).1 = nT1
  generalize rwLen (certEqTrans (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)) (.mul (.var 4) (.var 3))).1 = nT2
  generalize rwLen certMulComm.1 = nmComm
  revert nC1 nC3 nS3 nT1 nT2 nmComm
  apply hideStep
  intro nC1 nC3 nS3 nT1 nT2 nmComm hmComm hC1 hC3 hS3 hT1 hT2
  simp only [seqWidth, groupWidth, nnfLen, termLen,
    List.map, List.length, List.foldl] at hC1 hC3 hS3 hT1 hT2 ⊢
  omega

attribute [irreducible] certCramerFlipDet

private def certCramerBranchY :
    CertRW [.eq (.var 1) .zero, .neq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)),
            .neq (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)),
            .eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))] :=
  let hx : Term := .var 0
  let hy : Term := .var 1
  let px : Term := .var 2
  let py : Term := .var 3
  let qx : Term := .var 4
  let qy : Term := .var 5
  let pCrossY := certCrossCancel hy hx py px qy qx
  let pCanY := certMulCancelRightAt hy (.mul py qx) (.mul qy px) h6_v1 h7_v1 h7_p34
  let pYraw : CertRW [.eq hy .zero, .neq (.mul hy py) (.mul hx px),
                      .neq (.mul hy qy) (.mul hx qx), .eq (.mul py qx) (.mul qy px)] :=
    certCutEq (.mul (.mul py qx) hy) (.mul (.mul qy px) hy) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pCrossY)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pCanY)
  let pY1 : CertRW [.eq hy .zero, .neq (.mul hx px) (.mul hy py),
                    .neq (.mul hy qy) (.mul hx qx), .eq (.mul py qx) (.mul qy px)] :=
    certCutEq (.mul hy py) (.mul hx px) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)))
        (certEqSymm (.mul hx px) (.mul hy py)))
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pYraw)
  let pY2 : CertRW [.eq hy .zero, .neq (.mul hx px) (.mul hy py),
                    .neq (.mul hx qx) (.mul hy qy), .eq (.mul py qx) (.mul qy px)] :=
    certCutEq (.mul hy qy) (.mul hx qx) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)))
        (certEqSymm (.mul hx qx) (.mul hy qy)))
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pY1)
  certCutEq (.mul py qx) (.mul qy px) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
    (certWk (fun f hf => by simp only [hx, hy, px, py, qx, qy, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pY2)
    (certWk (fun f hf => by simp only [px, py, qx, qy, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) certCramerFlipDet)

private theorem certCramerBranchY_rwLen_lt : rwLen certCramerBranchY.1 < 18000000 := by
  unfold certCramerBranchY
  dsimp only
  have hCrossY := certCrossCancel_rwLen_le (.var 1) (.var 0) (.var 3) (.var 2) (.var 5) (.var 4)
  have hCanY := certMulCancelRightAt_rwLen_le (.var 1) (.mul (.var 3) (.var 4)) (.mul (.var 5) (.var 2))
    h6_v1 h7_v1 h7_p34
  have htY8 : rwLen (rwProof_alpha_tautology (.all 6 (.all 7 (.or (.eq (.var 1) .zero)
      (.or (.neq (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 1))) (.eq (.var 6) (.var 7)))))) rfl).1 < 2 ^ 15 := by decide
  have htY6 : rwLen (rwProof_alpha_tautology (.all 7 (.or (.eq (.var 1) .zero)
      (.or (.neq (.mul (.mul (.var 3) (.var 4)) (.var 1)) (.mul (.var 7) (.var 1)))
           (.eq (.mul (.var 3) (.var 4)) (.var 7))))) rfl).1 < 2 ^ 15 := by decide
  have htY7 : rwLen (rwProof_alpha_tautology (.or (.eq (.var 1) .zero)
      (.or (.neq (.mul (.mul (.var 3) (.var 4)) (.var 1)) (.mul (.mul (.var 5) (.var 2)) (.var 1)))
           (.eq (.mul (.var 3) (.var 4)) (.mul (.var 5) (.var 2))))) rfl).1 < 2 ^ 15 := by decide
  have hFlip := certCramerFlipDet_rwLen_lt
  have hS1 := certEqSymm_rwLen_le (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))
  have hS2 := certEqSymm_rwLen_le (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))
  simp only [certCutEq_rwLen, certWk_rwLen_eq]
  revert hCrossY hCanY hFlip hS1 hS2
  generalize rwLen (certCrossCancel (.var 1) (.var 0) (.var 3) (.var 2) (.var 5) (.var 4)).1 = nCrossY
  generalize rwLen (certMulCancelRightAt (.var 1) (.mul (.var 3) (.var 4)) (.mul (.var 5) (.var 2)) h6_v1 h7_v1 h7_p34).1 = nCanY
  generalize rwLen certCramerFlipDet.1 = nFlip
  generalize rwLen (certEqSymm (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))).1 = nS1
  generalize rwLen (certEqSymm (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5))).1 = nS2
  revert nCrossY nCanY nFlip nS1 nS2
  apply hideStep
  intro nCrossY nCanY nFlip nS1 nS2 hCrossY hCanY hFlip hS1 hS2
  simp only [seqWidth, groupWidth, nnfLen, termLen,
    List.map, List.length, List.foldl] at hCrossY hCanY hS1 hS2 ⊢
  omega

attribute [irreducible] certCramerBranchY

/-- **Pillar 3 (`certCramerTransversal` — LITERAL PA Proof of `E8EndpointCompanions.endpoint_choice`):**
    Zero-hypothesis `checkDomain`-certified `TargetCalculus.RWProof` proving
    `∀ hx hy px py qx qy, (hx = 0 ∧ hy = 0) ∨ hx * px ≠ hy * py ∨ hx * qx ≠ hy * qy ∨ px * qy = qx * py`
    directly from Peano's axioms! -/
def certCramerTransversal : CertRW [cramerTransversalForm] :=
  let hx : Term := .var 0
  let hy : Term := .var 1
  let px : Term := .var 2
  let py : Term := .var 3
  let qx : Term := .var 4
  let qy : Term := .var 5
  let fHz : NNFForm := .and (.eq hx .zero) (.eq hy .zero)
  let fDP : NNFForm := .neq (.mul hx px) (.mul hy py)
  let fDQ : NNFForm := .neq (.mul hx qx) (.mul hy qy)
  let fDet : NNFForm := .eq (.mul px qy) (.mul qx py)
  let pAnd : CertRW [fHz, fDP, fDQ, fDet] :=
    certAndIntro rfl rfl (noShadowSeq_triple rfl rfl rfl) certCramerBranchX certCramerBranchY
  let p1in : CertRW [fDQ, fDet, fHz, fDP] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pAnd
  let p1 : CertRW [.or fDQ fDet, fHz, fDP] :=
    packOrLeft rfl rfl (noShadowSeq_pair rfl rfl) p1in
  let p2in : CertRW [fDP, .or fDQ fDet, fHz] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) p1
  let p2 : CertRW [.or fDP (.or fDQ fDet), fHz] :=
    packOrLeft rfl rfl (noShadowSeq_singleton rfl) p2in
  let pBody := certPackOr rfl rfl
    (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) p2)
  certCast (by rfl)
    (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl
      (certAllNumIntro 3 rfl (certAllNumIntro 4 rfl (certAllNumIntro 5 rfl pBody))))))

theorem certCramerTransversal_rwLen_lt : rwLen certCramerTransversal.1 < 2 ^ 25 := by
  unfold certCramerTransversal
  dsimp only
  have hBX := certCramerBranchX_rwLen_lt
  have hBY := certCramerBranchY_rwLen_lt
  simp only [certCast_rwLen, certAllNumIntro_rwLen, certPackOr_rwLen, packOrLeft_rwLen,
    certAndIntro_rwLen, certWk_rwLen_eq]
  revert hBX hBY
  generalize rwLen certCramerBranchX.1 = nBX
  generalize rwLen certCramerBranchY.1 = nBY
  revert nBX nBY
  apply hideStep
  intro nBX nBY hBX hBY
  simp only [seqWidth, groupWidth, nnfLen, termLen, List.map, List.length, List.foldl]
  simp only [← Nat.add_assoc, Nat.reduceAdd]
  omega

attribute [irreducible] certCramerTransversal

/-! ## Section 7: Direct Literal `CertRW` Proof of Pillar 4 (`certE8NoPathMaster`) & Master Assembly -/

/-- Instantiate `certCramerTransversal` at `(v44, v45, v46, v47, v48, v49)` (all disjoint from `0..5`!)
    and unpack the 4-way disjunction into the sequent
    `[v44 = 0 ∧ v45 = 0, v44*v46 ≠ v45*v47, v44*v48 ≠ v45*v49, v46*v49 = v48*v47]`. -/
private def certInst1 (x : Nat) (t : Term) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.all x body) = true)
    (hfree : freeForTermNNF x t body = true)
    (p : CertRW [.all x body]) : CertRW [substNNF x t body] :=
  have hns_sub : noShadowingNNF [] [] (substNNF x t body) = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hns
    rw [noShadowingNNF_substNNF]
    exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns.2
  certAllNumInstWithTaut t hns hfree (rwProof_alpha_tautology _ hns_sub) p

private theorem certInst1_rwLen (x : Nat) (t : Term) (body : NNFForm)
    (hns : noShadowingNNF [] [] (.all x body) = true)
    (hfree : freeForTermNNF x t body = true)
    (p : CertRW [.all x body])
    {g : NNFForm} (hg : substNNF x t body = g) (hnsg : noShadowingNNF [] [] g = true) :
    rwLen (certInst1 x t body hns hfree p).1 =
      28 + nnfLen (.all x body) + 2 * nnfLen (.ex x (dualNNF body)) +
      4 * nnfLen g + termLen t + rwLen p.1 + rwLen (rwProof_alpha_tautology g hnsg).1 := by
  unfold certInst1
  dsimp only
  rw [certAllNumInstWithTaut_rwLen, alpha_taut_rwLen_eq hg _ hnsg, hg]

def certCramerAt44_49 :
    CertRW [.and (.eq (.var 44) .zero) (.eq (.var 45) .zero),
            .neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)),
            .neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49)),
            .eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47))] :=
  let p0 : CertRW [.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 0) .zero) (.eq (.var 1) .zero))
      (.or (.neq (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
        (.or (.neq (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
             (.eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3)))))))))))] :=
    certCast (by rfl) certCramerTransversal
  let p1 : CertRW [.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 1) .zero))
      (.or (.neq (.mul (.var 44) (.var 2)) (.mul (.var 1) (.var 3)))
        (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 1) (.var 5)))
             (.eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))))))))))] :=
    certCast (by rfl) (certInst1 0 (.var 44) _ rfl rfl p0)
  let p2 : CertRW [.all 2 (.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
      (.or (.neq (.mul (.var 44) (.var 2)) (.mul (.var 45) (.var 3)))
        (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
             (.eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3)))))))))] :=
    certCast (by rfl) (certInst1 1 (.var 45) _ rfl rfl p1)
  let p3 : CertRW [.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
      (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 3)))
        (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
             (.eq (.mul (.var 46) (.var 5)) (.mul (.var 4) (.var 3))))))))] :=
    certCast (by rfl) (certInst1 2 (.var 46) _ rfl rfl p2)
  let p4 : CertRW [.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
      (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
        (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
             (.eq (.mul (.var 46) (.var 5)) (.mul (.var 4) (.var 47)))))))] :=
    certCast (by rfl) (certInst1 3 (.var 47) _ rfl rfl p3)
  let p5 : CertRW [.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
      (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
        (.or (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 5)))
             (.eq (.mul (.var 46) (.var 5)) (.mul (.var 48) (.var 47))))))] :=
    certCast (by rfl) (certInst1 4 (.var 48) _ rfl rfl p4)
  let p6 : CertRW [.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
                    (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
                      (.or (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49)))
                           (.eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47)))))] :=
    certCast (by rfl) (certInst1 5 (.var 49) _ rfl rfl p5)
  let hA : NNFForm := .and (.eq (.var 44) .zero) (.eq (.var 45) .zero)
  let hB : NNFForm := .neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47))
  let hC : NNFForm := .neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49))
  let hD : NNFForm := .eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47))
  let tA := rwProof_alpha_tautology hA rfl
  let tB := certLitTaut hB rfl
  let tCD := certTautOrLit hC hD rfl rfl
  let p3way : CertRW [hA, hB, .or hC hD] := certUnpackOr3 rfl rfl rfl tA tB tCD p6
  let pCD_un : CertRW [dualNNF (.or hC hD), hC, hD] :=
    certAndIntro rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp only [dualNNF, hC, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp) (noShadowSeq_triple rfl rfl rfl) (certLitTaut hC rfl))
      (certWk (fun f hf => by simp only [dualNNF, hD, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp) (noShadowSeq_triple rfl rfl rfl) (certLitTaut hD rfl))
  let p3way' : CertRW [.or hC hD, hA, hB, hC, hD] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) p3way
  let pCD_un' : CertRW [dualNNF (.or hC hD), hA, hB, hC, hD] :=
    certWk (fun f hf => by simp only [dualNNF, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pCD_un
  certCut (.or hC hD) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p3way' pCD_un'

private theorem certCramerAt44_49_rwLen_lt : rwLen certCramerAt44_49.1 < 2 ^ 25 + 2 ^ 20 := by
  unfold certCramerAt44_49
  dsimp only
  have hBase := certCramerTransversal_rwLen_lt
  have ht0 : rwLen (rwProof_alpha_tautology
      (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 1) .zero))
        (.or (.neq (.mul (.var 44) (.var 2)) (.mul (.var 1) (.var 3)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 1) (.var 5)))
               (.eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))))))))))) rfl).1 < 2 ^ 17 := by decide
  have ht1 : rwLen (rwProof_alpha_tautology
      (.all 2 (.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 2)) (.mul (.var 45) (.var 3)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3)))))))))) rfl).1 < 2 ^ 17 := by decide
  have ht2 : rwLen (rwProof_alpha_tautology
      (.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 3)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 46) (.var 5)) (.mul (.var 4) (.var 3))))))))) rfl).1 < 2 ^ 17 := by decide
  have ht3 : rwLen (rwProof_alpha_tautology
      (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 46) (.var 5)) (.mul (.var 4) (.var 47)))))))) rfl).1 < 2 ^ 17 := by decide
  have ht4 : rwLen (rwProof_alpha_tautology
      (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
          (.or (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 46) (.var 5)) (.mul (.var 48) (.var 47))))))) rfl).1 < 2 ^ 17 := by decide
  have ht5 : rwLen (rwProof_alpha_tautology
      (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
          (.or (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49)))
               (.eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47)))))) rfl).1 < 2 ^ 17 := by decide
  have htA : rwLen (rwProof_alpha_tautology (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero)) rfl).1 < 2 ^ 13 := by decide
  have hLB := certLitTaut_rwLen_le (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47))) rfl
  have hLC := certLitTaut_rwLen_le (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49))) rfl
  have hLD := certLitTaut_rwLen_le (.eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47))) rfl
  have hTCD := certTautOrLit_rwLen_le
    (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49)))
    (.eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47))) rfl rfl
  rw [certCut_rwLen, certWk_rwLen_eq, certWk_rwLen_eq]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (certUnpackOr3_rwLen_le _ _ _ _ _ _ _) _) _) ?_
  rw [certCast_rwLen]
  rw [certInst1_rwLen 5 (.var 49) _ _ _ _ (g := .or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
          (.or (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49)))
               (.eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47)))))) rfl rfl]
  rw [certCast_rwLen, certInst1_rwLen 4 (.var 48) _ _ _ _ (g := .all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
          (.or (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 46) (.var 5)) (.mul (.var 48) (.var 47))))))) rfl rfl]
  rw [certCast_rwLen, certInst1_rwLen 3 (.var 47) _ _ _ _ (g := .all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 46) (.var 5)) (.mul (.var 4) (.var 47)))))))) rfl rfl]
  rw [certCast_rwLen, certInst1_rwLen 2 (.var 46) _ _ _ _ (g := .all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 3)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 46) (.var 5)) (.mul (.var 4) (.var 3))))))))) rfl rfl]
  rw [certCast_rwLen, certInst1_rwLen 1 (.var 45) _ _ _ _ (g := .all 2 (.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 2)) (.mul (.var 45) (.var 3)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3)))))))))) rfl rfl]
  rw [certCast_rwLen, certInst1_rwLen 0 (.var 44) _ _ _ _ (g := .all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 1) .zero))
        (.or (.neq (.mul (.var 44) (.var 2)) (.mul (.var 1) (.var 3)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 1) (.var 5)))
               (.eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))))))))))) rfl rfl]
  rw [certCast_rwLen]
  revert hBase
  generalize rwLen certCramerTransversal.1 = nCr
  revert nCr
  apply hideStep
  intro nCr hBase
  generalize rwLen (rwProof_alpha_tautology
      (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 1) .zero))
        (.or (.neq (.mul (.var 44) (.var 2)) (.mul (.var 1) (.var 3)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 1) (.var 5)))
               (.eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3))))))))))) rfl).1 = nt0 at ht0 ⊢
  generalize rwLen (rwProof_alpha_tautology
      (.all 2 (.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 2)) (.mul (.var 45) (.var 3)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 2) (.var 5)) (.mul (.var 4) (.var 3)))))))))) rfl).1 = nt1 at ht1 ⊢
  generalize rwLen (rwProof_alpha_tautology
      (.all 3 (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 3)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 46) (.var 5)) (.mul (.var 4) (.var 3))))))))) rfl).1 = nt2 at ht2 ⊢
  generalize rwLen (rwProof_alpha_tautology
      (.all 4 (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
          (.or (.neq (.mul (.var 44) (.var 4)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 46) (.var 5)) (.mul (.var 4) (.var 47)))))))) rfl).1 = nt3 at ht3 ⊢
  generalize rwLen (rwProof_alpha_tautology
      (.all 5 (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
          (.or (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 5)))
               (.eq (.mul (.var 46) (.var 5)) (.mul (.var 48) (.var 47))))))) rfl).1 = nt4 at ht4 ⊢
  generalize rwLen (rwProof_alpha_tautology
      (.or (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero))
        (.or (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47)))
          (.or (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49)))
               (.eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47)))))) rfl).1 = nt5 at ht5 ⊢
  simp only [dualNNF, certAndIntro_rwLen, certWk_rwLen_eq, seqWidth, groupWidth, nnfLen, termLen,
    List.map, List.length, List.foldl] at htA hLB hLC hLD hTCD ⊢
  generalize rwLen (rwProof_alpha_tautology (.and (.eq (.var 44) .zero) (.eq (.var 45) .zero)) rfl).1 = ntA at htA ⊢
  generalize rwLen (certLitTaut (.neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47))) rfl).1 = nLB at hLB ⊢
  generalize rwLen (certLitTaut (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49))) rfl).1 = nLC at hLC ⊢
  generalize rwLen (certLitTaut (.eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47))) rfl).1 = nLD at hLD ⊢
  generalize rwLen (certTautOrLit (.neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49)))
    (.eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47))) rfl rfl).1 = nTCD at hTCD ⊢
  simp [← Nat.add_assoc]
  omega

attribute [irreducible] certCramerAt44_49

/-- Helper: pack `certCompanionCore 13 14 (.var vA) (.var vB)` into `[dual(gap), ep]` matching
    the exact NNF shape of `e8NoPathWitnessBody`! -/
private def certDualGapOrEp (vA vB : Nat) :
    CertRW [.or (.or (.and (.mem (.var vA) 13) (.and (.mem (.var vB) 13) (.neq .zero (.succ .zero))))
                     (.and (.mem (.var vA) 14) (.and (.mem (.var vB) 14) (.neq .zero (.succ .zero)))))
                (.or (.and (.nmem (.var vA) 13) (.nmem (.var vA) 14))
                     (.and (.nmem (.var vB) 13) (.nmem (.var vB) 14))),
            .or (.and (.mem (.var vA) 13) (.mem (.var vB) 14))
                (.and (.mem (.var vA) 14) (.mem (.var vB) 13))] :=
  let cU13 : NNFForm := .and (.mem (.var vA) 13) (.and (.mem (.var vB) 13) (.neq .zero (.succ .zero)))
  let cV14 : NNFForm := .and (.mem (.var vA) 14) (.and (.mem (.var vB) 14) (.neq .zero (.succ .zero)))
  let nA : NNFForm := .and (.nmem (.var vA) 13) (.nmem (.var vA) 14)
  let nB : NNFForm := .and (.nmem (.var vB) 13) (.nmem (.var vB) 14)
  let epAB : NNFForm := .or (.and (.mem (.var vA) 13) (.mem (.var vB) 14)) (.and (.mem (.var vA) 14) (.mem (.var vB) 13))
  let core := certCompanionCore 13 14 (.var vA) (.var vB)
  let p1 : CertRW [.or cU13 cV14, nA, nB, epAB] :=
    packOrLeft rfl rfl (noShadowSeq_triple rfl rfl rfl) core
  let p1' : CertRW [nA, nB, .or cU13 cV14, epAB] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p1
  let p2 : CertRW [.or nA nB, .or cU13 cV14, epAB] :=
    packOrLeft rfl rfl (noShadowSeq_pair rfl rfl) p1'
  let p2' : CertRW [.or cU13 cV14, .or nA nB, epAB] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) p2
  packOrLeft rfl rfl (noShadowSeq_singleton rfl) p2'

private theorem certDualGapOrEp_rwLen_le (vA vB : Nat) :
    rwLen (certDualGapOrEp vA vB).1 ≤ 20000 + 800 * vA + 800 * vB := by
  unfold certDualGapOrEp
  dsimp only
  have hCore := certCompanionCore_rwLen_le 13 14 (.var vA) (.var vB)
  simp only [packOrLeft, certWk_rwLen_eq, certOrIntroLeft_rwLen, certOrIntroRight_rwLen,
    seqWidth, groupWidth, nnfLen, termLen, List.map, List.length, List.foldl] at hCore ⊢
  omega

attribute [irreducible] certDualGapOrEp

private def certE8NoPathDualBody :
    CertRW [nnf (vrFormToTC e8NoPathWitnessBody) .neg] :=
  let dGapP := nnf (vrFormToTC (.and (.and (.imp (.mem (.var 40) 13) (.imp (.mem (.var 41) 13) vrBot))
                                           (.imp (.mem (.var 40) 14) (.imp (.mem (.var 41) 14) vrBot)))
                                     (.and (.or (.mem (.var 40) 13) (.mem (.var 40) 14))
                                           (.or (.mem (.var 41) 13) (.mem (.var 41) 14))))) .neg
  let dGapQ := nnf (vrFormToTC (.and (.and (.imp (.mem (.var 42) 13) (.imp (.mem (.var 43) 13) vrBot))
                                           (.imp (.mem (.var 42) 14) (.imp (.mem (.var 43) 14) vrBot)))
                                     (.and (.or (.mem (.var 42) 13) (.mem (.var 42) 14))
                                           (.or (.mem (.var 43) 13) (.mem (.var 43) 14))))) .neg
  let epP : NNFForm := .or (.and (.mem (.var 40) 13) (.mem (.var 41) 14))
                           (.and (.mem (.var 40) 14) (.mem (.var 41) 13))
  let epQ : NNFForm := .or (.and (.mem (.var 42) 13) (.mem (.var 43) 14))
                           (.and (.mem (.var 42) 14) (.mem (.var 43) 13))
  let hHz : NNFForm := .and (.eq (.var 44) .zero) (.eq (.var 45) .zero)
  let hDet : NNFForm := .eq (.mul (.var 46) (.var 49)) (.mul (.var 48) (.var 47))
  let hDP : NNFForm := .neq (.mul (.var 44) (.var 46)) (.mul (.var 45) (.var 47))
  let hDQ : NNFForm := .neq (.mul (.var 44) (.var 48)) (.mul (.var 45) (.var 49))
  let pP : CertRW [dGapP, epP] := certCast (by rfl) (certDualGapOrEp 40 41)
  let pQ : CertRW [dGapQ, epQ] := certCast (by rfl) (certDualGapOrEp 42 43)
  let pCr : CertRW [hHz, hDP, hDQ, hDet] := certCramerAt44_49
  let s1 : List NNFForm := [dGapP, hHz, hDQ, hDet]
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)
  let pWithP : CertRW (.and epP hDP :: s1) :=
    certAndIntro rfl rfl hs1
      (certWk (fun f hf => by simp only [s1, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl hs1) pP)
      (certWk (fun f hf => by simp only [s1, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl hs1) pCr)
  let s2 : List NNFForm := [dGapP, dGapQ, hHz, hDet, .and epP hDP]
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
  let pWithPQ : CertRW (.and epQ hDQ :: s2) :=
    certAndIntro rfl rfl hs2
      (certWk (fun f hf => by simp only [s2, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl hs2) pQ)
      (certWk (fun f hf => by simp only [s2, s1, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl hs2) pWithP)
  let pG1in : CertRW [.and epP hDP, .and epQ hDQ, dGapP, dGapQ, hHz, hDet] :=
    certWk (fun f hf => by simp only [s2, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)))) pWithPQ
  let pG1 : CertRW [.or (.and epP hDP) (.and epQ hDQ), dGapP, dGapQ, hHz, hDet] :=
    packOrLeft rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pG1in
  let pG2in : CertRW [hHz, hDet, dGapP, dGapQ, .or (.and epP hDP) (.and epQ hDQ)] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pG1
  let pG2 : CertRW [.or hHz hDet, dGapP, dGapQ, .or (.and epP hDP) (.and epQ hDQ)] :=
    packOrLeft rfl rfl (noShadowSeq_triple rfl rfl rfl) pG2in
  let pG3in : CertRW [.or hHz hDet, .or (.and epP hDP) (.and epQ hDQ), dGapP, dGapQ] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pG2
  let pG3 : CertRW [.or (.or hHz hDet) (.or (.and epP hDP) (.and epQ hDQ)), dGapP, dGapQ] :=
    packOrLeft rfl rfl (noShadowSeq_pair rfl rfl) pG3in
  let pG3' : CertRW [dGapP, dGapQ, .or (.or hHz hDet) (.or (.and epP hDP) (.and epQ hDQ))] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pG3
  certCast (by rfl) (certPackOr3 rfl rfl rfl pG3')

private theorem certE8NoPathDualBody_rwLen_lt : rwLen certE8NoPathDualBody.1 < 2 ^ 25 + 2 ^ 20 + 2 ^ 19 := by
  unfold certE8NoPathDualBody
  dsimp only
  have hP := certDualGapOrEp_rwLen_le 40 41
  have hQ := certDualGapOrEp_rwLen_le 42 43
  have hCr := certCramerAt44_49_rwLen_lt
  rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (certPackOr3_rwLen_le rfl rfl rfl _) ?_
  simp only [packOrLeft_rwLen, certAndIntro_rwLen, certWk_rwLen_eq, certCast_rwLen]
  revert hP hQ hCr
  generalize rwLen (certDualGapOrEp 40 41).1 = nP
  generalize rwLen (certDualGapOrEp 42 43).1 = nQ
  generalize rwLen certCramerAt44_49.1 = nCr
  revert nP nQ nCr
  apply hideStep
  intro nP nQ nCr hP hQ hCr
  simp only [vrBot, vrFormToTC, vrTermToTC, nnf,
    seqWidth, groupWidth, nnfLen, termLen, List.map, List.length, List.foldl]
  simp [← Nat.add_assoc]
  omega

attribute [irreducible] certE8NoPathDualBody

private def certE8NoPathAll10 :
    CertRW [.all 40 (.all 41 (.all 42 (.all 43 (.all 44
      (.all 45 (.all 46 (.all 47 (.all 48 (.all 49 (nnf (vrFormToTC e8NoPathWitnessBody) .neg))))))))))] :=
  certAllNumIntro 40 rfl (certAllNumIntro 41 rfl (certAllNumIntro 42 rfl (certAllNumIntro 43 rfl
    (certAllNumIntro 44 rfl (certAllNumIntro 45 rfl (certAllNumIntro 46 rfl (certAllNumIntro 47 rfl
      (certAllNumIntro 48 rfl (certAllNumIntro 49 rfl certE8NoPathDualBody)))))))))

private theorem certE8NoPathAll10_rwLen_lt : rwLen certE8NoPathAll10.1 < 2 ^ 25 + 2 ^ 21 := by
  unfold certE8NoPathAll10
  have hDB := certE8NoPathDualBody_rwLen_lt
  have hWLen : nnfLen (nnf (vrFormToTC e8NoPathWitnessBody) .neg) < 5000 := by decide
  simp only [certAllNumIntro_rwLen]
  revert hDB
  generalize rwLen certE8NoPathDualBody.1 = nDB
  revert nDB
  apply hideStep
  intro nDB hDB
  simp only [nnfLen]
  generalize nnfLen (nnf (vrFormToTC e8NoPathWitnessBody) .neg) = nW at hWLen ⊢
  simp [← Nat.add_assoc]
  omega

attribute [irreducible] certE8NoPathAll10

/-- **Pillar 4 (`certE8NoPathMaster`):**
    Literal zero-hypothesis `checkDomain`-certified `TargetCalculus.RWProof` of
    `e8NoPathMasterForm` (`E8BareSquareObstruction.no_path`) with Cramer transversality
    discharged internally from Peano's axioms! -/
def certE8NoPathMaster : CertRW [e8NoPathMasterForm] :=
  let st : NNFForm := .mem .zero 10
  let nst : NNFForm := .nmem .zero 10
  let pe : NNFForm := .mem .zero 11
  let npe : NNFForm := .nmem .zero 11
  let sq : NNFForm := .mem .zero 12
  let nsq : NNFForm := .nmem .zero 12
  let ne01 : NNFForm := .neq .zero (.succ .zero)
  let all10 : NNFForm := .all 40 (.all 41 (.all 42 (.all 43 (.all 44
      (.all 45 (.all 46 (.all 47 (.all 48 (.all 49 (nnf (vrFormToTC e8NoPathWitnessBody) .neg))))))))))
  let sideO : List NNFForm := [.and pe ne01, .and sq all10, nst]
  have hSideO : noShadowSeq sideO := noShadowSeq_triple rfl rfl rfl
  let o1 : CertRW (st :: sideO) :=
    certWk (fun f hf => by simp only [dualNNF, st, nst, sideO, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl hSideO) (certLitTaut st rfl)
  let o2a : CertRW (npe :: sideO) :=
    let pPe : CertRW (pe :: npe :: sideO) :=
      certWk (fun f hf => by simp only [dualNNF, pe, npe, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hSideO)) (certLitTaut pe rfl)
    let pNe : CertRW (ne01 :: npe :: sideO) :=
      certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hSideO)) (certNumeralNe 0 1 zero_ne_one_proof)
    certWk (fun f hf => by simp only [sideO, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl hSideO) (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hSideO) pPe pNe)
  let o2b : CertRW (nsq :: sideO) :=
    let pSq : CertRW (sq :: nsq :: sideO) :=
      certWk (fun f hf => by simp only [dualNNF, sq, nsq, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hSideO)) (certLitTaut sq rfl)
    let pA10 : CertRW (all10 :: nsq :: sideO) :=
      certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hSideO)) certE8NoPathAll10
    certWk (fun f hf => by simp only [sideO, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl hSideO) (certAndIntro rfl rfl (noShadowSeq_cons_of rfl hSideO) pSq pA10)
  let oAll : CertRW (.and st (.and npe nsq) :: sideO) :=
    certAndIntro rfl rfl hSideO o1 (certAndIntro rfl rfl hSideO o2a o2b)
  let q1in : CertRW [.and sq all10, nst, .and st (.and npe nsq), .and pe ne01] :=
    certWk (fun f hf => by simp only [sideO, List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) oAll
  let q1 : CertRW [.or (.and sq all10) nst, .and st (.and npe nsq), .and pe ne01] :=
    packOrLeft rfl rfl (noShadowSeq_pair rfl rfl) q1in
  let q2in : CertRW [.and pe ne01, .or (.and sq all10) nst, .and st (.and npe nsq)] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) q1
  let q2 : CertRW [.or (.and pe ne01) (.or (.and sq all10) nst), .and st (.and npe nsq)] :=
    packOrLeft rfl rfl (noShadowSeq_singleton rfl) q2in
  let qBody := certPackOr rfl rfl
    (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) q2)
  certCast (by rfl)
    (certAllSetIntro 10 rfl (certAllSetIntro 11 rfl (certAllSetIntro 12 rfl
      (certAllSetIntro 13 rfl (certAllSetIntro 14 rfl qBody)))))

theorem certE8NoPathMaster_rwLen_lt : rwLen certE8NoPathMaster.1 < 2 ^ 26 := by
  unfold certE8NoPathMaster
  dsimp only
  have hA10 := certE8NoPathAll10_rwLen_lt
  have h01 := certNumeralNe_rwLen_tight 0 1 zero_ne_one_proof
  have hLst := certLitTaut_rwLen_le (.mem .zero 10) rfl
  have hLpe := certLitTaut_rwLen_le (.mem .zero 11) rfl
  have hLsq := certLitTaut_rwLen_le (.mem .zero 12) rfl
  have hWLen : nnfLen (nnf (vrFormToTC e8NoPathWitnessBody) .neg) < 5000 := by decide
  simp only [certCast_rwLen, certAllSetIntro_rwLen, certPackOr_rwLen, packOrLeft_rwLen,
    certAndIntro_rwLen, certWk_rwLen_eq]
  revert hA10
  generalize rwLen certE8NoPathAll10.1 = nA10
  revert nA10
  apply hideStep
  intro nA10 hA10
  simp only [seqWidth, groupWidth, nnfLen, termLen, List.map, List.length, List.foldl] at hLst hLpe hLsq ⊢
  generalize rwLen (certNumeralNe 0 1 zero_ne_one_proof).1 = n01 at h01 ⊢
  generalize rwLen (certLitTaut (.mem .zero 10) rfl).1 = nLst at hLst ⊢
  generalize rwLen (certLitTaut (.mem .zero 11) rfl).1 = nLpe at hLpe ⊢
  generalize rwLen (certLitTaut (.mem .zero 12) rfl).1 = nLsq at hLsq ⊢
  generalize nnfLen (nnf (vrFormToTC e8NoPathWitnessBody) .neg) = nW at hWLen ⊢
  simp [← Nat.add_assoc]
  omega

attribute [irreducible] certE8NoPathMaster

/-! ## Section 8: Master Literal `TargetCalculus.RWProof` (`certE8BareSquareNoPath`) & Proved Bounds -/

/-- **Master Literal `checkDomain`-Certified `TargetCalculus.RWProof` (`certE8BareSquareNoPath`):**
    Conjoins ALL FOUR zero-hypothesis `CertRW` pillars of `E8BareSquareObstruction.no_path`
    into ONE single closed, shadowing-free, computable `TargetCalculus.RWProof`! -/
def certE8BareSquareNoPath : CertRW [e8BareSquareNoPathForm] :=
  certAndIntro rfl rfl noShadowSeq_nil certE8BareSquareTable
    (certAndIntro rfl rfl noShadowSeq_nil certE8DiagonalCoverAndCompanion
      (certAndIntro rfl rfl noShadowSeq_nil certCramerTransversal certE8NoPathMaster))

theorem certE8BareSquareNoPath_checkDomain : checkDomain certE8BareSquareNoPath.1 :=
  certE8BareSquareNoPath.2

theorem certE8BareSquareNoPath_noShadowing :
    noShadowingNNF [] [] e8BareSquareNoPathForm = true := rfl

/-- Standard-model soundness of `certE8BareSquareNoPath` in `(ℕ, 𝒫(ℕ))`! -/
theorem certE8BareSquareNoPath_sound (env : Env) :
    holdsNNF env e8BareSquareNoPathForm := by
  have h := rwProof_sound_sequent certE8BareSquareNoPath.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Tower bridge helper: any `n ≤ 2 ^ e` with `e ≤ 65536` satisfies `n ≤ tower 5 < tower 1000`. -/
theorem le_tower_5_of_le_pow2 {n e : Nat} (hn : n ≤ 2 ^ e) (he : e ≤ 65536) :
    n ≤ ProtocolC.ReceiptComposition.tower 5 := by
  have h4 : e ≤ ProtocolC.ReceiptComposition.tower 4 := by
    rw [ProtocolC.ReceiptComposition.tower_four]; exact he
  have hpow : 2 ^ e ≤ ProtocolC.ReceiptComposition.tower 5 := by
    rw [show (5 : Nat) = 4 + 1 from rfl, ProtocolC.ReceiptComposition.tower_succ]
    exact Nat.pow_le_pow_right (by decide) h4
  exact Nat.le_trans hn hpow

/-- **Proved Explicit Unshared `TargetCalculus.rwLen` Ceiling:** `< 2 ^ 27`! -/
theorem certE8BareSquareNoPath_rwLen_lt_pow27 :
    rwLen certE8BareSquareNoPath.1 < 2 ^ 27 := by
  unfold certE8BareSquareNoPath
  have h1 := certE8BareSquareTable_rwLen_lt
  have h2 := certE8DiagonalCoverAndCompanion_rwLen_lt
  have h3 := certCramerTransversal_rwLen_lt
  have h4 := certE8NoPathMaster_rwLen_lt
  have hl34 : nnfLen (.and cramerTransversalForm e8NoPathMasterForm) < 4000 := by decide
  have hl234 : nnfLen (.and e8DiagonalCoverAndCompanionForm
      (.and cramerTransversalForm e8NoPathMasterForm)) < 5000 := by decide
  have hl1234 : nnfLen (.and e8BareSquareTableForm
      (.and e8DiagonalCoverAndCompanionForm
        (.and cramerTransversalForm e8NoPathMasterForm))) < 6000 := by decide
  have h34 := certAndNil_rwLen_lt rfl rfl certCramerTransversal certE8NoPathMaster h3 h4 hl34
  have h234 := certAndNil_rwLen_lt rfl rfl certE8DiagonalCoverAndCompanion _ h2 h34 hl234
  have h1234 := certAndNil_rwLen_lt rfl rfl certE8BareSquareTable _ h1 h234 hl1234
  exact Nat.lt_trans h1234 (by decide)

/-- **Certified Below `tower 5`:** `rwLen certE8BareSquareNoPath.1 ≤ tower 5`! -/
theorem certE8BareSquareNoPath_rwLen_le_tower_5 :
    rwLen certE8BareSquareNoPath.1 ≤ ProtocolC.ReceiptComposition.tower 5 :=
  le_tower_5_of_le_pow2 (Nat.le_of_lt certE8BareSquareNoPath_rwLen_lt_pow27) (by decide)

/-- **Certified Strictly Below `tower 1000`:** `rwLen certE8BareSquareNoPath.1 < tower 1000`! -/
theorem certE8BareSquareNoPath_rwLen_lt_tower_1000 :
    rwLen certE8BareSquareNoPath.1 < ProtocolC.ReceiptComposition.tower 1000 :=
  Nat.lt_of_le_of_lt certE8BareSquareNoPath_rwLen_le_tower_5
    (ProtocolC.ReceiptComposition.tower_strictMono (by decide : 5 < 1000))

/-! ## Section 9: Exact Semantic Correspondence to `Tree3E8BareSquareObstruction.no_path` -/

private def defaultEnv : Env := (fun _ => 0, fun _ _ => False)

/-- Direct extraction of all 4 semantic pillars on `(ℕ, 𝒫(ℕ))` from `certE8BareSquareNoPath_sound`. -/
theorem e8BareSquareNoPath_extract_all :
    (∀ M : Nat → Prop,
      (M 2 ∨ M 3 ∨ M 4) → (M 0 ∨ M 3 ∨ M 4) → (M 0 ∨ M 1 ∨ M 4) → (M 1 ∨ M 2 ∨ M 4) →
      M 4 ∨ (M 0 ∧ M 2) ∨ (M 1 ∧ M 3)) ∧
    (∀ U V : Nat → Prop,
      (U 0 ∧ U 2) → (V 1 ∧ V 3) →
      (U 0 ∨ V 0) ∧ (U 1 ∨ V 1) ∧ (U 2 ∨ V 2) ∧ (U 3 ∨ V 3)) ∧
    (∀ U V : Nat → Prop, ∀ p r : Nat,
      (U p → U r → 0 = 1) → (V p → V r → 0 = 1) →
      (U p ∨ V p) → (U r ∨ V r) → (U p ∧ V r) ∨ (V p ∧ U r)) ∧
    (∀ hx hy px py qx qy : Nat,
      ¬(hx = 0 ∧ hy = 0) → hx * px = hy * py → hx * qx = hy * qy → px * qy = qx * py) := by
  have h := certE8BareSquareNoPath_sound defaultEnv
  rcases h with ⟨hT, hCC, hCr, _⟩
  rcases hCC with ⟨hCov, hComp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M h01 h12 h23 h30
    have hM := hT M
    simp only [envUpdateSet] at hM
    rcases hM with hnot01 | hnot12 | hnot23 | hnot30 | hok
    · rcases h01 with h2 | h3 | h4
      · exact False.elim (hnot01.1 h2)
      · exact False.elim (hnot01.2.1 h3)
      · exact False.elim (hnot01.2.2 h4)
    · rcases h12 with h0 | h3 | h4
      · exact False.elim (hnot12.1 h0)
      · exact False.elim (hnot12.2.1 h3)
      · exact False.elim (hnot12.2.2 h4)
    · rcases h23 with h0 | h1 | h4
      · exact False.elim (hnot23.1 h0)
      · exact False.elim (hnot23.2.1 h1)
      · exact False.elim (hnot23.2.2 h4)
    · rcases h30 with h1 | h2 | h4
      · exact False.elim (hnot30.1 h1)
      · exact False.elim (hnot30.2.1 h2)
      · exact False.elim (hnot30.2.2 h4)
    · exact hok
  · intro U V hU hV
    have hUV := hCov U V
    simp only [envUpdateSet] at hUV
    rcases hUV with (hnu | hnv) | hok
    · exact False.elim (hnu hU.1)
    · exact False.elim (hnv hU.2)
    · rcases hok with (hnv1 | hnv3) | hres
      · exact False.elim (hnv1 hV.1)
      · exact False.elim (hnv3 hV.2)
      · exact hres
  · intro U V p r hnu hnv hp hr
    have hC := hComp U V p r
    simp only [envUpdateSet, envUpdateNum] at hC
    rcases hC with h1 | h2 | h3 | h4 | hok
    · exact False.elim (h1.2.2 (hnu h1.1 h1.2.1))
    · exact False.elim (h2.2.2 (hnv h2.1 h2.2.1))
    · rcases hp with hpu | hpv
      · exact False.elim (h3.1 hpu)
      · exact False.elim (h3.2 hpv)
    · rcases hr with hru | hrv
      · exact False.elim (h4.1 hru)
      · exact False.elim (h4.2 hrv)
    · exact hok
  · intro hx hy px py qx qy hnz hdp hdq
    have hR := hCr hx hy px py qx qy
    simp only [envUpdateNum] at hR
    rcases hR with hz | hndp | hndq | hdet
    · exact False.elim (hnz hz)
    · exact False.elim (hndp hdp)
    · exact False.elim (hndq hdq)
    · exact hdet

/-- Exact `Fin 5` bare-square diagonal dichotomy (`E8BareSquareDiagonals.table`),
    extracted directly from `certE8BareSquareNoPath_sound`! -/
theorem e8BareSquareTable_fin5_exact (M : Fin 5 → Prop)
    (h01 : ∃ k : Fin 5, M k ∧ k ≠ ⟨0, by decide⟩ ∧ k ≠ ⟨1, by decide⟩)
    (h12 : ∃ k : Fin 5, M k ∧ k ≠ ⟨1, by decide⟩ ∧ k ≠ ⟨2, by decide⟩)
    (h23 : ∃ k : Fin 5, M k ∧ k ≠ ⟨2, by decide⟩ ∧ k ≠ ⟨3, by decide⟩)
    (h30 : ∃ k : Fin 5, M k ∧ k ≠ ⟨3, by decide⟩ ∧ k ≠ ⟨0, by decide⟩) :
    M ⟨4, by decide⟩ ∨ (M ⟨0, by decide⟩ ∧ M ⟨2, by decide⟩) ∨ (M ⟨1, by decide⟩ ∧ M ⟨3, by decide⟩) := by
  let Mnat : Nat → Prop := fun n => if h : n < 5 then M ⟨n, h⟩ else False
  have hT := e8BareSquareNoPath_extract_all.1 Mnat
  have lift : ∀ k : Fin 5, M k → Mnat k.val := fun k hk => by simp [Mnat, k.isLt, hk]
  have a01 : Mnat 2 ∨ Mnat 3 ∨ Mnat 4 := by
    rcases h01 with ⟨⟨v, hv⟩, hm, hn0, hn1⟩
    have h234 : v = 2 ∨ v = 3 ∨ v = 4 := by
      have hne0 : v ≠ 0 := fun h => hn0 (Fin.ext h)
      have hne1 : v ≠ 1 := fun h => hn1 (Fin.ext h)
      omega
    rcases h234 with rfl | rfl | rfl
    · exact Or.inl (lift ⟨2, hv⟩ hm)
    · exact Or.inr (Or.inl (lift ⟨3, hv⟩ hm))
    · exact Or.inr (Or.inr (lift ⟨4, hv⟩ hm))
  have a12 : Mnat 0 ∨ Mnat 3 ∨ Mnat 4 := by
    rcases h12 with ⟨⟨v, hv⟩, hm, hn1, hn2⟩
    have h034 : v = 0 ∨ v = 3 ∨ v = 4 := by
      have hne1 : v ≠ 1 := fun h => hn1 (Fin.ext h)
      have hne2 : v ≠ 2 := fun h => hn2 (Fin.ext h)
      omega
    rcases h034 with rfl | rfl | rfl
    · exact Or.inl (lift ⟨0, hv⟩ hm)
    · exact Or.inr (Or.inl (lift ⟨3, hv⟩ hm))
    · exact Or.inr (Or.inr (lift ⟨4, hv⟩ hm))
  have a23 : Mnat 0 ∨ Mnat 1 ∨ Mnat 4 := by
    rcases h23 with ⟨⟨v, hv⟩, hm, hn2, hn3⟩
    have h014 : v = 0 ∨ v = 1 ∨ v = 4 := by
      have hne2 : v ≠ 2 := fun h => hn2 (Fin.ext h)
      have hne3 : v ≠ 3 := fun h => hn3 (Fin.ext h)
      omega
    rcases h014 with rfl | rfl | rfl
    · exact Or.inl (lift ⟨0, hv⟩ hm)
    · exact Or.inr (Or.inl (lift ⟨1, hv⟩ hm))
    · exact Or.inr (Or.inr (lift ⟨4, hv⟩ hm))
  have a30 : Mnat 1 ∨ Mnat 2 ∨ Mnat 4 := by
    rcases h30 with ⟨⟨v, hv⟩, hm, hn3, hn0⟩
    have h124 : v = 1 ∨ v = 2 ∨ v = 4 := by
      have hne3 : v ≠ 3 := fun h => hn3 (Fin.ext h)
      have hne0 : v ≠ 0 := fun h => hn0 (Fin.ext h)
      omega
    rcases h124 with rfl | rfl | rfl
    · exact Or.inl (lift ⟨1, hv⟩ hm)
    · exact Or.inr (Or.inl (lift ⟨2, hv⟩ hm))
    · exact Or.inr (Or.inr (lift ⟨4, hv⟩ hm))
  have res := hT a01 a12 a23 a30
  simpa [Mnat] using res

/-- Exact `Fin 5` diagonal cover (`E8BareSquareDiagonals.cover`), extracted from
    `certE8BareSquareNoPath_sound`! -/
theorem e8DiagonalCover_fin5_exact (U V : Fin 5 → Prop)
    (hU : U ⟨0, by decide⟩ ∧ U ⟨2, by decide⟩)
    (hV : V ⟨1, by decide⟩ ∧ V ⟨3, by decide⟩) :
    ∀ k : Fin 5, k ≠ ⟨4, by decide⟩ → U k ∨ V k := by
  let Unat : Nat → Prop := fun n => if h : n < 5 then U ⟨n, h⟩ else False
  let Vnat : Nat → Prop := fun n => if h : n < 5 then V ⟨n, h⟩ else False
  have hCov := e8BareSquareNoPath_extract_all.2.1 Unat Vnat
    ⟨by simpa [Unat] using hU.1, by simpa [Unat] using hU.2⟩
    ⟨by simpa [Vnat] using hV.1, by simpa [Vnat] using hV.2⟩
  intro ⟨v, hv⟩ hne4
  have hv4 : v ≠ 4 := fun h => hne4 (Fin.ext h)
  have hcases : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · simpa [Unat, Vnat] using hCov.1
  · simpa [Unat, Vnat] using hCov.2.1
  · simpa [Unat, Vnat] using hCov.2.2.1
  · simpa [Unat, Vnat] using hCov.2.2.2

/-- Exact signed integer-plane 2D Cramer transversal choice (`E8EndpointCompanions.endpoint_choice`)
    over `ℤ²`, matching the unsigned PA identity proved in `certCramerTransversal`! -/
theorem e8CramerTransversal_int_plane_exact (hx hy px py qx qy : Int)
    (hDet : px * qy - py * qx ≠ 0) (hNonZero : hx ≠ 0 ∨ hy ≠ 0) :
    hx * px + hy * py ≠ 0 ∨ hx * qx + hy * qy ≠ 0 := by
  by_cases h1 : hx * px + hy * py = 0
  · by_cases h2 : hx * qx + hy * qy = 0
    · exfalso
      have hxDet : hx * (px * qy - py * qx) = 0 := by
        have e1 : hx * (px * qy) - hx * (py * qx) =
            (hx * px) * qy - (hx * qx) * py := by
          rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm py qx]
        have e2 : (hx * px) * qy = -(hy * py) * qy := by
          have : hx * px = -(hy * py) := by omega
          rw [this]
        have e3 : (hx * qx) * py = -(hy * qy) * py := by
          have : hx * qx = -(hy * qy) := by omega
          rw [this]
        have e4 : -(hy * py) * qy = -(hy * qy) * py := by
          rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm py qy]
        rw [Int.mul_sub, e1, e2, e3, e4, Int.sub_self]
      have hyDet : hy * (px * qy - py * qx) = 0 := by
        have e1 : hy * (px * qy) - hy * (py * qx) =
            (hy * qy) * px - (hy * py) * qx := by
          rw [Int.mul_comm px qy, Int.mul_assoc, Int.mul_assoc]
        have e2 : (hy * qy) * px = -(hx * qx) * px := by
          have : hy * qy = -(hx * qx) := by omega
          rw [this]
        have e3 : (hy * py) * qx = -(hx * px) * qx := by
          have : hy * py = -(hx * px) := by omega
          rw [this]
        have e4 : -(hx * qx) * px = -(hx * px) * qx := by
          rw [Int.neg_mul, Int.neg_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_comm qx px]
        rw [Int.mul_sub, e1, e2, e3, e4, Int.sub_self]
      rcases hNonZero with hxz | hyz
      · rcases Int.mul_eq_zero.mp hxDet with h | h
        · exact hxz h
        · exact hDet h
      · rcases Int.mul_eq_zero.mp hyDet with h | h
        · exact hyz h
        · exact hDet h
    · exact Or.inr h2
  · exact Or.inl h1

/-- **End-to-End `E8BareSquareObstruction.no_path` Semantic Extraction Theorem:**
    Extracts `¬ Step` directly from our kernel-certified `TargetCalculus.RWProof`
    `certE8BareSquareNoPath` whenever the bare-square selection, gap rotation,
    diagonal exclusion, and endpoint obstruction hypotheses hold! -/
theorem e8NoPath_extract_no_path
    (Step Pent Sq : Prop) (U V : Nat → Prop)
    (hSel : Step → Pent ∨ Sq)
    (hNoPent : ¬ Pent)
    (hSq : Sq → ∃ p r q s hx hy px py qx qy : Nat,
      (U p → U r → False) ∧ (V p → V r → False) ∧ (U p ∨ V p) ∧ (U r ∨ V r) ∧
      (U q → U s → False) ∧ (V q → V s → False) ∧ (U q ∨ V q) ∧ (U s ∨ V s) ∧
      (hx ≠ 0 ∨ hy ≠ 0) ∧ px * qy ≠ qx * py ∧
      (((U p ∧ V r) ∨ (V p ∧ U r)) → hx * px = hy * py) ∧
      (((U q ∧ V s) ∨ (V q ∧ U s)) → hx * qx = hy * qy)) :
    ¬ Step := by
  have hAll := e8BareSquareNoPath_extract_all
  have hComp := hAll.2.2.1
  have hCr := hAll.2.2.2
  intro hSt
  rcases hSel hSt with hP | hS
  · exact hNoPent hP
  · rcases hSq hS with
      ⟨p, r, q, s, hx, hy, px, py, qx, qy,
       hnuP, hnvP, hpHit, hrHit, hnuQ, hnvQ, hqHit, hsHit,
       hnz, hDetNe, hObsP, hObsQ⟩
    have hEpP : (U p ∧ V r) ∨ (V p ∧ U r) :=
      hComp U V p r (fun a b => False.elim (hnuP a b)) (fun a b => False.elim (hnvP a b)) hpHit hrHit
    have hEpQ : (U q ∧ V s) ∨ (V q ∧ U s) :=
      hComp U V q s (fun a b => False.elim (hnuQ a b)) (fun a b => False.elim (hnvQ a b)) hqHit hsHit
    have hnz' : ¬(hx = 0 ∧ hy = 0) := by
      intro ⟨h0, h1⟩; rcases hnz with ha | hb; exact ha h0; exact hb h1
    exact hDetNe (hCr hx hy px py qx qy hnz' (hObsP hEpP) (hObsQ hEpQ))

end ProtocolC.E8BareSquareNoPathRW

