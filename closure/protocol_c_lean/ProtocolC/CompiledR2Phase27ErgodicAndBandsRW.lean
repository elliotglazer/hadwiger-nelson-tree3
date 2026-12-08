/-
  Protocol C — R2 Phase 27 Ergodic & Vanishing Finite Line Bands Arithmetic Core:
  Literal, `checkDomain`-Certified `TargetCalculus.RWProof` Constructions with
  Proved Explicit Concrete `rwLen` Upper Bounds (Zero Proxy Gap, Pure `Init` + `ProtocolC.*`):

  Compiles the subtraction-free Peano Arithmetic heart of R2 Phase 27 (`AA1a` + `AA1b`,
  backing `1d4a838f`..`37791c4d`) into ONE single closed, zero-shadowing `CertRW` / `RWProof`
  term (`certR2Phase27ErgodicAndBandsFull`) sharing `D4AndE11BudgetInequalitiesRW.ringCtx`
  (discharged ONCE at the top):

    1. `ergodicGap27Delta32Form` (`1d4a838f` `WinningGap.zeroth`, `31δ/32 - δ/8 = 27δ/32`):
         `∀ g Sk, 31 * Sk ≤ g + 4 * Sk → 27 * Sk ≤ g`
    2. `invariantEventZeroOneForm` (`1d4a838f` `InvariantEvents.zero_one`, AA1b form):
         `∀ M p q, p + q = M → M * p + q * p = p * p → p = 0 ∨ q = 0`
    3. `invariantEventIdemZeroOneForm` (`1d4a838f` `InvariantEvents.zero_one`, direct idempotence):
         `∀ M p q, p + q = M → M * p = p * p → p = 0 ∨ q = 0`
    4. `factorDenPosForm` (`a950298e`/`d2b30d26` `RawProduct.factorDen` positivity):
         `∀ C d P4, 1 ≤ C → 1 ≤ d → 1 ≤ P4 → 1 ≤ (C * d) * P4`
    5. `factorTabulateStepForm` (`a950298e`/`d2b30d26` `RawProduct.tabulate` step coherence):
         `∀ Dp fD sc pp pn, Dp = sc * pp → Dp * (fD * pn) = (sc * fD) * (pp * pn)`
    6. `colourMassPsWeakScaleForm` (`dad9764c`/`ac9b0379`/`e604ea81`, weak `p_s >= 1` scaling):
         `∀ ps a b, 1 ≤ ps → a ≤ b → ps * a ≤ ps * b`
    7. `colourMassPsStrictScaleForm` (`dad9764c`/`ac9b0379`/`e604ea81`, strict `p_s >= 1` scaling):
         `∀ ps a b, 1 ≤ ps → a < b → ps * a < ps * b`
    8. `w8DirectGridScale128Form` (`e604ea81`, direct grid `2^(g+7) = 128 * 2^g` strict `p_s` scaling):
         `∀ ps a b, 1 ≤ ps → a < b → 128 * (ps * a) < 128 * (ps * b)`
    9. `antitoneZeroCollapseForm` (`37791c4d` `FiniteLineBands.anti` / `.vanishing`):
         `∀ a b c, c ≤ b → b ≤ a → a = 0 → c = 0`
   10. `dyadicToleranceSepForm` (`37791c4d` `FiniteLineBands.intersection` dyadic separation):
         `∀ err dist, err < dist → ¬(dist ≤ err)`

  Pure Lean 4 (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, 100% kernel-checked,
  standard Lean axioms only, 100% computable).
-/
import ProtocolC.TargetCalculus
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.Phase19DistinctnessAndPAAxiomsRW
import ProtocolC.PASemiringLawsRW
import ProtocolC.PAOrderAndInequalityLawsRW
import ProtocolC.D4AndE11BudgetInequalitiesRW

namespace ProtocolC.CompiledR2Phase27ErgodicAndBandsRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.PAOrderAndInequalityLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW

/-! ## Part 1: Budget-Tracked `RWB` Combinator Layer Over `CertRW` & `ringCtx` -/

/-- A `checkDomain`-certified `CertRW` paired with a pure computable `Nat` upper bound on `rwLen`. -/
structure RWB (Γ : List NNFForm) where
  cert : CertRW Γ
  bound : Nat
  hle : rwLen cert.1 ≤ bound

private theorem strLen_Exists : "Exists".length = 6 := rfl
private theorem strLen_All : "All".length = 3 := rfl

private theorem substTerm_lt20_loc {x : Nat} {s t : Term} (hx : 20 ≤ x) (ht : maxVarTerm t < 20) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)

private theorem freeFor_lt20_loc {x y : Nat} {s : Term} {φ : NNFForm}
    (hy : 20 ≤ y) (hs : maxVarTerm s < 20) (hf : freeForTermNNF x s φ = true) :
    freeForTermNNF x s (.ex y φ) = true := by
  simp only [freeForTermNNF]
  split
  · rfl
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    exact ⟨fun hm => by have := termVars_le_maxVarTerm hm; omega, hf⟩

private theorem not_mem_termVars_of_gt_loc {v : Nat} {t : Term} (h : maxVarTerm t < v) :
    v ∉ termVars t :=
  fun hm => by have := termVars_le_maxVarTerm hm; omega

private theorem not_mem_freeVarsNNF_leW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (leFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt_loc ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt_loc hb h2

private theorem not_mem_freeVarsNNF_notLeW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLeFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt_loc ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt_loc hb h2

private theorem not_mem_freeVarsNNF_ltW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (ltFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt_loc ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt_loc hb h2

private theorem not_mem_freeVarsNNF_notLtW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLtFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt_loc ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt_loc hb h2

private theorem not_mem_freeVarsNNF_neq_loc {v : Nat} {a b : Term}
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (.neq a b) := by
  simp only [freeVarsNNF, List.mem_append]
  rintro (h1 | h2)
  · exact not_mem_termVars_of_gt_loc ha h1
  · exact not_mem_termVars_of_gt_loc hb h2

/-- Cast an `RWB` along a sequent equality (zero overhead). -/
def bCast {Γ Δ : List NNFForm} (h : Γ = Δ) (p : RWB Γ) : RWB Δ :=
  ⟨certCast h p.cert, p.bound, by rw [certCast_rwLen]; exact p.hle⟩

/-- Weaken an `RWB` to any no-shadowing superset sequent (zero `rwLen` overhead!). -/
def bWk {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (hΔ : noShadowSeq Δ) (p : RWB Γ) : RWB Δ :=
  ⟨certWk hsub hΔ p.cert, p.bound, by rw [certWk_rwLen]; exact p.hle⟩

/-- Lift a closed `RWB [φ]` into `RWB (φ :: side)`. -/
def bLift {φ : NNFForm} {side : List NNFForm} (hφ : noShadowingNNF [] [] φ = true)
    (hside : noShadowSeq side) (p : RWB [φ]) : RWB (φ :: side) :=
  bWk (fun f hf => by simp at hf; subst hf; exact List.mem_cons_self)
    (noShadowSeq_cons_of hφ hside) p

/-- Swap the top two formulas of a sequent (zero overhead). -/
def bSwap2 {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : RWB (a :: b :: s)) : RWB (b :: a :: s) :=
  bWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    (noShadowSeq_cons_of hb (noShadowSeq_cons_of ha hs)) p

/-- Budget-tracked `Cut`. -/
def bCut {side : List NNFForm} (f : NNFForm) (hside : noShadowSeq side)
    (p1 : RWB (f :: side)) (p2 : RWB (dualNNF f :: side)) : RWB side :=
  ⟨certCut f hside p1.cert p2.cert,
   8 + 2 * seqWidth side + nnfLen f + p1.bound + p2.bound,
   by rw [certCut_rwLen]; have := p1.hle; have := p2.hle; omega⟩

/-- Budget-tracked `And` introduction. -/
def bAndIntro {side : List NNFForm} {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (pa : RWB (a :: side)) (pb : RWB (b :: side)) :
    RWB (.and a b :: side) :=
  ⟨certAndIntro ha hb hside pa.cert pb.cert,
   8 + seqWidth side + nnfLen (.and a b) + seqWidth (.and a b :: side) + pa.bound + pb.bound,
   by rw [certAndIntro_rwLen]; have := pa.hle; have := pb.hle; omega⟩

/-- Budget-tracked left `Or` introduction. -/
def bOrIntroLeft {side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : RWB (a :: side)) : RWB (.or a b :: side) :=
  ⟨certOrIntroLeft a b ha hb hside p.cert,
   7 + seqWidth side + nnfLen (.or a b) + seqWidth (.or a b :: side) + p.bound,
   by rw [certOrIntroLeft_rwLen]; have := p.hle; omega⟩

/-- Budget-tracked right `Or` introduction. -/
def bOrIntroRight {side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : RWB (b :: side)) : RWB (.or a b :: side) :=
  ⟨certOrIntroRight a b ha hb hside p.cert,
   7 + seqWidth side + nnfLen (.or a b) + seqWidth (.or a b :: side) + p.bound,
   by rw [certOrIntroRight_rwLen]; have := p.hle; omega⟩

/-- Pack `[a, b] ++ s` into `[.or a b] ++ s`. -/
def bPackOr2 {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : RWB (a :: b :: s)) : RWB (.or a b :: s) :=
  have hor : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let p1 := bOrIntroLeft a b ha hb (noShadowSeq_cons_of hb hs) p
  let p2 := bOrIntroRight a b ha hb (noShadowSeq_cons_of hor hs) (bSwap2 hor hb hs p1)
  bWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ht) (noShadowSeq_cons_of hor hs) p2

/-- Budget-tracked `RWProof.exNum`. -/
def bExNum {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true)
    (hns : noShadowingNNF [] [] (.ex x body) = true) (hside : noShadowSeq side)
    (p : RWB (substNNF x t body :: side)) : RWB (.ex x body :: side) :=
  ⟨mkExNum x body t hfree hns hside p.cert,
   8 + seqWidth side + groupWidth [nnfLen (.ex x body), termLen t] +
     seqWidth (.ex x body :: side) + p.bound,
   by
     simp only [mkExNum, rwLen, strLen_Exists]
     have := p.hle; omega⟩

/-- Budget-tracked `RWProof.allNum`. -/
def bAllNum {side : List NNFForm} (x : Nat) (body : NNFForm) (e : Nat)
    (hfree : freeForTermNNF x (.var e) body = true)
    (heSide : ∀ q ∈ side, e ∉ freeVarsNNF q)
    (heF : e ∉ freeVarsNNF (.all x body))
    (hns : noShadowingNNF [] [] (.all x body) = true) (hside : noShadowSeq side)
    (p : RWB (substNNF x (.var e) body :: side)) : RWB (.all x body :: side) :=
  ⟨mkAllNum x body e hfree heSide heF hns hside p.cert,
   5 + seqWidth side + groupWidth [nnfLen (.all x body), e + 2] +
     seqWidth (.all x body :: side) + p.bound,
   by
     simp only [mkAllNum, rwLen, strLen_All]
     have := p.hle; omega⟩

/-- Wrap a universal binder `all x` over a formula in `ringCtx` (eigenvar `x` is fresh in `ringCtx`). -/
def bAllRing (x : Nat) {φ : NNFForm}
    (hns : noShadowingNNF [] [] (.all x φ) = true)
    (p : RWB (φ :: ringCtx)) : RWB (.all x φ :: ringCtx) :=
  bAllNum x φ x (freeForTermNNF_self x φ)
    (fun q hq => ringCtx_freeVars_nil q hq x)
    (by simp [freeVarsNNF]) hns noShadowSeq_ringCtx
    (bCast (by rw [substNNF_self]) p)

/-- Budget-tracked literal tautology `[dualNNF lit, lit]`. -/
def bLitTaut (lit : NNFForm) (hlit : isLiteralNNF lit = true) : RWB [dualNNF lit, lit] :=
  ⟨certLitTaut lit hlit, 13 + 3 * nnfLen lit, certLitTaut_rwLen_le lit hlit⟩

/-- Pull `.eq s t` from head `.neq s t :: side`. -/
def bLitHyp0 {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    RWB (.eq s t :: .neq s t :: side) :=
  bWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (bLitTaut (.eq s t) rfl)

/-- Pull `.eq s t` from depth-1 `φ :: .neq s t :: side`. -/
def bLitHyp1 {φ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side) :
    RWB (.eq s t :: φ :: .neq s t :: side) :=
  bWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ (noShadowSeq_cons_of rfl hside)))
    (bLitTaut (.eq s t) rfl)

/-- Pull `.eq s t` from depth-2 `φ1 :: φ2 :: .neq s t :: side`. -/
def bLitHyp2 {φ1 φ2 : NNFForm} {s t : Term} {side : List NNFForm}
    (h1 : noShadowingNNF [] [] φ1 = true) (h2 : noShadowingNNF [] [] φ2 = true)
    (hside : noShadowSeq side) :
    RWB (.eq s t :: φ1 :: φ2 :: .neq s t :: side) :=
  bWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of h1 (noShadowSeq_cons_of h2 (noShadowSeq_cons_of rfl hside))))
    (bLitTaut (.eq s t) rfl)

/-- Budget-tracked equality reflexivity in any side context. -/
def bRefl {side : List NNFForm} (hside : noShadowSeq side) (t : Term) :
    RWB (.eq t t :: side) :=
  bLift rfl hside ⟨certEqRefl t, 15 + 3 * termLen t, Nat.le_of_eq (certEqRefl_rwLen t)⟩

/-- Budget-tracked equality symmetry in any side context. -/
def bSymm {side : List NNFForm} (hside : noShadowSeq side) {s t : Term}
    (p : RWB (.eq s t :: side)) : RWB (.eq t s :: side) :=
  let sRes := .eq t s :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pW : RWB (.eq s t :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  let pSym : RWB (.neq s t :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes)
      ⟨certEqSymm s t, 85 + 17 * termLen s + 8 * termLen t, certEqSymm_rwLen_le s t⟩
  bCut (.eq s t) hRes pW pSym

/-- Budget-tracked equality transitivity in any side context. -/
def bTrans {side : List NNFForm} (hside : noShadowSeq side) {a b c : Term}
    (p1 : RWB (.eq a b :: side)) (p2 : RWB (.eq b c :: side)) :
    RWB (.eq a c :: side) :=
  let sAC := .eq a c :: side
  have hAC : noShadowSeq sAC := noShadowSeq_cons_of rfl hside
  let pTr : RWB (.neq a b :: .neq b c :: sAC) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hAC))
      ⟨certEqTrans a b c, 33 + 5 * termLen a + 3 * termLen b + 3 * termLen c, certEqTrans_rwLen_le a b c⟩
  let p1W : RWB (.eq a b :: .neq b c :: sAC) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hAC)) p1
  let pMid : RWB (.neq b c :: sAC) :=
    bCut (.eq a b) (noShadowSeq_cons_of rfl hAC) p1W pTr
  let p2W : RWB (.eq b c :: sAC) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hAC) p2
  bCut (side := sAC) (.eq b c) hAC p2W pMid

/-- Budget-tracked successor congruence. -/
def bSuccCong {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (p : RWB (.eq a b :: side)) : RWB (.eq (.succ a) (.succ b) :: side) :=
  let sRes := .eq (.succ a) (.succ b) :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pC : RWB (.neq a b :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes)
      ⟨certSuccCong a b, 85 + 17 * termLen a + 7 * termLen b, certSuccCong_rwLen_le a b⟩
  let pW : RWB (.eq a b :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  bCut (side := sRes) (.eq a b) hRes pW pC

/-- Budget-tracked left addition congruence `a = b → a + c = b + c`. -/
def bAddCongL {side : List NNFForm} (hside : noShadowSeq side) {a b : Term} (c : Term)
    (p : RWB (.eq a b :: side)) : RWB (.eq (.add a c) (.add b c) :: side) :=
  let sRes := .eq (.add a c) (.add b c) :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pC : RWB (.neq a b :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes)
      ⟨certAddCongLeft a b c, 90 + 18 * termLen a + 7 * termLen b + 18 * termLen c,
       certAddCongLeft_rwLen_le a b c⟩
  let pW : RWB (.eq a b :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  bCut (side := sRes) (.eq a b) hRes pW pC

/-- Budget-tracked right addition congruence `b = c → a + b = a + c`. -/
def bAddCongR {side : List NNFForm} (hside : noShadowSeq side) (a : Term) {b c : Term}
    (p : RWB (.eq b c :: side)) : RWB (.eq (.add a b) (.add a c) :: side) :=
  let sRes := .eq (.add a b) (.add a c) :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pC : RWB (.neq b c :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes)
      ⟨certAddCongRight a b c, 90 + 18 * termLen b + 7 * termLen c + 18 * termLen a,
       certAddCongRight_rwLen_le a b c⟩
  let pW : RWB (.eq b c :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  bCut (side := sRes) (.eq b c) hRes pW pC

/-- Budget-tracked two-sided addition congruence. -/
def bAddCong {side : List NNFForm} (hside : noShadowSeq side) {a b c d : Term}
    (p1 : RWB (.eq a b :: side)) (p2 : RWB (.eq c d :: side)) :
    RWB (.eq (.add a c) (.add b d) :: side) :=
  bTrans hside (bAddCongL hside c p1) (bAddCongR hside b p2)

/-- Budget-tracked left multiplication congruence `a = b → a * c = b * c`. -/
def bMulCongL {side : List NNFForm} (hside : noShadowSeq side) {a b : Term} (c : Term)
    (p : RWB (.eq a b :: side)) : RWB (.eq (.mul a c) (.mul b c) :: side) :=
  let sRes := .eq (.mul a c) (.mul b c) :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pC : RWB (.neq a b :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes)
      ⟨certMulCongLeft a b c, 90 + 18 * termLen a + 7 * termLen b + 18 * termLen c,
       certMulCongLeft_rwLen_le a b c⟩
  let pW : RWB (.eq a b :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  bCut (side := sRes) (.eq a b) hRes pW pC

/-- Budget-tracked right multiplication congruence `b = c → a * b = a * c`. -/
def bMulCongR {side : List NNFForm} (hside : noShadowSeq side) (a : Term) {b c : Term}
    (p : RWB (.eq b c :: side)) : RWB (.eq (.mul a b) (.mul a c) :: side) :=
  let sRes := .eq (.mul a b) (.mul a c) :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pC : RWB (.neq b c :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes)
      ⟨certMulCongRight a b c, 90 + 18 * termLen b + 7 * termLen c + 18 * termLen a,
       certMulCongRight_rwLen_le a b c⟩
  let pW : RWB (.eq b c :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  bCut (side := sRes) (.eq b c) hRes pW pC

/-- Budget-tracked 1-variable instantiation of `∀ v20, l = r` from `ringCtx`. -/
def bInst1Eq {side : List NNFForm} (hside : noShadowSeq side)
    (l r s : Term) (hmem : dualNNF (.all 20 (.eq l r)) ∈ side) :
    RWB (.eq (substTerm 20 s l) (substTerm 20 s r) :: side) :=
  let ls := substTerm 20 s l
  let rs := substTerm 20 s r
  let pAx : RWB [.neq ls rs, .eq ls rs] := bLitTaut (.eq ls rs) rfl
  let pW : RWB (substNNF 20 s (.neq l r) :: .eq ls rs :: side) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pAx
  let pEx : RWB (.ex 20 (.neq l r) :: .eq ls rs :: side) :=
    bExNum 20 (.neq l r) s rfl rfl (noShadowSeq_cons_of rfl hside) pW
  bWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_of_mem _ hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ht) (noShadowSeq_cons_of rfl hside) pEx

/-- Budget-tracked 2-variable instantiation of `∀ v20 ∀ v21, l = r` from `ringCtx`. -/
def bInst2Eq {side : List NNFForm} (hside : noShadowSeq side)
    (l r s t : Term) (hs : maxVarTerm s < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.eq l r))) ∈ side) :
    RWB (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r)) :: side) :=
  let ls := substTerm 21 t (substTerm 20 s l)
  let rs := substTerm 21 t (substTerm 20 s r)
  let pAx : RWB [.neq ls rs, .eq ls rs] := bLitTaut (.eq ls rs) rfl
  let pW : RWB (substNNF 21 t (substNNF 20 s (.neq l r)) :: .eq ls rs :: side) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pAx
  let pEx1 : RWB (.ex 21 (substNNF 20 s (.neq l r)) :: .eq ls rs :: side) :=
    bExNum 21 (substNNF 20 s (.neq l r)) t rfl rfl (noShadowSeq_cons_of rfl hside) pW
  let pEx1' : RWB (substNNF 20 s (.ex 21 (.neq l r)) :: .eq ls rs :: side) :=
    bCast (by simp [substNNF]) pEx1
  let pEx0 : RWB (.ex 20 (.ex 21 (.neq l r)) :: .eq ls rs :: side) :=
    bExNum 20 (.ex 21 (.neq l r)) s (freeFor_lt20_loc (by omega) hs rfl) rfl
      (noShadowSeq_cons_of rfl hside) pEx1'
  bWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_of_mem _ hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ht) (noShadowSeq_cons_of rfl hside) pEx0

/-- Budget-tracked 3-variable instantiation of `∀ v20 ∀ v21 ∀ v22, l = r` from `ringCtx`. -/
def bInst3Eq {side : List NNFForm} (hside : noShadowSeq side)
    (l r s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.all 22 (.eq l r)))) ∈ side) :
    RWB (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
             (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side) :=
  let ls := substTerm 22 u (substTerm 21 t (substTerm 20 s l))
  let rs := substTerm 22 u (substTerm 21 t (substTerm 20 s r))
  let pAx : RWB [.neq ls rs, .eq ls rs] := bLitTaut (.eq ls rs) rfl
  let pW : RWB (substNNF 22 u (substNNF 21 t (substNNF 20 s (.neq l r))) :: .eq ls rs :: side) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) pAx
  let pEx2 : RWB (.ex 22 (substNNF 21 t (substNNF 20 s (.neq l r))) :: .eq ls rs :: side) :=
    bExNum 22 (substNNF 21 t (substNNF 20 s (.neq l r))) u rfl rfl (noShadowSeq_cons_of rfl hside) pW
  let pEx2' : RWB (substNNF 21 t (.ex 22 (substNNF 20 s (.neq l r))) :: .eq ls rs :: side) :=
    bCast (by simp [substNNF]) pEx2
  let pEx1 : RWB (.ex 21 (.ex 22 (substNNF 20 s (.neq l r))) :: .eq ls rs :: side) :=
    bExNum 21 (.ex 22 (substNNF 20 s (.neq l r))) t (freeFor_lt20_loc (by omega) ht rfl) rfl
      (noShadowSeq_cons_of rfl hside) pEx2'
  let pEx1' : RWB (substNNF 20 s (.ex 21 (.ex 22 (.neq l r))) :: .eq ls rs :: side) :=
    bCast (by simp [substNNF]) pEx1
  let pEx0 : RWB (.ex 20 (.ex 21 (.ex 22 (.neq l r))) :: .eq ls rs :: side) :=
    bExNum 20 (.ex 21 (.ex 22 (.neq l r))) s
      (freeFor_lt20_loc (by omega) hs (freeFor_lt20_loc (by omega) hs rfl)) rfl
      (noShadowSeq_cons_of rfl hside) pEx1'
  bWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | htail
    · exact List.mem_cons_of_mem _ hmem
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ htail) (noShadowSeq_cons_of rfl hside) pEx0

def bAddComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 20) : RWB (.eq (.add s t) (.add t s) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_loc (x := 21) (by decide) hs])
    (bInst2Eq hside (.add (.var 20) (.var 21)) (.add (.var 21) (.var 20)) s t hs
      (hr _ (by simp [ringCtx, ringLaws, addComm20Form])))

def bAddAssoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    RWB (.eq (.add (.add s t) u) (.add s (.add t u)) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_loc (x := 21) (by decide) hs,
      substTerm_lt20_loc (x := 22) (by decide) hs, substTerm_lt20_loc (x := 22) (by decide) ht])
    (bInst3Eq hside (.add (.add (.var 20) (.var 21)) (.var 22))
      (.add (.var 20) (.add (.var 21) (.var 22))) s t u hs ht
      (hr _ (by simp [ringCtx, ringLaws, addAssoc20Form])))

def bMulComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 20) : RWB (.eq (.mul s t) (.mul t s) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_loc (x := 21) (by decide) hs])
    (bInst2Eq hside (.mul (.var 20) (.var 21)) (.mul (.var 21) (.var 20)) s t hs
      (hr _ (by simp [ringCtx, ringLaws, mulComm20Form])))

def bMulAssoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    RWB (.eq (.mul (.mul s t) u) (.mul s (.mul t u)) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_loc (x := 21) (by decide) hs,
      substTerm_lt20_loc (x := 22) (by decide) hs, substTerm_lt20_loc (x := 22) (by decide) ht])
    (bInst3Eq hside (.mul (.mul (.var 20) (.var 21)) (.var 22))
      (.mul (.var 20) (.mul (.var 21) (.var 22))) s t u hs ht
      (hr _ (by simp [ringCtx, ringLaws, mulAssoc20Form])))

def bMulLDist {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) :
    RWB (.eq (.mul s (.add t u)) (.add (.mul s t) (.mul s u)) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_loc (x := 21) (by decide) hs,
      substTerm_lt20_loc (x := 22) (by decide) hs, substTerm_lt20_loc (x := 22) (by decide) ht])
    (bInst3Eq hside (.mul (.var 20) (.add (.var 21) (.var 22)))
      (.add (.mul (.var 20) (.var 21)) (.mul (.var 20) (.var 22))) s t u hs ht
      (hr _ (by simp [ringCtx, ringLaws, mulLDist20Form])))

def bMulRDist {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20) (hu : maxVarTerm u < 20) :
    RWB (.eq (.mul (.add s t) u) (.add (.mul s u) (.mul t u)) :: side) :=
  have hst : maxVarTerm (.add s t) < 20 := by simp [maxVarTerm]; omega
  bTrans hside (bMulComm hside hr (.add s t) u hst)
    (bTrans hside (bMulLDist hside hr u s t hu hs)
      (bAddCong hside (bMulComm hside hr u s hu) (bMulComm hside hr u t hu)))

def bAddSuccL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (s t : Term) (hs : maxVarTerm s < 20) :
    RWB (.eq (.add (.succ s) t) (.succ (.add s t)) :: side) :=
  bCast (by simp [substTerm, substTerm_lt20_loc (x := 21) (by decide) hs])
    (bInst2Eq hside (.add (.succ (.var 20)) (.var 21)) (.succ (.add (.var 20) (.var 21))) s t hs
      (hr _ (by simp [ringCtx, ringLaws, addSuccL20Form])))

def bAddZeroL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (t : Term) :
    RWB (.eq (.add .zero t) t :: side) :=
  bCast (by simp [substTerm])
    (bInst1Eq hside (.add .zero (.var 20)) (.var 20) t
      (hr _ (by simp [ringCtx, ringLaws, addZeroL20Form])))

def bAddZeroR {side : List NNFForm} (hside : noShadowSeq side) (t : Term) :
    RWB (.eq (.add t .zero) t :: side) :=
  bLift rfl hside ⟨certAddZero t, 155 + 18 * termLen t, certAddZero_rwLen_le t⟩

def bAddSuccR {side : List NNFForm} (hside : noShadowSeq side) (s t : Term) :
    RWB (.eq (.add s (.succ t)) (.succ (.add s t)) :: side) :=
  bLift rfl hside ⟨certAddSuccS s t, 1200 + 280 * termLen s + 40 * termLen t, certAddSuccS_rwLen_le s t⟩

def bMulOneL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (t : Term) :
    RWB (.eq (.mul (.succ .zero) t) t :: side) :=
  bCast (by simp [substTerm])
    (bInst1Eq hside (.mul (.succ .zero) (.var 20)) (.var 20) t
      (hr _ (by simp [ringCtx, ringLaws, mulOneL20Form])))

def bMulOneR {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : maxVarTerm t < 20) : RWB (.eq (.mul t (.succ .zero)) t :: side) :=
  bTrans hside (bMulComm hside hr t (.succ .zero) ht) (bMulOneL hside hr t)

def bMulSuccR {side : List NNFForm} (hside : noShadowSeq side) (s t : Term) :
    RWB (.eq (.mul s (.succ t)) (.add (.mul s t) s) :: side) :=
  bLift rfl hside ⟨certMulSuccS s t, 1200 + 380 * termLen s + 40 * termLen t, certMulSuccS_rwLen_le s t⟩

def bMulLeftComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    RWB (.eq (.mul a (.mul b c)) (.mul b (.mul a c)) :: side) :=
  bTrans hside (bSymm hside (bMulAssoc hside hr a b c ha hb))
    (bTrans hside (bMulCongL hside c (bMulComm hside hr a b ha))
      (bMulAssoc hside hr b a c hb ha))

/-- Budget-tracked left additive cancellation in `ringCtx`: `c + a = c + b → a = b`. -/
def bAddCancelL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b c : Term} (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (p : RWB (.eq (.add c a) (.add c b) :: side)) : RWB (.eq a b :: side) :=
  let sRes := .eq a b :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let body := NNFForm.and (.eq (.add (.var 22) (.var 20)) (.add (.var 22) (.var 21)))
                          (.neq (.var 20) (.var 21))
  let pLeft : RWB (.eq (.add c a) (.add c b) :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  let pRight : RWB (.neq a b :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes) (bLitTaut (.eq a b) rfl)
  let pAnd : RWB (.and (.eq (.add c a) (.add c b)) (.neq a b) :: sRes) :=
    bAndIntro rfl rfl hRes pLeft pRight
  have hSubEq : substNNF 22 c (substNNF 21 b (substNNF 20 a body)) =
      .and (.eq (.add c a) (.add c b)) (.neq a b) := by
    simp [body, substNNF, substTerm,
      substTerm_lt20_loc (x := 21) (by decide) ha,
      substTerm_lt20_loc (x := 22) (by decide) ha,
      substTerm_lt20_loc (x := 22) (by decide) hb]
  let pAnd' : RWB (substNNF 22 c (substNNF 21 b (substNNF 20 a body)) :: sRes) :=
    bCast (by rw [hSubEq]) pAnd
  let pEx2 : RWB (.ex 22 (substNNF 21 b (substNNF 20 a body)) :: sRes) :=
    bExNum 22 (substNNF 21 b (substNNF 20 a body)) c rfl rfl hRes pAnd'
  let pEx2' : RWB (substNNF 21 b (.ex 22 (substNNF 20 a body)) :: sRes) :=
    bCast (by simp [substNNF]) pEx2
  let pEx1 : RWB (.ex 21 (.ex 22 (substNNF 20 a body)) :: sRes) :=
    bExNum 21 (.ex 22 (substNNF 20 a body)) b (freeFor_lt20_loc (by decide) hb rfl) rfl hRes pEx2'
  let pEx1' : RWB (substNNF 20 a (.ex 21 (.ex 22 body)) :: sRes) :=
    bCast (by simp [substNNF]) pEx1
  let pEx0 : RWB (.ex 20 (.ex 21 (.ex 22 body)) :: sRes) :=
    bExNum 20 (.ex 21 (.ex 22 body)) a
      (freeFor_lt20_loc (by decide) ha (freeFor_lt20_loc (by decide) ha rfl)) rfl hRes pEx1'
  bWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | ht
    · exact List.mem_cons_of_mem _ (hr _ (by simp [ringCtx, ringLaws, addCancelL20Form, body, dualNNF]))
    · exact ht) hRes pEx0

/-- Budget-tracked `a + b = 0 → a = 0` from `PAOrderAndInequalityLawsRW.certAddEqZeroLeftAt`. -/
def bAddEqZeroLeft {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (p : RWB (.eq (.add a b) .zero :: side)) : RWB (.eq a .zero :: side) :=
  let sRes := .eq a .zero :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pW : RWB (.eq (.add a b) .zero :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  let pLaw : RWB (.neq (.add a b) .zero :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes)
      ⟨certAddEqZeroLeftAt a b,
       3500 + 450 * termLen a + 450 * termLen b + 2 ^ 16,
       Nat.le_trans (certAddEqZeroLeftAt_rwLen_le a b)
         (Nat.add_le_add_left (Nat.le_of_lt certAddEqZeroLeft_rwLen_lt) _)⟩
  bCut (side := sRes) (.eq (.add a b) .zero) hRes pW pLaw

/-- Budget-tracked `a * b = 0 → a = 0 ∨ b = 0` from `PAOrderAndInequalityLawsRW.certMulEqZeroAt`. -/
def bMulEqZero {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (p : RWB (.eq (.mul a b) .zero :: side)) : RWB (.or (.eq a .zero) (.eq b .zero) :: side) :=
  let sRes := .or (.eq a .zero) (.eq b .zero) :: side
  have hRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pW : RWB (.eq (.mul a b) .zero :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hRes) p
  let pLaw : RWB (.neq (.mul a b) .zero :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self)
      (noShadowSeq_cons_of rfl hRes)
      ⟨certMulEqZeroAt a b,
       7500 + 700 * termLen a + 700 * termLen b + 2 ^ 19,
       Nat.le_trans (certMulEqZeroAt_rwLen_le a b)
         (Nat.add_le_add_left (Nat.le_of_lt certMulEqZero_rwLen_lt) _)⟩
  bCut (side := sRes) (.eq (.mul a b) .zero) hRes pW pLaw

/-- Budget-tracked `S(t) = 0 → False` (derives empty conclusion `side`). -/
def bSuccEqZeroElim {side : List NNFForm} (hside : noShadowSeq side) {t : Term}
    (p : RWB (.eq (.succ t) .zero :: side)) : RWB side :=
  let pNe : RWB (.neq (.succ t) .zero :: side) :=
    bLift rfl hside ⟨certSuccNonZero t, 160 + 12 * termLen t, certSuccNonZero_rwLen_le t⟩
  bCut (.eq (.succ t) .zero) hside p pNe

/-! ## Part 2: Budget-Tracked `O(log n)` Binary Successor & Addition Inside `ringCtx` -/

private def bBinSuccStep {side : List NNFForm} (hside : noShadowSeq side)
    (n : Nat) (pRec : RWB (.eq (.succ (binTerm ((n + 2) / 2))) (binTerm ((n + 2) / 2 + 1)) :: side)) :
    RWB (.eq (.succ (binTerm (n + 2))) (binTerm (n + 3)) :: side) :=
  if hev : (n + 2) % 2 = 0 then
    have hne : ((n + 3) % 2 == 0) = false := beq_false_of_ne (by omega)
    have hdiv : (n + 3) / 2 = (n + 2) / 2 := by omega
    bCast (by
      congr 1
      rw [binTerm_step n, binTerm_step (n + 1)]
      simp only [hev, beq_self_eq_true, ↓reduceIte, hne, Bool.false_eq_true, hdiv])
      (bRefl hside (.succ (.mul (.succ (.succ .zero)) (binTerm ((n + 2) / 2)))))
  else
    have hne : ((n + 2) % 2 == 0) = false := beq_false_of_ne hev
    have hev' : (n + 3) % 2 = 0 := by omega
    have hdiv' : (n + 3) / 2 = (n + 2) / 2 + 1 := by omega
    let q := (n + 2) / 2
    let t2 : Term := .succ (.succ .zero)
    let p1 : RWB (.eq (.mul t2 (.succ (binTerm q)))
                      (.succ (.succ (.mul t2 (binTerm q)))) :: side) :=
      bTrans hside (bMulSuccR hside t2 (binTerm q))
        (bTrans hside (bAddSuccR hside (.mul t2 (binTerm q)) (.succ .zero))
          (bSuccCong hside
            (bTrans hside (bAddSuccR hside (.mul t2 (binTerm q)) .zero)
              (bSuccCong hside (bAddZeroR hside (.mul t2 (binTerm q)))))))
    let p2 := bTrans hside (bSymm hside p1) (bMulCongR hside t2 pRec)
    bCast (by
      congr 1
      have hL : binTerm (n + 2) = .succ (.mul t2 (binTerm q)) := by
        rw [binTerm_step n, hne]; rfl
      have hR : binTerm (n + 3) = .mul t2 (binTerm (q + 1)) := by
        rw [binTerm_step (n + 1), show ((n + 3) % 2 == 0) = true from beq_iff_eq.mpr hev', hdiv']; rfl
      rw [hL, hR]) p2

private def bBinSuccAux {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (fuel n : Nat) → n < fuel → RWB (.eq (.succ (binTerm n)) (binTerm (n + 1)) :: side)
  | 0, _, hfuel => False.elim (by omega)
  | _ + 1, 0, _ => bRefl hside (.succ .zero)
  | _ + 1, 1, _ =>
    bCast (by rfl) (bSymm hside (bMulOneR hside hr (.succ (.succ .zero)) (by decide)))
  | fuel + 1, n + 2, hfuel =>
    bBinSuccStep hside n (bBinSuccAux hside hr fuel ((n + 2) / 2) (by omega))

/-- Budget-tracked `O(log n)` binary successor `S(binTerm n) = binTerm (n + 1)`. -/
def bBinSucc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (n : Nat) :
    RWB (.eq (.succ (binTerm n)) (binTerm (n + 1)) :: side) :=
  bBinSuccAux hside hr (n + 1) n (Nat.lt_succ_self n)

private def bBinAddStep {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat)
    (pRec : RWB (.eq (.add (binTerm ((a + 2) / 2)) (binTerm ((b + 2) / 2)))
                     (binTerm ((a + 2) / 2 + (b + 2) / 2)) :: side)) :
    RWB (.eq (.add (binTerm (a + 2)) (binTerm (b + 2))) (binTerm ((a + 2) + (b + 2))) :: side) :=
  let qa := (a + 2) / 2
  let qb := (b + 2) / 2
  let t2 : Term := .succ (.succ .zero)
  have h2 : maxVarTerm t2 < 20 := by decide
  have hqa : maxVarTerm (binTerm qa) < 20 := by rw [maxVarTerm_binTerm]; omega
  let pEven : RWB (.eq (.add (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)))
                       (.mul t2 (binTerm (qa + qb))) :: side) :=
    bTrans hside (bSymm hside (bMulLDist hside hr t2 (binTerm qa) (binTerm qb) h2 hqa))
      (bMulCongR hside t2 pRec)
  if ha : (a + 2) % 2 = 0 then
    if hb : (b + 2) % 2 = 0 then
      have hab : ((a + 2) + (b + 2)) % 2 = 0 := by omega
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb := by omega
      bCast (by
        congr 1
        have hA : binTerm (a + 2) = .mul t2 (binTerm qa) := by rw [binTerm_step]; simp [ha, qa, t2]
        have hB : binTerm (b + 2) = .mul t2 (binTerm qb) := by rw [binTerm_step]; simp [hb, qb, t2]
        have hS : binTerm ((a + 2) + (b + 2)) = .mul t2 (binTerm (qa + qb)) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step]; simp [← hk, hab, hdiv, t2]
        rw [hA, hB, hS]) pEven
    else
      have hbn : ((b + 2) % 2 == 0) = false := beq_false_of_ne hb
      have hab : (((a + 2) + (b + 2)) % 2 == 0) = false := beq_false_of_ne (by omega)
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb := by omega
      let p := bTrans hside (bAddSuccR hside (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)))
        (bSuccCong hside pEven)
      bCast (by
        congr 1
        have hA : binTerm (a + 2) = .mul t2 (binTerm qa) := by
          rw [binTerm_step a, beq_iff_eq.mpr ha]; rfl
        have hB : binTerm (b + 2) = .succ (.mul t2 (binTerm qb)) := by
          rw [binTerm_step b, hbn]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .succ (.mul t2 (binTerm (qa + qb))) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, hab, hdiv]; rfl
        rw [hA, hB, hS]) p
  else
    have han : ((a + 2) % 2 == 0) = false := beq_false_of_ne ha
    have h2qa : maxVarTerm (.mul t2 (binTerm qa)) < 20 := by
      simp [maxVarTerm, t2, maxVarTerm_binTerm]
    if hb : (b + 2) % 2 = 0 then
      have hab : (((a + 2) + (b + 2)) % 2 == 0) = false := beq_false_of_ne (by omega)
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb := by omega
      let p := bTrans hside (bAddSuccL hside hr (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)) h2qa)
        (bSuccCong hside pEven)
      bCast (by
        congr 1
        have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm qa)) := by
          rw [binTerm_step a, han]; rfl
        have hB : binTerm (b + 2) = .mul t2 (binTerm qb) := by
          rw [binTerm_step b, beq_iff_eq.mpr hb]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .succ (.mul t2 (binTerm (qa + qb))) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, hab, hdiv]; rfl
        rw [hA, hB, hS]) p
    else
      have hbn : ((b + 2) % 2 == 0) = false := beq_false_of_ne hb
      have hab : ((a + 2) + (b + 2)) % 2 = 0 := by omega
      have hdiv : ((a + 2) + (b + 2)) / 2 = qa + qb + 1 := by omega
      let p1 := bTrans hside
        (bAddSuccL hside hr (.mul t2 (binTerm qa)) (.succ (.mul t2 (binTerm qb))) h2qa)
        (bSuccCong hside
          (bTrans hside (bAddSuccR hside (.mul t2 (binTerm qa)) (.mul t2 (binTerm qb)))
            (bSuccCong hside pEven)))
      let p2 : RWB (.eq (.mul t2 (.succ (binTerm (qa + qb))))
                        (.succ (.succ (.mul t2 (binTerm (qa + qb))))) :: side) :=
        bTrans hside (bMulSuccR hside t2 (binTerm (qa + qb)))
          (bTrans hside (bAddSuccR hside (.mul t2 (binTerm (qa + qb))) (.succ .zero))
            (bSuccCong hside
              (bTrans hside (bAddSuccR hside (.mul t2 (binTerm (qa + qb))) .zero)
                (bSuccCong hside (bAddZeroR hside (.mul t2 (binTerm (qa + qb))))))))
      let p3 := bTrans hside (bTrans hside p1 (bSymm hside p2))
        (bMulCongR hside t2 (bBinSucc hside hr (qa + qb)))
      bCast (by
        congr 1
        have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm qa)) := by
          rw [binTerm_step a, han]; rfl
        have hB : binTerm (b + 2) = .succ (.mul t2 (binTerm qb)) := by
          rw [binTerm_step b, hbn]; rfl
        have hS : binTerm ((a + 2) + (b + 2)) = .mul t2 (binTerm (qa + qb + 1)) := by
          have hk : (a + 2) + (b + 2) = (a + b + 2) + 2 := by omega
          rw [hk, binTerm_step, ← hk, beq_iff_eq.mpr hab, hdiv]; rfl
        rw [hA, hB, hS]) p3

private def bBinAddAux {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (fuel a b : Nat) → a + b < fuel →
    RWB (.eq (.add (binTerm a) (binTerm b)) (binTerm (a + b)) :: side)
  | 0, _, _, hfuel => False.elim (by omega)
  | _ + 1, 0, b, _ => bCast (by rw [Nat.zero_add]; rfl) (bAddZeroL hside hr (binTerm b))
  | _ + 1, a, 0, _ => bCast (by rw [Nat.add_zero]; rfl) (bAddZeroR hside (binTerm a))
  | _ + 1, 1, b, _ =>
    bCast (by rw [Nat.add_comm]; rfl)
      (bTrans hside (bAddSuccL hside hr .zero (binTerm b) (by decide))
        (bTrans hside (bSuccCong hside (bAddZeroL hside hr (binTerm b)))
          (bBinSucc hside hr b)))
  | _ + 1, a, 1, _ =>
    bCast (by rfl)
      (bTrans hside (bAddSuccR hside (binTerm a) .zero)
        (bTrans hside (bSuccCong hside (bAddZeroR hside (binTerm a)))
          (bBinSucc hside hr a)))
  | fuel + 1, a + 2, b + 2, hfuel =>
    bBinAddStep hside hr a b (bBinAddAux hside hr fuel ((a + 2) / 2) ((b + 2) / 2) (by omega))

/-- Budget-tracked `O(log n)` binary addition `binTerm a + binTerm b = binTerm (a + b)`. -/
def bBinAdd {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (a b : Nat) :
    RWB (.eq (.add (binTerm a) (binTerm b)) (binTerm (a + b)) :: side) :=
  bBinAddAux hside hr (a + b + 1) a b (Nat.lt_succ_self _)

/-! ## Part 3: All 10 R2 Phase-27 Ergodic & Vanishing Line-Band Theorems Inside `ringCtx` -/

/-! ### Theorem 1: Ergodic `27δ/32` Gap Algebra (`31δ/32 - δ/8 = 27δ/32`) -/

/-- `∀ g Sk, 31 * Sk ≤ g + 4 * Sk → 27 * Sk ≤ g`. -/
def ergodicGap27Delta32Form : NNFForm :=
  .all 0 (.all 1
    (.or (notLeFormW 10 (.mul (binTerm 31) (.var 1)) (.add (.var 0) (.mul (binTerm 4) (.var 1))))
         (leFormW 11 (.mul (binTerm 27) (.var 1)) (.var 0))))

def bErgodicGap27Delta32InRing : RWB (ergodicGap27Delta32Form :: ringCtx) :=
  let g : Term := .var 0
  let sk : Term := .var 1
  let w : Term := .var 10
  let t31 := binTerm 31
  let t27 := binTerm 27
  let t4  := binTerm 4
  let hyp : NNFForm := .neq (.add (.mul t31 sk) w) (.add g (.mul t4 sk))
  let side : List NNFForm := hyp :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  have h4s : maxVarTerm (.mul t4 sk) < 20 := by
    simp [maxVarTerm, t4, sk, maxVarTerm_binTerm]
  have h27s : maxVarTerm (.mul t27 sk) < 20 := by
    simp [maxVarTerm, t27, sk, maxVarTerm_binTerm]
  have h27 : maxVarTerm t27 < 20 := by rw [maxVarTerm_binTerm]; omega
  have h4  : maxVarTerm t4 < 20 := by rw [maxVarTerm_binTerm]; omega
  have h27sw : maxVarTerm (.add (.mul t27 sk) w) < 20 := by
    simp [maxVarTerm, t27, sk, w, maxVarTerm_binTerm]
  -- 1. `4*Sk + (27*Sk + w) = (4*Sk + 27*Sk) + w = (27*Sk + 4*Sk) + w = (27 + 4)*Sk + w = 31*Sk + w`
  let p1 : RWB (.eq (.add (.mul t4 sk) (.add (.mul t27 sk) w))
                    (.add (.add (.mul t4 sk) (.mul t27 sk)) w) :: side) :=
    bSymm hside (bAddAssoc hside hr (.mul t4 sk) (.mul t27 sk) w h4s h27s)
  let p2 : RWB (.eq (.add (.add (.mul t4 sk) (.mul t27 sk)) w)
                    (.add (.add (.mul t27 sk) (.mul t4 sk)) w) :: side) :=
    bAddCongL hside w (bAddComm hside hr (.mul t4 sk) (.mul t27 sk) h4s)
  let p3 : RWB (.eq (.add (.add (.mul t27 sk) (.mul t4 sk)) w)
                    (.add (.mul (.add t27 t4) sk) w) :: side) :=
    bAddCongL hside w (bSymm hside (bMulRDist hside hr t27 t4 sk h27 h4 (by decide)))
  let p4 : RWB (.eq (.add (.mul (.add t27 t4) sk) w) (.add (.mul t31 sk) w) :: side) :=
    bAddCongL hside w (bMulCongL hside sk (bBinAdd hside hr 27 4))
  -- 2. `31*Sk + w = g + 4*Sk = 4*Sk + g`
  let p5 : RWB (.eq (.add (.mul t31 sk) w) (.add g (.mul t4 sk)) :: side) :=
    bLitHyp0 noShadowSeq_ringCtx
  let p6 : RWB (.eq (.add g (.mul t4 sk)) (.add (.mul t4 sk) g) :: side) :=
    bAddComm hside hr g (.mul t4 sk) (by decide)
  let pAll : RWB (.eq (.add (.mul t4 sk) (.add (.mul t27 sk) w))
                      (.add (.mul t4 sk) g) :: side) :=
    bTrans hside p1 (bTrans hside p2 (bTrans hside p3 (bTrans hside p4 (bTrans hside p5 p6))))
  -- 3. Cancel `4*Sk` on the left → `27*Sk + w = g`!
  let pCancel : RWB (.eq (.add (.mul t27 sk) w) g :: side) :=
    bAddCancelL hside hr h27sw (by decide) pAll
  -- 4. Existentially introduce witness `v11 := v10`
  let pSub : RWB (substNNF 11 w (.eq (.add (.mul t27 sk) (.var 11)) g) :: side) :=
    bCast (by simp [substNNF, substTerm, t27, sk, g, w,
      substTerm_of_not_mem (show 11 ∉ termVars (binTerm 27) by rw [termVars_binTerm]; simp)]) pCancel
  let pEx : RWB (leFormW 11 (.mul t27 sk) g :: side) :=
    bExNum 11 (.eq (.add (.mul t27 sk) (.var 11)) g) w rfl rfl hside pSub
  -- 5. Universally close `v10` on the hypothesis
  let pSw : RWB (hyp :: leFormW 11 (.mul t27 sk) g :: ringCtx) :=
    bSwap2 rfl rfl noShadowSeq_ringCtx pEx
  let sGoal := leFormW 11 (.mul t27 sk) g :: ringCtx
  have hsGoal : noShadowSeq sGoal := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.mul t31 sk) (.add g (.mul t4 sk)) :: sGoal) :=
    bAllNum 10 hyp 10 (freeForTermNNF_self 10 hyp)
      (fun q hq => by
        simp only [sGoal, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_freeVarsNNF_leW (by decide)
            (by simp [maxVarTerm, t27, sk, maxVarTerm_binTerm]) (by decide)
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [hyp, freeVarsNNF]) rfl hsGoal
      (bCast (by rw [substNNF_self]) pSw)
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl pBody)

theorem bErgodicGap27Delta32InRing_bound_lt :
    bErgodicGap27Delta32InRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 2: Invariant-Event `zero_one` Midpoint Extremality Dichotomy (`AA1b` Form) -/

/-- `∀ M p q, p + q = M → M * p + q * p = p * p → p = 0 ∨ q = 0`. -/
def invariantEventZeroOneForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (.neq (.add (.var 1) (.var 2)) (.var 0))
      (.or (.neq (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 1))) (.mul (.var 1) (.var 1)))
           (.or (.eq (.var 1) .zero) (.eq (.var 2) .zero))))))

def bInvariantEventZeroOneInRing : RWB (invariantEventZeroOneForm :: ringCtx) :=
  let M : Term := .var 0
  let p : Term := .var 1
  let q : Term := .var 2
  let h1 : NNFForm := .neq (.add p q) M
  let h2 : NNFForm := .neq (.add (.mul M p) (.mul q p)) (.mul p p)
  let side : List NNFForm := h2 :: h1 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  -- `p*p + (q*p + q*p) = (p*p + q*p) + q*p = (p+q)*p + q*p = M*p + q*p = p*p = p*p + 0`
  let s1 := bSymm hside (bAddAssoc hside hr (.mul p p) (.mul q p) (.mul q p) (by decide) (by decide))
  let s2 := bAddCongL hside (.mul q p) (bSymm hside (bMulRDist hside hr p q p (by decide) (by decide) (by decide)))
  let s3 := bAddCongL hside (.mul q p) (bMulCongL hside p (bLitHyp1 rfl noShadowSeq_ringCtx))
  let s4 : RWB (.eq (.add (.mul M p) (.mul q p)) (.mul p p) :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let s5 := bSymm hside (bAddZeroR hside (.mul p p))
  let sAll := bTrans hside s1 (bTrans hside s2 (bTrans hside s3 (bTrans hside s4 s5)))
  -- Cancel `p*p` → `q*p + q*p = 0` → `q*p = 0` → `q = 0 ∨ p = 0` → `p = 0 ∨ q = 0`
  let sQP2 := bAddCancelL hside hr (by decide) (by decide) sAll
  let sQP := bAddEqZeroLeft hside sQP2
  let sQpOr : RWB (.or (.eq q .zero) (.eq p .zero) :: side) := bMulEqZero hside sQP
  -- Commute `q = 0 ∨ p = 0` to `p = 0 ∨ q = 0` via `bCut`!
  let sRes := .or (.eq p .zero) (.eq q .zero) :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pL : RWB (.neq q .zero :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes)
      (bOrIntroRight (.eq p .zero) (.eq q .zero) rfl rfl (noShadowSeq_cons_of rfl hside)
        (bLitHyp0 hside))
  let pR : RWB (.neq p .zero :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes)
      (bOrIntroLeft (.eq p .zero) (.eq q .zero) rfl rfl (noShadowSeq_cons_of rfl hside)
        (bLitHyp0 hside))
  let pDual := bAndIntro rfl rfl hsRes pL pR
  let sQpOrW : RWB (.or (.eq q .zero) (.eq p .zero) :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes) sQpOr
  let sGoal := bCut (.or (.eq q .zero) (.eq p .zero)) hsRes sQpOrW pDual
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) sGoal)
  let pOr2 := bPackOr2 rfl rfl noShadowSeq_ringCtx
    (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pOr2))

theorem bInvariantEventZeroOneInRing_bound_lt :
    bInvariantEventZeroOneInRing.bound < 2 ^ 20 := by decide

/-! ### Theorem 3: Invariant-Event Direct Idempotence Dichotomy (`M * p = p * p`) -/

/-- `∀ M p q, p + q = M → M * p = p * p → p = 0 ∨ q = 0`. -/
def invariantEventIdemZeroOneForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (.neq (.add (.var 1) (.var 2)) (.var 0))
      (.or (.neq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 1)))
           (.or (.eq (.var 1) .zero) (.eq (.var 2) .zero))))))

def bInvariantEventIdemZeroOneInRing : RWB (invariantEventIdemZeroOneForm :: ringCtx) :=
  let M : Term := .var 0
  let p : Term := .var 1
  let q : Term := .var 2
  let h1 : NNFForm := .neq (.add p q) M
  let h2 : NNFForm := .neq (.mul M p) (.mul p p)
  let side : List NNFForm := h2 :: h1 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  -- `p*p + q*p = (p+q)*p = M*p = p*p = p*p + 0` → `q*p = 0` → `p = 0 ∨ q = 0`
  let s1 := bSymm hside (bMulRDist hside hr p q p (by decide) (by decide) (by decide))
  let s2 := bMulCongL hside p (bLitHyp1 rfl noShadowSeq_ringCtx)
  let s3 : RWB (.eq (.mul M p) (.mul p p) :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let s4 := bSymm hside (bAddZeroR hside (.mul p p))
  let sAll := bTrans hside s1 (bTrans hside s2 (bTrans hside s3 s4))
  let sQP := bAddCancelL hside hr (by decide) (by decide) sAll
  let sQpOr := bMulEqZero hside sQP
  let sRes := .or (.eq p .zero) (.eq q .zero) :: side
  have hsRes : noShadowSeq sRes := noShadowSeq_cons_of rfl hside
  let pL : RWB (.neq q .zero :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes)
      (bOrIntroRight (.eq p .zero) (.eq q .zero) rfl rfl (noShadowSeq_cons_of rfl hside)
        (bLitHyp0 hside))
  let pR : RWB (.neq p .zero :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes)
      (bOrIntroLeft (.eq p .zero) (.eq q .zero) rfl rfl (noShadowSeq_cons_of rfl hside)
        (bLitHyp0 hside))
  let pDual := bAndIntro rfl rfl hsRes pL pR
  let sQpOrW : RWB (.or (.eq q .zero) (.eq p .zero) :: sRes) :=
    bWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl hsRes) sQpOr
  let sGoal := bCut (.or (.eq q .zero) (.eq p .zero)) hsRes sQpOrW pDual
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) sGoal)
  let pOr2 := bPackOr2 rfl rfl noShadowSeq_ringCtx
    (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pOr2))

theorem bInvariantEventIdemZeroOneInRing_bound_lt :
    bInvariantEventIdemZeroOneInRing.bound < 2 ^ 20 := by decide

/-! ### Theorem 4: Raw Product Factor Denominator Positivity (`1 ≤ C * d * 4^d`) -/

/-- Helper inside `ringCtx`: from `1 + w1 = a` and `1 + w2 = b`, derive `1 + (w2 + w1 * b) = a * b`. -/
private def bPosMulPos {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b w1 w2 : Term} (hw1 : maxVarTerm w1 < 20) (hb : maxVarTerm b < 20) (hw2 : maxVarTerm w2 < 20)
    (pa : RWB (.eq (.add (.succ .zero) w1) a :: side))
    (pb : RWB (.eq (.add (.succ .zero) w2) b :: side)) :
    RWB (.eq (.add (.succ .zero) (.add w2 (.mul w1 b))) (.mul a b) :: side) :=
  -- `1 + (w2 + w1*b) = (1 + w2) + w1*b = b + w1*b = 1*b + w1*b = (1 + w1)*b = a*b`
  let p1 := bSymm hside (bAddAssoc hside hr (.succ .zero) w2 (.mul w1 b) (by decide) hw2)
  let p2 := bAddCongL hside (.mul w1 b) pb
  let p3 := bAddCongL hside (.mul w1 b) (bSymm hside (bMulOneL hside hr b))
  let p4 := bSymm hside (bMulRDist hside hr (.succ .zero) w1 b (by decide) hw1 hb)
  let p5 := bMulCongL hside b pa
  bTrans hside p1 (bTrans hside p2 (bTrans hside p3 (bTrans hside p4 p5)))

/-- `∀ C d P4, 1 ≤ C → 1 ≤ d → 1 ≤ P4 → 1 ≤ (C * d) * P4`. -/
def factorDenPosForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.succ .zero) (.var 0))
      (.or (notLeFormW 11 (.succ .zero) (.var 1))
        (.or (notLeFormW 12 (.succ .zero) (.var 2))
             (leFormW 13 (.succ .zero) (.mul (.mul (.var 0) (.var 1)) (.var 2))))))))

def bFactorDenPosInRing : RWB (factorDenPosForm :: ringCtx) :=
  let C : Term := .var 0
  let d : Term := .var 1
  let P4 : Term := .var 2
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let w2 : Term := .var 12
  let h0 : NNFForm := .neq (.add (.succ .zero) w0) C
  let h1 : NNFForm := .neq (.add (.succ .zero) w1) d
  let h2 : NNFForm := .neq (.add (.succ .zero) w2) P4
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let pC : RWB (.eq (.add (.succ .zero) w0) C :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let pd : RWB (.eq (.add (.succ .zero) w1) d :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pP4 : RWB (.eq (.add (.succ .zero) w2) P4 :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let wCd : Term := .add w1 (.mul w0 d)
  let pCd : RWB (.eq (.add (.succ .zero) wCd) (.mul C d) :: side) :=
    bPosMulPos hside hr (by decide) (by decide) (by decide) pC pd
  let wAll : Term := .add w2 (.mul wCd P4)
  let pAll : RWB (.eq (.add (.succ .zero) wAll) (.mul (.mul C d) P4) :: side) :=
    bPosMulPos hside hr (by decide) (by decide) (by decide) pCd pP4
  -- Introduce `∃ v13` with witness `wAll`
  let pSub : RWB (substNNF 13 wAll (.eq (.add (.succ .zero) (.var 13)) (.mul (.mul C d) P4)) :: side) :=
    bCast (by simp [substNNF, substTerm, C, d, P4, wAll]) pAll
  let gGoal := leFormW 13 (.succ .zero) (.mul (.mul C d) P4)
  let pEx : RWB (gGoal :: side) :=
    bExNum 13 (.eq (.add (.succ .zero) (.var 13)) (.mul (.mul C d) P4)) wAll rfl rfl hside pSub
  -- Close `v12` → `notLeFormW 12 1 P4 ∨ gGoal`
  let s12 := gGoal :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 (.succ .zero) P4 :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun q hq => by
        simp only [s12, List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | hrc
        · exact not_mem_freeVarsNNF_leW (by decide) (by decide) (by decide)
        · exact not_mem_freeVarsNNF_neq_loc (by decide) (by decide)
        · exact not_mem_freeVarsNNF_neq_loc (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pEx))
  let g12 := NNFForm.or (notLeFormW 12 (.succ .zero) P4) gGoal
  let pOr12 : RWB (g12 :: h1 :: h0 :: ringCtx) :=
    bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  -- Close `v11` → `notLeFormW 11 1 d ∨ g12`
  let s11 := g12 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 (.succ .zero) d :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · simp only [g12, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_freeVarsNNF_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_freeVarsNNF_leW (by decide) (by decide) (by decide) hb
        · exact not_mem_freeVarsNNF_neq_loc (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr12))
  let g11 := NNFForm.or (notLeFormW 11 (.succ .zero) d) g12
  let pOr11 : RWB (g11 :: h0 :: ringCtx) :=
    bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  -- Close `v10` → `notLeFormW 10 1 C ∨ g11`
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) C :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, g12, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc)
          · exact not_mem_freeVarsNNF_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_freeVarsNNF_notLeW (by decide) (by decide) (by decide) hb
          · exact not_mem_freeVarsNNF_leW (by decide) (by decide) (by decide) hc
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bFactorDenPosInRing_bound_lt :
    bFactorDenPosInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 5: Raw Product Multiplicative Tabulate Step Coherence -/

/-- `∀ Dp fD sc pp pn, Dp = sc * pp → Dp * (fD * pn) = (sc * fD) * (pp * pn)`. -/
def factorTabulateStepForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (.or (.neq (.var 0) (.mul (.var 2) (.var 3)))
         (.eq (.mul (.var 0) (.mul (.var 1) (.var 4)))
              (.mul (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 4)))))))))

def bFactorTabulateStepInRing : RWB (factorTabulateStepForm :: ringCtx) :=
  let Dp : Term := .var 0
  let fD : Term := .var 1
  let sc : Term := .var 2
  let pp : Term := .var 3
  let pn : Term := .var 4
  let hyp : NNFForm := .neq Dp (.mul sc pp)
  let side : List NNFForm := hyp :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  -- `Dp*(fD*pn) = (sc*pp)*(fD*pn) = sc*(pp*(fD*pn)) = sc*(fD*(pp*pn)) = (sc*fD)*(pp*pn)`
  let p1 := bMulCongL hside (.mul fD pn) (bLitHyp0 noShadowSeq_ringCtx)
  let p2 := bMulAssoc hside hr sc pp (.mul fD pn) (by decide) (by decide)
  let p3 := bMulCongR hside sc (bMulLeftComm hside hr pp fD pn (by decide) (by decide))
  let p4 := bSymm hside (bMulAssoc hside hr sc fD (.mul pp pn) (by decide) (by decide))
  let pEq := bTrans hside p1 (bTrans hside p2 (bTrans hside p3 p4))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pEq)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl pBody))))

theorem bFactorTabulateStepInRing_bound_lt :
    bFactorTabulateStepInRing.bound < 2 ^ 18 := by decide

/-! ### Theorem 6: Positive Colour-Mass `p_s >= 1` Weak Scaling Invariance -/

/-- `∀ ps a b, 1 ≤ ps → a ≤ b → ps * a ≤ ps * b`. -/
def colourMassPsWeakScaleForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.succ .zero) (.var 0))
      (.or (notLeFormW 11 (.var 1) (.var 2))
           (leFormW 12 (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))))))

def bColourMassPsWeakScaleInRing : RWB (colourMassPsWeakScaleForm :: ringCtx) :=
  let ps : Term := .var 0
  let a : Term := .var 1
  let b : Term := .var 2
  let w : Term := .var 11
  let h1 : NNFForm := .neq (.add a w) b
  let side : List NNFForm := h1 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  -- `ps*a + ps*w = ps*(a + w) = ps*b`
  let pEq := bTrans hside
    (bSymm hside (bMulLDist hside hr ps a w (by decide) (by decide)))
    (bMulCongR hside ps (bLitHyp0 noShadowSeq_ringCtx))
  let pSub : RWB (substNNF 12 (.mul ps w) (.eq (.add (.mul ps a) (.var 12)) (.mul ps b)) :: side) :=
    bCast (by simp [substNNF, substTerm, ps, a, b, w]) pEq
  let gGoal := leFormW 12 (.mul ps a) (.mul ps b)
  let pEx := bExNum 12 (.eq (.add (.mul ps a) (.var 12)) (.mul ps b)) (.mul ps w) rfl rfl hside pSub
  let s11 := gGoal :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll11 : RWB (notLeFormW 11 a b :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_freeVarsNNF_leW (by decide) (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pEx))
  let pOr1 := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll11
  let pBody := bOrIntroRight (notLeFormW 10 (.succ .zero) ps)
    (.or (notLeFormW 11 a b) gGoal) rfl rfl noShadowSeq_ringCtx pOr1
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bColourMassPsWeakScaleInRing_bound_lt :
    bColourMassPsWeakScaleInRing.bound < 2 ^ 17 := by decide

/-! ### Theorem 7: Positive Colour-Mass `p_s >= 1` Strict Scaling Invariance -/

/-- Helper inside `ringCtx`: from `1 + k = ps` and `a + S(d) = b`, derive
    `ps * a + S(ps * d + k) = ps * b`. -/
private def bStrictScaleEq {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {ps a b k d : Term} (hps : maxVarTerm ps < 20) (ha : maxVarTerm a < 20)
    (pPs : RWB (.eq (.add (.succ .zero) k) ps :: side))
    (pLt : RWB (.eq (.add a (.succ d)) b :: side)) :
    RWB (.eq (.add (.mul ps a) (.succ (.add (.mul ps d) k))) (.mul ps b) :: side) :=
  -- `S(k) = S(0 + k) = S(0) + k = ps`
  let pSkEqPs : RWB (.eq (.succ k) ps :: side) :=
    bTrans hside (bSuccCong hside (bSymm hside (bAddZeroL hside hr k)))
      (bTrans hside (bSymm hside (bAddSuccL hside hr .zero k (by decide))) pPs)
  -- `S(ps*d + k) = ps*d + S(k) = ps*d + ps = ps * S(d)`
  let pStep1 := bSymm hside (bAddSuccR hside (.mul ps d) k)
  let pStep2 := bAddCongR hside (.mul ps d) pSkEqPs
  let pStep3 := bSymm hside (bMulSuccR hside ps d)
  let pS := bTrans hside pStep1 (bTrans hside pStep2 pStep3)
  -- `ps*a + S(ps*d + k) = ps*a + ps*S(d) = ps*(a + S(d)) = ps*b`
  bTrans hside (bAddCongR hside (.mul ps a) pS)
    (bTrans hside (bSymm hside (bMulLDist hside hr ps a (.succ d) hps ha))
      (bMulCongR hside ps pLt))

/-- `∀ ps a b, 1 ≤ ps → a < b → ps * a < ps * b`. -/
def colourMassPsStrictScaleForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.succ .zero) (.var 0))
      (.or (notLtFormW 11 (.var 1) (.var 2))
           (ltFormW 12 (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))))))

def bColourMassPsStrictScaleInRing : RWB (colourMassPsStrictScaleForm :: ringCtx) :=
  let ps : Term := .var 0
  let a : Term := .var 1
  let b : Term := .var 2
  let k : Term := .var 10
  let d : Term := .var 11
  let h0 : NNFForm := .neq (.add (.succ .zero) k) ps
  let h1 : NNFForm := .neq (.add a (.succ d)) b
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let pPs : RWB (.eq (.add (.succ .zero) k) ps :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pLt : RWB (.eq (.add a (.succ d)) b :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let wOut : Term := .add (.mul ps d) k
  let pEq := bStrictScaleEq hside hr (by decide) (by decide) pPs pLt
  let pSub : RWB (substNNF 12 wOut (.eq (.add (.mul ps a) (.succ (.var 12))) (.mul ps b)) :: side) :=
    bCast (by simp [substNNF, substTerm, ps, a, b, wOut]) pEq
  let gGoal := ltFormW 12 (.mul ps a) (.mul ps b)
  let pEx := bExNum 12 (.eq (.add (.mul ps a) (.succ (.var 12))) (.mul ps b)) wOut rfl rfl hside pSub
  -- Close `v11` → `notLtFormW 11 a b ∨ gGoal`
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLtFormW 11 a b :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_freeVarsNNF_ltW (by decide) (by decide) (by decide)
        · exact not_mem_freeVarsNNF_neq_loc (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let g11 := NNFForm.or (notLtFormW 11 a b) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  -- Close `v10` → `notLeFormW 10 1 ps ∨ g11`
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) ps :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_freeVarsNNF_notLtW (by decide) (by decide) (by decide) ha
          · exact not_mem_freeVarsNNF_ltW (by decide) (by decide) (by decide) hb
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bColourMassPsStrictScaleInRing_bound_lt :
    bColourMassPsStrictScaleInRing.bound < 2 ^ 18 := by decide

/-! ### Theorem 8: Direct-Grid `2^(g+7) = 128 * 2^g` Strict Positive Colour-Mass Scaling -/

/-- `∀ ps a b, 1 ≤ ps → a < b → 128 * (ps * a) < 128 * (ps * b)`. -/
def w8DirectGridScale128Form : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.succ .zero) (.var 0))
      (.or (notLtFormW 11 (.var 1) (.var 2))
           (ltFormW 12 (.mul (binTerm 128) (.mul (.var 0) (.var 1)))
                       (.mul (binTerm 128) (.mul (.var 0) (.var 2))))))))

def bW8DirectGridScale128InRing : RWB (w8DirectGridScale128Form :: ringCtx) :=
  let ps : Term := .var 0
  let a : Term := .var 1
  let b : Term := .var 2
  let k : Term := .var 10
  let d : Term := .var 11
  let t128 := binTerm 128
  let t127 := binTerm 127
  let h0 : NNFForm := .neq (.add (.succ .zero) k) ps
  let h1 : NNFForm := .neq (.add a (.succ d)) b
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  have h128 : maxVarTerm t128 < 20 := by rw [maxVarTerm_binTerm]; omega
  let pPs : RWB (.eq (.add (.succ .zero) k) ps :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pLt : RWB (.eq (.add a (.succ d)) b :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  -- Step 1: `ps * a + S(wMid) = ps * b`
  let wMid : Term := .add (.mul ps d) k
  let pMid : RWB (.eq (.add (.mul ps a) (.succ wMid)) (.mul ps b) :: side) :=
    bStrictScaleEq hside hr (by decide) (by decide) pPs pLt
  -- Step 2: `1 + binTerm 127 = binTerm 128` via `bBinSucc 127` + `bAddSuccL` + `bAddZeroL`
  let p128 : RWB (.eq (.add (.succ .zero) t127) t128 :: side) :=
    bTrans hside (bAddSuccL hside hr .zero t127 (by decide))
      (bTrans hside (bSuccCong hside (bAddZeroL hside hr t127)) (bBinSucc hside hr 127))
  -- Step 3: Apply `bStrictScaleEq` with `ps := 128`, `k := 127`!
  let wOut : Term := .add (.mul t128 wMid) t127
  let pEq : RWB (.eq (.add (.mul t128 (.mul ps a)) (.succ wOut)) (.mul t128 (.mul ps b)) :: side) :=
    bStrictScaleEq hside hr h128 (by decide) p128 pMid
  let pSub : RWB (substNNF 12 wOut (.eq (.add (.mul t128 (.mul ps a)) (.succ (.var 12)))
                                        (.mul t128 (.mul ps b))) :: side) :=
    bCast (by simp [substNNF, substTerm, t128, ps, a, b, wOut,
      substTerm_of_not_mem (show 12 ∉ termVars (binTerm 128) by rw [termVars_binTerm]; simp)]) pEq
  let gGoal := ltFormW 12 (.mul t128 (.mul ps a)) (.mul t128 (.mul ps b))
  let pEx := bExNum 12 (.eq (.add (.mul t128 (.mul ps a)) (.succ (.var 12)))
                            (.mul t128 (.mul ps b))) wOut rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLtFormW 11 a b :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_freeVarsNNF_ltW (by decide)
            (by simp [maxVarTerm, t128, ps, a, maxVarTerm_binTerm])
            (by simp [maxVarTerm, t128, ps, b, maxVarTerm_binTerm])
        · exact not_mem_freeVarsNNF_neq_loc (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let g11 := NNFForm.or (notLtFormW 11 a b) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) ps :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_freeVarsNNF_notLtW (by decide) (by decide) (by decide) ha
          · exact not_mem_freeVarsNNF_ltW (by decide)
              (by simp [maxVarTerm, t128, ps, a, maxVarTerm_binTerm])
              (by simp [maxVarTerm, t128, ps, b, maxVarTerm_binTerm]) hb
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bW8DirectGridScale128InRing_bound_lt :
    bW8DirectGridScale128InRing.bound < 2 ^ 20 := by decide

/-! ### Theorem 9: Horizontal Antitone Zero-Collapse (`37791c4d` `FiniteLineBands.anti` / `.vanishing`) -/

/-- `∀ a b c, c ≤ b → b ≤ a → a = 0 → c = 0`. -/
def antitoneZeroCollapseForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.var 2) (.var 1))
      (.or (notLeFormW 11 (.var 1) (.var 0))
        (.or (.neq (.var 0) .zero) (.eq (.var 2) .zero))))))

def bAntitoneZeroCollapseInRing : RWB (antitoneZeroCollapseForm :: ringCtx) :=
  let a : Term := .var 0
  let b : Term := .var 1
  let c : Term := .var 2
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let h0 : NNFForm := .neq (.add c w0) b
  let h1 : NNFForm := .neq (.add b w1) a
  let h2 : NNFForm := .neq a .zero
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  -- `c + (w0 + w1) = (c + w0) + w1 = b + w1 = a = 0` → `c = 0`
  let p0 : RWB (.eq (.add c w0) b :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add b w1) a :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq a .zero :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pSum := bTrans hside
    (bSymm hside (bAddAssoc hside hr c w0 w1 (by decide) (by decide)))
    (bTrans hside (bAddCongL hside w1 p0) (bTrans hside p1 p2))
  let pC0 : RWB (.eq c .zero :: side) := bAddEqZeroLeft hside pSum
  let pOr2 : RWB (.or h2 (.eq c .zero) :: h1 :: h0 :: ringCtx) :=
    bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pC0)
  let g2 := NNFForm.or h2 (.eq c .zero)
  let s11 := g2 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 b a :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · simp [g2, h2, a, c, freeVarsNNF, termVars]
        · exact not_mem_freeVarsNNF_neq_loc (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr2))
  let g11 := NNFForm.or (notLeFormW 11 b a) g2
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 c b :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_freeVarsNNF_notLeW (by decide) (by decide) (by decide) ha
          · simp [g2, h2, a, c, freeVarsNNF, termVars] at hb
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bAntitoneZeroCollapseInRing_bound_lt :
    bAntitoneZeroCollapseInRing.bound < 2 ^ 18 := by decide

/-! ### Theorem 10: Dyadic Tolerance Separation (`37791c4d` `FiniteLineBands.intersection`) -/

/-- `∀ err dist, err < dist → ¬(dist ≤ err)`. -/
def dyadicToleranceSepForm : NNFForm :=
  .all 0 (.all 1
    (.or (notLtFormW 10 (.var 0) (.var 1))
         (notLeFormW 11 (.var 1) (.var 0))))

def bDyadicToleranceSepInRing : RWB (dyadicToleranceSepForm :: ringCtx) :=
  let err : Term := .var 0
  let dist : Term := .var 1
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let h0 : NNFForm := .neq (.add err (.succ w0)) dist
  let h1 : NNFForm := .neq (.add dist w1) err
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  -- `err + S(w0 + w1) = err + (S(w0) + w1) = (err + S(w0)) + w1 = dist + w1 = err = err + 0`
  let p1 := bAddCongR hside err (bSymm hside (bAddSuccL hside hr w0 w1 (by decide)))
  let p2 := bSymm hside (bAddAssoc hside hr err (.succ w0) w1 (by decide) (by decide))
  let p3 := bAddCongL hside w1 (bLitHyp1 rfl noShadowSeq_ringCtx)
  let p4 : RWB (.eq (.add dist w1) err :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p5 := bSymm hside (bAddZeroR hside err)
  let pEq := bTrans hside p1 (bTrans hside p2 (bTrans hside p3 (bTrans hside p4 p5)))
  -- Cancel `err` → `S(w0 + w1) = 0` → contradiction (`⊢ side`)!
  let pSucc0 : RWB (.eq (.succ (.add w0 w1)) .zero :: side) :=
    bAddCancelL hside hr (by decide) (by decide) pEq
  let pContr : RWB (h1 :: h0 :: ringCtx) := bSuccEqZeroElim hside pSucc0
  -- Close `v11` on `h1` → `notLeFormW 11 dist err`
  let s11 := h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll11 : RWB (notLeFormW 11 dist err :: h0 :: ringCtx) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_freeVarsNNF_neq_loc (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11 (bCast (by rw [substNNF_self]) pContr)
  -- Close `v10` on `h0` → `notLtFormW 10 err dist`
  let s10 := notLeFormW 11 dist err :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLtFormW 10 err dist :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_freeVarsNNF_notLeW (by decide) (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pAll11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl pBody)

theorem bDyadicToleranceSepInRing_bound_lt :
    bDyadicToleranceSepInRing.bound < 2 ^ 18 := by decide

/-! ## Part 4: Master Conjoined R2 Phase-27 `CertRW` / `RWProof`, Concrete `rwLen`, & `Nat` Extraction -/

/-- Single closed NNF sentence conjoining ALL 10 R2 Phase-27 Ergodic & Vanishing Line-Band theorems. -/
def r2Phase27ErgodicAndBandsFullForm : NNFForm :=
  .and ergodicGap27Delta32Form
    (.and invariantEventZeroOneForm
      (.and invariantEventIdemZeroOneForm
        (.and factorDenPosForm
          (.and factorTabulateStepForm
            (.and colourMassPsWeakScaleForm
              (.and colourMassPsStrictScaleForm
                (.and w8DirectGridScale128Form
                  (.and antitoneZeroCollapseForm dyadicToleranceSepForm))))))))

/-- Exact `100%` binder-shadowing certificate: `noShadowingNNF [] [] = true` by `rfl`. -/
theorem r2Phase27ErgodicAndBandsFull_noShadowing :
    noShadowingNNF [] [] r2Phase27ErgodicAndBandsFullForm = true := rfl

/-- All 10 theorems conjoined inside the shared `ringCtx` (zero semiring-law duplication). -/
def bR2Phase27ErgodicAndBandsInRing : RWB (r2Phase27ErgodicAndBandsFullForm :: ringCtx) :=
  bAndIntro rfl rfl noShadowSeq_ringCtx bErgodicGap27Delta32InRing
    (bAndIntro rfl rfl noShadowSeq_ringCtx bInvariantEventZeroOneInRing
      (bAndIntro rfl rfl noShadowSeq_ringCtx bInvariantEventIdemZeroOneInRing
        (bAndIntro rfl rfl noShadowSeq_ringCtx bFactorDenPosInRing
          (bAndIntro rfl rfl noShadowSeq_ringCtx bFactorTabulateStepInRing
            (bAndIntro rfl rfl noShadowSeq_ringCtx bColourMassPsWeakScaleInRing
              (bAndIntro rfl rfl noShadowSeq_ringCtx bColourMassPsStrictScaleInRing
                (bAndIntro rfl rfl noShadowSeq_ringCtx bW8DirectGridScale128InRing
                  (bAndIntro rfl rfl noShadowSeq_ringCtx bAntitoneZeroCollapseInRing
                    bDyadicToleranceSepInRing))))))))

/-- Explicit concrete `rwLen` bound inside `ringCtx`: `< 6,000,000`. -/
theorem bR2Phase27ErgodicAndBandsInRing_bound_lt :
    bR2Phase27ErgodicAndBandsInRing.bound < 6000000 := by
  have h1 := bErgodicGap27Delta32InRing_bound_lt
  have h2 := bInvariantEventZeroOneInRing_bound_lt
  have h3 := bInvariantEventIdemZeroOneInRing_bound_lt
  have h4 := bFactorDenPosInRing_bound_lt
  have h5 := bFactorTabulateStepInRing_bound_lt
  have h6 := bColourMassPsWeakScaleInRing_bound_lt
  have h7 := bColourMassPsStrictScaleInRing_bound_lt
  have h8 := bW8DirectGridScale128InRing_bound_lt
  have h9 := bAntitoneZeroCollapseInRing_bound_lt
  have h10 := bDyadicToleranceSepInRing_bound_lt
  dsimp only [bR2Phase27ErgodicAndBandsInRing, bAndIntro]
  have hsw : seqWidth ringCtx < 3000 := by decide
  have hl : nnfLen r2Phase27ErgodicAndBandsFullForm < 2000 := by decide
  have hs1 : seqWidth (r2Phase27ErgodicAndBandsFullForm :: ringCtx) < 5000 := by decide
  dsimp only [r2Phase27ErgodicAndBandsFullForm] at hl hs1
  have hs2 : seqWidth (
      .and invariantEventZeroOneForm
        (.and invariantEventIdemZeroOneForm
          (.and factorDenPosForm
            (.and factorTabulateStepForm
              (.and colourMassPsWeakScaleForm
                (.and colourMassPsStrictScaleForm
                  (.and w8DirectGridScale128Form
                    (.and antitoneZeroCollapseForm dyadicToleranceSepForm))))))) :: ringCtx) < 5000 := by decide
  have hs3 : seqWidth (
      .and invariantEventIdemZeroOneForm
        (.and factorDenPosForm
          (.and factorTabulateStepForm
            (.and colourMassPsWeakScaleForm
              (.and colourMassPsStrictScaleForm
                (.and w8DirectGridScale128Form
                  (.and antitoneZeroCollapseForm dyadicToleranceSepForm)))))) :: ringCtx) < 5000 := by decide
  have hs4 : seqWidth (
      .and factorDenPosForm
        (.and factorTabulateStepForm
          (.and colourMassPsWeakScaleForm
            (.and colourMassPsStrictScaleForm
              (.and w8DirectGridScale128Form
                (.and antitoneZeroCollapseForm dyadicToleranceSepForm))))) :: ringCtx) < 5000 := by decide
  have hs5 : seqWidth (
      .and factorTabulateStepForm
        (.and colourMassPsWeakScaleForm
          (.and colourMassPsStrictScaleForm
            (.and w8DirectGridScale128Form
              (.and antitoneZeroCollapseForm dyadicToleranceSepForm)))) :: ringCtx) < 5000 := by decide
  have hs6 : seqWidth (
      .and colourMassPsWeakScaleForm
        (.and colourMassPsStrictScaleForm
          (.and w8DirectGridScale128Form
            (.and antitoneZeroCollapseForm dyadicToleranceSepForm))) :: ringCtx) < 5000 := by decide
  have hs7 : seqWidth (
      .and colourMassPsStrictScaleForm
        (.and w8DirectGridScale128Form
          (.and antitoneZeroCollapseForm dyadicToleranceSepForm)) :: ringCtx) < 5000 := by decide
  have hs8 : seqWidth (
      .and w8DirectGridScale128Form
        (.and antitoneZeroCollapseForm dyadicToleranceSepForm) :: ringCtx) < 5000 := by decide
  have hs9 : seqWidth (
      .and antitoneZeroCollapseForm dyadicToleranceSepForm :: ringCtx) < 5000 := by decide
  have hn2 : nnfLen (
      .and invariantEventZeroOneForm
        (.and invariantEventIdemZeroOneForm
          (.and factorDenPosForm
            (.and factorTabulateStepForm
              (.and colourMassPsWeakScaleForm
                (.and colourMassPsStrictScaleForm
                  (.and w8DirectGridScale128Form
                    (.and antitoneZeroCollapseForm dyadicToleranceSepForm)))))))) < 2000 := by decide
  have hn3 : nnfLen (
      .and invariantEventIdemZeroOneForm
        (.and factorDenPosForm
          (.and factorTabulateStepForm
            (.and colourMassPsWeakScaleForm
              (.and colourMassPsStrictScaleForm
                (.and w8DirectGridScale128Form
                  (.and antitoneZeroCollapseForm dyadicToleranceSepForm))))))) < 2000 := by decide
  have hn4 : nnfLen (
      .and factorDenPosForm
        (.and factorTabulateStepForm
          (.and colourMassPsWeakScaleForm
            (.and colourMassPsStrictScaleForm
              (.and w8DirectGridScale128Form
                (.and antitoneZeroCollapseForm dyadicToleranceSepForm)))))) < 2000 := by decide
  have hn5 : nnfLen (
      .and factorTabulateStepForm
        (.and colourMassPsWeakScaleForm
          (.and colourMassPsStrictScaleForm
            (.and w8DirectGridScale128Form
              (.and antitoneZeroCollapseForm dyadicToleranceSepForm))))) < 2000 := by decide
  have hn6 : nnfLen (
      .and colourMassPsWeakScaleForm
        (.and colourMassPsStrictScaleForm
          (.and w8DirectGridScale128Form
            (.and antitoneZeroCollapseForm dyadicToleranceSepForm)))) < 2000 := by decide
  have hn7 : nnfLen (
      .and colourMassPsStrictScaleForm
        (.and w8DirectGridScale128Form
          (.and antitoneZeroCollapseForm dyadicToleranceSepForm))) < 2000 := by decide
  have hn8 : nnfLen (
      .and w8DirectGridScale128Form
        (.and antitoneZeroCollapseForm dyadicToleranceSepForm)) < 2000 := by decide
  have hn9 : nnfLen (.and antitoneZeroCollapseForm dyadicToleranceSepForm) < 2000 := by decide
  omega

/-- **Master Literal `checkDomain`-Certified `TargetCalculus.RWProof` Term** discharging
    `ringCtx` ONCE and proving ALL 10 R2 Phase-27 Ergodic & Vanishing Line-Band theorems! -/
def certR2Phase27ErgodicAndBandsFull : CertRW [r2Phase27ErgodicAndBandsFullForm] :=
  certDischargeRingCtx r2Phase27ErgodicAndBandsFull_noShadowing bR2Phase27ErgodicAndBandsInRing.cert

/-- Exact `checkDomain` witness for `certR2Phase27ErgodicAndBandsFull`. -/
theorem certR2Phase27ErgodicAndBandsFull_checkDomain :
    checkDomain certR2Phase27ErgodicAndBandsFull.1 :=
  certR2Phase27ErgodicAndBandsFull.2

/-- **Proved Explicit Concrete `rwLen` Upper Bound:** `< 2 ^ 24` (`16,777,216`)! -/
theorem certR2Phase27ErgodicAndBandsFull_rwLen_lt_2pow24 :
    rwLen certR2Phase27ErgodicAndBandsFull.1 < 2 ^ 24 := by
  have hDis := certDischargeRingCtx_rwLen_le r2Phase27ErgodicAndBandsFull_noShadowing
    bR2Phase27ErgodicAndBandsInRing.cert
  have hIn := Nat.lt_of_le_of_lt bR2Phase27ErgodicAndBandsInRing.hle
    bR2Phase27ErgodicAndBandsInRing_bound_lt
  have hLen : nnfLen r2Phase27ErgodicAndBandsFullForm < 2000 := by decide
  change rwLen (certDischargeRingCtx r2Phase27ErgodicAndBandsFull_noShadowing
    bR2Phase27ErgodicAndBandsInRing.cert).1 < 2 ^ 24
  omega

/-- Explicit corollary: `rwLen < 2 ^ 30` (and `< 2 ^ 40`, astronomically `< tower 5`). -/
theorem certR2Phase27ErgodicAndBandsFull_rwLen_lt_2pow40 :
    rwLen certR2Phase27ErgodicAndBandsFull.1 < 2 ^ 40 :=
  Nat.lt_trans certR2Phase27ErgodicAndBandsFull_rwLen_lt_2pow24 (by decide)

/-- Standard-model soundness of `certR2Phase27ErgodicAndBandsFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certR2Phase27ErgodicAndBandsFull_sound (env : Env) :
    holdsNNF env r2Phase27ErgodicAndBandsFullForm := by
  have h := rwProof_sound_sequent certR2Phase27ErgodicAndBandsFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Extract ALL 10 standard `Nat` R2 Phase-27 Ergodic & Vanishing Line-Band theorems directly
    from the single kernel-verified `TargetCalculus.RWProof` term `certR2Phase27ErgodicAndBandsFull`! -/
theorem certR2Phase27ErgodicAndBandsFull_extract_nat (env : Env) :
    (∀ g Sk : Nat, 31 * Sk ≤ g + 4 * Sk → 27 * Sk ≤ g) ∧
    (∀ M p q : Nat, p + q = M → M * p + q * p = p * p → p = 0 ∨ q = 0) ∧
    (∀ M p q : Nat, p + q = M → M * p = p * p → p = 0 ∨ q = 0) ∧
    (∀ C d P4 : Nat, 1 ≤ C → 1 ≤ d → 1 ≤ P4 → 1 ≤ (C * d) * P4) ∧
    (∀ Dp fD sc pp pn : Nat, Dp = sc * pp → Dp * (fD * pn) = (sc * fD) * (pp * pn)) ∧
    (∀ ps a b : Nat, 1 ≤ ps → a ≤ b → ps * a ≤ ps * b) ∧
    (∀ ps a b : Nat, 1 ≤ ps → a < b → ps * a < ps * b) ∧
    (∀ ps a b : Nat, 1 ≤ ps → a < b → 128 * (ps * a) < 128 * (ps * b)) ∧
    (∀ a b c : Nat, c ≤ b → b ≤ a → a = 0 → c = 0) ∧
    (∀ err dist : Nat, err < dist → ¬(dist ≤ err)) := by
  have h := certR2Phase27ErgodicAndBandsFull_sound env
  simp only [r2Phase27ErgodicAndBandsFullForm,
    ergodicGap27Delta32Form, invariantEventZeroOneForm, invariantEventIdemZeroOneForm,
    factorDenPosForm, factorTabulateStepForm,
    colourMassPsWeakScaleForm, colourMassPsStrictScaleForm, w8DirectGridScale128Form,
    antitoneZeroCollapseForm, dyadicToleranceSepForm,
    leFormW, notLeFormW, ltFormW, notLtFormW,
    holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum, ↓reduceIte,
    show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide,
    show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 10 by decide, show (0 : Nat) ≠ 11 by decide,
    show (0 : Nat) ≠ 12 by decide, show (0 : Nat) ≠ 13 by decide,
    show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 4 by decide,
    show (1 : Nat) ≠ 10 by decide, show (1 : Nat) ≠ 11 by decide, show (1 : Nat) ≠ 12 by decide,
    show (1 : Nat) ≠ 13 by decide,
    show (2 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 10 by decide,
    show (2 : Nat) ≠ 11 by decide, show (2 : Nat) ≠ 12 by decide, show (2 : Nat) ≠ 13 by decide,
    show (3 : Nat) ≠ 4 by decide] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Ergodic 27δ/32 gap
    intro g Sk hle
    rcases h1 g Sk with hno | ⟨w, hw⟩
    · exact False.elim (hno (g + 4 * Sk - 31 * Sk) (by omega))
    · omega
  · -- 2. Invariant-event zero-one (AA1b form)
    intro M p q hpq hid
    rcases h2 M p q with hne1 | hne2 | hok
    · exact False.elim (hne1 hpq)
    · exact False.elim (hne2 hid)
    · exact hok
  · -- 3. Invariant-event zero-one (direct idempotence)
    intro M p q hpq hid
    rcases h3 M p q with hne1 | hne2 | hok
    · exact False.elim (hne1 hpq)
    · exact False.elim (hne2 hid)
    · exact hok
  · -- 4. Factor denominator positivity
    intro C d P4 hC hd hP4
    rcases h4 C d P4 with hno1 | hno2 | hno3 | ⟨w, hw⟩
    · exact False.elim (hno1 (C - 1) (by omega))
    · exact False.elim (hno2 (d - 1) (by omega))
    · exact False.elim (hno3 (P4 - 1) (by omega))
    · omega
  · -- 5. Factor tabulate step
    intro Dp fD sc pp pn hDp
    rcases h5 Dp fD sc pp pn with hne | heq
    · exact False.elim (hne hDp)
    · exact heq
  · -- 6. Positive colour-mass p_s weak scaling
    intro ps a b hps hab
    rcases h6 ps a b with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (ps - 1) (by omega))
    · exact False.elim (hno2 (b - a) (by omega))
    · omega
  · -- 7. Positive colour-mass p_s strict scaling
    intro ps a b hps hab
    rcases h7 ps a b with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (ps - 1) (by omega))
    · exact False.elim (hno2 (b - a - 1) (by omega))
    · omega
  · -- 8. W8 direct-grid 128 * (p_s * x) strict scaling
    intro ps a b hps hab
    rcases h8 ps a b with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (ps - 1) (by omega))
    · exact False.elim (hno2 (b - a - 1) (by omega))
    · omega
  · -- 9. Horizontal antitone zero-collapse
    intro a b c hcb hba ha0
    rcases h9 a b c with hno1 | hno2 | hno3 | hc0
    · exact False.elim (hno1 (b - c) (by omega))
    · exact False.elim (hno2 (a - b) (by omega))
    · exact False.elim (hno3 ha0)
    · exact hc0
  · -- 10. Dyadic tolerance separation
    intro err dist hlt hle
    rcases h10 err dist with hno1 | hno2
    · exact hno1 (dist - err - 1) (by omega)
    · exact hno2 (err - dist) (by omega)

end ProtocolC.CompiledR2Phase27ErgodicAndBandsRW
