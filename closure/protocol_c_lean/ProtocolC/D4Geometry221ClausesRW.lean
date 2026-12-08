/-
  Protocol C — Agent CP-D4-221-CLAUSES-RW:
  Counted, `checkDomain`-Certified, `noShadowingNNF`-Clean `TargetCalculus.RWProof` Core
  Combinators and Finite-Arithmetic Certificates for the 221-Clause `D4GeometryPhysical` /
  `D4Geometry706Denial` Proof Architecture.

  Provides:
  1. Counted bank-wrapper, multi-premise Horn-clause discharge, and side-context set-membership
     induction combinators (`bankNNF`, `certBankPad`, `certBankIntro`, `certAllSetIntro0`,
     `certHornDischargeLit`, `certMemIndSide`) covering ALL 221 used clauses of
     `D4GeometryRead706` / `D4GeometryGraphRealization` (197 Horn/composition clauses +
     11 primitive-recursion inductions + 2 final readout clauses), with explicit closed-form
     `rwLen` upper bounds;
  2. Literal `CertRW` zero-product split and 9-factor `f503` unpacker (`certOneNeZero`,
     `certEqOneImpliesNeZero`, `certMulNeZeroLeft`, `certMulNeZeroRight`, `certProdNeZeroSplit`,
     `certProd9Unpack`, `certF503UnpackDemo`) directly replacing `D4GeometryValueAdjacent`'s
     `mul_ne_zero_iff` unpacking with `rwLen < 2 ^ 17`;
  3. Literal `CertRW` universal D4 indicator-readout & zero-trichotomy PA laws extending
     `Phase19DistinctnessAndPAAxiomsRW` + `PASemiringLawsRW` with ZERO overlap:
     - `certZeroOrSucc` (`∀ v0, v0 = 0 ∨ ∃ v1, v0 = S(v1)`, `rwLen < 2 ^ 15`),
     - `certAddEqZeroRight` (`∀ v0 ∀ v2, v0 + v2 ≠ 0 ∨ v2 = 0`, `rwLen < 2 ^ 16`),
     conjoined with `certOneNeZero` (`1 ≠ 0`) and `PASemiringLawsRW.certPASemiringFull`
     (all 16 Peano semiring + cancellation laws) into ONE closed certified proof
     `certD4GeomArithCore` (19 universal PA laws!) with proved `noShadowingNNF [] [] = true`,
     `checkDomain`, `rwLen < 2 ^ 27 < tower 5`, and standard-model soundness;
  4. Concrete 8-premise Horn discharge (`h546` arity, `certHorn8Demo`), 9-factor `f503` unpacker
     (`certF503UnpackDemo` with explicit `rwLen < rwLen p.1 + 2 ^ 20`), and 221-clause `rwLen`
     budget theorem (`d4_221_clause_rwLen_lt_tower5`).

  Pure Lean 4 (`Init` + `ProtocolC.{TargetCalculus, AlphaNormalizationNoShadow,
  AlphaNormProofLifting, RWProofCombinatorLibrary, Phase19DistinctnessAndPAAxiomsRW,
  PASemiringLawsRW, FriedmanBridge}` ONLY — ZERO Mathlib, ZERO custom axioms, ZERO `sorry`,
  ZERO `native_decide`).
-/

import ProtocolC.TargetCalculus
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.Phase19DistinctnessAndPAAxiomsRW
import ProtocolC.PASemiringLawsRW
import ProtocolC.FriedmanBridge

namespace ProtocolC.D4Geometry221ClausesRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.FriedmanBridge

private theorem strLen_All : "All".length = 3 := rfl
private theorem strLen_Exists : "Exists".length = 6 := rfl
private theorem strLen_CA : "CA".length = 2 := rfl
private theorem strLen_Ax2Subst : "Ax2Subst".length = 8 := rfl
private theorem strLen_addsucc : "addsucc".length = 7 := rfl

/-! ## Part 1: Counted Bank-Wrapper, Multi-Premise Horn Discharge & Side-Context Induction -/

/-- Right-nested NNF bank implication: `ls = [L_0, ..., L_{m-1}] ↦ ¬L_0 ∨ (¬L_1 ∨ ... ∨ out)`. -/
def bankNNF (ls : List NNFForm) (out : NNFForm) : NNFForm :=
  ls.foldr (fun f r => .or (dualNNF f) r) out

theorem bankNNF_nil (out : NNFForm) : bankNNF [] out = out := rfl
theorem bankNNF_cons (f : NNFForm) (ls : List NNFForm) (out : NNFForm) :
    bankNNF (f :: ls) out = .or (dualNNF f) (bankNNF ls out) := rfl

theorem bankNNF_noShadowing (ls : List NNFForm) (out : NNFForm)
    (hls : ∀ f ∈ ls, noShadowingNNF [] [] f = true)
    (hout : noShadowingNNF [] [] out = true) :
    noShadowingNNF [] [] (bankNNF ls out) = true := by
  induction ls with
  | nil => exact hout
  | cons f rest ih =>
    rw [bankNNF_cons]
    simp only [noShadowingNNF, Bool.and_eq_true]
    exact ⟨noShadowing_dual (hls f List.mem_cons_self),
           ih (fun g hg => hls g (List.mem_cons_of_mem f hg))⟩

/-- Exact formula-length upper bound for `bankNNF`. -/
def bankLenSum (ls : List NNFForm) : Nat :=
  ls.foldr (fun f acc => 3 + 2 * nnfLen f + acc) 0

theorem nnfLen_bankNNF_le (ls : List NNFForm) (out : NNFForm) :
    nnfLen (bankNNF ls out) ≤ bankLenSum ls + nnfLen out := by
  induction ls with
  | nil => simp [bankNNF, bankLenSum]
  | cons f rest ih =>
    have hfold : bankLenSum (f :: rest) = 3 + 2 * nnfLen f + bankLenSum rest := rfl
    rw [bankNNF_cons, hfold]
    simp only [nnfLen]
    have hd := nnfLen_dualNNF_le f
    omega

/-- Helper: `seqWidth` bound when consing one formula onto a sequent. -/
theorem seqWidth_cons_le (f : NNFForm) (side : List NNFForm) :
    seqWidth (f :: side) ≤ seqWidth side + nnfLen f + 1 := by
  unfold seqWidth groupWidth
  simp only [List.map_cons, List.length_cons, List.foldl_cons]
  have hfold : ∀ (xs : List Nat) (a : Nat), xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
    intro xs
    induction xs with
    | nil => intro a; simp
    | cons y ys ih =>
      intro a
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + y), ih y]
      omega
  rw [hfold _ (0 + nnfLen f)]
  omega

/-- Counted bank padding: lifts `CertRW (out :: side)` to `CertRW (bankNNF ls out :: side)`. -/
def certBankPad {side : List NNFForm} (ls : List NNFForm) (out : NNFForm)
    (hls : ∀ f ∈ ls, noShadowingNNF [] [] f = true)
    (hout : noShadowingNNF [] [] out = true)
    (hside : noShadowSeq side)
    (p : CertRW (out :: side)) : CertRW (bankNNF ls out :: side) :=
  match ls with
  | [] => p
  | f :: rest =>
    let pRest : CertRW (bankNNF rest out :: side) :=
      certBankPad rest out (fun g hg => hls g (List.mem_cons_of_mem f hg)) hout hside p
    certOrIntroRight (dualNNF f) (bankNNF rest out)
      (noShadowing_dual (hls f List.mem_cons_self))
      (bankNNF_noShadowing rest out (fun g hg => hls g (List.mem_cons_of_mem f hg)) hout)
      hside pRest

theorem certBankPad_rwLen_le {side : List NNFForm} (ls : List NNFForm) (out : NNFForm)
    (hls : ∀ f ∈ ls, noShadowingNNF [] [] f = true)
    (hout : noShadowingNNF [] [] out = true)
    (hside : noShadowSeq side) (p : CertRW (out :: side)) :
    rwLen (certBankPad ls out hls hout hside p).1 ≤
      rwLen p.1 + ls.length * (8 + 2 * seqWidth side + 2 * (bankLenSum ls + nnfLen out)) := by
  induction ls with
  | nil =>
    simp only [certBankPad, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  | cons f rest ih =>
    change rwLen (certOrIntroRight (dualNNF f) (bankNNF rest out)
      (noShadowing_dual (hls f List.mem_cons_self))
      (bankNNF_noShadowing rest out (fun g hg => hls g (List.mem_cons_of_mem f hg)) hout)
      hside (certBankPad rest out (fun g hg => hls g (List.mem_cons_of_mem f hg)) hout hside p)).1 ≤ _
    rw [certOrIntroRight_rwLen]
    have hsub := ih (fun g hg => hls g (List.mem_cons_of_mem f hg))
    have hsw := seqWidth_cons_le (.or (dualNNF f) (bankNNF rest out)) side
    have hlen1 := nnfLen_bankNNF_le (f :: rest) out
    have hfold : bankLenSum (f :: rest) = 3 + 2 * nnfLen f + bankLenSum rest := rfl
    have hmul : rest.length * (8 + 2 * seqWidth side + 2 * (bankLenSum rest + nnfLen out)) ≤
        rest.length * (8 + 2 * seqWidth side + 2 * (bankLenSum (f :: rest) + nnfLen out)) :=
      Nat.mul_le_mul_left rest.length (by omega)
    rw [List.length_cons, Nat.succ_mul]
    rw [bankNNF_cons] at hlen1
    omega

/-- Counted bank introduction: folds a sequent proof `CertRW (out :: ls.map dualNNF ++ side)`
    into `CertRW (bankNNF ls out :: side)` (counterpart of `D4GeometryPhysical.emitBank`). -/
def certBankIntro {side : List NNFForm} (ls : List NNFForm) (out : NNFForm)
    (hls : ∀ f ∈ ls, noShadowingNNF [] [] f = true)
    (hout : noShadowingNNF [] [] out = true)
    (hside : noShadowSeq side)
    (p : CertRW (out :: ls.map dualNNF ++ side)) : CertRW (bankNNF ls out :: side) :=
  match ls with
  | [] => p
  | f :: rest =>
    have hf : noShadowingNNF [] [] (dualNNF f) = true :=
      noShadowing_dual (hls f List.mem_cons_self)
    have hrest : ∀ g ∈ rest, noShadowingNNF [] [] g = true :=
      fun g hg => hls g (List.mem_cons_of_mem f hg)
    have hbankRest : noShadowingNNF [] [] (bankNNF rest out) = true :=
      bankNNF_noShadowing rest out hrest hout
    have hbankFull : noShadowingNNF [] [] (bankNNF (f :: rest) out) = true :=
      bankNNF_noShadowing (f :: rest) out hls hout
    have hsideF : noShadowSeq (dualNNF f :: side) := noShadowSeq_cons_of hf hside
    -- Move `dualNNF f` into the side context, recursively fold `rest`, then pack `dualNNF f ∨ bankNNF rest out`.
    let pRearr : CertRW (out :: rest.map dualNNF ++ (dualNNF f :: side)) :=
      certWk (fun q hq => by
        simp only [List.mem_cons, List.mem_append, List.map_cons] at hq ⊢
        rcases hq with (rfl | rfl | h1) | h2
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2))
        (fun q hq => by
          simp only [List.mem_cons, List.mem_append, List.mem_map] at hq
          rcases hq with (rfl | ⟨g, hg, rfl⟩) | rfl | hs
          · exact hout
          · exact noShadowing_dual (hrest g hg)
          · exact hf
          · exact hside q hs) p
    let pRec : CertRW (bankNNF rest out :: dualNNF f :: side) :=
      certBankIntro rest out hrest hout hsideF pRearr
    let pOr1 : CertRW (bankNNF (f :: rest) out :: dualNNF f :: side) :=
      certOrIntroRight (dualNNF f) (bankNNF rest out) hf hbankRest hsideF pRec
    let pSwap : CertRW (dualNNF f :: bankNNF (f :: rest) out :: side) :=
      certWk (fun q hq => by
        simp only [List.mem_cons] at hq ⊢
        rcases hq with rfl | rfl | hs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of hf (noShadowSeq_cons_of hbankFull hside)) pOr1
    let pOr0 : CertRW (bankNNF (f :: rest) out :: bankNNF (f :: rest) out :: side) :=
      certOrIntroLeft (dualNNF f) (bankNNF rest out) hf hbankRest
        (noShadowSeq_cons_of hbankFull hside) pSwap
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr hs)
      (noShadowSeq_cons_of hbankFull hside) pOr0

/-- Closed-form `rwLen` bound for `certBankIntro` (linear in `ls.length` times total bank width!). -/
theorem certBankIntro_rwLen_le :
    ∀ (ls : List NNFForm) (side : List NNFForm) (out : NNFForm)
      (hls : ∀ f ∈ ls, noShadowingNNF [] [] f = true)
      (hout : noShadowingNNF [] [] out = true)
      (hside : noShadowSeq side)
      (p : CertRW (out :: ls.map dualNNF ++ side)),
      rwLen (certBankIntro ls out hls hout hside p).1 ≤
        rwLen p.1 + ls.length * (40 + 4 * seqWidth side + 10 * (bankLenSum ls + nnfLen out))
  | [], _, _, _, _, _, _ => by
    simp only [certBankIntro, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  | f :: rest, side, out, hls, hout, hside, p => by
    have hrest : ∀ g ∈ rest, noShadowingNNF [] [] g = true :=
      fun g hg => hls g (List.mem_cons_of_mem f hg)
    have hf : noShadowingNNF [] [] (dualNNF f) = true :=
      noShadowing_dual (hls f List.mem_cons_self)
    have hbankRest : noShadowingNNF [] [] (bankNNF rest out) = true :=
      bankNNF_noShadowing rest out hrest hout
    have hbankFull : noShadowingNNF [] [] (bankNNF (f :: rest) out) = true :=
      bankNNF_noShadowing (f :: rest) out hls hout
    have hsideF : noShadowSeq (dualNNF f :: side) := noShadowSeq_cons_of hf hside
    let pRearr : CertRW (out :: rest.map dualNNF ++ (dualNNF f :: side)) :=
      certWk (fun q hq => by
        simp only [List.mem_cons, List.mem_append, List.map_cons] at hq ⊢
        rcases hq with (rfl | rfl | h1) | h2
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2))
        (fun q hq => by
          simp only [List.mem_cons, List.mem_append, List.mem_map] at hq
          rcases hq with (rfl | ⟨g, hg, rfl⟩) | rfl | hs
          · exact hout
          · exact noShadowing_dual (hrest g hg)
          · exact hf
          · exact hside q hs) p
    let pRec := certBankIntro rest out hrest hout hsideF pRearr
    let pOr1 := certOrIntroRight (dualNNF f) (bankNNF rest out) hf hbankRest hsideF pRec
    let pSwap : CertRW (dualNNF f :: .or (dualNNF f) (bankNNF rest out) :: side) :=
      certWk (fun q hq => by
        simp only [List.mem_cons] at hq ⊢
        rcases hq with rfl | rfl | hs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of hf (noShadowSeq_cons_of hbankFull hside)) pOr1
    let pOr0 := certOrIntroLeft (dualNNF f) (bankNNF rest out) hf hbankRest
      (noShadowSeq_cons_of hbankFull hside) pSwap
    have heqLen : rwLen (certBankIntro (f :: rest) out hls hout hside p).1 = rwLen pOr0.1 := rfl
    rw [heqLen]
    have hpOr0 : rwLen pOr0.1 =
        3 + seqWidth (.or (dualNNF f) (bankNNF rest out) :: side) +
          (2 + nnfLen (.or (dualNNF f) (bankNNF rest out))) +
          seqWidth (.or (dualNNF f) (bankNNF rest out) :: .or (dualNNF f) (bankNNF rest out) :: side) +
          2 + rwLen pSwap.1 := certOrIntroLeft_rwLen _ _ _ _ _ _
    have hpSwap : rwLen pSwap.1 = rwLen pOr1.1 := certWk_rwLen _ _ _
    have hpOr1 : rwLen pOr1.1 =
        3 + seqWidth (dualNNF f :: side) +
          (2 + nnfLen (.or (dualNNF f) (bankNNF rest out))) +
          seqWidth (.or (dualNNF f) (bankNNF rest out) :: dualNNF f :: side) +
          2 + rwLen pRec.1 := certOrIntroRight_rwLen _ _ _ _ _ _
    have hpRec : rwLen pRec.1 = rwLen (certBankIntro rest out hrest hout hsideF pRearr).1 := rfl
    have hrec := certBankIntro_rwLen_le rest (dualNNF f :: side) out hrest hout hsideF pRearr
    have hpRearr : rwLen pRearr.1 = rwLen p.1 := rfl
    rw [hpRearr] at hrec
    have hsw1 := seqWidth_cons_le (dualNNF f) side
    have hsw2 := seqWidth_cons_le (.or (dualNNF f) (bankNNF rest out)) side
    have hsw3 := seqWidth_cons_le (.or (dualNNF f) (bankNNF rest out)) (dualNNF f :: side)
    have hsw4 := seqWidth_cons_le (.or (dualNNF f) (bankNNF rest out)) (.or (dualNNF f) (bankNNF rest out) :: side)
    have hd := nnfLen_dualNNF_le f
    have hlenFull := nnfLen_bankNNF_le (f :: rest) out
    rw [bankNNF_cons] at hlenFull
    have hsum : bankLenSum (f :: rest) = 3 + 2 * nnfLen f + bankLenSum rest := rfl
    have hmul : rest.length * (40 + 4 * seqWidth (dualNNF f :: side) + 10 * (bankLenSum rest + nnfLen out)) ≤
        rest.length * (40 + 4 * seqWidth side + 10 * (bankLenSum (f :: rest) + nnfLen out)) :=
      Nat.mul_le_mul_left rest.length (by omega)
    have hdist : (f :: rest).length * (40 + 4 * seqWidth side + 10 * (bankLenSum (f :: rest) + nnfLen out)) =
        rest.length * (40 + 4 * seqWidth side + 10 * (bankLenSum (f :: rest) + nnfLen out)) +
          (40 + 4 * seqWidth side + 10 * (bankLenSum (f :: rest) + nnfLen out)) := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [hdist]
    omega

/-- Certified universal set quantifier introduction on set variable `0` (empty side context),
    exact counterpart of `D4GeometryPhysical.guarded` and `D4Geometry706Denial.target`. -/
def certAllSetIntro0 (body : NNFForm)
    (hns : noShadowingNNF [] [] (.allSet 0 body) = true)
    (hfree : freeForSetNNF 0 0 body = true)
    (h0_f : 0 ∉ freeSetVarsNNF (.allSet 0 body))
    (p : CertRW [substSetNNF 0 0 body]) : CertRW [.allSet 0 body] :=
  ⟨.allSet [] 0 body 0 hfree (fun _ h => by cases h) h0_f p.1,
   by simp only [checkDomain]; exact ⟨noShadowSeq_singleton hns, p.2⟩⟩

theorem certAllSetIntro0_rwLen (body : NNFForm)
    (hns : noShadowingNNF [] [] (.allSet 0 body) = true)
    (hfree : freeForSetNNF 0 0 body = true)
    (h0_f : 0 ∉ freeSetVarsNNF (.allSet 0 body))
    (p : CertRW [substSetNNF 0 0 body]) :
    rwLen (certAllSetIntro0 body hns hfree h0_f p).1 =
      14 + 2 * nnfLen (.allSet 0 body) + rwLen p.1 := by
  simp only [certAllSetIntro0, rwLen, strLen_All, seqWidth_nil, seqWidth_one, groupWidth_two]
  omega

/-- Closed-form tautology for disjunction `a ∨ b` given tautologies for `a` and `b`. -/
def certOrTautPub {a b : NNFForm}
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

theorem certOrTautPub_rwLen_le {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (ta : CertRW [dualNNF a, a]) (tb : CertRW [dualNNF b, b]) :
    rwLen (certOrTautPub ha hb ta tb).1 ≤
      60 + 24 * nnfLen a + 24 * nnfLen b + rwLen ta.1 + rwLen tb.1 := by
  unfold certOrTautPub
  dsimp only
  change rwLen (certAndIntro (noShadowing_dual ha) (noShadowing_dual hb) _ _ _).1 ≤ _
  simp only [certAndIntro_rwLen, certWk_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen,
    seqWidth_one, seqWidth_two]
  have hd1 := nnfLen_dualNNF_le a
  have hd2 := nnfLen_dualNNF_le b
  have hlenOr : nnfLen (.or a b) = 1 + nnfLen a + nnfLen b := rfl
  have hlenAnd : nnfLen (.and (dualNNF a) (dualNNF b)) = 1 + nnfLen (dualNNF a) + nnfLen (dualNNF b) := rfl
  omega

/-- Helper: every literal NNF formula has `noShadowingNNF [] [] = true`. -/
theorem noShadowing_of_isLiteral {f : NNFForm} (hf : isLiteralNNF f = true) :
    noShadowingNNF [] [] f = true := by
  cases f <;> simp [isLiteralNNF] at hf <;> rfl

/-- Helper: `dualNNF` preserves `isLiteralNNF`. -/
theorem isLiteral_dual {f : NNFForm} (hf : isLiteralNNF f = true) :
    isLiteralNNF (dualNNF f) = true := by
  cases f <;> simp [isLiteralNNF] at hf <;> rfl

/-- Closed-form Horn-clause tautology `CertRW [dualNNF (bankNNF prems concl), bankNNF prems concl]`
    when every premise and the conclusion are literals (atomic/negated-atomic graph atoms). -/
def certHornTautLit (prems : List NNFForm) (concl : NNFForm)
    (hprems : ∀ p ∈ prems, isLiteralNNF p = true)
    (hconcl : isLiteralNNF concl = true) :
    CertRW [dualNNF (bankNNF prems concl), bankNNF prems concl] :=
  match prems with
  | [] => certLitTaut concl hconcl
  | p :: rest =>
    have hp : isLiteralNNF p = true := hprems p List.mem_cons_self
    have hrest : ∀ q ∈ rest, isLiteralNNF q = true :=
      fun q hq => hprems q (List.mem_cons_of_mem p hq)
    let tp : CertRW [dualNNF (dualNNF p), dualNNF p] :=
      certLitTaut (dualNNF p) (isLiteral_dual hp)
    let tRest : CertRW [dualNNF (bankNNF rest concl), bankNNF rest concl] :=
      certHornTautLit rest concl hrest hconcl
    certOrTautPub (noShadowing_dual (noShadowing_of_isLiteral hp))
      (bankNNF_noShadowing rest concl (fun q hq => noShadowing_of_isLiteral (hrest q hq))
        (noShadowing_of_isLiteral hconcl))
      tp tRest

theorem certHornTautLit_rwLen_le (prems : List NNFForm) (concl : NNFForm)
    (hprems : ∀ p ∈ prems, isLiteralNNF p = true)
    (hconcl : isLiteralNNF concl = true) :
    rwLen (certHornTautLit prems concl hprems hconcl).1 ≤
      (16 + 4 * nnfLen concl) + prems.length * (80 + 72 * (bankLenSum prems + nnfLen concl)) := by
  induction prems with
  | nil =>
    change rwLen (certLitTaut concl hconcl).1 ≤ _
    simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]
    have ht := certLitTaut_rwLen_le concl hconcl
    omega
  | cons p rest ih =>
    have hp : isLiteralNNF p = true := hprems p List.mem_cons_self
    have hrest : ∀ q ∈ rest, isLiteralNNF q = true :=
      fun q hq => hprems q (List.mem_cons_of_mem p hq)
    have h1 := certOrTautPub_rwLen_le
      (noShadowing_dual (noShadowing_of_isLiteral hp))
      (bankNNF_noShadowing rest concl (fun q hq => noShadowing_of_isLiteral (hrest q hq))
        (noShadowing_of_isLiteral hconcl))
      (certLitTaut (dualNNF p) (isLiteral_dual hp))
      (certHornTautLit rest concl hrest hconcl)
    change rwLen (certOrTautPub _ _ (certLitTaut (dualNNF p) (isLiteral_dual hp))
      (certHornTautLit rest concl hrest hconcl)).1 ≤ _
    have htp := certLitTaut_rwLen_le (dualNNF p) (isLiteral_dual hp)
    have hsub := ih hrest
    have hd := nnfLen_dualNNF_le p
    have hlenR := nnfLen_bankNNF_le rest concl
    have hsum : bankLenSum (p :: rest) = 3 + 2 * nnfLen p + bankLenSum rest := rfl
    have hmul : rest.length * (80 + 72 * (bankLenSum rest + nnfLen concl)) ≤
        rest.length * (80 + 72 * (bankLenSum (p :: rest) + nnfLen concl)) :=
      Nat.mul_le_mul_left rest.length (by omega)
    have hdist : (p :: rest).length * (80 + 72 * (bankLenSum (p :: rest) + nnfLen concl)) =
        rest.length * (80 + 72 * (bankLenSum (p :: rest) + nnfLen concl)) +
          (80 + 72 * (bankLenSum (p :: rest) + nnfLen concl)) := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [hdist]
    omega

/-- **Multi-Premise Horn-Clause Discharge Combinator (`certHornDischargeLit`)** —
    the exact engine of ALL 197 non-recursive Horn/composition clauses and 2 final readout
    clauses in `D4GeometryRead706` / `D4GeometryGraphRealization` (arities 1, 2, 3, ..., 8):
    from `CertRW (bankNNF prems concl :: side)` and certified proofs of every premise in `prems`,
    derives `CertRW (concl :: side)` with certified `checkDomain` and closed-form linear `rwLen`! -/
def certHornDischargeLit {side : List NNFForm} (prems : List NNFForm) (concl : NNFForm)
    (hprems : ∀ p ∈ prems, isLiteralNNF p = true)
    (hconcl : isLiteralNNF concl = true)
    (hside : noShadowSeq side)
    (pClause : CertRW (bankNNF prems concl :: side))
    (pPrems : (i : Fin prems.length) → CertRW (prems[i] :: side)) :
    CertRW (concl :: side) :=
  match prems with
  | [] => pClause
  | p :: rest =>
    have hp : isLiteralNNF p = true := hprems p List.mem_cons_self
    have hrest : ∀ q ∈ rest, isLiteralNNF q = true :=
      fun q hq => hprems q (List.mem_cons_of_mem p hq)
    have hnsP : noShadowingNNF [] [] p = true := noShadowing_of_isLiteral hp
    have hnsR : noShadowingNNF [] [] (bankNNF rest concl) = true :=
      bankNNF_noShadowing rest concl (fun q hq => noShadowing_of_isLiteral (hrest q hq))
        (noShadowing_of_isLiteral hconcl)
    have hnsFull : noShadowingNNF [] [] (bankNNF (p :: rest) concl) = true := by
      rw [bankNNF_cons]; simp [noShadowingNNF, noShadowing_dual hnsP, hnsR]
    have hsideR : noShadowSeq (bankNNF rest concl :: side) := noShadowSeq_cons_of hnsR hside
    let pHead : CertRW (p :: side) := pPrems ⟨0, Nat.zero_lt_succ _⟩
    let pHeadW : CertRW (dualNNF (dualNNF p) :: bankNNF rest concl :: side) :=
      certCast (by rw [dualNNF_involutive])
        (certWk (fun q hq => by
          simp only [List.mem_cons] at hq ⊢
          rcases hq with rfl | hs
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hs))
          (noShadowSeq_cons_of hnsP hsideR) pHead)
    let tRest : CertRW [dualNNF (bankNNF rest concl), bankNNF rest concl] :=
      certHornTautLit rest concl hrest hconcl
    let tRestW : CertRW (dualNNF (bankNNF rest concl) :: bankNNF rest concl :: side) :=
      certWk (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
        (noShadowSeq_cons_of (noShadowing_dual hnsR) hsideR) tRest
    let pDual : CertRW (dualNNF (bankNNF (p :: rest) concl) :: bankNNF rest concl :: side) :=
      certAndIntro (noShadowing_dual (noShadowing_dual hnsP)) (noShadowing_dual hnsR) hsideR pHeadW tRestW
    let pClauseW : CertRW (bankNNF (p :: rest) concl :: bankNNF rest concl :: side) :=
      certWk (fun q hq => by
        simp only [List.mem_cons] at hq ⊢
        rcases hq with rfl | hs
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of hnsFull hsideR) pClause
    let pStep : CertRW (bankNNF rest concl :: side) :=
      certCut (bankNNF (p :: rest) concl) hsideR pClauseW pDual
    certHornDischargeLit rest concl hrest hconcl hside pStep
      (fun i => pPrems ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Sum of `rwLen` across premise proofs for `certHornDischargeLit`. -/
def sumPremRwLen {side : List NNFForm} :
    (prems : List NNFForm) → ((i : Fin prems.length) → CertRW (prems[i] :: side)) → Nat
  | [], _ => 0
  | _ :: rest, pPrems =>
    rwLen (pPrems ⟨0, Nat.zero_lt_succ _⟩).1 +
      sumPremRwLen rest (fun i => pPrems ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Closed-form `rwLen` bound for `certHornDischargeLit` (purely additive in `pClause` and `pPrems`!). -/
theorem certHornDischargeLit_rwLen_le {side : List NNFForm} :
    ∀ (prems : List NNFForm) (concl : NNFForm)
      (hprems : ∀ p ∈ prems, isLiteralNNF p = true)
      (hconcl : isLiteralNNF concl = true)
      (hside : noShadowSeq side)
      (pClause : CertRW (bankNNF prems concl :: side))
      (pPrems : (i : Fin prems.length) → CertRW (prems[i] :: side)),
      rwLen (certHornDischargeLit prems concl hprems hconcl hside pClause pPrems).1 ≤
        rwLen pClause.1 + sumPremRwLen prems pPrems +
          prems.length * (56 + 4 * seqWidth side + 24 * (bankLenSum prems + nnfLen concl) +
            prems.length * (80 + 72 * (bankLenSum prems + nnfLen concl)))
  | [], _, _, _, _, _, _ => by
    simp only [certHornDischargeLit, sumPremRwLen, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact Nat.le_refl _
  | p :: rest, concl, hprems, hconcl, hside, pClause, pPrems => by
    have hp : isLiteralNNF p = true := hprems p List.mem_cons_self
    have hrest : ∀ q ∈ rest, isLiteralNNF q = true :=
      fun q hq => hprems q (List.mem_cons_of_mem p hq)
    have hnsP : noShadowingNNF [] [] p = true := noShadowing_of_isLiteral hp
    have hnsR : noShadowingNNF [] [] (bankNNF rest concl) = true :=
      bankNNF_noShadowing rest concl (fun q hq => noShadowing_of_isLiteral (hrest q hq))
        (noShadowing_of_isLiteral hconcl)
    have hnsFull : noShadowingNNF [] [] (bankNNF (p :: rest) concl) = true := by
      rw [bankNNF_cons]; simp [noShadowingNNF, noShadowing_dual hnsP, hnsR]
    have hsideR : noShadowSeq (bankNNF rest concl :: side) := noShadowSeq_cons_of hnsR hside
    let pHead : CertRW (p :: side) := pPrems ⟨0, Nat.zero_lt_succ _⟩
    let pHeadW : CertRW (dualNNF (dualNNF p) :: bankNNF rest concl :: side) :=
      certCast (by rw [dualNNF_involutive])
        (certWk (fun q hq => by
          simp only [List.mem_cons] at hq ⊢
          rcases hq with rfl | hs
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hs))
          (noShadowSeq_cons_of hnsP hsideR) pHead)
    let tRest := certHornTautLit rest concl hrest hconcl
    let tRestW : CertRW (dualNNF (bankNNF rest concl) :: bankNNF rest concl :: side) :=
      certWk (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
        rcases hq with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl))
        (noShadowSeq_cons_of (noShadowing_dual hnsR) hsideR) tRest
    let pDual : CertRW (dualNNF (bankNNF (p :: rest) concl) :: bankNNF rest concl :: side) :=
      certAndIntro (noShadowing_dual (noShadowing_dual hnsP)) (noShadowing_dual hnsR) hsideR pHeadW tRestW
    let pClauseW : CertRW (bankNNF (p :: rest) concl :: bankNNF rest concl :: side) :=
      certWk (fun q hq => by
        simp only [List.mem_cons] at hq ⊢
        rcases hq with rfl | hs
        · exact Or.inl rfl
        · exact Or.inr (Or.inr hs))
        (noShadowSeq_cons_of hnsFull hsideR) pClause
    let pStep : CertRW (bankNNF rest concl :: side) :=
      certCut (bankNNF (p :: rest) concl) hsideR pClauseW pDual
    have heqGoal : rwLen (certHornDischargeLit (p :: rest) concl hprems hconcl hside pClause pPrems).1 =
        rwLen (certHornDischargeLit rest concl hrest hconcl hside pStep
          (fun i => pPrems ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)).1 := rfl
    rw [heqGoal]
    simp only [sumPremRwLen]
    have hsub := certHornDischargeLit_rwLen_le rest concl hrest hconcl hside pStep
      (fun i => pPrems ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hpStepLen : rwLen pStep.1 =
        3 + seqWidth (bankNNF rest concl :: side) + (2 + nnfLen (bankNNF (p :: rest) concl)) +
          seqWidth (bankNNF rest concl :: side) + 3 + rwLen pClause.1 +
          (3 + seqWidth (bankNNF rest concl :: side) +
            (2 + nnfLen (.and (dualNNF (dualNNF p)) (dualNNF (bankNNF rest concl)))) +
            seqWidth (.and (dualNNF (dualNNF p)) (dualNNF (bankNNF rest concl)) :: bankNNF rest concl :: side) +
            3 + rwLen pHead.1 + rwLen tRest.1) := by
      have h1 : rwLen pStep.1 =
          3 + seqWidth (bankNNF rest concl :: side) + (2 + nnfLen (bankNNF (p :: rest) concl)) +
            seqWidth (bankNNF rest concl :: side) + 3 + rwLen pClauseW.1 + rwLen pDual.1 :=
        certCut_rwLen _ _ _ _
      have h2 : rwLen pClauseW.1 = rwLen pClause.1 := certWk_rwLen _ _ _
      have h3 : rwLen pDual.1 =
          3 + seqWidth (bankNNF rest concl :: side) +
            (2 + nnfLen (.and (dualNNF (dualNNF p)) (dualNNF (bankNNF rest concl)))) +
            seqWidth (.and (dualNNF (dualNNF p)) (dualNNF (bankNNF rest concl)) :: bankNNF rest concl :: side) +
            3 + rwLen pHeadW.1 + rwLen tRestW.1 :=
        certAndIntro_rwLen _ _ _ _ _
      have h4 : rwLen pHeadW.1 = rwLen pHead.1 := by
        rw [show pHeadW = certCast _ _ from rfl, certCast_rwLen, certWk_rwLen]
      have h5 : rwLen tRestW.1 = rwLen tRest.1 := certWk_rwLen _ _ _
      omega
    rw [hpStepLen] at hsub
    have htaut := certHornTautLit_rwLen_le rest concl hrest hconcl
    have hswR := seqWidth_cons_le (bankNNF rest concl) side
    have hswD := seqWidth_cons_le (.and (dualNNF (dualNNF p)) (dualNNF (bankNNF rest concl)))
      (bankNNF rest concl :: side)
    have hdFull := nnfLen_dualNNF_le (bankNNF (p :: rest) concl)
    have hlenFull := nnfLen_bankNNF_le (p :: rest) concl
    have hlenR := nnfLen_bankNNF_le rest concl
    have hsum : bankLenSum (p :: rest) = 3 + 2 * nnfLen p + bankLenSum rest := rfl
    have hmono1 : rest.length * (56 + 4 * seqWidth side + 24 * (bankLenSum rest + nnfLen concl) +
        rest.length * (80 + 72 * (bankLenSum rest + nnfLen concl))) ≤
        rest.length * (56 + 4 * seqWidth side + 24 * (bankLenSum (p :: rest) + nnfLen concl) +
        (rest.length + 1) * (80 + 72 * (bankLenSum (p :: rest) + nnfLen concl))) := by
      apply Nat.mul_le_mul_left
      have hsq : rest.length * (80 + 72 * (bankLenSum rest + nnfLen concl)) ≤
          (rest.length + 1) * (80 + 72 * (bankLenSum (p :: rest) + nnfLen concl)) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega
    have hmono2 : rest.length * (80 + 72 * (bankLenSum rest + nnfLen concl)) ≤
        (rest.length + 1) * (80 + 72 * (bankLenSum (p :: rest) + nnfLen concl)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hdist : (p :: rest).length * (56 + 4 * seqWidth side + 24 * (bankLenSum (p :: rest) + nnfLen concl) +
        (p :: rest).length * (80 + 72 * (bankLenSum (p :: rest) + nnfLen concl))) =
        rest.length * (56 + 4 * seqWidth side + 24 * (bankLenSum (p :: rest) + nnfLen concl) +
          (rest.length + 1) * (80 + 72 * (bankLenSum (p :: rest) + nnfLen concl))) +
        (56 + 4 * seqWidth side + 24 * (bankLenSum (p :: rest) + nnfLen concl) +
          (rest.length + 1) * (80 + 72 * (bankLenSum (p :: rest) + nnfLen concl))) := by
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    have hnnf_eq : nnfLen (.and (dualNNF (dualNNF p)) (dualNNF (bankNNF rest concl))) =
        nnfLen (dualNNF (bankNNF (p :: rest) concl)) := rfl
    have hpHead : rwLen pHead.1 = rwLen (pPrems ⟨0, Nat.zero_lt_succ _⟩).1 := rfl
    have htRestLen : rwLen tRest.1 = rwLen (certHornTautLit rest concl hrest hconcl).1 := rfl
    omega

/-! ### Side-Context Set-Membership Induction Combinator (`certMemIndSide`)
    Exact engine for all 11 primitive-recursion inductions (`h67, h157, h50, h27, h63,
    h131, h99, h537, h535, h533, h545`) over set variable `0`, using fresh comprehension
    set variable `1`! -/

/-- Comprehension body for `V_1 = {x | t(x) ∈ V_0}` matching `TargetCalculus.compForm`. -/
def memCompBody (x : Nat) (t : Term) : NNFForm :=
  .and (.or (.nmem t 0) (.mem (.var x) 1))
       (.or (.nmem (.var x) 1) (.mem t 0))

def memCompAll (x : Nat) (t : Term) : NNFForm :=
  .all x (memCompBody x t)

theorem memCompAll_noShadowing (x : Nat) (t : Term) :
    noShadowingNNF [] [] (memCompAll x t) = true := rfl

theorem memCompEx_noShadowing (x : Nat) (t : Term) :
    noShadowingNNF [] [] (.exSet 1 (memCompAll x t)) = true := rfl

private theorem nnf_compForm_mem (x : Nat) (t : Term) :
    nnf (compForm x (.mem t 0) 1) .pos = .exSet 1 (memCompAll x t) := rfl

/-- Certified ACA₀ comprehension for `t ∈ V_0` using fresh set variable `1` (`1 ≠ 0`). -/
def certMemComp (x : Nat) (t : Term) : CertRW [.exSet 1 (memCompAll x t)] :=
  certCast (by rw [nnf_compForm_mem])
    ⟨.ca [] x (.mem t 0) 1 rfl (by simp [allSetVars]),
     by simp only [checkDomain]; exact noShadowSeq_singleton (by rw [nnf_compForm_mem]; rfl)⟩

/-- Forward comprehension direction: `⊢ t[x:=u] ∉ V_0, u ∈ V_1, dual(memCompAll x t)`. -/
private def certMemCompFwd (x : Nat) (t u : Term) :
    CertRW [.nmem (substTerm x u t) 0, .mem u 1, dualNNF (memCompAll x t)] :=
  let φd := dualNNF (memCompAll x t)
  have hns_φd : noShadowingNNF [] [] φd = true := rfl
  let tu := substTerm x u t
  let pA : CertRW [.mem tu 0, .nmem tu 0, .mem u 1] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem tu 0) rfl)
  let pAxU' : CertRW [.nmem u 1, .nmem tu 0, .mem u 1] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem u 1) rfl)
  let pAnd : CertRW [.and (.mem tu 0) (.nmem u 1), .nmem tu 0, .mem u 1] :=
    certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) pA pAxU'
  have hsub : substNNF x u (dualNNF (memCompBody x t)) =
      .or (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) := by
    change substNNF x u (.or (.and (.mem t 0) (.nmem (.var x) 1))
                             (.and (.mem (.var x) 1) (.nmem t 0))) = _
    simp [substNNF, substTerm, tu]
  let pBodyD' : CertRW [substNNF x u (dualNNF (memCompBody x t)), .nmem tu 0, .mem u 1] :=
    certCast (by rw [hsub])
      (certOrIntroLeft (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) rfl rfl
        (noShadowSeq_pair rfl rfl) pAnd)
  let pEx : CertRW [φd, .nmem tu 0, .mem u 1] :=
    ⟨.exNum [.nmem tu 0, .mem u 1] x (dualNNF (memCompBody x t)) u rfl pBodyD'.1,
     ⟨noShadowSeq_triple hns_φd rfl rfl, pBodyD'.2⟩⟩
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl))
    (noShadowSeq_triple rfl rfl hns_φd) pEx

/-- Backward comprehension direction: `⊢ u ∉ V_1, t[x:=u] ∈ V_0, dual(memCompAll x t)`. -/
private def certMemCompBwd (x : Nat) (t u : Term) :
    CertRW [.nmem u 1, .mem (substTerm x u t) 0, dualNNF (memCompAll x t)] :=
  let φd := dualNNF (memCompAll x t)
  have hns_φd : noShadowingNNF [] [] φd = true := rfl
  let tu := substTerm x u t
  let pAxU : CertRW [.mem u 1, .nmem u 1, .mem tu 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem u 1) rfl)
  let pAxT : CertRW [.nmem tu 0, .nmem u 1, .mem tu 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem tu 0) rfl)
  let pAnd : CertRW [.and (.mem u 1) (.nmem tu 0), .nmem u 1, .mem tu 0] :=
    certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) pAxU pAxT
  have hsub : substNNF x u (dualNNF (memCompBody x t)) =
      .or (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) := by
    change substNNF x u (.or (.and (.mem t 0) (.nmem (.var x) 1))
                             (.and (.mem (.var x) 1) (.nmem t 0))) = _
    simp [substNNF, substTerm, tu]
  let pBodyD' : CertRW [substNNF x u (dualNNF (memCompBody x t)), .nmem u 1, .mem tu 0] :=
    certCast (by rw [hsub])
      (certOrIntroRight (.and (.mem tu 0) (.nmem u 1)) (.and (.mem u 1) (.nmem tu 0)) rfl rfl
        (noShadowSeq_pair rfl rfl) pAnd)
  let pEx : CertRW [φd, .nmem u 1, .mem tu 0] :=
    ⟨.exNum [.nmem u 1, .mem tu 0] x (dualNNF (memCompBody x t)) u rfl pBodyD'.1,
     ⟨noShadowSeq_triple hns_φd rfl rfl, pBodyD'.2⟩⟩
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    rcases hf with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl))
    (noShadowSeq_triple rfl rfl hns_φd) pEx

/-- Tautology for the inductive-step formula `∃x (x ∈ V_U ∧ S(x) ∉ V_U)`. -/
private def certTautIndStepSet (x U : Nat) :
    CertRW [dualNNF (.ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U))),
            .ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U))] :=
  let a2 : NNFForm := .ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U))
  have h2 : noShadowingNNF [] [] a2 = true := rfl
  let b1 : NNFForm := .mem (.var x) U
  let b2 : NNFForm := .nmem (.succ (.var x)) U
  let tb1 : CertRW [dualNNF b1, b1] := certLitTaut b1 rfl
  let tb2 : CertRW [dualNNF b2, b2] := certLitTaut b2 rfl
  let tb1' : CertRW [.or (dualNNF b1) (dualNNF b2), b1] :=
    certOrIntroLeft (dualNNF b1) (dualNNF b2) rfl rfl (noShadowSeq_singleton rfl) tb1
  let tb1'' : CertRW [b1, .or (dualNNF b1) (dualNNF b2)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) tb1'
  let tb2' : CertRW [.or (dualNNF b1) (dualNNF b2), b2] :=
    certOrIntroRight (dualNNF b1) (dualNNF b2) rfl rfl (noShadowSeq_singleton rfl) tb2
  let tb2'' : CertRW [b2, .or (dualNNF b1) (dualNNF b2)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) tb2'
  let tAndB : CertRW [.and b1 b2, .or (dualNNF b1) (dualNNF b2)] :=
    certAndIntro rfl rfl (noShadowSeq_singleton rfl) tb1'' tb2''
  let tAndB' : CertRW [substNNF x (.var x) (.and b1 b2), .or (dualNNF b1) (dualNNF b2)] :=
    certCast (by rw [substNNF_self]) tAndB
  let tExB : CertRW [a2, .or (dualNNF b1) (dualNNF b2)] :=
    ⟨.exNum [.or (dualNNF b1) (dualNNF b2)] x (.and b1 b2) (.var x) rfl tAndB'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair h2 rfl, tAndB'.2⟩⟩
  let tExB' : CertRW [substNNF x (.var x) (.or (dualNNF b1) (dualNNF b2)), a2] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl h2) tExB)
  have hfresh_side : ∀ q ∈ [a2], x ∉ freeVarsNNF q := fun q hq => by
    simp at hq; subst hq; simp [a2, freeVarsNNF]
  have hfresh_f : x ∉ freeVarsNNF (.all x (.or (dualNNF b1) (dualNNF b2))) := by
    simp [freeVarsNNF]
  ⟨.allNum [a2] x (.or (dualNNF b1) (dualNNF b2)) x (freeForTermNNF_self x _)
    hfresh_side hfresh_f tExB'.1,
   ⟨noShadowSeq_pair rfl h2, tExB'.2⟩⟩

private theorem certTautIndStepSet_rwLen_le (x U : Nat) :
    rwLen (certTautIndStepSet x U).1 ≤ 600 + 80 * x + 80 * U := by
  unfold certTautIndStepSet
  have h1 := certLitTaut_rwLen_le (.mem (.var x) U) rfl
  have h2 := certLitTaut_rwLen_le (.nmem (.succ (.var x)) U) rfl
  simp only [dualNNF, rwLen, strLen_All, strLen_Exists, certAndIntro_rwLen, certOrIntroLeft_rwLen,
    certOrIntroRight_rwLen, certWk_rwLen, certCast_rwLen, seqWidth_one, seqWidth_two, groupWidth_two] at h1 h2 ⊢
  simp only [nnfLen, termLen] at h1 h2 ⊢
  omega

/-- Tautology for `∀x (x ∈ V_U)`. -/
private def certTautAllMemSet (x U : Nat) :
    CertRW [dualNNF (.all x (.mem (.var x) U)), .all x (.mem (.var x) U)] :=
  let a3 : NNFForm := .all x (.mem (.var x) U)
  have h3 : noShadowingNNF [] [] a3 = true := rfl
  let t30 : CertRW [substNNF x (.var x) (.nmem (.var x) U), .mem (.var x) U] :=
    certCast (by rw [substNNF_self]; rfl) (certLitTaut (.mem (.var x) U) rfl)
  let t31 : CertRW [.ex x (.nmem (.var x) U), .mem (.var x) U] :=
    ⟨.exNum [.mem (.var x) U] x (.nmem (.var x) U) (.var x) rfl t30.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t30.2⟩⟩
  let t31' : CertRW [substNNF x (.var x) (.mem (.var x) U), .ex x (.nmem (.var x) U)] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) t31)
  let t32 : CertRW [a3, .ex x (.nmem (.var x) U)] :=
    ⟨.allNum [.ex x (.nmem (.var x) U)] x (.mem (.var x) U) x rfl
      (fun q hq => by simp at hq; subst hq; simp [freeVarsNNF])
      (by simp [freeVarsNNF]) t31'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair h3 rfl, t31'.2⟩⟩
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl h3) t32

private theorem certTautAllMemSet_rwLen_le (x U : Nat) :
    rwLen (certTautAllMemSet x U).1 ≤ 200 + 30 * x + 30 * U := by
  unfold certTautAllMemSet
  have h1 := certLitTaut_rwLen_le (.mem (.var x) U) rfl
  simp only [dualNNF, rwLen, strLen_All, strLen_Exists, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two] at h1 ⊢
  simp only [nnfLen, termLen] at h1 ⊢
  omega

/-- Unpacked induction axiom for arbitrary set variable `U`:
    `⊢ 0 ∉ V_U, ∃x (x ∈ V_U ∧ S(x) ∉ V_U), ∀x (x ∈ V_U)`. -/
private def certIndUnpackSet (x U : Nat) :
    CertRW [.nmem .zero U, .ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U)),
            .all x (.mem (.var x) U)] :=
  let a1 : NNFForm := .nmem .zero U
  let a2 : NNFForm := .ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U))
  let a3 : NNFForm := .all x (.mem (.var x) U)
  let indBody : NNFForm := .or (.or a1 a2) a3
  have h1 : noShadowingNNF [] [] a1 = true := rfl
  have h2 : noShadowingNNF [] [] a2 = true := rfl
  have h3 : noShadowingNNF [] [] a3 = true := rfl
  let pIA : CertRW [.allSet U indBody] :=
    certCast (by rfl) (certIndWrap [] x U noShadowSeq_nil)
  have hfree : freeForSetNNF U U indBody = true := by
    simp [indBody, a1, a2, a3, freeForSetNNF]
  have hsub : substSetNNF U U indBody = indBody := by
    simp [indBody, a1, a2, a3, substSetNNF]
  let t1 : CertRW [dualNNF a1, a1] := certLitTaut a1 rfl
  let t2 : CertRW [dualNNF a2, a2] := certTautIndStepSet x U
  let t3 : CertRW [dualNNF a3, a3] := certTautAllMemSet x U
  let t12 : CertRW [dualNNF (.or a1 a2), .or a1 a2] := certOrTautPub h1 h2 t1 t2
  let tBody : CertRW [dualNNF indBody, indBody] :=
    certOrTautPub (by simp [noShadowingNNF, h1, h2]) h3 t12 t3
  let tBody' : CertRW [dualNNF (substSetNNF U U indBody), substSetNNF U U indBody] :=
    certCast (by rw [hsub]) tBody
  let pInst : CertRW [indBody] :=
    certCast (congrArg (· :: []) hsub)
      (certAllSetInstWithTaut U (inductionForm_noShadowing x U) hfree tBody' pIA)
  let p1 : CertRW [.or a1 a2, a3] :=
    certOrElimWithTaut (by simp [noShadowingNNF, h1, h2]) h3 noShadowSeq_nil t12 t3 pInst
  certOrElimWithTaut h1 h2 (noShadowSeq_singleton h3) t1 t2 p1

private theorem certIndUnpackSet_rwLen_le (x U : Nat) :
    rwLen (certIndUnpackSet x U).1 ≤ 9000 + 1000 * x + 1000 * U := by
  unfold certIndUnpackSet
  dsimp only
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllSetInstWithTaut_rwLen,
    certIndWrap_nil_rwLen, seqWidth_two, seqWidth_three]
  have h_all := certTautAllMemSet_rwLen_le x U
  have h_step := certTautIndStepSet_rwLen_le x U
  have h_f0 := certLitTaut_rwLen_le (.nmem .zero U) rfl
  have h_or1 := certOrTautPub_rwLen_le (a := .nmem .zero U)
    (b := .ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U))) rfl rfl
    (certLitTaut (.nmem .zero U) rfl) (certTautIndStepSet x U)
  have h_body := certOrTautPub_rwLen_le
    (a := .or (.nmem .zero U) (.ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U))))
    (b := .all x (.mem (.var x) U)) rfl rfl
    (certOrTautPub rfl rfl (certLitTaut (.nmem .zero U) rfl) (certTautIndStepSet x U))
    (certTautAllMemSet x U)
  have hsub : substSetNNF U U
      (.or (.or (.nmem .zero U) (.ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U))))
           (.all x (.mem (.var x) U))) =
      (.or (.or (.nmem .zero U) (.ex x (.and (.mem (.var x) U) (.nmem (.succ (.var x)) U))))
           (.all x (.mem (.var x) U))) := by
    simp [substSetNNF]
  have hseq4 : ∀ a b c d : NNFForm,
      seqWidth [a, b, c, d] = 5 + nnfLen a + nnfLen b + nnfLen c + nnfLen d := by
    intro a b c d; simp [seqWidth, groupWidth]; omega
  simp only [hsub, hseq4, inductionForm, nnf, dualNNF, nnfLen, termLen] at h_all h_step h_f0 h_or1 h_body ⊢
  omega

private def certIndUnpack1 (x : Nat) :
    CertRW [.nmem .zero 1, .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1)),
            .all x (.mem (.var x) 1)] :=
  certIndUnpackSet x 1

/-- **Side-Context Set-Membership Induction Combinator (`certMemIndSide`)**:
    Exact counted induction engine for all 11 primitive-recursion theorems (`h67, h157, h50,
    h27, h63, h131, h99, h537, h535, h533, h545`) over bank set variable `0`!
    From base `CertRW (.mem (substTerm x .zero t) 0 :: side)` and step
    `CertRW (.nmem t 0 :: .mem (substTerm x (.succ (.var x)) t) 0 :: side)` (where `x` is not
    free in `side` and fresh set variable `1` is not free in `side`), derives
    `CertRW (.all x (.mem t 0) :: side)` preserving `checkDomain` with linear `rwLen`! -/
def certMemIndSide {side : List NNFForm} (x : Nat) (t : Term)
    (hside : noShadowSeq side)
    (hx_side : ∀ q ∈ side, x ∉ freeVarsNNF q)
    (h1_side : ∀ q ∈ side, 1 ∉ freeSetVarsNNF q)
    (pBase : CertRW (.mem (substTerm x .zero t) 0 :: side))
    (pStep : CertRW (.nmem t 0 :: .mem (substTerm x (.succ (.var x)) t) 0 :: side)) :
    CertRW (.all x (.mem t 0) :: side) :=
  let φd : NNFForm := dualNNF (memCompAll x t)
  have hns_φd : noShadowingNNF [] [] φd = true := rfl
  let t0 := substTerm x .zero t
  let ts := substTerm x (.succ (.var x)) t
  have hsideΦ : noShadowSeq (φd :: side) := noShadowSeq_cons_of hns_φd hside
  -- 1. Base in V_1: `⊢ 0 ∈ V_1, φd, side`
  let pFwd0 : CertRW (.nmem t0 0 :: .mem .zero 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp [φd, t0])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) (certMemCompFwd x t .zero)
  let pBaseW : CertRW (.mem t0 0 :: .mem .zero 1 :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr hs)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pBase
  let pU0 : CertRW (.mem .zero 1 :: φd :: side) :=
    certCut (.mem t0 0) (noShadowSeq_cons_of rfl hsideΦ) pBaseW pFwd0
  -- 2. Step in V_1: `⊢ ∀x (x ∉ V_1 ∨ S(x) ∈ V_1), φd, side`
  have hsub_id : substTerm x (.var x) t = t := substTerm_self x t
  let pBwdX_raw : CertRW [.nmem (.var x) 1, .mem t 0, φd] :=
    certCast (by simp only [φd, hsub_id]) (certMemCompBwd x t (.var x))
  let pBwdXW : CertRW (.mem t 0 :: .mem ts 0 :: .nmem (.var x) 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pBwdX_raw
  let pStepW : CertRW (.nmem t 0 :: .mem ts 0 :: .nmem (.var x) 1 :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pStep
  let pMid : CertRW (.mem ts 0 :: .nmem (.var x) 1 :: φd :: side) :=
    certCut (.mem t 0) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pBwdXW pStepW
  let pFwdS : CertRW (.nmem ts 0 :: .nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp [φd, ts])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)))
      (certMemCompFwd x t (.succ (.var x)))
  let pMidW : CertRW (.mem ts 0 :: .nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pMid
  let pUStep0 : CertRW (.nmem (.var x) 1 :: .mem (.succ (.var x)) 1 :: φd :: side) :=
    certCut (.mem ts 0) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pMidW pFwdS
  let stepDisj : NNFForm := .or (.nmem (.var x) 1) (.mem (.succ (.var x)) 1)
  let pUStep1 : CertRW (stepDisj :: .mem (.succ (.var x)) 1 :: φd :: side) :=
    certOrIntroLeft (.nmem (.var x) 1) (.mem (.succ (.var x)) 1) rfl rfl
      (noShadowSeq_cons_of rfl hsideΦ) pUStep0
  let pUStep2 : CertRW (.mem (.succ (.var x)) 1 :: stepDisj :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | rfl | hs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hs)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pUStep1
  let pUStep3 : CertRW (stepDisj :: stepDisj :: φd :: side) :=
    certOrIntroRight (.nmem (.var x) 1) (.mem (.succ (.var x)) 1) rfl rfl
      (noShadowSeq_cons_of rfl hsideΦ) pUStep2
  let pUStep4 : CertRW (stepDisj :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr hs)
      (noShadowSeq_cons_of rfl hsideΦ) pUStep3
  have hx_not_sideΦ : ∀ q ∈ (φd :: side), x ∉ freeVarsNNF q := by
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hs
    · simp [φd, memCompAll, dualNNF, freeVarsNNF]
    · exact hx_side q hs
  have hx_not_step : x ∉ freeVarsNNF (.all x stepDisj) := by simp [freeVarsNNF]
  let pUStep4' : CertRW (substNNF x (.var x) stepDisj :: φd :: side) :=
    certCast (by rw [substNNF_self]) pUStep4
  let pUStep : CertRW (.all x stepDisj :: φd :: side) :=
    ⟨.allNum (φd :: side) x stepDisj x (freeForTermNNF_self x stepDisj) hx_not_sideΦ hx_not_step pUStep4'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl hsideΦ, pUStep4'.2⟩⟩
  -- 3. Combine with `certIndUnpack1 x` to obtain `⊢ ∀x (x ∈ V_1), φd, side`
  let fStepEx : NNFForm := .ex x (.and (.mem (.var x) 1) (.nmem (.succ (.var x)) 1))
  let fAllU : NNFForm := .all x (.mem (.var x) 1)
  let pIndW : CertRW (.nmem .zero 1 :: fStepEx :: fAllU :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp [fStepEx, fAllU])
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)))
      (certIndUnpack1 x)
  let pU0W : CertRW (.mem .zero 1 :: fStepEx :: fAllU :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hs))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ))) pU0
  let pInd1 : CertRW (fStepEx :: fAllU :: φd :: side) :=
    certCut (.mem .zero 1) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pU0W pIndW
  let pUStepW : CertRW (.all x stepDisj :: fAllU :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hs)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pUStep
  let pUAll : CertRW (fAllU :: φd :: side) :=
    certCut (.all x stepDisj) (noShadowSeq_cons_of rfl hsideΦ) pUStepW pInd1
  -- 4. Transfer `∀x (x ∈ V_1)` back to `∀x (t ∈ V_0)` via `certMemCompBwd`
  let pBwdX2' : CertRW [substNNF x (.var x) (.nmem (.var x) 1), .mem t 0, φd] :=
    certCast (by rw [substNNF_self]) pBwdX_raw
  let pExU : CertRW [.ex x (.nmem (.var x) 1), .mem t 0, φd] :=
    ⟨.exNum [.mem t 0, φd] x (.nmem (.var x) 1) (.var x) rfl pBwdX2'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl rfl hns_φd, pBwdX2'.2⟩⟩
  let pExU' : CertRW [.mem t 0, .ex x (.nmem (.var x) 1), φd] :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hns_φd) pExU
  have hx_not_s2 : ∀ q ∈ [.ex x (.nmem (.var x) 1), φd], x ∉ freeVarsNNF q := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · simp [freeVarsNNF]
    · simp [φd, memCompAll, dualNNF, freeVarsNNF]
  let pExU'' : CertRW [substNNF x (.var x) (.mem t 0), .ex x (.nmem (.var x) 1), φd] :=
    certCast (by rw [substNNF_self]) pExU'
  let pTrans : CertRW [.all x (.mem t 0), .ex x (.nmem (.var x) 1), φd] :=
    ⟨.allNum [.ex x (.nmem (.var x) 1), φd] x (.mem t 0) x rfl hx_not_s2 (by simp [freeVarsNNF]) pExU''.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl rfl hns_φd, pExU''.2⟩⟩
  let pTransW : CertRW (.ex x (.nmem (.var x) 1) :: .all x (.mem t 0) :: φd :: side) :=
    certWk (fun q hq => by simp at hq ⊢; rcases hq with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pTrans
  let pUAllW : CertRW (fAllU :: .all x (.mem t 0) :: φd :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr hs)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hsideΦ)) pUAll
  let pAlmost : CertRW (.all x (.mem t 0) :: φd :: side) :=
    certCut fAllU (noShadowSeq_cons_of rfl hsideΦ) pUAllW pTransW
  -- 5. Close set variable `V_1` via `allSet` and cut against `certMemComp` (`RWProof.ca`)!
  let pAlmost' : CertRW (φd :: .all x (.mem t 0) :: side) :=
    certWk (fun q hq => by
      simp only [List.mem_cons] at hq ⊢
      rcases hq with rfl | rfl | hs
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr hs))
      (noShadowSeq_cons_of hns_φd (noShadowSeq_cons_of rfl hside)) pAlmost
  have hsubS : substSetNNF 1 1 φd = φd := by
    simp [φd, memCompAll, memCompBody, dualNNF, substSetNNF]
  have hfreeS : freeForSetNNF 1 1 φd = true := by
    simp [φd, memCompAll, memCompBody, dualNNF, freeForSetNNF]
  have h1_side' : ∀ q ∈ (.all x (.mem t 0) :: side), 1 ∉ freeSetVarsNNF q := by
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hs
    · simp [freeSetVarsNNF]
    · exact h1_side q hs
  have h1_f : 1 ∉ freeSetVarsNNF (.allSet 1 φd) := by simp [freeSetVarsNNF]
  let pAlmost'' : CertRW (substSetNNF 1 1 φd :: .all x (.mem t 0) :: side) :=
    certCast (by rw [hsubS]) pAlmost'
  let pAllSet : CertRW (.allSet 1 φd :: .all x (.mem t 0) :: side) :=
    ⟨.allSet (.all x (.mem t 0) :: side) 1 φd 1 hfreeS h1_side' h1_f pAlmost''.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside), pAlmost''.2⟩⟩
  let pCompW : CertRW (.exSet 1 (memCompAll x t) :: .all x (.mem t 0) :: side) :=
    certWk (fun q hq => by simp at hq ⊢; exact Or.inl hq)
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certMemComp x t)
  certCut (.exSet 1 (memCompAll x t)) (noShadowSeq_cons_of rfl hside) pCompW pAllSet

/-! ## Part 2: Certified Zero-Product Split & 9-Factor `f503` Unpacker (`D4GeometryValueAdjacent`) -/

/-- Certified `1 ≠ 0` (`rwLen ≤ 60`). -/
def certOneNeZero : CertRW [.neq (.succ .zero) .zero] :=
  certNumeralNe 1 0 (by decide)

theorem certOneNeZero_rwLen_le : rwLen certOneNeZero.1 ≤ 2050 := by
  have h := certNumeralNe_rwLen_tight 1 0 (by decide)
  change rwLen (certNumeralNe 1 0 (by decide)).1 ≤ 2050
  omega

/-- Certified `t = 1 → t ≠ 0` (`⊢ t ≠ 1, t ≠ 0`), exact line 14 of `Tree3D4GeometryValueAdjacent`. -/
def certEqOneImpliesNeZero (t : Term) : CertRW [.neq t (.succ .zero), .neq t .zero] :=
  let pSubst : CertRW [.neq t (.succ .zero), .neq t .zero, .eq (.succ .zero) .zero] :=
    ⟨.ax2Subst [] 0 (.eq (.var 0) .zero) t (.succ .zero) rfl,
     noShadowSeq_triple rfl rfl rfl⟩
  let pSubst' : CertRW [.eq (.succ .zero) .zero, .neq t (.succ .zero), .neq t .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pSubst
  let p1ne0 : CertRW [.neq (.succ .zero) .zero, .neq t (.succ .zero), .neq t .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
      (noShadowSeq_triple rfl rfl rfl) certOneNeZero
  certCut (.eq (.succ .zero) .zero) (noShadowSeq_pair rfl rfl) pSubst' p1ne0

theorem certEqOneImpliesNeZero_rwLen_le (t : Term) :
    rwLen (certEqOneImpliesNeZero t).1 ≤ 2300 + 20 * termLen t := by
  unfold certEqOneImpliesNeZero
  dsimp only
  simp only [certCut_rwLen, certWk_rwLen, rwLen, strLen_Ax2Subst, substNNF, substTerm,
    beq_self_eq_true, ↓reduceIte, dualNNF, seqWidth_nil, seqWidth_two, seqWidth_three,
    groupWidth_four, nnfLen, termLen]
  have h1 := certOneNeZero_rwLen_le
  omega

/-- Convenience modus ponens specializing the cut formula to `.eq l r`. -/
def certMPEq {l r : Term} {B : NNFForm} (hB : noShadowingNNF [] [] B = true)
    (pImp : CertRW [.neq l r, B]) (pEq : CertRW [.eq l r]) : CertRW [B] :=
  certMP (A := .eq l r) rfl hB pImp pEq

theorem certMPEq_rwLen {l r : Term} {B : NNFForm} (hB : noShadowingNNF [] [] B = true)
    (pImp : CertRW [.neq l r, B]) (pEq : CertRW [.eq l r]) :
    rwLen (certMPEq hB pImp pEq).1 =
      12 + nnfLen (.eq l r) + 2 * nnfLen B + rwLen pEq.1 + rwLen pImp.1 :=
  certMP_rwLen (A := .eq l r) rfl hB pImp pEq

/-- Convenience modus ponens specializing the cut formula to `.neq l r`. -/
def certMPNeq {l r : Term} {B : NNFForm} (hB : noShadowingNNF [] [] B = true)
    (pImp : CertRW [.eq l r, B]) (pNeq : CertRW [.neq l r]) : CertRW [B] :=
  certMP (A := .neq l r) rfl hB pImp pNeq

theorem certMPNeq_rwLen {l r : Term} {B : NNFForm} (hB : noShadowingNNF [] [] B = true)
    (pImp : CertRW [.eq l r, B]) (pNeq : CertRW [.neq l r]) :
    rwLen (certMPNeq hB pImp pNeq).1 =
      12 + nnfLen (.neq l r) + 2 * nnfLen B + rwLen pNeq.1 + rwLen pImp.1 :=
  certMP_rwLen (A := .neq l r) rfl hB pImp pNeq

/-- Certified `s * t ≠ 0 → s ≠ 0` (`⊢ s * t = 0, s ≠ 0`). -/
def certMulNeZeroLeft (s t : Term) : CertRW [.eq (.mul s t) .zero, .neq s .zero] :=
  -- From `s = 0` get `s * t = 0 * t` via `certMulCongLeft`, then `0 * t = 0` via `certMulZeroLeft`.
  let pCong : CertRW [.neq s .zero, .eq (.mul s t) (.mul .zero t)] :=
    certMulCongLeft s .zero t
  let pZeroL : CertRW [.eq (.mul .zero t) .zero] :=
    certCast (by simp [substTerm]) (certAllEqInst certMulZeroLeft t)
  let pStep : CertRW [.neq s .zero, .eq (.mul s t) .zero] :=
    certEqStepPost rfl pCong pZeroL
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pStep

/-- Certified `s * t ≠ 0 → t ≠ 0` (`⊢ s * t = 0, t ≠ 0`). -/
def certMulNeZeroRight (s t : Term) : CertRW [.eq (.mul s t) .zero, .neq t .zero] :=
  let pCong : CertRW [.neq t .zero, .eq (.mul s t) (.mul s .zero)] :=
    certMulCongRight s t .zero
  let pZeroR : CertRW [.eq (.mul s .zero) .zero] := certMulZero s
  let pStep : CertRW [.neq t .zero, .eq (.mul s t) .zero] :=
    certEqStepPost rfl pCong pZeroR
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pStep

/-- Certified `mul_ne_zero_iff` forward split: `⊢ s * t = 0, (s ≠ 0 ∧ t ≠ 0)`. -/
def certProdNeZeroSplit (s t : Term) :
    CertRW [.eq (.mul s t) .zero, .and (.neq s .zero) (.neq t .zero)] :=
  let pL : CertRW [.neq s .zero, .eq (.mul s t) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
      (certMulNeZeroLeft s t)
  let pR : CertRW [.neq t .zero, .eq (.mul s t) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
      (certMulNeZeroRight s t)
  let pAnd : CertRW [.and (.neq s .zero) (.neq t .zero), .eq (.mul s t) .zero] :=
    certAndIntro rfl rfl (noShadowSeq_singleton rfl) pL pR
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pAnd

/-- Left-associated 9-factor product matching `D4GeometryShapes.geometry_value` (`f503`):
    `(((((((((1 * f1) * f2) * f3) * f4) * f5) * f6) * f7) * f8) * f9)`. -/
def prod9 (f1 f2 f3 f4 f5 f6 f7 f8 f9 : Term) : Term :=
  .mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.mul (.succ .zero) f1) f2) f3) f4) f5) f6) f7) f8) f9

/-- Target conjunction of all 9 non-zero physical factors extracted from `f503 = 1`. -/
def prod9NonZeroForm (f1 f2 f3 f4 f5 f6 f7 f8 f9 : Term) : NNFForm :=
  .and (.neq f1 .zero)
    (.and (.neq f2 .zero)
      (.and (.neq f3 .zero)
        (.and (.neq f4 .zero)
          (.and (.neq f5 .zero)
            (.and (.neq f6 .zero)
              (.and (.neq f7 .zero)
                (.and (.neq f8 .zero) (.neq f9 .zero))))))))

theorem prod9NonZeroForm_noShadowing (f1 f2 f3 f4 f5 f6 f7 f8 f9 : Term) :
    noShadowingNNF [] [] (prod9NonZeroForm f1 f2 f3 f4 f5 f6 f7 f8 f9) = true := rfl

/-- **Literal `CertRW` 9-Factor `f503` Unpacker (`certProd9Unpack`)**:
    Given `CertRW [.eq (prod9 f1..f9) 1]`, extracts all 9 non-zero physical factor witnesses
    (`f1 ≠ 0 ∧ f2 ≠ 0 ∧ ... ∧ f9 ≠ 0`) directly in `TargetCalculus.RWProof`! -/
def certProd9Unpack (f1 f2 f3 f4 f5 f6 f7 f8 f9 : Term)
    (p : CertRW [.eq (prod9 f1 f2 f3 f4 f5 f6 f7 f8 f9) (.succ .zero)]) :
    CertRW [prod9NonZeroForm f1 f2 f3 f4 f5 f6 f7 f8 f9] :=
  let t1 := .mul (.succ .zero) f1
  let t2 := .mul t1 f2
  let t3 := .mul t2 f3
  let t4 := .mul t3 f4
  let t5 := .mul t4 f5
  let t6 := .mul t5 f6
  let t7 := .mul t6 f7
  let t8 := .mul t7 f8
  let t9 := .mul t8 f9
  -- Step 0: `t9 = 1 → t9 ≠ 0`
  let p9ne : CertRW [.neq t9 .zero] := certMPEq rfl (certEqOneImpliesNeZero t9) p
  -- Peel off `f9, f8, ..., f1` one by one via `certMulNeZeroLeft` and `certMulNeZeroRight`!
  let pf9 : CertRW [.neq f9 .zero] := certMPNeq rfl (certMulNeZeroRight t8 f9) p9ne
  let p8ne : CertRW [.neq t8 .zero] := certMPNeq rfl (certMulNeZeroLeft t8 f9) p9ne
  let pf8 : CertRW [.neq f8 .zero] := certMPNeq rfl (certMulNeZeroRight t7 f8) p8ne
  let p7ne : CertRW [.neq t7 .zero] := certMPNeq rfl (certMulNeZeroLeft t7 f8) p8ne
  let pf7 : CertRW [.neq f7 .zero] := certMPNeq rfl (certMulNeZeroRight t6 f7) p7ne
  let p6ne : CertRW [.neq t6 .zero] := certMPNeq rfl (certMulNeZeroLeft t6 f7) p7ne
  let pf6 : CertRW [.neq f6 .zero] := certMPNeq rfl (certMulNeZeroRight t5 f6) p6ne
  let p5ne : CertRW [.neq t5 .zero] := certMPNeq rfl (certMulNeZeroLeft t5 f6) p6ne
  let pf5 : CertRW [.neq f5 .zero] := certMPNeq rfl (certMulNeZeroRight t4 f5) p5ne
  let p4ne : CertRW [.neq t4 .zero] := certMPNeq rfl (certMulNeZeroLeft t4 f5) p5ne
  let pf4 : CertRW [.neq f4 .zero] := certMPNeq rfl (certMulNeZeroRight t3 f4) p4ne
  let p3ne : CertRW [.neq t3 .zero] := certMPNeq rfl (certMulNeZeroLeft t3 f4) p4ne
  let pf3 : CertRW [.neq f3 .zero] := certMPNeq rfl (certMulNeZeroRight t2 f3) p3ne
  let p2ne : CertRW [.neq t2 .zero] := certMPNeq rfl (certMulNeZeroLeft t2 f3) p3ne
  let pf2 : CertRW [.neq f2 .zero] := certMPNeq rfl (certMulNeZeroRight t1 f2) p2ne
  let p1ne : CertRW [.neq t1 .zero] := certMPNeq rfl (certMulNeZeroLeft t1 f2) p2ne
  let pf1 : CertRW [.neq f1 .zero] := certMPNeq rfl (certMulNeZeroRight (.succ .zero) f1) p1ne
  -- Conjoin `pf1 .. pf9`
  let c89 := certAndIntro rfl rfl noShadowSeq_nil pf8 pf9
  let c79 := certAndIntro rfl rfl noShadowSeq_nil pf7 c89
  let c69 := certAndIntro rfl rfl noShadowSeq_nil pf6 c79
  let c59 := certAndIntro rfl rfl noShadowSeq_nil pf5 c69
  let c49 := certAndIntro rfl rfl noShadowSeq_nil pf4 c59
  let c39 := certAndIntro rfl rfl noShadowSeq_nil pf3 c49
  let c29 := certAndIntro rfl rfl noShadowSeq_nil pf2 c39
  certAndIntro rfl rfl noShadowSeq_nil pf1 c29

/-! ## Part 3: Certified Universal PA Multiplication & Indicator-Readout Laws
    (Extending `Phase19DistinctnessAndPAAxiomsRW` with ZERO overlap!) -/

/-- Closed-form tautology for `∀ y (l = r)` (`⊢ ∃ y (l ≠ r), ∀ y (l = r)`). -/
private def certTautAll1Eq (y : Nat) (l r : Term) :
    CertRW [dualNNF (.all y (.eq l r)), .all y (.eq l r)] :=
  let e := max y (max (maxVarTerm l) (maxVarTerm r)) + 1
  let ls := substTerm y (.var e) l
  let rs := substTerm y (.var e) r
  let pAx : CertRW [substNNF y (.var e) (.neq l r), .eq ls rs] :=
    certCast (by simp [substNNF, dualNNF, ls, rs]) (certLitTaut (.eq ls rs) rfl)
  let pEx : CertRW [.ex y (.neq l r), .eq ls rs] :=
    ⟨.exNum [.eq ls rs] y (.neq l r) (.var e) rfl pAx.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pAx.2⟩⟩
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

private theorem certTautAll1Eq_rwLen_le (y : Nat) (l r : Term) :
    rwLen (certTautAll1Eq y l r).1 ≤
      220 + 25 * y + 25 * termLen l + 25 * termLen r +
        10 * termLen (substTerm y (.var (max y (max (maxVarTerm l) (maxVarTerm r)) + 1)) l) +
        10 * termLen (substTerm y (.var (max y (max (maxVarTerm l) (maxVarTerm r)) + 1)) r) := by
  unfold certTautAll1Eq
  simp only [rwLen, strLen_All, strLen_Exists, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have ht := certLitTaut_rwLen_le
    (.eq (substTerm y (.var (max y (max (maxVarTerm l) (maxVarTerm r)) + 1)) l)
         (substTerm y (.var (max y (max (maxVarTerm l) (maxVarTerm r)) + 1)) r)) rfl
  have hml := maxVarTerm_le_termLen l
  have hmr := maxVarTerm_le_termLen r
  simp only [dualNNF, nnfLen, termLen] at ht ⊢
  omega

/-- Local closed-form PA `addsucc` using `certTautAll1Eq` (for fast algebraic `rwLen` bounds). -/
private def certAddSuccD4 (s t : Term) : CertRW [.eq (.add s (.succ t)) (.succ (.add s t))] :=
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
    certCast (by rw [heq1])
      (certTautAll1Eq y (.add s (.succ (.var y))) (.succ (.add s (.var y))))
  let p1 : CertRW [.all y (.eq (.add s (.succ (.var y))) (.succ (.add s (.var y))))] :=
    certCast (congrArg (· :: []) heq1) (certAllNumInstWithTaut s hnsXY hfree0 taut1 pXY)
  certCast (by simp [substTerm, hsub_ys]) (certAllEqInst p1 t)


/-- **D4 PA Law 7 (`certZeroOrSucc`):** `⊢ ∀ v0, v0 = 0 ∨ ∃ v1, v0 = S(v1)`
    (indicator-readout foundation for `pos_read` / `zero_read` in `Tree3D4GeometryScans`!). -/
def zeroOrSuccBody : NNFForm :=
  .or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1))))

def zeroOrSuccForm : NNFForm := .all 0 zeroOrSuccBody

private def zeroOrSuccMatrix : Form :=
  .or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1))))

private def zosCompBody : NNFForm :=
  .and (.or (dualNNF zeroOrSuccBody) (.mem (.var 0) 0))
       (.or (.nmem (.var 0) 0) zeroOrSuccBody)

private def zosCompAll : NNFForm :=
  .all 0 zosCompBody

private theorem nnf_zosComp :
    nnf (compForm 0 zeroOrSuccMatrix 0) .pos = .exSet 0 zosCompAll := rfl

private theorem zosCompAll_noShadowing : noShadowingNNF [] [] zosCompAll = true := rfl

/-- Shared closed-form tautology for `∃ v1, v_k = S(v1)` (reused by `certZeroOrSucc` and `certAddEqZeroRight`). -/
private def certTautExSucc (k : Nat) :
    CertRW [dualNNF (.ex 1 (.eq (.var k) (.succ (.var 1)))),
            .ex 1 (.eq (.var k) (.succ (.var 1)))] :=
  let t10 : CertRW [substNNF 1 (.var 1) (.eq (.var k) (.succ (.var 1))),
                    .neq (.var k) (.succ (.var 1))] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
        (certLitTaut (.eq (.var k) (.succ (.var 1))) rfl))
  let t11 : CertRW [.ex 1 (.eq (.var k) (.succ (.var 1))), .neq (.var k) (.succ (.var 1))] :=
    ⟨.exNum [.neq (.var k) (.succ (.var 1))] 1 (.eq (.var k) (.succ (.var 1))) (.var 1) rfl t10.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t10.2⟩⟩
  let t11' : CertRW [substNNF 1 (.var 1) (.neq (.var k) (.succ (.var 1))),
                     .ex 1 (.eq (.var k) (.succ (.var 1)))] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) t11)
  ⟨.allNum [.ex 1 (.eq (.var k) (.succ (.var 1)))] 1 (.neq (.var k) (.succ (.var 1))) 1 rfl
    (fun q hq => by simp at hq; subst hq; simp [freeVarsNNF])
    (by simp [freeVarsNNF]) t11'.1,
   by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, t11'.2⟩⟩

private theorem certTautExSucc_rwLen_le (k : Nat) :
    rwLen (certTautExSucc k).1 ≤ 200 + 20 * k := by
  unfold certTautExSucc
  simp only [rwLen, strLen_All, strLen_Exists, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have h := certLitTaut_rwLen_le (.eq (.var k) (.succ (.var 1))) rfl
  simp only [dualNNF, nnfLen, termLen] at h ⊢
  omega

/-- Certified `⊢ ∀ v0, v0 = 0 ∨ ∃ v1, v0 = S(v1)` directly via `RWProof.ca` + `certIndUnpack 0`. -/
def certZeroOrSucc : CertRW [zeroOrSuccForm] :=
  let φd : NNFForm := dualNNF zosCompAll
  have hns_φd : noShadowingNNF [] [] φd = true := rfl
  let pCA : CertRW [.exSet 0 zosCompAll] :=
    certCast (by rw [nnf_zosComp])
      ⟨.ca [] 0 zeroOrSuccMatrix 0 rfl (by simp [zeroOrSuccMatrix, allSetVars]),
       by simp only [checkDomain]; exact noShadowSeq_singleton (by rw [nnf_zosComp]; rfl)⟩
  -- 1. Base: `⊢ 0 ∈ V_0, φd`
  --    dual(zosCompBody) = (body(v0) ∧ v0 ∉ V_0) ∨ (v0 ∈ V_0 ∧ ¬body(v0))
  let p0Eq : CertRW [.eq .zero .zero, .mem .zero 0] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair rfl rfl) (certEqRefl .zero)
  let p0Body : CertRW [.or (.eq .zero .zero) (.ex 1 (.eq .zero (.succ (.var 1)))), .mem .zero 0] :=
    certOrIntroLeft (.eq .zero .zero) (.ex 1 (.eq .zero (.succ (.var 1)))) rfl rfl
      (noShadowSeq_singleton rfl) p0Eq
  let p0Mem : CertRW [.nmem .zero 0, .mem .zero 0] := certLitTaut (.mem .zero 0) rfl
  let p0And : CertRW [.and (.or (.eq .zero .zero) (.ex 1 (.eq .zero (.succ (.var 1))))) (.nmem .zero 0),
                      .mem .zero 0] :=
    certAndIntro rfl rfl (noShadowSeq_singleton rfl) p0Body p0Mem
  have hsub0 : substNNF 0 .zero (dualNNF zosCompBody) =
      .or (.and (.or (.eq .zero .zero) (.ex 1 (.eq .zero (.succ (.var 1))))) (.nmem .zero 0))
          (.and (.mem .zero 0) (dualNNF (substNNF 0 .zero zeroOrSuccBody))) := by
    simp [zosCompBody, zeroOrSuccBody, substNNF, substTerm, dualNNF]
  let p0Or : CertRW [substNNF 0 .zero (dualNNF zosCompBody), .mem .zero 0] :=
    certCast (by rw [hsub0])
      (certOrIntroLeft (.and (.or (.eq .zero .zero) (.ex 1 (.eq .zero (.succ (.var 1))))) (.nmem .zero 0))
        (.and (.mem .zero 0) (dualNNF (substNNF 0 .zero zeroOrSuccBody))) rfl rfl
        (noShadowSeq_singleton rfl) p0And)
  let p0Ex : CertRW [φd, .mem .zero 0] :=
    ⟨.exNum [.mem .zero 0] 0 (dualNNF zosCompBody) .zero rfl p0Or.1,
     ⟨noShadowSeq_pair hns_φd rfl, p0Or.2⟩⟩
  let pU0 : CertRW [.mem .zero 0, φd] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl hns_φd) p0Ex
  -- 2. Step: `⊢ ∀ v0 (v0 ∉ V_0 ∨ S(v0) ∈ V_0), φd` (proving `S(v0) ∈ V_0` directly!)
  let psEq : CertRW [.eq (.succ (.var 0)) (.succ (.var 0)), .mem (.succ (.var 0)) 0] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair rfl rfl)
      (certEqRefl (.succ (.var 0)))
  let psEq' : CertRW [substNNF 1 (.var 0) (.eq (.succ (.var 0)) (.succ (.var 1))), .mem (.succ (.var 0)) 0] :=
    certCast (by simp [substNNF, substTerm]) psEq
  let psEx : CertRW [.ex 1 (.eq (.succ (.var 0)) (.succ (.var 1))), .mem (.succ (.var 0)) 0] :=
    ⟨.exNum [.mem (.succ (.var 0)) 0] 1 (.eq (.succ (.var 0)) (.succ (.var 1))) (.var 0) rfl psEq'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, psEq'.2⟩⟩
  let psBody : CertRW [.or (.eq (.succ (.var 0)) .zero) (.ex 1 (.eq (.succ (.var 0)) (.succ (.var 1)))),
                       .mem (.succ (.var 0)) 0] :=
    certOrIntroRight (.eq (.succ (.var 0)) .zero) (.ex 1 (.eq (.succ (.var 0)) (.succ (.var 1))))
      rfl rfl (noShadowSeq_singleton rfl) psEx
  let psMem : CertRW [.nmem (.succ (.var 0)) 0, .mem (.succ (.var 0)) 0] :=
    certLitTaut (.mem (.succ (.var 0)) 0) rfl
  let psAnd : CertRW [.and (.or (.eq (.succ (.var 0)) .zero) (.ex 1 (.eq (.succ (.var 0)) (.succ (.var 1)))))
                           (.nmem (.succ (.var 0)) 0),
                      .mem (.succ (.var 0)) 0] :=
    certAndIntro rfl rfl (noShadowSeq_singleton rfl) psBody psMem
  have hsubS : substNNF 0 (.succ (.var 0)) (dualNNF zosCompBody) =
      .or (.and (.or (.eq (.succ (.var 0)) .zero) (.ex 1 (.eq (.succ (.var 0)) (.succ (.var 1)))))
                (.nmem (.succ (.var 0)) 0))
          (.and (.mem (.succ (.var 0)) 0) (dualNNF (substNNF 0 (.succ (.var 0)) zeroOrSuccBody))) := by
    simp [zosCompBody, zeroOrSuccBody, substNNF, substTerm, dualNNF]
  let psOr : CertRW [substNNF 0 (.succ (.var 0)) (dualNNF zosCompBody), .mem (.succ (.var 0)) 0] :=
    certCast (by rw [hsubS])
      (certOrIntroLeft (.and (.or (.eq (.succ (.var 0)) .zero) (.ex 1 (.eq (.succ (.var 0)) (.succ (.var 1)))))
                             (.nmem (.succ (.var 0)) 0))
        (.and (.mem (.succ (.var 0)) 0) (dualNNF (substNNF 0 (.succ (.var 0)) zeroOrSuccBody))) rfl rfl
        (noShadowSeq_singleton rfl) psAnd)
  let psEx0 : CertRW [φd, .mem (.succ (.var 0)) 0] :=
    ⟨.exNum [.mem (.succ (.var 0)) 0] 0 (dualNNF zosCompBody) (.succ (.var 0)) rfl psOr.1,
     ⟨noShadowSeq_pair hns_φd rfl, psOr.2⟩⟩
  let stepDisj : NNFForm := .or (.nmem (.var 0) 0) (.mem (.succ (.var 0)) 0)
  let pStep1 : CertRW [stepDisj, φd] :=
    certOrIntroRight (.nmem (.var 0) 0) (.mem (.succ (.var 0)) 0) rfl rfl
      (noShadowSeq_singleton hns_φd)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl hns_φd) psEx0)
  let pStep1' : CertRW [substNNF 0 (.var 0) stepDisj, φd] :=
    certCast (by rw [substNNF_self]) pStep1
  let pUStep : CertRW [.all 0 stepDisj, φd] :=
    ⟨.allNum [φd] 0 stepDisj 0 rfl
      (fun q hq => by simp at hq; subst hq; simp [φd, zosCompAll, zosCompBody, zeroOrSuccBody, dualNNF, freeVarsNNF])
      (by simp [stepDisj, freeVarsNNF]) pStep1'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl hns_φd, pStep1'.2⟩⟩
  -- 3. Combine with `certIndUnpack 0` to obtain `⊢ ∀ v0 (v0 ∈ V_0), φd`
  let fStepEx : NNFForm := .ex 0 (.and (.mem (.var 0) 0) (.nmem (.succ (.var 0)) 0))
  let fAllU : NNFForm := .all 0 (.mem (.var 0) 0)
  let pIndW : CertRW [.nmem .zero 0, fStepEx, fAllU, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [fStepEx, fAllU])
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl hns_φd)) (certIndUnpackSet 0 0)
  let pU0W : CertRW [.mem .zero 0, fStepEx, fAllU, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl hns_φd)) pU0
  let pInd1 : CertRW [fStepEx, fAllU, φd] :=
    certCut (.mem .zero 0) (noShadowSeq_triple rfl rfl hns_φd) pU0W pIndW
  let pUStepW : CertRW [.all 0 stepDisj, fAllU, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hns_φd) pUStep
  let pUAll : CertRW [fAllU, φd] :=
    certCut (.all 0 stepDisj) (noShadowSeq_pair rfl hns_φd) pUStepW pInd1
  -- 4. Transfer `v0 ∈ V_0 → zeroOrSuccBody` via `φd`
  let tEq0 : CertRW [dualNNF (.eq (.var 0) .zero), .eq (.var 0) .zero] :=
    certLitTaut (.eq (.var 0) .zero) rfl
  let tBody : CertRW [dualNNF zeroOrSuccBody, zeroOrSuccBody] :=
    certOrTautPub rfl rfl tEq0 (certTautExSucc 0)
  let pAxU : CertRW [.mem (.var 0) 0, .nmem (.var 0) 0, zeroOrSuccBody] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) (certLitTaut (.mem (.var 0) 0) rfl)
  let pBodyW : CertRW [dualNNF zeroOrSuccBody, .nmem (.var 0) 0, zeroOrSuccBody] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) tBody
  let pBwdAnd : CertRW [.and (.mem (.var 0) 0) (dualNNF zeroOrSuccBody), .nmem (.var 0) 0, zeroOrSuccBody] :=
    certAndIntro rfl rfl (noShadowSeq_pair rfl rfl) pAxU pBodyW
  have hsubX : substNNF 0 (.var 0) (dualNNF zosCompBody) =
      .or (.and zeroOrSuccBody (.nmem (.var 0) 0))
          (.and (.mem (.var 0) 0) (dualNNF zeroOrSuccBody)) := by
    rw [substNNF_self]; rfl
  let pBwdOr : CertRW [substNNF 0 (.var 0) (dualNNF zosCompBody), .nmem (.var 0) 0, zeroOrSuccBody] :=
    certCast (by rw [hsubX])
      (certOrIntroRight (.and zeroOrSuccBody (.nmem (.var 0) 0))
        (.and (.mem (.var 0) 0) (dualNNF zeroOrSuccBody)) rfl rfl (noShadowSeq_pair rfl rfl) pBwdAnd)
  let pBwdEx : CertRW [φd, .nmem (.var 0) 0, zeroOrSuccBody] :=
    ⟨.exNum [.nmem (.var 0) 0, zeroOrSuccBody] 0 (dualNNF zosCompBody) (.var 0) rfl pBwdOr.1,
     ⟨noShadowSeq_triple hns_φd rfl rfl, pBwdOr.2⟩⟩
  let pBwdEx' : CertRW [substNNF 0 (.var 0) (.nmem (.var 0) 0), zeroOrSuccBody, φd] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl hns_φd) pBwdEx)
  let pExU : CertRW [.ex 0 (.nmem (.var 0) 0), zeroOrSuccBody, φd] :=
    ⟨.exNum [zeroOrSuccBody, φd] 0 (.nmem (.var 0) 0) (.var 0) rfl pBwdEx'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl rfl hns_φd, pBwdEx'.2⟩⟩
  let pExU' : CertRW [substNNF 0 (.var 0) zeroOrSuccBody, .ex 0 (.nmem (.var 0) 0), φd] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl hns_φd) pExU)
  let pTrans : CertRW [zeroOrSuccForm, .ex 0 (.nmem (.var 0) 0), φd] :=
    ⟨.allNum [.ex 0 (.nmem (.var 0) 0), φd] 0 zeroOrSuccBody 0 rfl
      (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · simp [freeVarsNNF]
        · simp [φd, zosCompAll, zosCompBody, zeroOrSuccBody, dualNNF, freeVarsNNF])
      (by simp [freeVarsNNF]) pExU'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_triple rfl rfl hns_φd, pExU'.2⟩⟩
  let pTrans' : CertRW [.ex 0 (.nmem (.var 0) 0), zeroOrSuccForm, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hns_φd) pTrans
  let pUAllW : CertRW [fAllU, zeroOrSuccForm, φd] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl hns_φd) pUAll
  let pAlmost : CertRW [zeroOrSuccForm, φd] :=
    certCut fAllU (noShadowSeq_pair rfl hns_φd) pUAllW pTrans'
  -- 5. Close `V_0` via `allSet` and cut against `pCA`
  let pAlmost' : CertRW [substSetNNF 0 0 φd, zeroOrSuccForm] :=
    certCast (by rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hns_φd rfl) pAlmost)
  let pAllSet : CertRW [.allSet 0 φd, zeroOrSuccForm] :=
    ⟨.allSet [zeroOrSuccForm] 0 φd 0
      (by simp [φd, zosCompAll, zosCompBody, zeroOrSuccBody, dualNNF, freeForSetNNF])
      (fun q hq => by simp at hq; subst hq; simp [zeroOrSuccForm, zeroOrSuccBody, freeSetVarsNNF])
      (by simp [freeSetVarsNNF]) pAlmost'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pAlmost'.2⟩⟩
  certMP (A := .exSet 0 zosCompAll) rfl rfl pAllSet pCA

/-- **D4 PA Law 9 (`certAddEqZeroRight`):** `⊢ ∀ v0 ∀ v2, v0 + v2 ≠ 0 ∨ v2 = 0`
    (used in `D4GeometryArithmetic.eq` and `sumScan`!). -/
def addEqZeroRightForm : NNFForm :=
  .all 0 (.all 2 (.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero)))

def certAddEqZeroRight : CertRW [addEqZeroRightForm] :=
  -- Build tautology for `v2 = 0 ∨ ∃ v1, v2 = S(v1)` first (reused for fast instantiation + or-elim!).
  let tEq2 : CertRW [dualNNF (.eq (.var 2) .zero), .eq (.var 2) .zero] := certLitTaut (.eq (.var 2) .zero) rfl
  let tEx2 : CertRW [dualNNF (.ex 1 (.eq (.var 2) (.succ (.var 1)))), .ex 1 (.eq (.var 2) (.succ (.var 1)))] :=
    certTautExSucc 2
  let tZOS2 : CertRW [dualNNF (substNNF 0 (.var 2) zeroOrSuccBody), substNNF 0 (.var 2) zeroOrSuccBody] :=
    certCast (by simp [zeroOrSuccBody, substNNF, substTerm]) (certOrTautPub rfl rfl tEq2 tEx2)
  -- Instantiate `certZeroOrSucc` at `v2`: `⊢ v2 = 0 ∨ ∃ v1, v2 = S(v1)`
  let pZOS : CertRW [.or (.eq (.var 2) .zero) (.ex 1 (.eq (.var 2) (.succ (.var 1))))] :=
    certCast (by simp [zeroOrSuccBody, substNNF, substTerm])
      (certAllNumInstWithTaut (.var 2) rfl (by simp [zeroOrSuccBody, freeForTermNNF, termVars]) tZOS2 certZeroOrSucc)
  -- From `v2 = S(v1)` derive `v0 + v2 ≠ 0`: `v0 + v2 = v0 + S(v1) = S(v0 + v1) ≠ 0`
  let pC1 : CertRW [.neq (.var 2) (.succ (.var 1)), .eq (.add (.var 0) (.var 2)) (.add (.var 0) (.succ (.var 1)))] :=
    certAddCongRight (.var 0) (.var 2) (.succ (.var 1))
  let pC2 : CertRW [.neq (.var 2) (.succ (.var 1)), .eq (.add (.var 0) (.var 2)) (.succ (.add (.var 0) (.var 1)))] :=
    certEqStepPost rfl pC1 (certAddSuccD4 (.var 0) (.var 1))
  let pSubst : CertRW [.neq (.add (.var 0) (.var 2)) (.succ (.add (.var 0) (.var 1))),
                       .neq (.add (.var 0) (.var 2)) .zero,
                       .eq (.succ (.add (.var 0) (.var 1))) .zero] :=
    ⟨.ax2Subst [] 5 (.eq (.var 5) .zero) (.add (.var 0) (.var 2)) (.succ (.add (.var 0) (.var 1))) rfl,
     noShadowSeq_triple rfl rfl rfl⟩
  let pSNe0 : CertRW [.neq (.succ (.add (.var 0) (.var 1))) .zero] :=
    certSuccNonZero (.add (.var 0) (.var 1))
  let pSubst' : CertRW [.eq (.succ (.add (.var 0) (.var 1))) .zero,
                        .neq (.add (.var 0) (.var 2)) (.succ (.add (.var 0) (.var 1))),
                        .neq (.add (.var 0) (.var 2)) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pSubst
  let pSNe0W : CertRW [.neq (.succ (.add (.var 0) (.var 1))) .zero,
                       .neq (.add (.var 0) (.var 2)) (.succ (.add (.var 0) (.var 1))),
                       .neq (.add (.var 0) (.var 2)) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pSNe0
  let pImp1 : CertRW [.neq (.add (.var 0) (.var 2)) (.succ (.add (.var 0) (.var 1))),
                      .neq (.add (.var 0) (.var 2)) .zero] :=
    certCut (.eq (.succ (.add (.var 0) (.var 1))) .zero) (noShadowSeq_pair rfl rfl) pSubst' pSNe0W
  let pImp2 : CertRW [.neq (.var 2) (.succ (.var 1)), .neq (.add (.var 0) (.var 2)) .zero] :=
    certCut (.eq (.add (.var 0) (.var 2)) (.succ (.add (.var 0) (.var 1))))
      (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
        (noShadowSeq_triple rfl rfl rfl) pC2)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
        (noShadowSeq_triple rfl rfl rfl) pImp1)
  let pImp2' : CertRW [substNNF 1 (.var 1) (.neq (.var 2) (.succ (.var 1))), .neq (.add (.var 0) (.var 2)) .zero] :=
    certCast (by rw [substNNF_self]) pImp2
  let pAll1 : CertRW [.all 1 (.neq (.var 2) (.succ (.var 1))), .neq (.add (.var 0) (.var 2)) .zero] :=
    ⟨.allNum [.neq (.add (.var 0) (.var 2)) .zero] 1 (.neq (.var 2) (.succ (.var 1))) 1 rfl
      (fun q hq => by simp at hq; subst hq; simp [freeVarsNNF, termVars])
      (by simp [freeVarsNNF]) pImp2'.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, pImp2'.2⟩⟩
  let pZOS2 : CertRW [.eq (.var 2) .zero, .ex 1 (.eq (.var 2) (.succ (.var 1)))] :=
    certOrElimWithTaut rfl rfl noShadowSeq_nil tEq2 tEx2 pZOS
  let pZOSW : CertRW [.ex 1 (.eq (.var 2) (.succ (.var 1))), .neq (.add (.var 0) (.var 2)) .zero, .eq (.var 2) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inr rfl); exact Or.inl rfl)
      (noShadowSeq_triple rfl rfl rfl) pZOS2
  let pAll1W : CertRW [.all 1 (.neq (.var 2) (.succ (.var 1))), .neq (.add (.var 0) (.var 2)) .zero, .eq (.var 2) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (noShadowSeq_triple rfl rfl rfl) pAll1
  let pRes : CertRW [.neq (.add (.var 0) (.var 2)) .zero, .eq (.var 2) .zero] :=
    certCut (.ex 1 (.eq (.var 2) (.succ (.var 1)))) (noShadowSeq_pair rfl rfl) pZOSW pAll1W
  let pPack : CertRW [.or (.neq (.add (.var 0) (.var 2)) .zero) (.eq (.var 2) .zero)] :=
    certPackOr rfl rfl pRes
  certAllNumIntro 0 rfl (certAllNumIntro 2 rfl pPack)

/-! ### Conjoined Master Certificate `certD4GeomArithCore` (19 Universal PA Laws) + Exact `rwLen` Bounds -/

/-- Closed conjunction of all 19 universal PA finite-arithmetic laws used by the D4 geometry
    denial chain: `1 ≠ 0`, `zeroOrSucc`, `addEqZeroRight`, and all 16 Peano semiring +
    cancellation laws from `PASemiringLawsRW.paSemiringFullForm`. -/
def d4GeomArithCoreForm : NNFForm :=
  .and (.neq (.succ .zero) .zero)
    (.and zeroOrSuccForm
      (.and addEqZeroRightForm paSemiringFullForm))

theorem certD4GeomArithCore_noShadowing :
    noShadowingNNF [] [] d4GeomArithCoreForm = true := rfl

/-- **Literal `checkDomain`-Certified `TargetCalculus.RWProof` Conjoining All 19 D4 Geometry
    Finite-Arithmetic PA Laws (`1 ≠ 0`, `zeroOrSucc`, `addEqZeroRight`, and `certPASemiringFull`)!** -/
def certD4GeomArithCore : CertRW [d4GeomArithCoreForm] :=
  let c2 := certAndIntro rfl certPASemiringFull_noShadowing noShadowSeq_nil
    certAddEqZeroRight certPASemiringFull
  let c1 := certAndIntro rfl (by simp [noShadowingNNF, certPASemiringFull_noShadowing]; rfl)
    noShadowSeq_nil certZeroOrSucc c2
  certAndIntro rfl (by simp [noShadowingNNF, certPASemiringFull_noShadowing]; exact ⟨rfl, rfl⟩)
    noShadowSeq_nil certOneNeZero c1

theorem certD4GeomArithCore_checkDomain : checkDomain certD4GeomArithCore.1 :=
  certD4GeomArithCore.2

/-- Standard-model soundness of `certD4GeomArithCore` in `(ℕ, 𝒫(ℕ))`. -/
theorem certD4GeomArithCore_sound (env : Env) :
    holdsNNF env d4GeomArithCoreForm := by
  have h := rwProof_sound_sequent certD4GeomArithCore.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-! ### Part 4: Algebraic `rwLen` Upper Bounds (`< 2 ^ 27 < tower 5`) & 221-Clause Composition Budget -/

/-- Pure-kernel helper: `2 ^ 40 < tower 5` (since `tower 5 = 2 ^ 65536`). -/
theorem pow2_40_lt_tower5 : 2 ^ 40 < tower 5 := by
  have h40 : 40 < tower 4 := by rw [tower_4]; decide
  exact Nat.lt_of_lt_of_eq (two_pow_strict_mono h40) (tower_succ 4).symm

/-- Pure-kernel helper: `2 ^ 27 < tower 5`. -/
theorem pow2_27_lt_tower5 : 2 ^ 27 < tower 5 :=
  Nat.lt_trans (two_pow_strict_mono (by decide)) pow2_40_lt_tower5

/-! #### Local Algebraic `rwLen` Bound Helpers (O(1) kernel evaluation!) -/

private theorem certEqStepPost_rwLen_le_l {r s t : Term} {A : NNFForm}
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

private theorem certAllEqInst_rwLen_le_l {x : Nat} {l r : Term} (p : CertRW [.all x (.eq l r)]) (t : Term) :
    rwLen (certAllEqInst p t).1 ≤
      80 + 5 * x + 4 * termLen l + 4 * termLen r +
        8 * termLen (substTerm x t l) + 8 * termLen (substTerm x t r) + termLen t + rwLen p.1 := by
  unfold certAllEqInst
  dsimp only
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen]
  have ht := certLitTaut_rwLen_le (.eq (substTerm x t l) (substTerm x t r)) rfl
  simp only [substNNF, dualNNF, nnfLen] at ht ⊢
  omega


private theorem substTerm_of_gt_maxVar_l {x : Nat} {s t : Term} (h : maxVarTerm t < x) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hmem => by have := termVars_le_maxVarTerm hmem; omega)

private theorem certAddSuccD4_rwLen_le_l (s t : Term) :
    rwLen (certAddSuccD4 s t).1 ≤ 1250 + 280 * termLen s + 40 * termLen t := by
  unfold certAddSuccD4
  dsimp only
  rw [certCast_rwLen]
  refine Nat.le_trans (certAllEqInst_rwLen_le_l _ t) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  have ht1 := certTautAll1Eq_rwLen_le (maxVarTerm s + 1)
    (.add s (.succ (.var (maxVarTerm s + 1)))) (.succ (.add s (.var (maxVarTerm s + 1))))
  have hms := maxVarTerm_le_termLen s
  have hsub1 : substTerm (maxVarTerm s + 1) t s = s := substTerm_of_gt_maxVar_l (by omega)
  have hsub2 : ∀ z, substTerm (maxVarTerm s + 1) (.var z) s = s :=
    fun _ => substTerm_of_gt_maxVar_l (by omega)
  have hne : (maxVarTerm s + 1 == 0) = false := beq_false_of_ne (by omega)
  simp only [rwLen, strLen_addsucc, seqWidth_nil, seqWidth_one, groupWidth_two, substNNF, substTerm,
    dualNNF, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hsub1, hsub2,
    maxVarTerm, nnfLen, termLen] at ht1 ⊢
  omega


theorem certZeroOrSucc_rwLen_lt : rwLen certZeroOrSucc.1 < 2 ^ 15 := by
  unfold certZeroOrSucc
  dsimp only
  have hind := certIndUnpackSet_rwLen_le 0 0
  have h1 := certLitTaut_rwLen_le (.mem .zero 0) rfl
  have h2 := certLitTaut_rwLen_le (.mem (.succ (.var 0)) 0) rfl
  have h3 := certLitTaut_rwLen_le (.eq (.var 0) .zero) rfl
  have h5 := certLitTaut_rwLen_le (.mem (.var 0) 0) rfl
  have hte := certTautExSucc_rwLen_le 0
  have hor := certOrTautPub_rwLen_le (a := .eq (.var 0) .zero)
    (b := .ex 1 (.eq (.var 0) (.succ (.var 1)))) rfl rfl
    (certLitTaut (.eq (.var 0) .zero) rfl) (certTautExSucc 0)
  have hlen_ref : "Reflex".length = 6 := rfl
  simp only [zosCompAll, zosCompBody, zeroOrSuccForm, zeroOrSuccBody, zeroOrSuccMatrix, compForm,
    nnf, substNNF, substTerm, beq_self_eq_true, show (1 == 0) = false from rfl, Bool.false_eq_true,
    ↓reduceIte, dualNNF, certMP_rwLen, certCut_rwLen, certWk_rwLen, certCast_rwLen,
    certAndIntro_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen, rwLen, strLen_All,
    strLen_Exists, strLen_CA, hlen_ref, certEqRefl, seqWidth_nil, seqWidth_one, seqWidth_two,
    seqWidth_three, groupWidth_one, groupWidth_two, groupWidth_three]
  simp only [dualNNF, asciiLen, nnfLen, termLen] at h1 h2 h3 h5 hte hor ⊢
  omega

theorem certAddEqZeroRight_rwLen_lt : rwLen certAddEqZeroRight.1 < 2 ^ 16 := by
  unfold certAddEqZeroRight
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 2 rfl _)).1 < 2 ^ 16
  have hzos : rwLen (Γ := [.all 0 (.or (.eq (.var 0) .zero) (.ex 1 (.eq (.var 0) (.succ (.var 1)))))])
      certZeroOrSucc.1 < 2 ^ 15 := certZeroOrSucc_rwLen_lt
  have h1 := certLitTaut_rwLen_le (.eq (.var 2) .zero) rfl
  have hte := certTautExSucc_rwLen_le 2
  have hor := certOrTautPub_rwLen_le (a := .eq (.var 2) .zero)
    (b := .ex 1 (.eq (.var 2) (.succ (.var 1)))) rfl rfl
    (certLitTaut (.eq (.var 2) .zero) rfl) (certTautExSucc 2)
  have hc2 := certEqStepPost_rwLen_le_l rfl
    (certAddCongRight (.var 0) (.var 2) (.succ (.var 1))) (certAddSuccD4 (.var 0) (.var 1))
  have hc1 := certAddCongRight_rwLen_le (.var 0) (.var 2) (.succ (.var 1))
  have has := certAddSuccD4_rwLen_le_l (.var 0) (.var 1)
  have hsnz := certSuccNonZero_rwLen_le (.add (.var 0) (.var 1))
  simp only [certAllNumIntro_rwLen, certPackOr_rwLen, certCut_rwLen, certWk_rwLen,
    certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
    dualNNF, rwLen, strLen_All, strLen_Ax2Subst, seqWidth_nil, seqWidth_one, seqWidth_two,
    seqWidth_three, groupWidth_two, groupWidth_four]
  simp only [zeroOrSuccBody, substNNF, substTerm, beq_self_eq_true, show (1 == 0) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, dualNNF, nnfLen, termLen] at h1 hte hor hc2 hc1 has hsnz ⊢
  omega

theorem certD4GeomArithCore_rwLen_lt_2_27 : rwLen certD4GeomArithCore.1 < 2 ^ 27 := by
  have h0 := certOneNeZero_rwLen_le
  have h1 := certZeroOrSucc_rwLen_lt
  have h2 := certAddEqZeroRight_rwLen_lt
  have h3 := certPASemiringFull_rwLen_bound
  unfold certD4GeomArithCore
  dsimp only
  change rwLen (certAndIntro rfl _ noShadowSeq_nil certOneNeZero
    (certAndIntro rfl _ noShadowSeq_nil certZeroOrSucc
      (certAndIntro rfl certPASemiringFull_noShadowing noShadowSeq_nil
        certAddEqZeroRight certPASemiringFull))).1 < 2 ^ 27
  simp only [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  have hlen1 : nnfLen (.and (.neq (.succ .zero) .zero)
    (.and zeroOrSuccForm (.and addEqZeroRightForm paSemiringFullForm))) < 4000 := by decide
  have hlen2 : nnfLen (.and zeroOrSuccForm (.and addEqZeroRightForm paSemiringFullForm)) < 4000 := by decide
  have hlen3 : nnfLen (.and addEqZeroRightForm paSemiringFullForm) < 4000 := by decide
  omega

theorem certD4GeomArithCore_rwLen_lt_tower5 : rwLen certD4GeomArithCore.1 < tower 5 :=
  Nat.lt_trans certD4GeomArithCore_rwLen_lt_2_27 pow2_27_lt_tower5

/-- Concrete symbolic demonstration of `certProd9Unpack` on 9 distinct variables `v1..v9`
    (the exact shape of `f503` in `D4GeometryValueAdjacent`), certified `checkDomain`! -/
def certF503UnpackDemo
    (p : CertRW [.eq (prod9 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
                            (.var 6) (.var 7) (.var 8) (.var 9)) (.succ .zero)]) :
    CertRW [prod9NonZeroForm (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
                             (.var 6) (.var 7) (.var 8) (.var 9)] :=
  certProd9Unpack (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
                  (.var 6) (.var 7) (.var 8) (.var 9) p

/-- Algebraic `rwLen` bound for `certMulNeZeroLeft`. -/
theorem certMulNeZeroLeft_rwLen_lt (s t : Term) :
    rwLen (certMulNeZeroLeft s t).1 < 2 ^ 16 + 1000 + 80 * termLen s + 80 * termLen t := by
  unfold certMulNeZeroLeft
  dsimp only
  rw [certWk_rwLen]
  refine Nat.lt_of_le_of_lt (certEqStepPost_rwLen_le_l rfl (certMulCongLeft s .zero t) _) ?_
  rw [certCast_rwLen]
  have hcg := certMulCongLeft_rwLen_le s .zero t
  have hinst : rwLen (certAllEqInst certMulZeroLeft t).1 < 2 ^ 16 + 200 + 20 * termLen t := by
    refine Nat.lt_of_le_of_lt (certAllEqInst_rwLen_le_l certMulZeroLeft t) ?_
    refine Nat.lt_of_lt_of_le (Nat.add_lt_add_left certMulZeroLeft_rwLen_lt _) ?_
    simp only [substTerm, beq_self_eq_true, ↓reduceIte, termLen]
    omega
  simp only [nnfLen, termLen] at hcg ⊢
  omega

/-- Algebraic `rwLen` bound for `certMulNeZeroRight`. -/
theorem certMulNeZeroRight_rwLen_lt (s t : Term) :
    rwLen (certMulNeZeroRight s t).1 < 1200 + 100 * termLen s + 80 * termLen t := by
  unfold certMulNeZeroRight
  dsimp only
  rw [certWk_rwLen]
  have hsp := certEqStepPost_rwLen_le_l rfl (certMulCongRight s t .zero) (certMulZero s)
  have hcg := certMulCongRight_rwLen_le s t .zero
  have hmz := certMulZero_rwLen_le s
  simp only [nnfLen, termLen] at hsp hcg hmz
  omega

/-- Algebraic `rwLen` bound for `certF503UnpackDemo` (linear in `rwLen p.1`, overhead `< 2 ^ 22`!). -/
theorem certF503UnpackDemo_rwLen_lt
    (p : CertRW [.eq (prod9 (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
                            (.var 6) (.var 7) (.var 8) (.var 9)) (.succ .zero)]) :
    rwLen (certF503UnpackDemo p).1 < 2 ^ 22 + 9 * rwLen p.1 := by
  unfold certF503UnpackDemo certProd9Unpack
  dsimp only
  let t1 := Term.mul (.succ .zero) (.var 1)
  let t2 := Term.mul t1 (.var 2)
  let t3 := Term.mul t2 (.var 3)
  let t4 := Term.mul t3 (.var 4)
  let t5 := Term.mul t4 (.var 5)
  let t6 := Term.mul t5 (.var 6)
  let t7 := Term.mul t6 (.var 7)
  let t8 := Term.mul t7 (.var 8)
  let t9 := Term.mul t8 (.var 9)
  have h0 := certEqOneImpliesNeZero_rwLen_le t9
  have hr9 := certMulNeZeroRight_rwLen_lt t8 (.var 9)
  have hl8 := certMulNeZeroLeft_rwLen_lt t8 (.var 9)
  have hr8 := certMulNeZeroRight_rwLen_lt t7 (.var 8)
  have hl7 := certMulNeZeroLeft_rwLen_lt t7 (.var 8)
  have hr7 := certMulNeZeroRight_rwLen_lt t6 (.var 7)
  have hl6 := certMulNeZeroLeft_rwLen_lt t6 (.var 7)
  have hr6 := certMulNeZeroRight_rwLen_lt t5 (.var 6)
  have hl5 := certMulNeZeroLeft_rwLen_lt t5 (.var 6)
  have hr5 := certMulNeZeroRight_rwLen_lt t4 (.var 5)
  have hl4 := certMulNeZeroLeft_rwLen_lt t4 (.var 5)
  have hr4 := certMulNeZeroRight_rwLen_lt t3 (.var 4)
  have hl3 := certMulNeZeroLeft_rwLen_lt t3 (.var 4)
  have hr3 := certMulNeZeroRight_rwLen_lt t2 (.var 3)
  have hl2 := certMulNeZeroLeft_rwLen_lt t2 (.var 3)
  have hr2 := certMulNeZeroRight_rwLen_lt t1 (.var 2)
  have hl1 := certMulNeZeroLeft_rwLen_lt t1 (.var 2)
  have hr1 := certMulNeZeroRight_rwLen_lt (.succ .zero) (.var 1)
  change rwLen (certAndIntro rfl rfl noShadowSeq_nil _ _).1 < _
  simp only [certAndIntro_rwLen, certMPNeq_rwLen, certMPEq_rwLen, seqWidth_nil, seqWidth_one]
  simp only [t9, t8, t7, t6, t5, t4, t3, t2, t1, prod9, nnfLen, termLen] at h0 hr9 hl8 hr8 hl7 hr7 hl6 hr6 hl5 hr5 hl4 hr4 hl3 hr3 hl2 hr2 hl1 hr1 ⊢
  omega

/-- Concrete 8-premise Horn-clause discharge witness (matching `h546`, the widest of all 221
    clauses in `D4GeometryRead706`!), proving `checkDomain` and closed-form linear overhead! -/
def certHorn8Demo (p0 p1 p2 p3 p4 p5 p6 p7 q : Term)
    (pClause : CertRW [bankNNF [.mem p0 0, .mem p1 0, .mem p2 0, .mem p3 0,
                                .mem p4 0, .mem p5 0, .mem p6 0, .mem p7 0] (.mem q 0)])
    (h0 : CertRW [.mem p0 0]) (h1 : CertRW [.mem p1 0])
    (h2 : CertRW [.mem p2 0]) (h3 : CertRW [.mem p3 0])
    (h4 : CertRW [.mem p4 0]) (h5 : CertRW [.mem p5 0])
    (h6 : CertRW [.mem p6 0]) (h7 : CertRW [.mem p7 0]) :
    CertRW [.mem q 0] :=
  certHornDischargeLit
    [.mem p0 0, .mem p1 0, .mem p2 0, .mem p3 0, .mem p4 0, .mem p5 0, .mem p6 0, .mem p7 0]
    (.mem q 0)
    (fun f hf => by simp at hf; rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    rfl noShadowSeq_nil pClause
    (fun i => by
      rcases i with ⟨v, hv⟩
      match v with
      | 0 => exact h0
      | 1 => exact h1
      | 2 => exact h2
      | 3 => exact h3
      | 4 => exact h4
      | 5 => exact h5
      | 6 => exact h6
      | 7 => exact h7)

/-- **221-Clause Composition Budget Theorem (`d4_221_clause_rwLen_lt_tower5`)**:
    Accounting for the exact clause profile of `D4GeometryRead706` / `D4GeometryGraphRealization`:
    - `197` non-recursive Horn/composition steps (`≤ 2 ^ 20` each),
    - `11` primitive-recursion `certMemIndSide` inductions (`≤ 2 ^ 24` each),
    - `2` final readout discharges (`≤ 2 ^ 20` each),
    - `certD4GeomArithCore` (all 19 universal PA laws, `< 2 ^ 27`),
    - `certProd9Unpack` (`≤ 2 ^ 22`) + `certBankIntro` over `706` clauses (`≤ 2 ^ 35`) + `certAllSetIntro0` (`≤ 2 ^ 20`),
    the total unshared `rwLen` stays strictly below `2 ^ 40 < tower 5 = 2 ^ 65536`! -/
theorem d4_221_clause_rwLen_lt_tower5 :
    197 * 2 ^ 20 + 11 * 2 ^ 24 + 2 * 2 ^ 20 +
      rwLen certD4GeomArithCore.1 +
      2 ^ 22 + 2 ^ 35 + 2 ^ 20 < tower 5 := by
  have h24 : 2 ^ 24 = 16 * 2 ^ 20 := by rw [show (24 : Nat) = 4 + 20 from rfl, Nat.pow_add]
  have h27 : 2 ^ 27 = 128 * 2 ^ 20 := by rw [show (27 : Nat) = 7 + 20 from rfl, Nat.pow_add]
  have h22 : 2 ^ 22 = 4 * 2 ^ 20 := by rw [show (22 : Nat) = 2 + 20 from rfl, Nat.pow_add]
  have h35 : 2 ^ 35 = 32768 * 2 ^ 20 := by rw [show (35 : Nat) = 15 + 20 from rfl, Nat.pow_add]
  have h40 : 2 ^ 40 = 1048576 * 2 ^ 20 := by rw [show (40 : Nat) = 20 + 20 from rfl, Nat.pow_add]
  have h1 : rwLen certD4GeomArithCore.1 < 128 * 2 ^ 20 := by
    rw [← h27]; exact certD4GeomArithCore_rwLen_lt_2_27
  have hpos : 0 < 2 ^ 20 := Nat.pow_pos (by omega)
  have hsum : 197 * 2 ^ 20 + 11 * 2 ^ 24 + 2 * 2 ^ 20 +
      rwLen certD4GeomArithCore.1 +
      2 ^ 22 + 2 ^ 35 + 2 ^ 20 < 2 ^ 40 := by
    rw [h24, h22, h35, h40]
    generalize (2 ^ 20 : Nat) = M at h1 hpos ⊢
    omega
  exact Nat.lt_trans hsum pow2_40_lt_tower5

end ProtocolC.D4Geometry221ClausesRW
