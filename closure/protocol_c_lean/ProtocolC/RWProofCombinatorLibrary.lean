/-
  Protocol C — Agent PC-RW-LIB:
  100% Computable, `checkDomain`-Certified, `rwLen`-Bounded `TargetCalculus.RWProof`
  Derived-Rule Combinator & Concrete PA Numeral Arithmetic Proof Engine.

  Provides:
  1. Certified proof wrapper `CertRW Γ := { p : RWProof Γ // checkDomain p }` with
     computable derived rules (`certCut`, `certWk`, `certMP`, `certAndIntro`,
     `certAndElimLeft`, `certAndElimRight`, `certOrIntroLeft`, `certOrIntroRight`,
     `certOrElim`, `certOrComm`, `certImpTrans`, `certChainCuts`) and exact `rwLen`
     identities / linear chain bounds,
  2. Certified equality & congruence combinators (`certEqRefl`, `certEqSymm`,
     `certEqTrans`, `certSuccCong`, `certAddCongLeft`, `certAddCongRight`,
     `certMulCongLeft`, `certMulCongRight`) with explicit linear `rwLen` bounds,
  3. Certified PA axiom instantiators (`certAddZero`, `certAddSucc`, `certMulZero`,
     `certMulSucc`, `certSuccInj`, `certSuccNonZero`) and closed PA numeral proof
     generators (`certNumeralAdd`, `certNumeralMul`, `certNumeralNe`) with explicit
     polynomial `rwLen` bounds (quadratic for `+` and `≠`, cubic for `*`) plus live
     Phase-19 column-distinctness witnesses (`62 ≠ 84`, `106 ≠ 187`),
  4. Certified quantifier instantiation (`certAllNumInst`, `certAllSetInst`) and
     induction axiom wrapper (`certIndWrap`) with exact `rwLen` identities.

  Pure Lean 4 (`Init` + `ProtocolC.{TargetCalculus, AlphaNormalizationNoShadow,
  AlphaNormProofLifting}` ONLY — ZERO Mathlib, ZERO custom axioms, 100% computable).
-/
import ProtocolC.TargetCalculus
import ProtocolC.AlphaNormalizationNoShadow
import ProtocolC.AlphaNormProofLifting

namespace ProtocolC.RWProofCombinatorLibrary

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting

/-! ## Part 1: Certified Proof Wrapper (`CertRW`), Length Helpers & Propositional Combinators -/

/-- A `checkDomain`-certified one-sided Tait / Rathjen–Weiermann proof of sequent `Γ`. -/
abbrev CertRW (Γ : List NNFForm) := { p : RWProof Γ // checkDomain p }

/-! ### Exact `groupWidth`, `seqWidth`, and `noShadowSeq` Helpers -/

theorem groupWidth_nil : groupWidth [] = 2 := rfl
theorem groupWidth_one (w : Nat) : groupWidth [w] = 2 + w := by
  simp [groupWidth]
theorem groupWidth_two (w1 w2 : Nat) : groupWidth [w1, w2] = 3 + w1 + w2 := by
  simp [groupWidth]; omega
theorem groupWidth_three (w1 w2 w3 : Nat) : groupWidth [w1, w2, w3] = 4 + w1 + w2 + w3 := by
  simp [groupWidth]; omega
theorem groupWidth_four (w1 w2 w3 w4 : Nat) :
    groupWidth [w1, w2, w3, w4] = 5 + w1 + w2 + w3 + w4 := by
  simp [groupWidth]; omega

theorem seqWidth_nil : seqWidth [] = 2 := rfl
theorem seqWidth_one (f : NNFForm) : seqWidth [f] = 2 + nnfLen f := by
  simp [seqWidth, groupWidth_one]
theorem seqWidth_two (f g : NNFForm) : seqWidth [f, g] = 3 + nnfLen f + nnfLen g := by
  simp [seqWidth, groupWidth_two]
theorem seqWidth_three (f g h : NNFForm) :
    seqWidth [f, g, h] = 4 + nnfLen f + nnfLen g + nnfLen h := by
  simp [seqWidth, groupWidth_three]

private theorem strLen_Cut : "Cut".length = 3 := rfl
private theorem strLen_Ax1 : "Ax1".length = 3 := rfl
private theorem strLen_Ax2Subst : "Ax2Subst".length = 8 := rfl
private theorem strLen_Reflex : "Reflex".length = 6 := rfl
private theorem strLen_IA : "IA".length = 2 := rfl
private theorem strLen_Or0 : "Or0".length = 3 := rfl
private theorem strLen_Or1 : "Or1".length = 3 := rfl
private theorem strLen_And : "And".length = 3 := rfl
private theorem strLen_All : "All".length = 3 := rfl
private theorem strLen_Exists : "Exists".length = 6 := rfl
private theorem strLen_addzero : "addzero".length = 7 := rfl
private theorem strLen_addsucc : "addsucc".length = 7 := rfl
private theorem strLen_mulzero : "mulzero".length = 7 := rfl
private theorem strLen_mulsucc : "mulsucc".length = 7 := rfl
private theorem strLen_succinj : "succinj".length = 7 := rfl
private theorem strLen_succnonzero : "succnonzero".length = 11 := rfl

theorem nnfLen_dualNNF_lit_le {f : NNFForm} (hf : isLiteralNNF f = true) :
    nnfLen (dualNNF f) ≤ nnfLen f + 1 := by
  cases f <;> simp [isLiteralNNF] at hf <;> simp [dualNNF, nnfLen] <;> omega

theorem nnfLen_dualNNF_le (f : NNFForm) : nnfLen (dualNNF f) ≤ 2 * nnfLen f := by
  induction f with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [dualNNF, nnfLen]; omega
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, nnfLen]; omega
  | all _ _ ih | ex _ _ ih | allSet _ _ ih | exSet _ _ ih => simp [dualNNF, nnfLen]; omega

theorem noShadowSeq_nil : noShadowSeq [] := fun _ h => by cases h

theorem noShadowSeq_singleton {f : NNFForm} (hf : noShadowingNNF [] [] f = true) :
    noShadowSeq [f] := by
  intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hf

theorem noShadowSeq_pair {f g : NNFForm}
    (hf : noShadowingNNF [] [] f = true) (hg : noShadowingNNF [] [] g = true) :
    noShadowSeq [f, g] := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact hf
  · exact hg

theorem noShadowSeq_triple {f g h : NNFForm}
    (hf : noShadowingNNF [] [] f = true)
    (hg : noShadowingNNF [] [] g = true)
    (hh : noShadowingNNF [] [] h = true) :
    noShadowSeq [f, g, h] := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact hf
  · exact hg
  · exact hh

theorem noShadowSeq_cons_of {f : NNFForm} {Γ : List NNFForm}
    (hf : noShadowingNNF [] [] f = true) (hΓ : noShadowSeq Γ) :
    noShadowSeq (f :: Γ) := by
  intro q hq
  simp only [List.mem_cons] at hq
  rcases hq with rfl | htail
  · exact hf
  · exact hΓ q htail

theorem noShadowing_dual {f : NNFForm} (hf : noShadowingNNF [] [] f = true) :
    noShadowingNNF [] [] (dualNNF f) = true := by
  rw [noShadowingNNF_dualNNF]; exact hf

/-! ### Core Certified Structural & Propositional Combinators -/

/-- Certified weakening / exchange / contraction with exact zero `rwLen` overhead. -/
def certWk {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (hΔ : noShadowSeq Δ)
    (p : CertRW Γ) : CertRW Δ :=
  ⟨.wk hsub p.1, ⟨hΔ, p.2⟩⟩

theorem certWk_rwLen {Γ Δ : List NNFForm} (hsub : ∀ f ∈ Γ, f ∈ Δ) (hΔ : noShadowSeq Δ)
    (p : CertRW Γ) :
    rwLen (certWk hsub hΔ p).1 = rwLen p.1 := rfl

/-- Helper to cast a `CertRW` along a sequent equality while preserving exact `rwLen`. -/
def certCast {Γ Δ : List NNFForm} (h : Γ = Δ) (p : CertRW Γ) : CertRW Δ :=
  h ▸ p

theorem certCast_rwLen {Γ Δ : List NNFForm} (h : Γ = Δ) (p : CertRW Γ) :
    rwLen (certCast h p).1 = rwLen p.1 := by
  subst h; rfl

/-- Certified cut preserving `checkDomain`. -/
def certCut {side : List NNFForm} (f : NNFForm) (hside : noShadowSeq side)
    (p1 : CertRW (f :: side)) (p2 : CertRW (dualNNF f :: side)) : CertRW side :=
  ⟨.cut side f p1.1 p2.1, ⟨hside, p1.2, p2.2⟩⟩

theorem certCut_rwLen {side : List NNFForm} (f : NNFForm) (hside : noShadowSeq side)
    (p1 : CertRW (f :: side)) (p2 : CertRW (dualNNF f :: side)) :
    rwLen (certCut f hside p1 p2).1 =
      3 + seqWidth side + (2 + nnfLen f) + seqWidth side + 3 + rwLen p1.1 + rwLen p2.1 := by
  simp [certCut, rwLen, strLen_Cut, groupWidth_one]

/-- Certified Modus Ponens: from `[dualNNF A, B]` and `[A]`, derive `[B]`. -/
def certMP {A B : NNFForm}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (pImp : CertRW [dualNNF A, B]) (pA : CertRW [A]) : CertRW [B] :=
  let pA' : CertRW [A, B] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair hA hB) pA
  certCut A (noShadowSeq_singleton hB) pA' pImp

theorem certMP_rwLen {A B : NNFForm}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (pImp : CertRW [dualNNF A, B]) (pA : CertRW [A]) :
    rwLen (certMP hA hB pImp pA).1 =
      12 + nnfLen A + 2 * nnfLen B + rwLen pA.1 + rwLen pImp.1 := by
  unfold certMP
  rw [certCut_rwLen, certWk_rwLen, seqWidth_one]
  omega

/-- Certified disjunction introduction (left). -/
def certOrIntroLeft {side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side)
    (p : CertRW (a :: side)) : CertRW (.or a b :: side) :=
  ⟨.or0 side a b p.1, ⟨noShadowSeq_cons_of (by simp [noShadowingNNF, ha, hb]) hside, p.2⟩⟩

theorem certOrIntroLeft_rwLen {side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : CertRW (a :: side)) :
    rwLen (certOrIntroLeft a b ha hb hside p).1 =
      3 + seqWidth side + (2 + nnfLen (.or a b)) + seqWidth (.or a b :: side) + 2 + rwLen p.1 := by
  simp [certOrIntroLeft, rwLen, strLen_Or0, groupWidth_one]

/-- Certified disjunction introduction (right). -/
def certOrIntroRight {side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side)
    (p : CertRW (b :: side)) : CertRW (.or a b :: side) :=
  ⟨.or1 side a b p.1, ⟨noShadowSeq_cons_of (by simp [noShadowingNNF, ha, hb]) hside, p.2⟩⟩

theorem certOrIntroRight_rwLen {side : List NNFForm} (a b : NNFForm)
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : CertRW (b :: side)) :
    rwLen (certOrIntroRight a b ha hb hside p).1 =
      3 + seqWidth side + (2 + nnfLen (.or a b)) + seqWidth (.or a b :: side) + 2 + rwLen p.1 := by
  simp [certOrIntroRight, rwLen, strLen_Or1, groupWidth_one]

/-- Certified conjunction introduction on arbitrary side sequent. -/
def certAndIntro {side : List NNFForm} {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side)
    (pa : CertRW (a :: side)) (pb : CertRW (b :: side)) : CertRW (.and a b :: side) :=
  ⟨.and side a b pa.1 pb.1,
   ⟨noShadowSeq_cons_of (by simp [noShadowingNNF, ha, hb]) hside, pa.2, pb.2⟩⟩

theorem certAndIntro_rwLen {side : List NNFForm} {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side)
    (pa : CertRW (a :: side)) (pb : CertRW (b :: side)) :
    rwLen (certAndIntro ha hb hside pa pb).1 =
      3 + seqWidth side + (2 + nnfLen (.and a b)) + seqWidth (.and a b :: side) + 3 +
        rwLen pa.1 + rwLen pb.1 := by
  simp [certAndIntro, rwLen, strLen_And, groupWidth_one]

/-- Certified conjunction elimination (left): from `[.and a b]`, derive `[a]`. -/
def certAndElimLeft {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (p : CertRW [.and a b]) : CertRW [a] :=
  let hnsAnd : noShadowingNNF [] [] (.and a b) = true := by simp [noShadowingNNF, ha, hb]
  let tautA : CertRW [dualNNF a, a] := rwProof_alpha_tautology a ha
  let pOr : CertRW [.or (dualNNF a) (dualNNF b), a] :=
    certOrIntroLeft (dualNNF a) (dualNNF b) (noShadowing_dual ha) (noShadowing_dual hb)
      (noShadowSeq_singleton ha) tautA
  let pW : CertRW [.and a b, a] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair hnsAnd ha) p
  certCut (.and a b) (noShadowSeq_singleton ha) pW pOr

/-- Certified conjunction elimination (right): from `[.and a b]`, derive `[b]`. -/
def certAndElimRight {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (p : CertRW [.and a b]) : CertRW [b] :=
  let hnsAnd : noShadowingNNF [] [] (.and a b) = true := by simp [noShadowingNNF, ha, hb]
  let tautB : CertRW [dualNNF b, b] := rwProof_alpha_tautology b hb
  let pOr : CertRW [.or (dualNNF a) (dualNNF b), b] :=
    certOrIntroRight (dualNNF a) (dualNNF b) (noShadowing_dual ha) (noShadowing_dual hb)
      (noShadowSeq_singleton hb) tautB
  let pW : CertRW [.and a b, b] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair hnsAnd hb) p
  certCut (.and a b) (noShadowSeq_singleton hb) pW pOr

/-- Pack a 2-formula sequent `[a, b]` into a single disjunction `[.or a b]`. -/
def certPackOr {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (p : CertRW [a, b]) : CertRW [.or a b] :=
  let hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let p1 : CertRW [.or a b, b] := certOrIntroLeft a b ha hb (noShadowSeq_singleton hb) p
  let p2 : CertRW [b, .or a b] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hb hOr) p1
  let p3 : CertRW [.or a b, .or a b] := certOrIntroRight a b ha hb (noShadowSeq_singleton hOr) p2
  certWk (fun f hf => by simp at hf ⊢; exact hf) (noShadowSeq_singleton hOr) p3

theorem certPackOr_rwLen {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (p : CertRW [a, b]) :
    rwLen (certPackOr ha hb p).1 =
      24 + 6 * nnfLen (.or a b) + 2 * nnfLen b + rwLen p.1 := by
  unfold certPackOr
  dsimp only
  simp only [certWk_rwLen, certOrIntroRight_rwLen, certOrIntroLeft_rwLen,
      seqWidth_one, seqWidth_two]
  omega

/-- Fast certified tautology for any literal (`.eq`, `.neq`, `.mem`, `.nmem`) — 1 `Ax1` step! -/
def certLitTaut (lit : NNFForm) (hlit : isLiteralNNF lit = true) : CertRW [dualNNF lit, lit] :=
  match lit with
  | .eq t1 t2 =>
    certWk (Γ := [.eq t1 t2, .neq t1 t2]) (Δ := [.neq t1 t2, .eq t1 t2])
      (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair rfl rfl)
      ⟨.ax1 [] (.eq t1 t2) rfl, noShadowSeq_pair rfl rfl⟩
  | .neq t1 t2 =>
    ⟨.ax1 [] (.eq t1 t2) rfl, noShadowSeq_pair rfl rfl⟩
  | .mem t X =>
    certWk (Γ := [.mem t X, .nmem t X]) (Δ := [.nmem t X, .mem t X])
      (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair rfl rfl)
      ⟨.ax1 [] (.mem t X) rfl, noShadowSeq_pair rfl rfl⟩
  | .nmem t X =>
    ⟨.ax1 [] (.mem t X) rfl, noShadowSeq_pair rfl rfl⟩
  | .and _ _ | .or _ _ | .all _ _ | .ex _ _ | .allSet _ _ | .exSet _ _ =>
    False.elim (by simp [isLiteralNNF] at hlit)

theorem certLitTaut_rwLen_le (lit : NNFForm) (hlit : isLiteralNNF lit = true) :
    rwLen (certLitTaut lit hlit).1 ≤ 13 + 3 * nnfLen lit := by
  cases lit <;> simp [isLiteralNNF] at hlit
  · simp [certLitTaut, certWk, rwLen, strLen_Ax1, seqWidth_nil, seqWidth_two,
      groupWidth_one, dualNNF, nnfLen]; omega
  · simp [certLitTaut, rwLen, strLen_Ax1, seqWidth_nil, seqWidth_two,
      groupWidth_one, dualNNF, nnfLen]; omega
  · simp [certLitTaut, certWk, rwLen, strLen_Ax1, seqWidth_nil, seqWidth_two,
      groupWidth_one, dualNNF, nnfLen]; omega
  · simp [certLitTaut, rwLen, strLen_Ax1, seqWidth_nil, seqWidth_two,
      groupWidth_one, dualNNF, nnfLen]; omega

/-- Unpack a disjunction `[.or a b]` into `[a, b]` (general shadowing-free formulas). -/
def certOrElim {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (p : CertRW [.or a b]) : CertRW [a, b] :=
  let hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let ta : CertRW [dualNNF a, a, b] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (noShadowSeq_triple (noShadowing_dual ha) ha hb) (rwProof_alpha_tautology a ha)
  let tb : CertRW [dualNNF b, a, b] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple (noShadowing_dual hb) ha hb) (rwProof_alpha_tautology b hb)
  let pDual : CertRW [.and (dualNNF a) (dualNNF b), a, b] :=
    certAndIntro (noShadowing_dual ha) (noShadowing_dual hb) (noShadowSeq_pair ha hb) ta tb
  let pW : CertRW [.or a b, a, b] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple hOr ha hb) p
  certCut (.or a b) (noShadowSeq_pair ha hb) pW pDual

/-- Fast disjunction unpacking for two literals (using `certLitTaut`, linear `rwLen`). -/
def certOrElimLit {a b : NNFForm}
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true)
    (p : CertRW [.or a b]) : CertRW [a, b] :=
  have hnsa : noShadowingNNF [] [] a = true := by cases a <;> simp [isLiteralNNF] at ha <;> rfl
  have hnsb : noShadowingNNF [] [] b = true := by cases b <;> simp [isLiteralNNF] at hb <;> rfl
  let hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, hnsa, hnsb]
  let ta : CertRW [dualNNF a, a, b] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (noShadowSeq_triple (noShadowing_dual hnsa) hnsa hnsb) (certLitTaut a ha)
  let tb : CertRW [dualNNF b, a, b] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple (noShadowing_dual hnsb) hnsa hnsb) (certLitTaut b hb)
  let pDual : CertRW [.and (dualNNF a) (dualNNF b), a, b] :=
    certAndIntro (noShadowing_dual hnsa) (noShadowing_dual hnsb) (noShadowSeq_pair hnsa hnsb) ta tb
  let pW : CertRW [.or a b, a, b] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple hOr hnsa hnsb) p
  certCut (.or a b) (noShadowSeq_pair hnsa hnsb) pW pDual

theorem certOrElimLit_rwLen_le {a b : NNFForm}
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true)
    (p : CertRW [.or a b]) :
    rwLen (certOrElimLit ha hb p).1 ≤ 64 + 10 * nnfLen a + 10 * nnfLen b + rwLen p.1 := by
  unfold certOrElimLit
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, certAndIntro_rwLen, seqWidth_two, seqWidth_three]
  have h1 := certLitTaut_rwLen_le a ha
  have h2 := certLitTaut_rwLen_le b hb
  have hd1 := nnfLen_dualNNF_lit_le ha
  have hd2 := nnfLen_dualNNF_lit_le hb
  simp only [nnfLen] at *
  omega

/-- Certified disjunction commutativity: from `[.or a b]`, derive `[.or b a]`. -/
def certOrComm {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (p : CertRW [.or a b]) : CertRW [.or b a] :=
  let pUnpacked : CertRW [a, b] := certOrElim ha hb p
  let pSwapped : CertRW [b, a] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hb ha) pUnpacked
  certPackOr hb ha pSwapped

/-- Certified implication transitivity: `[dualNNF A, B]` + `[dualNNF B, C]` → `[dualNNF A, C]`. -/
def certImpTrans {A B C : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (p1 : CertRW [dualNNF A, B]) (p2 : CertRW [dualNNF B, C]) : CertRW [dualNNF A, C] :=
  let hAd := noShadowing_dual hA
  let hBd := noShadowing_dual hB
  let q1 : CertRW [B, dualNNF A, C] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_triple hB hAd hC) p1
  let q2 : CertRW [dualNNF B, dualNNF A, C] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple hBd hAd hC) p2
  certCut B (noShadowSeq_pair hAd hC) q1 q2

theorem certImpTrans_rwLen {A B C : NNFForm}
    (hA : noShadowingNNF [] [] A = true)
    (hB : noShadowingNNF [] [] B = true)
    (hC : noShadowingNNF [] [] C = true)
    (p1 : CertRW [dualNNF A, B]) (p2 : CertRW [dualNNF B, C]) :
    rwLen (certImpTrans hA hB hC p1 p2).1 =
      14 + 2 * nnfLen (dualNNF A) + nnfLen B + 2 * nnfLen C + rwLen p1.1 + rwLen p2.1 := by
  unfold certImpTrans
  rw [certCut_rwLen, certWk_rwLen, certWk_rwLen, seqWidth_two]
  omega

/-- Typed list of `k` certified implication steps `A₀ → A₁ → ... → A_k`. -/
inductive CertImpChain : NNFForm → NNFForm → Type where
  | nil (A : NNFForm) (hns : noShadowingNNF [] [] A = true) : CertImpChain A A
  | cons {A B C : NNFForm}
      (step : CertRW [dualNNF A, B])
      (hnsA : noShadowingNNF [] [] A = true)
      (hnsB : noShadowingNNF [] [] B = true)
      (hnsC : noShadowingNNF [] [] C = true)
      (rest : CertImpChain B C) : CertImpChain A C

/-- Compose an arbitrary `k`-step implication chain into a single `CertRW [dualNNF A, B]`. -/
def certChainCuts : {A B : NNFForm} → CertImpChain A B → CertRW [dualNNF A, B]
  | _, _, .nil A hns => rwProof_alpha_tautology A hns
  | _, _, .cons step hA hB hC rest =>
    certImpTrans hA hB hC step (certChainCuts rest)

/-- Number of cut steps in a `CertImpChain`. -/
def chainLength : {A B : NNFForm} → CertImpChain A B → Nat
  | _, _, .nil _ _ => 0
  | _, _, .cons _ _ _ _ rest => 1 + chainLength rest

/-- Sum of `rwLen` of all step proofs in a `CertImpChain` (plus base tautology at the tail). -/
def chainStepRwLenSum : {A B : NNFForm} → CertImpChain A B → Nat
  | _, _, .nil A hns => rwLen (rwProof_alpha_tautology A hns).1
  | _, _, .cons step _ _ _ rest => rwLen step.1 + chainStepRwLenSum rest

/-- Maximum `nnfLen` of any formula (or its dual) appearing along a `CertImpChain`. -/
def chainMaxFormulaLen : {A B : NNFForm} → CertImpChain A B → Nat
  | _, _, .nil A _ => max (nnfLen A) (nnfLen (dualNNF A))
  | _, _, .cons (A := A) (B := B) _ _ _ _ rest =>
    max (max (nnfLen A) (nnfLen (dualNNF A)))
      (max (nnfLen B) (chainMaxFormulaLen rest))

private theorem chainMaxFormulaLen_ge_target {A B : NNFForm} (c : CertImpChain A B) :
    nnfLen B ≤ chainMaxFormulaLen c := by
  induction c with
  | nil A _ => simp only [chainMaxFormulaLen]; omega
  | cons _ _ _ _ _ ih => simp only [chainMaxFormulaLen]; omega

/-- **Exact Linear Chain-Cut Bound:** composing `k = chainLength c` implication steps adds
    at most `k * (14 + 5 * M)` characters over the sum of step lengths, where `M` is the
    maximum formula width along the chain! -/
theorem certChainCuts_rwLen_le {A B : NNFForm} (c : CertImpChain A B) :
    rwLen (certChainCuts c).1 ≤
      chainStepRwLenSum c + chainLength c * (14 + 5 * chainMaxFormulaLen c) := by
  induction c with
  | nil A hns =>
    simp [certChainCuts, chainStepRwLenSum, chainLength]
  | @cons A B C step hA hB hC rest ih =>
    simp only [certChainCuts, chainStepRwLenSum, chainLength]
    rw [certImpTrans_rwLen]
    have hM_rest : chainMaxFormulaLen rest ≤
        chainMaxFormulaLen (.cons step hA hB hC rest) := by
      simp only [chainMaxFormulaLen]; omega
    have hM_Ad : nnfLen (dualNNF A) ≤ chainMaxFormulaLen (.cons step hA hB hC rest) := by
      simp only [chainMaxFormulaLen]; omega
    have hM_B : nnfLen B ≤ chainMaxFormulaLen (.cons step hA hB hC rest) := by
      simp only [chainMaxFormulaLen]; omega
    have hM_C : nnfLen C ≤ chainMaxFormulaLen (.cons step hA hB hC rest) :=
      Nat.le_trans (chainMaxFormulaLen_ge_target rest) hM_rest
    have hmul : chainLength rest * (14 + 5 * chainMaxFormulaLen rest) ≤
        chainLength rest * (14 + 5 * chainMaxFormulaLen (.cons step hA hB hC rest)) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ## Part 2: Certified Equality & Congruence Combinators (`Ax2Subst` + `Reflex`) -/

private theorem substTerm_of_gt_maxVar {x : Nat} {s t : Term} (h : maxVarTerm t < x) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hmem => by have := termVars_le_maxVarTerm hmem; omega)

/-- Certified reflexivity: `⊢ t = t`. -/
def certEqRefl (t : Term) : CertRW [.eq t t] :=
  ⟨.reflex [] t, noShadowSeq_singleton rfl⟩

theorem certEqRefl_rwLen (t : Term) :
    rwLen (certEqRefl t).1 = 15 + 3 * termLen t := by
  simp [certEqRefl, rwLen, strLen_Reflex, seqWidth_nil, seqWidth_one, groupWidth_one, nnfLen]
  omega

/-- Certified symmetry: `⊢ s ≠ t, t = s` (1 `Ax2Subst` + 1 `Reflex` + 1 `Cut`). -/
def certEqSymm (s t : Term) : CertRW [.neq s t, .eq t s] :=
  let x := maxVarTerm s + 1
  have hxs : substTerm x s s = s := substTerm_of_gt_maxVar (by omega)
  have hxt : substTerm x t s = s := substTerm_of_gt_maxVar (by omega)
  let lit : NNFForm := .eq (.var x) s
  have heq : [.neq s t, dualNNF (substNNF x s lit), substNNF x t lit] =
      [.neq s t, .neq s s, .eq t s] := by
    simp [lit, substNNF, dualNNF, substTerm, hxs, hxt]
  let hax : CertRW [.neq s t, .neq s s, .eq t s] :=
    certCast heq ⟨.ax2Subst [] x lit s t rfl, noShadowSeq_triple rfl rfl rfl⟩
  let hax' : CertRW [.neq s s, .neq s t, .eq t s] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) hax
  let hrefl : CertRW [.eq s s, .neq s t, .eq t s] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
      (noShadowSeq_triple rfl rfl rfl) (certEqRefl s)
  certCut (.eq s s) (noShadowSeq_pair rfl rfl) hrefl hax'

theorem certEqSymm_rwLen_le (s t : Term) :
    rwLen (certEqSymm s t).1 ≤ 85 + 17 * termLen s + 8 * termLen t := by
  unfold certEqSymm
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, certEqRefl_rwLen, certCast_rwLen, seqWidth_two]
  have hxs : substTerm (maxVarTerm s + 1) s s = s := substTerm_of_gt_maxVar (by omega)
  have hxt : substTerm (maxVarTerm s + 1) t s = s := substTerm_of_gt_maxVar (by omega)
  have hms := maxVarTerm_le_termLen s
  simp only [rwLen, strLen_Ax2Subst, seqWidth_nil, seqWidth_three, groupWidth_four,
    substNNF, dualNNF, substTerm, beq_self_eq_true, ↓reduceIte, hxs, hxt, nnfLen, termLen]
  omega

/-- Certified transitivity: `⊢ r ≠ s, s ≠ t, r = t` (1 single `Ax2Subst` + `wk`, ZERO cuts!). -/
def certEqTrans (r s t : Term) : CertRW [.neq r s, .neq s t, .eq r t] :=
  let x := maxVarTerm r + 1
  have hxs : substTerm x s r = r := substTerm_of_gt_maxVar (by omega)
  have hxt : substTerm x t r = r := substTerm_of_gt_maxVar (by omega)
  let lit : NNFForm := .eq r (.var x)
  have heq : [.neq s t, dualNNF (substNNF x s lit), substNNF x t lit] =
      [.neq s t, .neq r s, .eq r t] := by
    simp [lit, substNNF, dualNNF, substTerm, hxs, hxt]
  let hax : CertRW [.neq s t, .neq r s, .eq r t] :=
    certCast heq ⟨.ax2Subst [] x lit s t rfl, noShadowSeq_triple rfl rfl rfl⟩
  certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
    (noShadowSeq_triple rfl rfl rfl) hax

theorem certEqTrans_rwLen_le (r s t : Term) :
    rwLen (certEqTrans r s t).1 ≤ 33 + 5 * termLen r + 3 * termLen s + 3 * termLen t := by
  unfold certEqTrans
  dsimp only
  simp only [certWk_rwLen, certCast_rwLen]
  have hxs : substTerm (maxVarTerm r + 1) s r = r := substTerm_of_gt_maxVar (by omega)
  have hxt : substTerm (maxVarTerm r + 1) t r = r := substTerm_of_gt_maxVar (by omega)
  have hmr := maxVarTerm_le_termLen r
  simp only [rwLen, strLen_Ax2Subst, seqWidth_nil, seqWidth_three, groupWidth_four,
    substNNF, dualNNF, substTerm, beq_self_eq_true, ↓reduceIte, hxs, hxt, nnfLen, termLen]
  omega

/-- Apply symmetry to a certified proof of `⊢ s = t` to obtain `⊢ t = s`. -/
def certEqSymmApply {s t : Term} (p : CertRW [.eq s t]) : CertRW [.eq t s] :=
  certMP (A := .eq s t) rfl rfl (certEqSymm s t) p

/-- Apply transitivity to `⊢ r = s` and `⊢ s = t` to obtain `⊢ r = t`. -/
def certEqTransApply {r s t : Term} (p1 : CertRW [.eq r s]) (p2 : CertRW [.eq s t]) :
    CertRW [.eq r t] :=
  let htr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let p1' : CertRW [.eq r s, .neq s t, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) p1
  let hmid : CertRW [.neq s t, .eq r t] :=
    certCut (.eq r s) (noShadowSeq_pair rfl rfl) p1' htr
  certMP (A := .eq s t) rfl rfl hmid p2

theorem certEqTransApply_rwLen_le {r s t : Term}
    (p1 : CertRW [.eq r s]) (p2 : CertRW [.eq s t]) :
    rwLen (certEqTransApply p1 p2).1 ≤
      70 + 10 * termLen r + 8 * termLen s + 10 * termLen t + rwLen p1.1 + rwLen p2.1 := by
  unfold certEqTransApply
  dsimp only
  simp only [certMP_rwLen, dualNNF, certCut_rwLen, certWk_rwLen, seqWidth_two]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at *
  omega

/-- Generic congruence helper for any unary/binary term context `ctx : Term → Term` whose
    substitution at fresh `x` yields `ctx s` and `ctx t` cleanly. -/
private def certEqCongAux (x : Nat) (s t lhs : Term) (rhsTmpl : Term)
    (h1 : substTerm x s lhs = lhs) (h2 : substTerm x t lhs = lhs)
    (hs : substTerm x s rhsTmpl = lhs) :
    CertRW [.neq s t, .eq lhs (substTerm x t rhsTmpl)] :=
  let lit : NNFForm := .eq lhs rhsTmpl
  have heq : [.neq s t, dualNNF (substNNF x s lit), substNNF x t lit] =
      [.neq s t, .neq lhs lhs, .eq lhs (substTerm x t rhsTmpl)] := by
    simp [lit, substNNF, dualNNF, h1, h2, hs]
  let hax : CertRW [.neq s t, .neq lhs lhs, .eq lhs (substTerm x t rhsTmpl)] :=
    certCast heq ⟨.ax2Subst [] x lit s t rfl, noShadowSeq_triple rfl rfl rfl⟩
  let hax' : CertRW [.neq lhs lhs, .neq s t, .eq lhs (substTerm x t rhsTmpl)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) hax
  let hrefl : CertRW [.eq lhs lhs, .neq s t, .eq lhs (substTerm x t rhsTmpl)] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf)
      (noShadowSeq_triple rfl rfl rfl) (certEqRefl lhs)
  certCut (.eq lhs lhs) (noShadowSeq_pair rfl rfl) hrefl hax'

private theorem certEqCongAux_rwLen (x : Nat) (s t lhs rhsTmpl : Term)
    (h1 : substTerm x s lhs = lhs) (h2 : substTerm x t lhs = lhs)
    (hs : substTerm x s rhsTmpl = lhs) :
    rwLen (certEqCongAux x s t lhs rhsTmpl h1 h2 hs).1 =
      65 + x + 11 * termLen lhs + termLen rhsTmpl +
        4 * termLen s + 4 * termLen t + 3 * termLen (substTerm x t rhsTmpl) := by
  unfold certEqCongAux
  dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, certEqRefl_rwLen, certCast_rwLen, seqWidth_two]
  simp only [rwLen, strLen_Ax2Subst, seqWidth_nil, seqWidth_three, groupWidth_four,
    substNNF, dualNNF, h1, h2, hs, nnfLen]
  omega

/-- Certified successor congruence: `⊢ s ≠ t, S(s) = S(t)`. -/
def certSuccCong (s t : Term) : CertRW [.neq s t, .eq (.succ s) (.succ t)] :=
  let x := maxVarTerm s + 1
  have h1 : substTerm x s (.succ s) = .succ s := by
    simp [substTerm, substTerm_of_gt_maxVar (x := x) (t := s) (by omega)]
  have h2 : substTerm x t (.succ s) = .succ s := by
    simp [substTerm, substTerm_of_gt_maxVar (x := x) (t := s) (by omega)]
  have hs : substTerm x s (.succ (.var x)) = .succ s := by simp [substTerm]
  have ht : substTerm x t (.succ (.var x)) = .succ t := by simp [substTerm]
  certCast (by rw [ht]) (certEqCongAux x s t (.succ s) (.succ (.var x)) h1 h2 hs)

theorem certSuccCong_rwLen_le (s t : Term) :
    rwLen (certSuccCong s t).1 ≤ 85 + 17 * termLen s + 7 * termLen t := by
  unfold certSuccCong
  dsimp only
  simp only [certCast_rwLen, certEqCongAux_rwLen]
  have hms := maxVarTerm_le_termLen s
  simp [substTerm, termLen]
  omega

/-- Certified left addition congruence: `⊢ s ≠ t, s + u = t + u`. -/
def certAddCongLeft (s t u : Term) : CertRW [.neq s t, .eq (.add s u) (.add t u)] :=
  let x := max (maxVarTerm s) (maxVarTerm u) + 1
  have hxs : substTerm x s s = s := substTerm_of_gt_maxVar (by omega)
  have hxt : substTerm x t s = s := substTerm_of_gt_maxVar (by omega)
  have hxu1 : substTerm x s u = u := substTerm_of_gt_maxVar (by omega)
  have hxu2 : substTerm x t u = u := substTerm_of_gt_maxVar (by omega)
  have h1 : substTerm x s (.add s u) = .add s u := by simp [substTerm, hxs, hxu1]
  have h2 : substTerm x t (.add s u) = .add s u := by simp [substTerm, hxt, hxu2]
  have hs : substTerm x s (.add (.var x) u) = .add s u := by simp [substTerm, hxu1]
  have ht : substTerm x t (.add (.var x) u) = .add t u := by simp [substTerm, hxu2]
  certCast (by rw [ht]) (certEqCongAux x s t (.add s u) (.add (.var x) u) h1 h2 hs)

theorem certAddCongLeft_rwLen_le (s t u : Term) :
    rwLen (certAddCongLeft s t u).1 ≤ 90 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  unfold certAddCongLeft
  dsimp only
  simp only [certCast_rwLen, certEqCongAux_rwLen]
  have hms := maxVarTerm_le_termLen s
  have hmu := maxVarTerm_le_termLen u
  have hxu2 : substTerm (max (maxVarTerm s) (maxVarTerm u) + 1) t u = u :=
    substTerm_of_gt_maxVar (by omega)
  simp [substTerm, hxu2, termLen]
  omega

/-- Certified right addition congruence: `⊢ s ≠ t, u + s = u + t`. -/
def certAddCongRight (u s t : Term) : CertRW [.neq s t, .eq (.add u s) (.add u t)] :=
  let x := max (maxVarTerm s) (maxVarTerm u) + 1
  have hxs : substTerm x s s = s := substTerm_of_gt_maxVar (by omega)
  have hxt : substTerm x t s = s := substTerm_of_gt_maxVar (by omega)
  have hxu1 : substTerm x s u = u := substTerm_of_gt_maxVar (by omega)
  have hxu2 : substTerm x t u = u := substTerm_of_gt_maxVar (by omega)
  have h1 : substTerm x s (.add u s) = .add u s := by simp [substTerm, hxs, hxu1]
  have h2 : substTerm x t (.add u s) = .add u s := by simp [substTerm, hxt, hxu2]
  have hs : substTerm x s (.add u (.var x)) = .add u s := by simp [substTerm, hxu1]
  have ht : substTerm x t (.add u (.var x)) = .add u t := by simp [substTerm, hxu2]
  certCast (by rw [ht]) (certEqCongAux x s t (.add u s) (.add u (.var x)) h1 h2 hs)

theorem certAddCongRight_rwLen_le (u s t : Term) :
    rwLen (certAddCongRight u s t).1 ≤ 90 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  unfold certAddCongRight
  dsimp only
  simp only [certCast_rwLen, certEqCongAux_rwLen]
  have hms := maxVarTerm_le_termLen s
  have hmu := maxVarTerm_le_termLen u
  have hxu2 : substTerm (max (maxVarTerm s) (maxVarTerm u) + 1) t u = u :=
    substTerm_of_gt_maxVar (by omega)
  simp [substTerm, hxu2, termLen]
  omega

/-- Certified left multiplication congruence: `⊢ s ≠ t, s * u = t * u`. -/
def certMulCongLeft (s t u : Term) : CertRW [.neq s t, .eq (.mul s u) (.mul t u)] :=
  let x := max (maxVarTerm s) (maxVarTerm u) + 1
  have hxs : substTerm x s s = s := substTerm_of_gt_maxVar (by omega)
  have hxt : substTerm x t s = s := substTerm_of_gt_maxVar (by omega)
  have hxu1 : substTerm x s u = u := substTerm_of_gt_maxVar (by omega)
  have hxu2 : substTerm x t u = u := substTerm_of_gt_maxVar (by omega)
  have h1 : substTerm x s (.mul s u) = .mul s u := by simp [substTerm, hxs, hxu1]
  have h2 : substTerm x t (.mul s u) = .mul s u := by simp [substTerm, hxt, hxu2]
  have hs : substTerm x s (.mul (.var x) u) = .mul s u := by simp [substTerm, hxu1]
  have ht : substTerm x t (.mul (.var x) u) = .mul t u := by simp [substTerm, hxu2]
  certCast (by rw [ht]) (certEqCongAux x s t (.mul s u) (.mul (.var x) u) h1 h2 hs)

theorem certMulCongLeft_rwLen_le (s t u : Term) :
    rwLen (certMulCongLeft s t u).1 ≤ 90 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  unfold certMulCongLeft
  dsimp only
  simp only [certCast_rwLen, certEqCongAux_rwLen]
  have hms := maxVarTerm_le_termLen s
  have hmu := maxVarTerm_le_termLen u
  have hxu2 : substTerm (max (maxVarTerm s) (maxVarTerm u) + 1) t u = u :=
    substTerm_of_gt_maxVar (by omega)
  simp [substTerm, hxu2, termLen]
  omega

/-- Certified right multiplication congruence: `⊢ s ≠ t, u * s = u * t`. -/
def certMulCongRight (u s t : Term) : CertRW [.neq s t, .eq (.mul u s) (.mul u t)] :=
  let x := max (maxVarTerm s) (maxVarTerm u) + 1
  have hxs : substTerm x s s = s := substTerm_of_gt_maxVar (by omega)
  have hxt : substTerm x t s = s := substTerm_of_gt_maxVar (by omega)
  have hxu1 : substTerm x s u = u := substTerm_of_gt_maxVar (by omega)
  have hxu2 : substTerm x t u = u := substTerm_of_gt_maxVar (by omega)
  have h1 : substTerm x s (.mul u s) = .mul u s := by simp [substTerm, hxs, hxu1]
  have h2 : substTerm x t (.mul u s) = .mul u s := by simp [substTerm, hxt, hxu2]
  have hs : substTerm x s (.mul u (.var x)) = .mul u s := by simp [substTerm, hxu1]
  have ht : substTerm x t (.mul u (.var x)) = .mul u t := by simp [substTerm, hxu2]
  certCast (by rw [ht]) (certEqCongAux x s t (.mul u s) (.mul u (.var x)) h1 h2 hs)

theorem certMulCongRight_rwLen_le (u s t : Term) :
    rwLen (certMulCongRight u s t).1 ≤ 90 + 18 * termLen s + 7 * termLen t + 18 * termLen u := by
  unfold certMulCongRight
  dsimp only
  simp only [certCast_rwLen, certEqCongAux_rwLen]
  have hms := maxVarTerm_le_termLen s
  have hmu := maxVarTerm_le_termLen u
  have hxu2 : substTerm (max (maxVarTerm s) (maxVarTerm u) + 1) t u = u :=
    substTerm_of_gt_maxVar (by omega)
  simp [substTerm, hxu2, termLen]
  omega

/-! ## Part 3: Certified Quantifier Generalization, Instantiation & Induction Wrapper -/

theorem substTerm_self (x : Nat) (t : Term) : substTerm x (.var x) t = t := by
  induction t with
  | zero => rfl
  | var y =>
    simp only [substTerm]
    by_cases h : y = x
    · subst h; simp
    · have hne : (y == x) = false := beq_false_of_ne h
      simp [hne]
  | succ _ ih => simp [substTerm, ih]
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 => simp [substTerm, ih1, ih2]

theorem substNNF_self (x : Nat) (φ : NNFForm) : substNNF x (.var x) φ = φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => simp [substNNF, substTerm_self]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [substNNF, ih1, ih2]
  | all y f ih | ex y f ih =>
    simp only [substNNF]
    split
    · rfl
    · simp [ih]
  | allSet _ _ ih | exSet _ _ ih => simp [substNNF, ih]

theorem freeForTermNNF_self (x : Nat) (φ : NNFForm) : freeForTermNNF x (.var x) φ = true := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [freeForTermNNF, ih1, ih2]
  | all y f ih | ex y f ih =>
    simp only [freeForTermNNF]
    by_cases hyx : y = x
    · subst hyx; simp
    · have hne : (y == x) = false := beq_false_of_ne hyx
      simp only [hne, Bool.false_or]
      split
      · rfl
      · simp [termVars, hyx, ih]
  | allSet _ _ ih | exSet _ _ ih => exact ih

theorem freeForTermNNF_dualNNF (x : Nat) (t : Term) (φ : NNFForm) :
    freeForTermNNF x t (dualNNF φ) = freeForTermNNF x t φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, freeForTermNNF, ih1, ih2]
  | all y f ih | ex y f ih =>
    simp only [dualNNF, freeForTermNNF, freeVarsNNF_dualNNF, ih]
  | allSet _ _ ih | exSet _ _ ih => exact ih

theorem freeForSetNNF_dualNNF (X Y : Nat) (φ : NNFForm) :
    freeForSetNNF X Y (dualNNF φ) = freeForSetNNF X Y φ := by
  induction φ with
  | eq _ _ | neq _ _ | mem _ _ | nmem _ _ => rfl
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 => simp [dualNNF, freeForSetNNF, ih1, ih2]
  | all _ _ ih | ex _ _ ih => exact ih
  | allSet Z f ih | exSet Z f ih =>
    simp only [dualNNF, freeForSetNNF, freeSetVarsNNF_dualNNF, ih]

/-- Certified universal numeric generalization on a singleton sequent: `⊢ φ` → `⊢ ∀x φ`. -/
def certAllNumIntro (x : Nat) {φ : NNFForm}
    (hns : noShadowingNNF [] [] (.all x φ) = true)
    (p : CertRW [φ]) : CertRW [.all x φ] :=
  have he_f : x ∉ freeVarsNNF (.all x φ) := by simp [freeVarsNNF]
  let p' : CertRW [substNNF x (.var x) φ] := certCast (by rw [substNNF_self]) p
  ⟨.allNum [] x φ x (freeForTermNNF_self x φ) (fun _ h => by cases h) he_f p'.1,
   by simp only [checkDomain]; exact ⟨noShadowSeq_singleton hns, p'.2⟩⟩

theorem certAllNumIntro_rwLen (x : Nat) {φ : NNFForm}
    (hns : noShadowingNNF [] [] (.all x φ) = true) (p : CertRW [φ]) :
    rwLen (certAllNumIntro x hns p).1 =
      14 + x + 2 * nnfLen (.all x φ) + rwLen p.1 := by
  unfold certAllNumIntro
  dsimp only
  rw [rwLen, certCast_rwLen, strLen_All, seqWidth_nil, seqWidth_one, groupWidth_two]
  omega

/-- **Certified Universal Numeric Instantiation (`certAllNumInst`):**
    From ANY shadowing-free `CertRW [.all x φ]` and `freeForTermNNF x t φ = true`,
    computably derive `CertRW [substNNF x t φ]` preserving `checkDomain`! -/
def certAllNumInst {x : Nat} {φ : NNFForm} (t : Term)
    (hns : noShadowingNNF [] [] (.all x φ) = true)
    (hfree : freeForTermNNF x t φ = true)
    (p : CertRW [.all x φ]) : CertRW [substNNF x t φ] :=
  have hns_body : noShadowingNNF [] [] φ = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hns
    exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns.2
  have hns_sub : noShadowingNNF [] [] (substNNF x t φ) = true := by
    rw [noShadowingNNF_substNNF]; exact hns_body
  let taut : CertRW [dualNNF (substNNF x t φ), substNNF x t φ] :=
    rwProof_alpha_tautology (substNNF x t φ) hns_sub
  let taut' : CertRW [substNNF x t (dualNNF φ), substNNF x t φ] :=
    certCast (by rw [substNNF_dualNNF]) taut
  have hfree_d : freeForTermNNF x t (dualNNF φ) = true := by
    rw [freeForTermNNF_dualNNF]; exact hfree
  let pEx : CertRW [.ex x (dualNNF φ), substNNF x t φ] :=
    ⟨.exNum [substNNF x t φ] x (dualNNF φ) t hfree_d taut'.1,
     ⟨noShadowSeq_pair (noShadowing_dual hns) hns_sub, taut'.2⟩⟩
  certMP hns hns_sub pEx p

/-- Fast closed-form universal numeric instantiation when `φ` is a literal or disjunction of
    literals (or any body with a supplied `CertRW [dualNNF (substNNF x t φ), substNNF x t φ]`). -/
def certAllNumInstWithTaut {x : Nat} {φ : NNFForm} (t : Term)
    (hns : noShadowingNNF [] [] (.all x φ) = true)
    (hfree : freeForTermNNF x t φ = true)
    (taut : CertRW [dualNNF (substNNF x t φ), substNNF x t φ])
    (p : CertRW [.all x φ]) : CertRW [substNNF x t φ] :=
  have hns_body : noShadowingNNF [] [] φ = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hns
    exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns.2
  have hns_sub : noShadowingNNF [] [] (substNNF x t φ) = true := by
    rw [noShadowingNNF_substNNF]; exact hns_body
  let taut' : CertRW [substNNF x t (dualNNF φ), substNNF x t φ] :=
    certCast (by rw [substNNF_dualNNF]) taut
  have hfree_d : freeForTermNNF x t (dualNNF φ) = true := by
    rw [freeForTermNNF_dualNNF]; exact hfree
  let pEx : CertRW [.ex x (dualNNF φ), substNNF x t φ] :=
    ⟨.exNum [substNNF x t φ] x (dualNNF φ) t hfree_d taut'.1,
     ⟨noShadowSeq_pair (noShadowing_dual hns) hns_sub, taut'.2⟩⟩
  certMP hns hns_sub pEx p

theorem certAllNumInstWithTaut_rwLen {x : Nat} {φ : NNFForm} (t : Term)
    (hns : noShadowingNNF [] [] (.all x φ) = true)
    (hfree : freeForTermNNF x t φ = true)
    (taut : CertRW [dualNNF (substNNF x t φ), substNNF x t φ])
    (p : CertRW [.all x φ]) :
    rwLen (certAllNumInstWithTaut t hns hfree taut p).1 =
      28 + nnfLen (.all x φ) + 2 * nnfLen (.ex x (dualNNF φ)) +
        4 * nnfLen (substNNF x t φ) + termLen t + rwLen p.1 + rwLen taut.1 := by
  unfold certAllNumInstWithTaut
  dsimp only
  rw [certMP_rwLen]
  simp only [rwLen, strLen_Exists, certCast_rwLen, seqWidth_one, seqWidth_two, groupWidth_two]
  omega

/-- **Certified Universal Set Instantiation (`certAllSetInst`):**
    From ANY shadowing-free `CertRW [.allSet X φ]` and `freeForSetNNF X Y φ = true`,
    computably derive `CertRW [substSetNNF X Y φ]` preserving `checkDomain`! -/
def certAllSetInst {X : Nat} {φ : NNFForm} (Y : Nat)
    (hns : noShadowingNNF [] [] (.allSet X φ) = true)
    (hfree : freeForSetNNF X Y φ = true)
    (p : CertRW [.allSet X φ]) : CertRW [substSetNNF X Y φ] :=
  have hns_body : noShadowingNNF [] [] φ = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hns
    exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns.2
  have hns_sub : noShadowingNNF [] [] (substSetNNF X Y φ) = true := by
    rw [noShadowingNNF_substSetNNF]; exact hns_body
  let taut : CertRW [dualNNF (substSetNNF X Y φ), substSetNNF X Y φ] :=
    rwProof_alpha_tautology (substSetNNF X Y φ) hns_sub
  let taut' : CertRW [substSetNNF X Y (dualNNF φ), substSetNNF X Y φ] :=
    certCast (by rw [substSetNNF_dualNNF]) taut
  have hfree_d : freeForSetNNF X Y (dualNNF φ) = true := by
    rw [freeForSetNNF_dualNNF]; exact hfree
  let pEx : CertRW [.exSet X (dualNNF φ), substSetNNF X Y φ] :=
    ⟨.exSet [substSetNNF X Y φ] X (dualNNF φ) Y hfree_d taut'.1,
     ⟨noShadowSeq_pair (noShadowing_dual hns) hns_sub, taut'.2⟩⟩
  certMP hns hns_sub pEx p

/-- Second-order set-induction axiom `inductionForm x U` is unconditionally shadowing-free! -/
theorem inductionForm_noShadowing (x U : Nat) :
    noShadowingNNF [] [] (inductionForm x U) = true := by
  simp [inductionForm, nnf, noShadowingNNF]

/-- **Certified Induction Axiom Wrapper (`certIndWrap`):**
    Clean `checkDomain`-certified wrapper around `RWProof.ia` with exact `rwLen` identity. -/
def certIndWrap (side : List NNFForm) (x U : Nat) (hside : noShadowSeq side) :
    CertRW (inductionForm x U :: side) :=
  ⟨.ia side x U, noShadowSeq_cons_of (inductionForm_noShadowing x U) hside⟩

theorem certIndWrap_rwLen (side : List NNFForm) (x U : Nat) (hside : noShadowSeq side) :
    rwLen (certIndWrap side x U hside).1 =
      11 + x + U + seqWidth side + seqWidth (inductionForm x U :: side) := by
  simp [certIndWrap, rwLen, strLen_IA, groupWidth_two]
  omega

theorem certIndWrap_nil_rwLen (x U : Nat) :
    rwLen (certIndWrap [] x U noShadowSeq_nil).1 =
      15 + x + U + nnfLen (inductionForm x U) := by
  rw [certIndWrap_rwLen, seqWidth_nil, seqWidth_one]
  omega

/-! ## Part 4: Certified PA Axiom Instantiators & Closed Numeral Proof Generators -/

/-- Certified PA `addzero` instantiated at ANY term `s`: `⊢ s + 0 = s`. -/
def certAddZero (s : Term) : CertRW [.eq (.add s .zero) s] :=
  let body : NNFForm := .eq (.add (.var 0) .zero) (.var 0)
  let p0 : CertRW [body] := ⟨.addzero [] 0, noShadowSeq_singleton rfl⟩
  let pAll : CertRW [.all 0 body] := certAllNumIntro 0 rfl p0
  have heq : substNNF 0 s body = .eq (.add s .zero) s := by simp [body, substNNF, substTerm]
  let taut : CertRW [dualNNF (substNNF 0 s body), substNNF 0 s body] :=
    certCast (by rw [heq]) (certLitTaut (.eq (.add s .zero) s) rfl)
  certCast (congrArg (· :: []) heq) (certAllNumInstWithTaut s rfl rfl taut pAll)

theorem certAddZero_rwLen_le (s : Term) :
    rwLen (certAddZero s).1 ≤ 155 + 18 * termLen s := by
  unfold certAddZero
  dsimp only
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  have ht := certLitTaut_rwLen_le (.eq (.add s .zero) s) rfl
  simp only [rwLen, strLen_addzero, seqWidth_nil, seqWidth_one, groupWidth_one, substNNF, substTerm,
    dualNNF, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at ht ⊢
  omega

/-- Certified PA `mulzero` instantiated at ANY term `s`: `⊢ s * 0 = 0`. -/
def certMulZero (s : Term) : CertRW [.eq (.mul s .zero) .zero] :=
  let body : NNFForm := .eq (.mul (.var 0) .zero) .zero
  let p0 : CertRW [body] := ⟨.mulzero [] 0, noShadowSeq_singleton rfl⟩
  let pAll : CertRW [.all 0 body] := certAllNumIntro 0 rfl p0
  have heq : substNNF 0 s body = .eq (.mul s .zero) .zero := by simp [body, substNNF, substTerm]
  let taut : CertRW [dualNNF (substNNF 0 s body), substNNF 0 s body] :=
    certCast (by rw [heq]) (certLitTaut (.eq (.mul s .zero) .zero) rfl)
  certCast (congrArg (· :: []) heq) (certAllNumInstWithTaut s rfl rfl taut pAll)

theorem certMulZero_rwLen_le (s : Term) :
    rwLen (certMulZero s).1 ≤ 155 + 12 * termLen s := by
  unfold certMulZero
  dsimp only
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  have ht := certLitTaut_rwLen_le (.eq (.mul s .zero) .zero) rfl
  simp only [rwLen, strLen_mulzero, seqWidth_nil, seqWidth_one, groupWidth_one, substNNF, substTerm,
    dualNNF, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at ht ⊢
  omega

/-- Certified PA `succnonzero` instantiated at ANY term `s`: `⊢ S(s) ≠ 0`. -/
def certSuccNonZero (s : Term) : CertRW [.neq (.succ s) .zero] :=
  let body : NNFForm := .neq (.succ (.var 0)) .zero
  let p0 : CertRW [body] := ⟨.succnonzero [] 0, noShadowSeq_singleton rfl⟩
  let pAll : CertRW [.all 0 body] := certAllNumIntro 0 rfl p0
  have heq : substNNF 0 s body = .neq (.succ s) .zero := by simp [body, substNNF, substTerm]
  let taut : CertRW [dualNNF (substNNF 0 s body), substNNF 0 s body] :=
    certCast (by rw [heq]) (certLitTaut (.neq (.succ s) .zero) rfl)
  certCast (congrArg (· :: []) heq) (certAllNumInstWithTaut s rfl rfl taut pAll)

theorem certSuccNonZero_rwLen_le (s : Term) :
    rwLen (certSuccNonZero s).1 ≤ 160 + 12 * termLen s := by
  unfold certSuccNonZero
  dsimp only
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  have ht := certLitTaut_rwLen_le (.neq (.succ s) .zero) rfl
  simp only [rwLen, strLen_succnonzero, seqWidth_nil, seqWidth_one, groupWidth_one,
    substNNF, substTerm, dualNNF, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at ht ⊢
  omega

/-- Fast certified tautology for `∀y, lit` (where `lit` is a literal) — linear `rwLen`! -/
private def certAllLitTaut (y : Nat) (lit : NNFForm) (hlit : isLiteralNNF lit = true) :
    CertRW [.ex y (dualNNF lit), .all y lit] :=
  have hns_lit : ∀ ns, noShadowingNNF ns [] lit = true := by
    intro ns; cases lit <;> simp [isLiteralNNF] at hlit <;> rfl
  have hns_all : noShadowingNNF [] [] (.all y lit) = true := by
    simp [noShadowingNNF, hns_lit]
  have hns_ex : noShadowingNNF [] [] (.ex y (dualNNF lit)) = true := by
    rw [show NNFForm.ex y (dualNNF lit) = dualNNF (.all y lit) from rfl]
    exact noShadowing_dual hns_all
  let e := maxNumVarNNF (.all y lit) + 1
  have hlt : maxNumVarNNF lit < e := by simp only [e, maxNumVarNNF]; omega
  have hsub_lit : isLiteralNNF (substNNF y (.var e) lit) = true := by
    cases lit <;> simp [isLiteralNNF] at hlit <;> rfl
  let t0 : CertRW [dualNNF (substNNF y (.var e) lit), substNNF y (.var e) lit] :=
    certLitTaut (substNNF y (.var e) lit) hsub_lit
  let t1 : CertRW [substNNF y (.var e) (dualNNF lit), substNNF y (.var e) lit] :=
    certCast (by rw [substNNF_dualNNF]) t0
  have hns_sub : noShadowingNNF [] [] (substNNF y (.var e) lit) = true := by
    rw [noShadowingNNF_substNNF]; exact hns_lit []
  have hfree_d : freeForTermNNF y (.var e) (dualNNF lit) = true :=
    freeForTermNNF_var_of_gt_maxNumVar (by rw [maxNumVarNNF_dualNNF]; exact hlt)
  let pEx : CertRW [.ex y (dualNNF lit), substNNF y (.var e) lit] :=
    ⟨.exNum [substNNF y (.var e) lit] y (dualNNF lit) (.var e) hfree_d t1.1,
     ⟨noShadowSeq_pair hns_ex hns_sub, t1.2⟩⟩
  let pEx' : CertRW [substNNF y (.var e) lit, .ex y (dualNNF lit)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hns_sub hns_ex) pEx
  have hfree_a : freeForTermNNF y (.var e) lit = true := freeForTermNNF_var_of_gt_maxNumVar hlt
  have he_side : ∀ q ∈ [.ex y (dualNNF lit)], e ∉ freeVarsNNF q := by
    intro q hq hmem
    simp only [List.mem_singleton] at hq; subst hq
    have hle := freeVarsNNF_le_maxNumVarNNF hmem
    change maxNumVarNNF (dualNNF (.all y lit)) ≥ e at hle
    rw [maxNumVarNNF_dualNNF] at hle; simp only [e] at hle; omega
  have he_f : e ∉ freeVarsNNF (.all y lit) := by
    intro hmem
    have hle := freeVarsNNF_le_maxNumVarNNF hmem
    simp only [e] at hle; omega
  let pAll : CertRW [.all y lit, .ex y (dualNNF lit)] :=
    ⟨.allNum [.ex y (dualNNF lit)] y lit e hfree_a he_side he_f pEx'.1,
     ⟨noShadowSeq_pair hns_all hns_ex, pEx'.2⟩⟩
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hns_ex hns_all) pAll

private theorem termLen_substTerm_var_le (x e : Nat) (t : Term) :
    termLen (substTerm x (.var e) t) ≤ termLen t + termLen t * (e + 2) := by
  induction t with
  | zero => simp [substTerm, termLen]
  | var z =>
    simp only [substTerm]
    split
    · simp only [termLen]; have : 1 * (e + 2) ≤ (z + 2) * (e + 2) := Nat.mul_le_mul_right _ (by omega); omega
    · simp [termLen]
  | succ _ ih =>
    simp only [substTerm, termLen]; rw [Nat.add_mul, Nat.one_mul]; omega
  | add _ _ ih1 ih2 | mul _ _ ih1 ih2 =>
    simp only [substTerm, termLen]; rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega

/-- Certified tautology for a disjunction of two literals `a ∨ b` — linear `rwLen`! -/
private def certOrLitTaut (a b : NNFForm) (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true) :
    CertRW [dualNNF (.or a b), .or a b] :=
  let hnsa : noShadowingNNF [] [] a = true := by cases a <;> simp [isLiteralNNF] at ha <;> rfl
  let hnsb : noShadowingNNF [] [] b = true := by cases b <;> simp [isLiteralNNF] at hb <;> rfl
  let hnsOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, hnsa, hnsb]
  let ta : CertRW [a, dualNNF a] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair hnsa (noShadowing_dual hnsa)) (certLitTaut a ha)
  let q1 : CertRW [.or a b, dualNNF a] :=
    certOrIntroLeft a b hnsa hnsb (noShadowSeq_singleton (noShadowing_dual hnsa)) ta
  let q1' : CertRW [dualNNF a, .or a b] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair (noShadowing_dual hnsa) hnsOr) q1
  let tb : CertRW [b, dualNNF b] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair hnsb (noShadowing_dual hnsb)) (certLitTaut b hb)
  let q2 : CertRW [.or a b, dualNNF b] :=
    certOrIntroRight a b hnsa hnsb (noShadowSeq_singleton (noShadowing_dual hnsb)) tb
  let q2' : CertRW [dualNNF b, .or a b] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair (noShadowing_dual hnsb) hnsOr) q2
  certAndIntro (noShadowing_dual hnsa) (noShadowing_dual hnsb) (noShadowSeq_singleton hnsOr) q1' q2'

private theorem certOrLitTaut_rwLen_le (a b : NNFForm)
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true) :
    rwLen (certOrLitTaut a b ha hb).1 ≤ 80 + 14 * nnfLen a + 14 * nnfLen b := by
  unfold certOrLitTaut
  dsimp only
  simp only [dualNNF, certAndIntro_rwLen, certWk_rwLen, certOrIntroLeft_rwLen,
      certOrIntroRight_rwLen, seqWidth_one, seqWidth_two]
  have h1 := certLitTaut_rwLen_le a ha
  have h2 := certLitTaut_rwLen_le b hb
  have hd1 := nnfLen_dualNNF_lit_le ha
  have hd2 := nnfLen_dualNNF_lit_le hb
  simp only [nnfLen] at *
  omega

/-- Fast certified tautology for `∀y, a ∨ b` where `a, b` are literals. -/
private def certAllOrLitTaut (y : Nat) (a b : NNFForm)
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true) :
    CertRW [.ex y (dualNNF (.or a b)), .all y (.or a b)] :=
  have hnsa : ∀ ns, noShadowingNNF ns [] a = true := by
    intro ns; cases a <;> simp [isLiteralNNF] at ha <;> rfl
  have hnsb : ∀ ns, noShadowingNNF ns [] b = true := by
    intro ns; cases b <;> simp [isLiteralNNF] at hb <;> rfl
  have hnsOr : noShadowingNNF [] [] (.or a b) = true := by
    simp [noShadowingNNF, hnsa, hnsb]
  have hnsAll : noShadowingNNF [] [] (.all y (.or a b)) = true := by
    simp [noShadowingNNF, hnsa, hnsb]
  have hnsEx : noShadowingNNF [] [] (.ex y (dualNNF (.or a b))) = true := by
    rw [show NNFForm.ex y (dualNNF (.or a b)) = dualNNF (.all y (.or a b)) from rfl]
    exact noShadowing_dual hnsAll
  let e := maxNumVarNNF (.all y (.or a b)) + 1
  have hlt : maxNumVarNNF (.or a b) < e := by simp only [e, maxNumVarNNF]; omega
  have ha' : isLiteralNNF (substNNF y (.var e) a) = true := by
    cases a <;> simp [isLiteralNNF] at ha <;> rfl
  have hb' : isLiteralNNF (substNNF y (.var e) b) = true := by
    cases b <;> simp [isLiteralNNF] at hb <;> rfl
  let t0 : CertRW [dualNNF (substNNF y (.var e) (.or a b)), substNNF y (.var e) (.or a b)] :=
    certOrLitTaut (substNNF y (.var e) a) (substNNF y (.var e) b) ha' hb'
  let t1 : CertRW [substNNF y (.var e) (dualNNF (.or a b)), substNNF y (.var e) (.or a b)] :=
    certCast (by rw [substNNF_dualNNF]) t0
  have hns_sub : noShadowingNNF [] [] (substNNF y (.var e) (.or a b)) = true := by
    rw [noShadowingNNF_substNNF]; exact hnsOr
  have hfree_d : freeForTermNNF y (.var e) (dualNNF (.or a b)) = true :=
    freeForTermNNF_var_of_gt_maxNumVar (by rw [maxNumVarNNF_dualNNF]; exact hlt)
  let pEx : CertRW [.ex y (dualNNF (.or a b)), substNNF y (.var e) (.or a b)] :=
    ⟨.exNum [substNNF y (.var e) (.or a b)] y (dualNNF (.or a b)) (.var e) hfree_d t1.1,
     ⟨noShadowSeq_pair hnsEx hns_sub, t1.2⟩⟩
  let pEx' : CertRW [substNNF y (.var e) (.or a b), .ex y (dualNNF (.or a b))] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hns_sub hnsEx) pEx
  have hfree_a : freeForTermNNF y (.var e) (.or a b) = true := freeForTermNNF_var_of_gt_maxNumVar hlt
  have he_side : ∀ q ∈ [.ex y (dualNNF (.or a b))], e ∉ freeVarsNNF q := by
    intro q hq hmem
    simp only [List.mem_singleton] at hq; subst hq
    have hle := freeVarsNNF_le_maxNumVarNNF hmem
    change maxNumVarNNF (dualNNF (.all y (.or a b))) ≥ e at hle
    rw [maxNumVarNNF_dualNNF] at hle; simp only [e] at hle; omega
  have he_f : e ∉ freeVarsNNF (.all y (.or a b)) := by
    intro hmem
    have hle := freeVarsNNF_le_maxNumVarNNF hmem
    simp only [e] at hle; omega
  let pAll : CertRW [.all y (.or a b), .ex y (dualNNF (.or a b))] :=
    ⟨.allNum [.ex y (dualNNF (.or a b))] y (.or a b) e hfree_a he_side he_f pEx'.1,
     ⟨noShadowSeq_pair hnsAll hnsEx, pEx'.2⟩⟩
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hnsEx hnsAll) pAll

/-- Certified PA `addsucc` instantiated at ANY terms `s, t`: `⊢ s + S(t) = S(s + t)`. -/
def certAddSucc (s t : Term) : CertRW [.eq (.add s (.succ t)) (.succ (.add s t))] :=
  let y := maxVarTerm s + 1
  have hy0 : (y == 0) = false := beq_false_of_ne (by omega)
  have hy_not_s : y ∉ termVars s := fun h => by have := termVars_le_maxVarTerm h; omega
  have hsub_ys : substTerm y t s = s := substTerm_of_not_mem hy_not_s
  let body : NNFForm := .eq (.add (.var 0) (.succ (.var y))) (.succ (.add (.var 0) (.var y)))
  let p0 : CertRW [body] := ⟨.addsucc [] 0 y, noShadowSeq_singleton rfl⟩
  let pY : CertRW [.all y body] := certAllNumIntro y rfl p0
  have hnsXY : noShadowingNNF [] [] (.all 0 (.all y body)) = true := by
    simp [body, noShadowingNNF]
  let pXY : CertRW [.all 0 (.all y body)] := certAllNumIntro 0 hnsXY pY
  have hfree0 : freeForTermNNF 0 s (.all y body) = true := by
    simp [body, freeForTermNNF, hy0, hy_not_s]
  have heq1 : substNNF 0 s (.all y body) =
      .all y (.eq (.add s (.succ (.var y))) (.succ (.add s (.var y)))) := by
    simp [body, substNNF, substTerm, hy0]
  let taut1 : CertRW [dualNNF (substNNF 0 s (.all y body)), substNNF 0 s (.all y body)] :=
    certCast (by rw [heq1]; rfl)
      (certAllLitTaut y (.eq (.add s (.succ (.var y))) (.succ (.add s (.var y)))) rfl)
  let p1 : CertRW [.all y (.eq (.add s (.succ (.var y))) (.succ (.add s (.var y))))] :=
    certCast (congrArg (· :: []) heq1) (certAllNumInstWithTaut s hnsXY hfree0 taut1 pXY)
  have heq2 : substNNF y t (.eq (.add s (.succ (.var y))) (.succ (.add s (.var y)))) =
      .eq (.add s (.succ t)) (.succ (.add s t)) := by
    simp [substNNF, substTerm, hsub_ys]
  let taut2 : CertRW [dualNNF (substNNF y t (.eq (.add s (.succ (.var y))) (.succ (.add s (.var y))))),
                      substNNF y t (.eq (.add s (.succ (.var y))) (.succ (.add s (.var y))))] :=
    certCast (by rw [heq2]) (certLitTaut (.eq (.add s (.succ t)) (.succ (.add s t))) rfl)
  certCast (congrArg (· :: []) heq2) (certAllNumInstWithTaut t rfl rfl taut2 p1)

/-- Certified PA `mulsucc` instantiated at ANY terms `s, t`: `⊢ s * S(t) = s * t + s`. -/
def certMulSucc (s t : Term) : CertRW [.eq (.mul s (.succ t)) (.add (.mul s t) s)] :=
  let y := maxVarTerm s + 1
  have hy0 : (y == 0) = false := beq_false_of_ne (by omega)
  have hy_not_s : y ∉ termVars s := fun h => by have := termVars_le_maxVarTerm h; omega
  have hsub_ys : substTerm y t s = s := substTerm_of_not_mem hy_not_s
  let body : NNFForm := .eq (.mul (.var 0) (.succ (.var y))) (.add (.mul (.var 0) (.var y)) (.var 0))
  let p0 : CertRW [body] := ⟨.mulsucc [] 0 y, noShadowSeq_singleton rfl⟩
  let pY : CertRW [.all y body] := certAllNumIntro y rfl p0
  have hnsXY : noShadowingNNF [] [] (.all 0 (.all y body)) = true := by
    simp [body, noShadowingNNF]
  let pXY : CertRW [.all 0 (.all y body)] := certAllNumIntro 0 hnsXY pY
  have hfree0 : freeForTermNNF 0 s (.all y body) = true := by
    simp [body, freeForTermNNF, hy0, hy_not_s]
  have heq1 : substNNF 0 s (.all y body) =
      .all y (.eq (.mul s (.succ (.var y))) (.add (.mul s (.var y)) s)) := by
    simp [body, substNNF, substTerm, hy0]
  let taut1 : CertRW [dualNNF (substNNF 0 s (.all y body)), substNNF 0 s (.all y body)] :=
    certCast (by rw [heq1]; rfl)
      (certAllLitTaut y (.eq (.mul s (.succ (.var y))) (.add (.mul s (.var y)) s)) rfl)
  let p1 : CertRW [.all y (.eq (.mul s (.succ (.var y))) (.add (.mul s (.var y)) s))] :=
    certCast (congrArg (· :: []) heq1) (certAllNumInstWithTaut s hnsXY hfree0 taut1 pXY)
  have heq2 : substNNF y t (.eq (.mul s (.succ (.var y))) (.add (.mul s (.var y)) s)) =
      .eq (.mul s (.succ t)) (.add (.mul s t) s) := by
    simp [substNNF, substTerm, hsub_ys]
  let taut2 : CertRW [dualNNF (substNNF y t (.eq (.mul s (.succ (.var y))) (.add (.mul s (.var y)) s))),
                      substNNF y t (.eq (.mul s (.succ (.var y))) (.add (.mul s (.var y)) s))] :=
    certCast (by rw [heq2]) (certLitTaut (.eq (.mul s (.succ t)) (.add (.mul s t) s)) rfl)
  certCast (congrArg (· :: []) heq2) (certAllNumInstWithTaut t rfl rfl taut2 p1)

/-- Certified PA `succinj` instantiated at ANY terms `s, t`: `⊢ S(s) ≠ S(t), s = t`. -/
def certSuccInj (s t : Term) : CertRW [.neq (.succ s) (.succ t), .eq s t] :=
  let y := maxVarTerm s + 1
  have hy0 : (y == 0) = false := beq_false_of_ne (by omega)
  have hy_not_s : y ∉ termVars s := fun h => by have := termVars_le_maxVarTerm h; omega
  have hsub_ys : substTerm y t s = s := substTerm_of_not_mem hy_not_s
  let p0 : CertRW [.neq (.succ (.var 0)) (.succ (.var y)), .eq (.var 0) (.var y)] :=
    ⟨.succinj [] 0 y, noShadowSeq_pair rfl rfl⟩
  let body : NNFForm := .or (.neq (.succ (.var 0)) (.succ (.var y))) (.eq (.var 0) (.var y))
  let pOr : CertRW [body] := certPackOr rfl rfl p0
  let pY : CertRW [.all y body] := certAllNumIntro y rfl pOr
  have hnsXY : noShadowingNNF [] [] (.all 0 (.all y body)) = true := by
    simp [body, noShadowingNNF]
  let pXY : CertRW [.all 0 (.all y body)] := certAllNumIntro 0 hnsXY pY
  have hfree0 : freeForTermNNF 0 s (.all y body) = true := by
    simp [body, freeForTermNNF, hy0, hy_not_s]
  let bodyS : NNFForm := .or (.neq (.succ s) (.succ (.var y))) (.eq s (.var y))
  have heq1 : substNNF 0 s (.all y body) = .all y bodyS := by
    simp [body, bodyS, substNNF, substTerm, hy0]
  let taut1 : CertRW [dualNNF (substNNF 0 s (.all y body)), substNNF 0 s (.all y body)] :=
    certCast (by rw [heq1]; rfl)
      (certAllOrLitTaut y (.neq (.succ s) (.succ (.var y))) (.eq s (.var y)) rfl rfl)
  let p1 : CertRW [.all y bodyS] :=
    certCast (congrArg (· :: []) heq1) (certAllNumInstWithTaut s hnsXY hfree0 taut1 pXY)
  have heq2 : substNNF y t bodyS = .or (.neq (.succ s) (.succ t)) (.eq s t) := by
    simp [bodyS, substNNF, substTerm, hsub_ys]
  let taut2 : CertRW [dualNNF (substNNF y t bodyS), substNNF y t bodyS] :=
    certCast (by rw [heq2]) (certOrLitTaut (.neq (.succ s) (.succ t)) (.eq s t) rfl rfl)
  let p2 : CertRW [.or (.neq (.succ s) (.succ t)) (.eq s t)] :=
    certCast (congrArg (· :: []) heq2) (certAllNumInstWithTaut t rfl rfl taut2 p1)
  certOrElimLit rfl rfl p2

/-! ### Canonical Closed Numerals & Closed-Form `rwLen` Bounds on PA Axioms -/

/-- Canonical closed numeral term: `0 ↦ .zero`, `n + 1 ↦ .succ (numeral n)`. -/
def numeral : Nat → Term
  | 0 => .zero
  | n + 1 => .succ (numeral n)

theorem termLen_numeral (n : Nat) : termLen (numeral n) = n + 1 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [numeral, termLen, ih]; omega

theorem maxVarTerm_numeral (n : Nat) : maxVarTerm (numeral n) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [numeral, maxVarTerm, ih]

theorem termVars_numeral (n : Nat) : termVars (numeral n) = [] := by
  induction n with
  | zero => rfl
  | succ k ih => exact ih

theorem substTerm_numeral (x : Nat) (s : Term) (n : Nat) :
    substTerm x s (numeral n) = numeral n :=
  substTerm_of_not_mem (by rw [termVars_numeral]; simp)

private theorem certAllLitTaut_rwLen_le (y : Nat) {lit : NNFForm} (hlit : isLiteralNNF lit = true) :
    rwLen (certAllLitTaut y lit hlit).1 ≤
      80 + 11 * y + 2 * (maxNumVarNNF (.all y lit) + 1) + 9 * nnfLen lit +
        6 * nnfLen (substNNF y (.var (maxNumVarNNF (.all y lit) + 1)) lit) := by
  unfold certAllLitTaut
  dsimp only
  simp only [rwLen, strLen_All, strLen_Exists, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have ht := certLitTaut_rwLen_le (substNNF y (.var (maxNumVarNNF (.all y lit) + 1)) lit)
    (by cases lit <;> simp [isLiteralNNF] at hlit <;> rfl)
  have hd := nnfLen_dualNNF_lit_le hlit
  simp only [nnfLen, termLen] at ht hd ⊢
  omega

private theorem certAllOrLitTaut_rwLen_le (y : Nat) {a b : NNFForm}
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true) :
    rwLen (certAllOrLitTaut y a b ha hb).1 ≤
      160 + 11 * y + 2 * (maxNumVarNNF (.all y (.or a b)) + 1) +
        9 * nnfLen (.or a b) +
        18 * nnfLen (substNNF y (.var (maxNumVarNNF (.all y (.or a b)) + 1)) a) +
        18 * nnfLen (substNNF y (.var (maxNumVarNNF (.all y (.or a b)) + 1)) b) := by
  unfold certAllOrLitTaut
  dsimp only
  simp only [rwLen, strLen_All, strLen_Exists, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have ht := certOrLitTaut_rwLen_le
    (substNNF y (.var (maxNumVarNNF (.all y (.or a b)) + 1)) a)
    (substNNF y (.var (maxNumVarNNF (.all y (.or a b)) + 1)) b)
    (by cases a <;> simp [isLiteralNNF] at ha <;> rfl)
    (by cases b <;> simp [isLiteralNNF] at hb <;> rfl)
  have hd1 := nnfLen_dualNNF_lit_le ha
  have hd2 := nnfLen_dualNNF_lit_le hb
  simp only [substNNF, dualNNF, nnfLen, termLen] at ht hd1 hd2 ⊢
  omega

theorem certAddSucc_numeral_rwLen_le (a b : Nat) :
    rwLen (certAddSucc (numeral a) (numeral b)).1 ≤ 800 + 100 * a + 30 * b := by
  unfold certAddSucc
  dsimp only
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  have ht2 := certLitTaut_rwLen_le (.eq (.add (numeral a) (.succ (numeral b)))
    (.succ (.add (numeral a) (numeral b)))) rfl
  have ht1 := certAllLitTaut_rwLen_le (maxVarTerm (numeral a) + 1)
    (lit := .eq (.add (numeral a) (.succ (.var (maxVarTerm (numeral a) + 1))))
                (.succ (.add (numeral a) (.var (maxVarTerm (numeral a) + 1))))) rfl
  have h10 : (1 == 0) = false := rfl
  simp only [rwLen, strLen_addsucc, seqWidth_nil, seqWidth_one, groupWidth_two, substNNF, substTerm,
    dualNNF, maxNumVarNNF, maxVarTerm, maxVarTerm_numeral, Nat.zero_add, h10,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, substTerm_numeral, nnfLen, termLen,
    termLen_numeral] at ht1 ht2 ⊢
  omega

theorem certMulSucc_numeral_rwLen_le (a b : Nat) :
    rwLen (certMulSucc (numeral a) (numeral b)).1 ≤ 850 + 145 * a + 30 * b := by
  unfold certMulSucc
  dsimp only
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  have ht2 := certLitTaut_rwLen_le (.eq (.mul (numeral a) (.succ (numeral b)))
    (.add (.mul (numeral a) (numeral b)) (numeral a))) rfl
  have ht1 := certAllLitTaut_rwLen_le (maxVarTerm (numeral a) + 1)
    (lit := .eq (.mul (numeral a) (.succ (.var (maxVarTerm (numeral a) + 1))))
                (.add (.mul (numeral a) (.var (maxVarTerm (numeral a) + 1))) (numeral a))) rfl
  have h10 : (1 == 0) = false := rfl
  simp only [rwLen, strLen_mulsucc, seqWidth_nil, seqWidth_one, groupWidth_two, substNNF, substTerm,
    dualNNF, maxNumVarNNF, maxVarTerm, maxVarTerm_numeral, Nat.zero_add, h10,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, substTerm_numeral, nnfLen, termLen,
    termLen_numeral] at ht1 ht2 ⊢
  omega

theorem certSuccInj_numeral_rwLen_le (a b : Nat) :
    rwLen (certSuccInj (numeral a) (numeral b)).1 ≤ 1550 + 190 * a + 80 * b := by
  unfold certSuccInj
  dsimp only
  have helim := certOrElimLit_rwLen_le (a := .neq (.succ (numeral a)) (.succ (numeral b)))
    (b := .eq (numeral a) (numeral b)) rfl rfl
  refine Nat.le_trans (helim _) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen, certPackOr_rwLen]
  have ht2 := certOrLitTaut_rwLen_le (.neq (.succ (numeral a)) (.succ (numeral b)))
    (.eq (numeral a) (numeral b)) rfl rfl
  have ht1 := certAllOrLitTaut_rwLen_le (maxVarTerm (numeral a) + 1)
    (a := .neq (.succ (numeral a)) (.succ (.var (maxVarTerm (numeral a) + 1))))
    (b := .eq (numeral a) (.var (maxVarTerm (numeral a) + 1))) rfl rfl
  have h10 : (1 == 0) = false := rfl
  simp only [rwLen, strLen_succinj, seqWidth_nil, seqWidth_two, groupWidth_two, substNNF, substTerm,
    dualNNF, maxNumVarNNF, maxVarTerm, maxVarTerm_numeral, Nat.zero_add, h10,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, substTerm_numeral, nnfLen, termLen,
    termLen_numeral] at ht1 ht2 ⊢
  omega

/-! ### Closed PA Numeral Arithmetic Proof Generators (`+`, `*`, `≠`) & Polynomial Bounds -/

/-- **Certified PA Numeral Addition (`certNumeralAdd`):**
    Computably produces a `checkDomain`-valid `RWProof` of `numeral a + numeral b = numeral (a + b)`. -/
def certNumeralAdd (a : Nat) : (b : Nat) →
    CertRW [.eq (.add (numeral a) (numeral b)) (numeral (a + b))]
  | 0 => certAddZero (numeral a)
  | b + 1 =>
    let pStep : CertRW [.eq (.add (numeral a) (.succ (numeral b)))
                            (.succ (.add (numeral a) (numeral b)))] :=
      certAddSucc (numeral a) (numeral b)
    let pIH : CertRW [.eq (.add (numeral a) (numeral b)) (numeral (a + b))] :=
      certNumeralAdd a b
    let pLift : CertRW [.eq (.succ (.add (numeral a) (numeral b)))
                            (.succ (numeral (a + b)))] :=
      certMP (A := .eq (.add (numeral a) (numeral b)) (numeral (a + b))) rfl rfl
        (certSuccCong (.add (numeral a) (numeral b)) (numeral (a + b))) pIH
    certEqTransApply pStep pLift

/-- **Explicit Quadratic `rwLen` Bound for `certNumeralAdd`:**
    `rwLen (certNumeralAdd a b) ≤ 1200 * (a + b + 1) * (b + 1)`. -/
theorem certNumeralAdd_rwLen_le (a b : Nat) :
    rwLen (certNumeralAdd a b).1 ≤ 1200 * (a + b + 1) * (b + 1) := by
  induction b with
  | zero =>
    have h0 := certAddZero_rwLen_le (numeral a)
    simp only [termLen_numeral] at h0
    change rwLen (certAddZero (numeral a)).1 ≤ 1200 * (a + 0 + 1) * (0 + 1)
    omega
  | succ k ih =>
    change rwLen (certEqTransApply (certAddSucc (numeral a) (numeral k))
      (certMP (A := .eq (.add (numeral a) (numeral k)) (numeral (a + k))) rfl rfl
        (certSuccCong (.add (numeral a) (numeral k)) (numeral (a + k)))
        (certNumeralAdd a k))).1 ≤ 1200 * (a + (k + 1) + 1) * (k + 1 + 1)
    have htr := certEqTransApply_rwLen_le
      (certAddSucc (numeral a) (numeral k))
      (certMP (A := .eq (.add (numeral a) (numeral k)) (numeral (a + k))) rfl rfl
        (certSuccCong (.add (numeral a) (numeral k)) (numeral (a + k)))
        (certNumeralAdd a k))
    have hmp := certMP_rwLen (A := .eq (.add (numeral a) (numeral k)) (numeral (a + k)))
      (B := .eq (.succ (.add (numeral a) (numeral k))) (.succ (numeral (a + k)))) rfl rfl
      (certSuccCong (.add (numeral a) (numeral k)) (numeral (a + k)))
      (certNumeralAdd a k)
    have hcong := certSuccCong_rwLen_le (.add (numeral a) (numeral k)) (numeral (a + k))
    have hadd := certAddSucc_numeral_rwLen_le a k
    simp only [dualNNF, nnfLen, termLen, termLen_numeral] at htr hmp hcong hadd
    have hmono : 1200 * (a + k + 1) * (k + 1) ≤ 1200 * (a + (k + 1) + 1) * (k + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have hsplit : 1200 * (a + (k + 1) + 1) * (k + 1 + 1) =
        1200 * (a + (k + 1) + 1) * (k + 1) + 1200 * (a + (k + 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- **Certified PA Numeral Multiplication (`certNumeralMul`):**
    Computably produces a `checkDomain`-valid `RWProof` of `numeral a * numeral b = numeral (a * b)`. -/
def certNumeralMul (a : Nat) : (b : Nat) →
    CertRW [.eq (.mul (numeral a) (numeral b)) (numeral (a * b))]
  | 0 => certMulZero (numeral a)
  | b + 1 =>
    let pStep : CertRW [.eq (.mul (numeral a) (.succ (numeral b)))
                            (.add (.mul (numeral a) (numeral b)) (numeral a))] :=
      certMulSucc (numeral a) (numeral b)
    let pIH : CertRW [.eq (.mul (numeral a) (numeral b)) (numeral (a * b))] :=
      certNumeralMul a b
    let pLift : CertRW [.eq (.add (.mul (numeral a) (numeral b)) (numeral a))
                            (.add (numeral (a * b)) (numeral a))] :=
      certMP (A := .eq (.mul (numeral a) (numeral b)) (numeral (a * b))) rfl rfl
        (certAddCongLeft (.mul (numeral a) (numeral b)) (numeral (a * b)) (numeral a)) pIH
    let pAdd : CertRW [.eq (.add (numeral (a * b)) (numeral a)) (numeral (a * b + a))] :=
      certNumeralAdd (a * b) a
    certCast (by simp [numeral, Nat.mul_succ]) (certEqTransApply pStep (certEqTransApply pLift pAdd))

/-- **Explicit Cubic `rwLen` Bound for `certNumeralMul`:**
    `rwLen (certNumeralMul a b) ≤ 2600 * (a * b + a + b + 1) * (a + 1) * (b + 1)`. -/
theorem certNumeralMul_rwLen_le (a b : Nat) :
    rwLen (certNumeralMul a b).1 ≤ 2600 * (a * b + a + b + 1) * (a + 1) * (b + 1) := by
  induction b with
  | zero =>
    have h0 := certMulZero_rwLen_le (numeral a)
    simp only [termLen_numeral] at h0
    change rwLen (certMulZero (numeral a)).1 ≤ 2600 * (a * 0 + a + 0 + 1) * (a + 1) * (0 + 1)
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.mul_one]
    have h1 : 2600 * (a + 1) * 1 ≤ 2600 * (a + 1) * (a + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  | succ k ih =>
    unfold certNumeralMul
    dsimp only
    rw [certCast_rwLen]
    have htr1 := certEqTransApply_rwLen_le
      (certMulSucc (numeral a) (numeral k))
      (certEqTransApply
        (certMP (A := .eq (.mul (numeral a) (numeral k)) (numeral (a * k))) rfl rfl
          (certAddCongLeft (.mul (numeral a) (numeral k)) (numeral (a * k)) (numeral a))
          (certNumeralMul a k))
        (certNumeralAdd (a * k) a))
    have htr2 := certEqTransApply_rwLen_le
      (certMP (A := .eq (.mul (numeral a) (numeral k)) (numeral (a * k))) rfl rfl
        (certAddCongLeft (.mul (numeral a) (numeral k)) (numeral (a * k)) (numeral a))
        (certNumeralMul a k))
      (certNumeralAdd (a * k) a)
    have hmp := certMP_rwLen (A := .eq (.mul (numeral a) (numeral k)) (numeral (a * k)))
      (B := .eq (.add (.mul (numeral a) (numeral k)) (numeral a))
                (.add (numeral (a * k)) (numeral a))) rfl rfl
      (certAddCongLeft (.mul (numeral a) (numeral k)) (numeral (a * k)) (numeral a))
      (certNumeralMul a k)
    have hcong := certAddCongLeft_rwLen_le (.mul (numeral a) (numeral k)) (numeral (a * k)) (numeral a)
    have hms := certMulSucc_numeral_rwLen_le a k
    have hadd := certNumeralAdd_rwLen_le (a * k) a
    simp only [dualNNF, nnfLen, termLen, termLen_numeral] at htr1 htr2 hmp hcong hms
    have hM_le : a * k + a + k + 1 ≤ a * (k + 1) + a + (k + 1) + 1 := by
      rw [Nat.mul_succ]; omega
    have hih_lift :
        2600 * (a * k + a + k + 1) * (a + 1) * (k + 1) ≤
        2600 * (a * (k + 1) + a + (k + 1) + 1) * (a + 1) * (k + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hM_le))
    have hadd_le :
        1200 * (a * k + a + 1) * (a + 1) ≤
        1200 * (a * (k + 1) + a + (k + 1) + 1) * (a + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by rw [Nat.mul_succ]; omega))
    have hlin_le :
        1400 * (a * (k + 1) + a + (k + 1) + 1) ≤
        1400 * (a * (k + 1) + a + (k + 1) + 1) * (a + 1) := by
      have := Nat.mul_le_mul_left (1400 * (a * (k + 1) + a + (k + 1) + 1)) (show 1 ≤ a + 1 by omega)
      simpa using this
    have hstep_sum :
        2600 * (a * (k + 1) + a + (k + 1) + 1) * (a + 1) * (k + 1 + 1) =
        2600 * (a * (k + 1) + a + (k + 1) + 1) * (a + 1) * (k + 1) +
        (1200 * (a * (k + 1) + a + (k + 1) + 1) * (a + 1) +
         1400 * (a * (k + 1) + a + (k + 1) + 1) * (a + 1)) := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.add_mul, ← Nat.add_mul]
    have hmul_eq : a * (k + 1) = a * k + a := Nat.mul_succ a k
    omega

/-- **Certified PA Numeral Inequality (`certNumeralNe`):**
    For EVERY `a ≠ b`, computably produces a `checkDomain`-valid `RWProof` of
    `numeral a ≠ numeral b` via `succnonzero` + `succinj` recursion! -/
def certNumeralNe : (a b : Nat) → a ≠ b → CertRW [.neq (numeral a) (numeral b)]
  | 0, 0, h => False.elim (h rfl)
  | a + 1, 0, _ => certSuccNonZero (numeral a)
  | 0, b + 1, _ =>
    let hsnz : CertRW [.neq (.succ (numeral b)) .zero] := certSuccNonZero (numeral b)
    let hsym : CertRW [.neq .zero (.succ (numeral b)), .eq (.succ (numeral b)) .zero] :=
      certEqSymm .zero (.succ (numeral b))
    let hsym' : CertRW [.eq (.succ (numeral b)) .zero, .neq .zero (.succ (numeral b))] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) hsym
    let hsnz' : CertRW [.neq (.succ (numeral b)) .zero, .neq .zero (.succ (numeral b))] :=
      certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair rfl rfl) hsnz
    certCut (.eq (.succ (numeral b)) .zero) (noShadowSeq_singleton rfl) hsym' hsnz'
  | a + 1, b + 1, h =>
    have hab : a ≠ b := fun heq => h (congrArg Nat.succ heq)
    let pIH : CertRW [.neq (numeral a) (numeral b)] := certNumeralNe a b hab
    let pInj : CertRW [.neq (.succ (numeral a)) (.succ (numeral b)), .eq (numeral a) (numeral b)] :=
      certSuccInj (numeral a) (numeral b)
    let pInj' : CertRW [.eq (numeral a) (numeral b), .neq (.succ (numeral a)) (.succ (numeral b))] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pInj
    let pIH' : CertRW [.neq (numeral a) (numeral b), .neq (.succ (numeral a)) (.succ (numeral b))] :=
      certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair rfl rfl) pIH
    certCut (.eq (numeral a) (numeral b)) (noShadowSeq_singleton rfl) pInj' pIH'

/-- **Explicit Quadratic `rwLen` Bound for `certNumeralNe`:**
    `rwLen (certNumeralNe a b h) ≤ 1800 * (a + b + 1) * (min a b + 1)`. -/
theorem certNumeralNe_rwLen_le : ∀ (a b : Nat) (h : a ≠ b),
    rwLen (certNumeralNe a b h).1 ≤ 1800 * (a + b + 1) * (min a b + 1)
  | 0, 0, h => False.elim (h rfl)
  | a + 1, 0, _ => by
    have h0 := certSuccNonZero_rwLen_le (numeral a)
    simp only [termLen_numeral] at h0
    change rwLen (certSuccNonZero (numeral a)).1 ≤ 1800 * (a + 1 + 0 + 1) * (min (a + 1) 0 + 1)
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
    have ih := certNumeralNe_rwLen_le a b hab
    simp only [certNumeralNe]
    simp only [certCut_rwLen, dualNNF, numeral, certWk_rwLen, seqWidth_one]
    have hinj := certSuccInj_numeral_rwLen_le a b
    simp only [nnfLen, termLen, termLen_numeral] at hinj ⊢
    have hmin : min (a + 1) (b + 1) = min a b + 1 := by omega
    rw [hmin]
    have hmono : 1800 * (a + b + 1) * (min a b + 1) ≤
        1800 * (a + 1 + (b + 1) + 1) * (min a b + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have hsplit : 1800 * (a + 1 + (b + 1) + 1) * (min a b + 1 + 1) =
        1800 * (a + 1 + (b + 1) + 1) * (min a b + 1) +
        1800 * (a + 1 + (b + 1) + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-! ## Part 5: Live R2 Phase-19 Column-Distinctness & PA Arithmetic Kernel Benchmarks -/

/-- Live R2 Phase-19 concrete column-distinctness witness: `62 ≠ 84`. -/
def phase19_ne_62_84 : CertRW [.neq (numeral 62) (numeral 84)] :=
  certNumeralNe 62 84 (by decide)

/-- Live R2 Phase-19 concrete column-distinctness witness: `106 ≠ 187`. -/
def phase19_ne_106_187 : CertRW [.neq (numeral 106) (numeral 187)] :=
  certNumeralNe 106 187 (by decide)

/-- Concrete PA addition witness: `7 + 5 = 12`. -/
def bench_add_7_5 : CertRW [.eq (.add (numeral 7) (numeral 5)) (numeral 12)] :=
  certNumeralAdd 7 5

/-- Concrete PA multiplication witness: `4 * 3 = 12`. -/
def bench_mul_4_3 : CertRW [.eq (.mul (numeral 4) (numeral 3)) (numeral 12)] :=
  certNumeralMul 4 3

theorem phase19_ne_62_84_checkDomain : checkDomain phase19_ne_62_84.1 :=
  phase19_ne_62_84.2

theorem phase19_ne_106_187_checkDomain : checkDomain phase19_ne_106_187.1 :=
  phase19_ne_106_187.2

theorem phase19_ne_62_84_sound (env : Env) :
    evalTerm env.1 (numeral 62) ≠ evalTerm env.1 (numeral 84) := by
  have h := rwProof_sound_sequent phase19_ne_62_84.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

theorem phase19_ne_106_187_sound (env : Env) :
    evalTerm env.1 (numeral 106) ≠ evalTerm env.1 (numeral 187) := by
  have h := rwProof_sound_sequent phase19_ne_106_187.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

end ProtocolC.RWProofCombinatorLibrary
