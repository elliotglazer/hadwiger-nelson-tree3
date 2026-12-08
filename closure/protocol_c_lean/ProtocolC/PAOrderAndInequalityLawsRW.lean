import ProtocolC.TargetCalculus
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.Phase19DistinctnessAndPAAxiomsRW
import ProtocolC.PASemiringLawsRW

/-!
# Protocol C (`PC-PA-ORDER-RW`): Peano Order, Multiplicative Cancellation, Zero-Product & AM-GM Inequalities in Literal `TargetCalculus.RWProof`

Pure-`Init` Lean 4 (`v4.30.0-rc2`, zero Mathlib, `100%` kernel-checked and computable).

Extends `ProtocolC.PASemiringLawsRW` with **12 actual, literal, `checkDomain`-certified
`TargetCalculus.RWProof` terms** (`CertRW`) covering the complete Peano existential order
(`leF k a b := ∃ k, a + k = b`, `ltF k a b := ∃ k, a + S(k) = b`), order monotonicity,
zero-product, positive multiplicative cancellation, the binomial square identity, and the
foundational AM-GM / Cauchy–Schwarz inequality `2xy ≤ x² + y²`:

1.  `certLeRefl`:        `∀ x, x ≤ x`
2.  `certLeZero`:        `∀ x, 0 ≤ x`
3.  `certLeTrans`:       `∀ x y z, x ≤ y → y ≤ z → x ≤ z`
4.  `certLeAntisymm`:    `∀ x y, x ≤ y → y ≤ x → x = y`
5.  `certLeTotal`:       `∀ x y, x ≤ y ∨ y ≤ x`
6.  `certAddLeAddLeft`:  `∀ x y z, x ≤ y → z + x ≤ z + y`
7.  `certAddLeAddRight`: `∀ x y z, x ≤ y → x + z ≤ y + z`
8.  `certMulLeMulLeft`:  `∀ x y z, x ≤ y → z * x ≤ z * y`
9.  `certMulEqZero`:     `∀ x y, x * y = 0 → x = 0 ∨ y = 0`
10. `certMulCancelPos`:  `∀ x y z, z ≠ 0 → z * x = z * y → x = y`
11. `certBinomialSq`:    `∀ x y, (x + y) * (x + y) = (x * x + (x * y + x * y)) + y * y`
12. `certTwoMulLeSqSum`: `∀ x y, x * y + x * y ≤ x * x + y * y`

All 12 universal laws are conjoined into `certPAOrderFull : CertRW [paOrderFullForm]` with
proved `noShadowingNNF`, `checkDomain`, semantic soundness (`holdsNNF`), standard `Nat` law
extraction, and proved explicit upper bound `rwLen certPAOrderFull.1 < 2 ^ 25`.
-/

namespace ProtocolC.PAOrderAndInequalityLawsRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW

/-! ## Part 1: Canonical Existential Order (`leF`, `ltF`), Tautologies, General Induction & Helpers -/

private theorem strLen_All : "All".length = 3 := rfl
private theorem strLen_Exists : "Exists".length = 6 := rfl
private theorem strLen_CA : "CA".length = 2 := rfl

private theorem substTerm_of_gt_maxVar_o {x : Nat} {s t : Term} (h : maxVarTerm t < x) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hmem => by have := termVars_le_maxVarTerm hmem; omega)

/-- Canonical existential Peano non-strict order `a ≤ b` with explicit witness binder `k`
    (chosen disjoint from outer quantifiers to guarantee `noShadowingNNF [] [] = true`). -/
def leF (k : Nat) (a b : Term) : NNFForm :=
  .ex k (.eq (.add a (.var k)) b)

/-- Canonical existential Peano strict order `a < b` with explicit witness binder `k`. -/
def ltF (k : Nat) (a b : Term) : NNFForm :=
  .ex k (.eq (.add a (.succ (.var k))) b)

/-- Closed-form tautology for `∃k (l = r)`: `⊢ ∀k (l ≠ r), ∃k (l = r)`. -/
def certTautExEq (k : Nat) (l r : Term) :
    CertRW [dualNNF (.ex k (.eq l r)), .ex k (.eq l r)] :=
  let tAll : CertRW [.ex k (.eq l r), .all k (.neq l r)] :=
    certTautAll k (.neq l r) rfl
      (certLitTaut (substNNF k (.var (maxNumVarNNF (.all k (.neq l r)) + 1)) (.neq l r)) rfl)
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) tAll

theorem certTautExEq_rwLen_le (k : Nat) (l r : Term) :
    rwLen (certTautExEq k l r).1 ≤
      140 + 14 * k + 16 * termLen l + 16 * termLen r +
        2 * (maxNumVarNNF (.all k (.neq l r)) + 1) +
        10 * termLen (substTerm k (.var (maxNumVarNNF (.all k (.neq l r)) + 1)) l) +
        10 * termLen (substTerm k (.var (maxNumVarNNF (.all k (.neq l r)) + 1)) r) := by
  unfold certTautExEq
  dsimp only
  rw [certWk_rwLen]
  have h1 := certTautAll_rwLen_le k (.neq l r) rfl
    (certLitTaut (substNNF k (.var (maxNumVarNNF (.all k (.neq l r)) + 1)) (.neq l r)) rfl)
  have h2 := certLitTaut_rwLen_le
    (substNNF k (.var (maxNumVarNNF (.all k (.neq l r)) + 1)) (.neq l r)) rfl
  simp only [substNNF, dualNNF, nnfLen] at h1 h2 ⊢
  omega

/-- Closed-form conditional congruence: from `⊢ A, s = t` and `⊢ s ≠ t, u = v`, derive `⊢ A, u = v`. -/
def certImpCong {A : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true)
    (pImp : CertRW [A, .eq s t]) (pCong : CertRW [.neq s t, .eq u v]) :
    CertRW [A, .eq u v] :=
  let p1 : CertRW [.eq s t, A, .eq u v] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hA rfl) pImp
  let p2 : CertRW [.neq s t, A, .eq u v] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hA rfl) pCong
  certCut (.eq s t) (noShadowSeq_pair hA rfl) p1 p2

theorem certImpCong_rwLen_le {A : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true)
    (pImp : CertRW [A, .eq s t]) (pCong : CertRW [.neq s t, .eq u v]) :
    rwLen (certImpCong hA pImp pCong).1 ≤
      30 + 2 * nnfLen A + 4 * termLen s + 4 * termLen t + 4 * termLen u + 4 * termLen v +
        rwLen pImp.1 + rwLen pCong.1 := by
  unfold certImpCong; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two, nnfLen]
  omega

/-- Closed-form conditional transitivity: from `⊢ A, r = s` and `⊢ A, s = t`, derive `⊢ A, r = t`. -/
def certImpTrans {A : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true)
    (p1 : CertRW [A, .eq r s]) (p2 : CertRW [A, .eq s t]) :
    CertRW [A, .eq r t] :=
  let htr : CertRW [.neq r s, .neq s t, .eq r t] := certEqTrans r s t
  let q1 : CertRW [.eq r s, A, .neq s t, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hA rfl rfl)) p1
  let qtr : CertRW [.neq r s, A, .neq s t, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hA rfl rfl)) htr
  let qst : CertRW [A, .neq s t, .eq r t] :=
    certCut (.eq r s) (noShadowSeq_triple hA rfl rfl) q1 qtr
  let q2 : CertRW [.eq s t, A, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hA rfl) p2
  let qst' : CertRW [.neq s t, A, .eq r t] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hA rfl) qst
  certCut (.eq s t) (noShadowSeq_pair hA rfl) q2 qst'

theorem certImpTrans_rwLen_le {A : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true)
    (p1 : CertRW [A, .eq r s]) (p2 : CertRW [A, .eq s t]) :
    rwLen (certImpTrans hA p1 p2).1 ≤
      100 + 6 * nnfLen A + 14 * termLen r + 14 * termLen s + 14 * termLen t +
        rwLen p1.1 + rwLen p2.1 := by
  unfold certImpTrans; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two, seqWidth_three]
  have htr := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at htr ⊢
  omega

/-- Closed-form conditional symmetry: from `⊢ A, s = t`, derive `⊢ A, t = s`. -/
def certImpSymm {A : NNFForm} {s t : Term}
    (hA : noShadowingNNF [] [] A = true) (p : CertRW [A, .eq s t]) : CertRW [A, .eq t s] :=
  certImpCong hA p (certEqSymm s t)

theorem certImpSymm_rwLen_le {A : NNFForm} {s t : Term}
    (hA : noShadowingNNF [] [] A = true) (p : CertRW [A, .eq s t]) :
    rwLen (certImpSymm hA p).1 ≤ 140 + 2 * nnfLen A + 26 * termLen s + 18 * termLen t + rwLen p.1 := by
  unfold certImpSymm
  refine Nat.le_trans (certImpCong_rwLen_le hA p (certEqSymm s t)) ?_
  have hs := certEqSymm_rwLen_le s t
  omega

/-- Helper to cut an equality hypothesis `⊢ A, s = t` against `⊢ s ≠ t, B` → `⊢ A, B`. -/
def certImpCutEq {A B : NNFForm} {s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (p1 : CertRW [A, .eq s t]) (p2 : CertRW [.neq s t, B]) : CertRW [A, B] :=
  let q1 : CertRW [.eq s t, A, B] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hA hB) p1
  let q2 : CertRW [.neq s t, A, B] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hA hB) p2
  certCut (.eq s t) (noShadowSeq_pair hA hB) q1 q2

theorem certImpCutEq_rwLen_le {A B : NNFForm} {s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (p1 : CertRW [A, .eq s t]) (p2 : CertRW [.neq s t, B]) :
    rwLen (certImpCutEq hA hB p1 p2).1 ≤
      30 + 2 * nnfLen A + 2 * nnfLen B + 4 * termLen s + 4 * termLen t + rwLen p1.1 + rwLen p2.1 := by
  unfold certImpCutEq; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two, nnfLen]
  omega

/-! ### Capture-Free Instantiators for `certAddCancelLeft` and `certAddEqZeroLeft` -/

/-- Capture-free instantiation of `certAddEqZeroLeft` at ANY terms `a, b`:
    `⊢ a + b ≠ 0, a = 0`. -/
def certAddEqZeroLeftAt (a b : Term) : CertRW [.neq (.add a b) .zero, .eq a .zero] :=
  let w := max 2 (max (maxVarTerm a) (maxVarTerm b)) + 1
  have h1w : 1 ∉ termVars (.var w) := by simp [termVars]; omega
  have hw1 : (w == 1) = false := beq_false_of_ne (by omega)
  have hsub_wb : substTerm w a b = b := substTerm_of_gt_maxVar_o (by omega)
  let body0 : NNFForm := .all 1 (.or (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero))
  have hfree0 : freeForTermNNF 0 (.var w) body0 = true := by simp [body0, freeForTermNNF, h1w]
  let bodyW : NNFForm := .all 1 (.or (.neq (.add (.var w) (.var 1)) .zero) (.eq (.var w) .zero))
  have hsub0 : substNNF 0 (.var w) body0 = bodyW := by simp [body0, bodyW, substNNF, substTerm]
  let t0 : CertRW [dualNNF (substNNF 0 (.var w) body0), substNNF 0 (.var w) body0] :=
    certCast (by rw [hsub0])
      (certTautAllOrLitS 1 (.neq (.add (.var w) (.var 1)) .zero) (.eq (.var w) .zero) rfl rfl)
  let p1 : CertRW [bodyW] :=
    certCast (congrArg (· :: []) hsub0)
      (certAllNumInstWithTaut (.var w) rfl hfree0 t0 certAddEqZeroLeft)
  let phiWb : NNFForm := .or (.neq (.add (.var w) b) .zero) (.eq (.var w) .zero)
  have hsub1 : substNNF 1 b (.or (.neq (.add (.var w) (.var 1)) .zero) (.eq (.var w) .zero)) = phiWb := by
    simp [phiWb, substNNF, substTerm, hw1]
  let t1 : CertRW [dualNNF (substNNF 1 b (.or (.neq (.add (.var w) (.var 1)) .zero) (.eq (.var w) .zero))),
                   substNNF 1 b (.or (.neq (.add (.var w) (.var 1)) .zero) (.eq (.var w) .zero))] :=
    certCast (by rw [hsub1]) (certTautOrLit (.neq (.add (.var w) b) .zero) (.eq (.var w) .zero) rfl rfl)
  let pWb : CertRW [phiWb] :=
    certCast (congrArg (· :: []) hsub1) (certAllNumInstWithTaut b rfl rfl t1 p1)
  let pAllW : CertRW [.all w phiWb] := certAllNumIntro w rfl pWb
  let phiAb : NNFForm := .or (.neq (.add a b) .zero) (.eq a .zero)
  have hsubW : substNNF w a phiWb = phiAb := by simp [phiWb, phiAb, substNNF, substTerm, hsub_wb]
  let tW : CertRW [dualNNF (substNNF w a phiWb), substNNF w a phiWb] :=
    certCast (by rw [hsubW]) (certTautOrLit (.neq (.add a b) .zero) (.eq a .zero) rfl rfl)
  let pAb : CertRW [phiAb] :=
    certCast (congrArg (· :: []) hsubW) (certAllNumInstWithTaut a rfl rfl tW pAllW)
  certOrElimLit rfl rfl pAb

theorem certAddEqZeroLeftAt_rwLen_le (a b : Term) :
    rwLen (certAddEqZeroLeftAt a b).1 ≤
      3500 + 450 * termLen a + 450 * termLen b + rwLen certAddEqZeroLeft.1 := by
  unfold certAddEqZeroLeftAt
  dsimp only
  refine Nat.le_trans (certOrElimLit_rwLen_le rfl rfl _) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  let w := max 2 (max (maxVarTerm a) (maxVarTerm b)) + 1
  have hw1 : (w == 1) = false := beq_false_of_ne (by omega)
  have hsub_wb : substTerm w a b = b := substTerm_of_gt_maxVar_o (by omega)
  have hma := maxVarTerm_le_termLen a
  have hmb := maxVarTerm_le_termLen b
  have ht0 := certTautAllOrLitS_rwLen_le 1 (.neq (.add (.var w) (.var 1)) .zero) (.eq (.var w) .zero) rfl rfl
  have ht1 := certTautOrLit_rwLen_le (.neq (.add (.var w) b) .zero) (.eq (.var w) .zero) rfl rfl
  have htW := certTautOrLit_rwLen_le (.neq (.add a b) .zero) (.eq a .zero) rfl rfl
  have heq_rw : @rwLen [.all 0 (.all 1 (.or (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero)))] certAddEqZeroLeft.1 =
      rwLen certAddEqZeroLeft.1 := rfl
  rw [heq_rw]
  dsimp only [w] at ht0 ht1 htW hw1 hsub_wb
  simp only [substNNF, substTerm, dualNNF, hw1, hsub_wb, show (1 == 0) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, maxNumVarNNF, maxVarTerm,
    nnfLen, termLen] at ht0 ht1 htW ⊢
  omega

/-- Capture-free instantiation of `certAddCancelLeft` at ANY terms `a, b, c`:
    `⊢ c + a ≠ c + b, a = b`. -/
def certAddCancelLeftAt (a b c : Term) : CertRW [.neq (.add c a) (.add c b), .eq a b] :=
  let w1 := max 3 (max (maxVarTerm a) (max (maxVarTerm b) (maxVarTerm c))) + 1
  let w2 := w1 + 1
  have h1w1 : 1 ∉ termVars (.var w1) := by simp [termVars]; omega
  have h2w1 : 2 ∉ termVars (.var w1) := by simp [termVars]; omega
  have h2w2 : 2 ∉ termVars (.var w2) := by simp [termVars]; omega
  have hw11 : (w1 == 1) = false := beq_false_of_ne (by omega)
  have hw12 : (w1 == 2) = false := beq_false_of_ne (by omega)
  have hw22 : (w2 == 2) = false := beq_false_of_ne (by omega)
  have hw1w2 : (w1 == w2) = false := beq_false_of_ne (by omega)
  have hsub_w2c : substTerm w2 b c = c := substTerm_of_gt_maxVar_o (by omega)
  have hsub_w1b : substTerm w1 a b = b := substTerm_of_gt_maxVar_o (by omega)
  have hsub_w1c : substTerm w1 a c = c := substTerm_of_gt_maxVar_o (by omega)
  let body0 : NNFForm := .all 1 (.all 2 (.or (.neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))) (.eq (.var 0) (.var 1))))
  have hfree0 : freeForTermNNF 0 (.var w1) body0 = true := by simp [body0, freeForTermNNF, h1w1, h2w1]
  let bodyW1 : NNFForm := .all 1 (.all 2 (.or (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var 1))) (.eq (.var w1) (.var 1))))
  have hsub0 : substNNF 0 (.var w1) body0 = bodyW1 := by simp [body0, bodyW1, substNNF, substTerm]
  let t0 : CertRW [dualNNF (substNNF 0 (.var w1) body0), substNNF 0 (.var w1) body0] :=
    certCast (by rw [hsub0])
      (certTautAll2OrLitS 1 2 rfl (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var 1))) (.eq (.var w1) (.var 1)) rfl rfl)
  let p1 : CertRW [bodyW1] :=
    certCast (congrArg (· :: []) hsub0) (certAllNumInstWithTaut (.var w1) rfl hfree0 t0 certAddCancelLeft)
  let bodyW12 : NNFForm := .all 2 (.or (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var w2))) (.eq (.var w1) (.var w2)))
  have hfree1 : freeForTermNNF 1 (.var w2) (.all 2 (.or (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var 1))) (.eq (.var w1) (.var 1)))) = true := by
    simp [freeForTermNNF, h2w2]
  have hsub1 : substNNF 1 (.var w2) (.all 2 (.or (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var 1))) (.eq (.var w1) (.var 1)))) = bodyW12 := by
    simp [bodyW12, substNNF, substTerm, hw11]
  let t1 : CertRW [dualNNF (substNNF 1 (.var w2) (.all 2 (.or (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var 1))) (.eq (.var w1) (.var 1))))),
                   substNNF 1 (.var w2) (.all 2 (.or (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var 1))) (.eq (.var w1) (.var 1))))] :=
    certCast (by rw [hsub1])
      (certTautAllOrLitS 2 (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var w2))) (.eq (.var w1) (.var w2)) rfl rfl)
  let p2 : CertRW [bodyW12] :=
    certCast (congrArg (· :: []) hsub1) (certAllNumInstWithTaut (.var w2) rfl hfree1 t1 p1)
  let phi12c : NNFForm := .or (.neq (.add c (.var w1)) (.add c (.var w2))) (.eq (.var w1) (.var w2))
  have hsub2 : substNNF 2 c (.or (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var w2))) (.eq (.var w1) (.var w2))) = phi12c := by
    simp [phi12c, substNNF, substTerm, hw12, hw22]
  let t2 : CertRW [dualNNF (substNNF 2 c (.or (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var w2))) (.eq (.var w1) (.var w2)))),
                   substNNF 2 c (.or (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var w2))) (.eq (.var w1) (.var w2)))] :=
    certCast (by rw [hsub2]) (certTautOrLit (.neq (.add c (.var w1)) (.add c (.var w2))) (.eq (.var w1) (.var w2)) rfl rfl)
  let p12c : CertRW [phi12c] :=
    certCast (congrArg (· :: []) hsub2) (certAllNumInstWithTaut c rfl rfl t2 p2)
  let pAllW2 : CertRW [.all w2 phi12c] := certAllNumIntro w2 rfl p12c
  let phi1bc : NNFForm := .or (.neq (.add c (.var w1)) (.add c b)) (.eq (.var w1) b)
  have hsubW2 : substNNF w2 b phi12c = phi1bc := by simp [phi12c, phi1bc, substNNF, substTerm, hw1w2, hsub_w2c]
  let tW2 : CertRW [dualNNF (substNNF w2 b phi12c), substNNF w2 b phi12c] :=
    certCast (by rw [hsubW2]) (certTautOrLit (.neq (.add c (.var w1)) (.add c b)) (.eq (.var w1) b) rfl rfl)
  let p1bc : CertRW [phi1bc] :=
    certCast (congrArg (· :: []) hsubW2) (certAllNumInstWithTaut b rfl rfl tW2 pAllW2)
  let pAllW1 : CertRW [.all w1 phi1bc] := certAllNumIntro w1 rfl p1bc
  let phiAbc : NNFForm := .or (.neq (.add c a) (.add c b)) (.eq a b)
  have hsubW1 : substNNF w1 a phi1bc = phiAbc := by simp [phi1bc, phiAbc, substNNF, substTerm, hsub_w1b, hsub_w1c]
  let tW1 : CertRW [dualNNF (substNNF w1 a phi1bc), substNNF w1 a phi1bc] :=
    certCast (by rw [hsubW1]) (certTautOrLit (.neq (.add c a) (.add c b)) (.eq a b) rfl rfl)
  let pAbc : CertRW [phiAbc] :=
    certCast (congrArg (· :: []) hsubW1) (certAllNumInstWithTaut a rfl rfl tW1 pAllW1)
  certOrElimLit rfl rfl pAbc

theorem certAddCancelLeftAt_rwLen_le (a b c : Term) :
    rwLen (certAddCancelLeftAt a b c).1 ≤
      9500 + 1200 * termLen a + 1200 * termLen b + 1200 * termLen c + rwLen certAddCancelLeft.1 := by
  unfold certAddCancelLeftAt
  dsimp only
  refine Nat.le_trans (certOrElimLit_rwLen_le rfl rfl _) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  have heq_rw : @rwLen [.all 0 (.all 1 (.all 2 (.or (.neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))) (.eq (.var 0) (.var 1)))))] certAddCancelLeft.1 =
      rwLen certAddCancelLeft.1 := rfl
  rw [heq_rw]
  have hma := maxVarTerm_le_termLen a
  have hmb := maxVarTerm_le_termLen b
  have hmc := maxVarTerm_le_termLen c
  generalize hw1_def : max 3 (max (maxVarTerm a) (max (maxVarTerm b) (maxVarTerm c))) + 1 = w1
  have hw1_ge : 4 ≤ w1 := by omega
  have hw1_a : maxVarTerm a < w1 := by omega
  have hw1_b : maxVarTerm b < w1 := by omega
  have hw1_c : maxVarTerm c < w1 := by omega
  have hw11 : (w1 == 1) = false := beq_false_of_ne (by omega)
  have hw12 : (w1 == 2) = false := beq_false_of_ne (by omega)
  have hw22 : (w1 + 1 == 2) = false := beq_false_of_ne (by omega)
  have hw1w2 : (w1 == w1 + 1) = false := beq_false_of_ne (by omega)
  have hsub_w2c : substTerm (w1 + 1) b c = c := substTerm_of_gt_maxVar_o (by omega)
  have hsub_w1b : substTerm w1 a b = b := substTerm_of_gt_maxVar_o (by omega)
  have hsub_w1c : substTerm w1 a c = c := substTerm_of_gt_maxVar_o (by omega)
  have hmax0 : max 2 1 = 2 := rfl
  have hmax1 : max w1 2 = w1 := by omega
  have hmax2 : max 2 w1 = w1 := by omega
  have hmax3 : max 1 w1 = w1 := by omega
  have hmax4 : max w1 1 = w1 := by omega
  have hmax5 : max w1 w1 = w1 := by omega
  have ht0 := certTautAll2OrLitS_rwLen_le 1 2 rfl
    (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var 1))) (.eq (.var w1) (.var 1)) rfl rfl
  have ht1 := certTautAllOrLitS_rwLen_le 2
    (.neq (.add (.var 2) (.var w1)) (.add (.var 2) (.var (w1 + 1)))) (.eq (.var w1) (.var (w1 + 1))) rfl rfl
  have ht2 := certTautOrLit_rwLen_le (.neq (.add c (.var w1)) (.add c (.var (w1 + 1)))) (.eq (.var w1) (.var (w1 + 1))) rfl rfl
  have htW2 := certTautOrLit_rwLen_le (.neq (.add c (.var w1)) (.add c b)) (.eq (.var w1) b) rfl rfl
  have htW1 := certTautOrLit_rwLen_le (.neq (.add c a) (.add c b)) (.eq a b) rfl rfl
  simp only [substNNF, substTerm, dualNNF, hw11, hw12, hw22, hw1w2, hsub_w2c, hsub_w1b, hsub_w1c,
    show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, maxNumVarNNF, maxVarTerm,
    hmax0, hmax1, hmax2, hmax3, hmax4, hmax5, nnfLen, termLen] at ht0 ht1 ht2 htW2 htW1 ⊢
  omega

/-! ### General First-Order Arithmetic Induction Combinator `certFormInd` (`RWProof.ca` + `certIndUnpackS`) -/

/-- Comprehension matrix body for an arbitrary arithmetic `Form` `F`:
    `((dual φ ∨ x ∈ V0) ∧ (x ∉ V0 ∨ φ))` where `φ := nnf F .pos`. -/
def formCompBody (x : Nat) (F : Form) : NNFForm :=
  .and (.or (nnf F .neg) (.mem (.var x) 0)) (.or (.nmem (.var x) 0) (nnf F .pos))

def formCompAll (x : Nat) (F : Form) : NNFForm :=
  .all x (formCompBody x F)

theorem nnf_neg_eq_dualNNF (F : Form) : nnf F .neg = dualNNF (nnf F .pos) := by
  induction F with
  | eq _ _ | mem _ _ => rfl
  | neg f ih =>
    simp only [nnf, Polarity.flip]
    rw [ih, dualNNF_involutive]
  | and f1 f2 ih1 ih2 | or f1 f2 ih1 ih2 =>
    simp only [nnf, dualNNF, ih1, ih2]
  | imp f1 f2 ih1 ih2 =>
    simp only [nnf, dualNNF, ih1, ih2, dualNNF_involutive]
  | all _ f ih | ex _ f ih | allSet _ f ih | exSet _ f ih =>
    simp only [nnf, dualNNF, ih]

/-- Certified ACA₀ comprehension axiom for any arithmetic `Form` `F`. -/
def certFormComp (x : Nat) (F : Form) (harith : isArithmetic F = true)
    (hset : 0 ∉ allSetVars F)
    (hns : noShadowingNNF [] [] (.exSet 0 (formCompAll x F)) = true) :
    CertRW [.exSet 0 (formCompAll x F)] :=
  have heq : [nnf (compForm x F 0) .pos] = [.exSet 0 (formCompAll x F)] := rfl
  certCast heq ⟨.ca [] x F 0 harith hset,
    by simp only [checkDomain]; exact noShadowSeq_singleton (by rw [← heq] at *; exact hns)⟩

theorem certFormComp_rwLen_le (x : Nat) (F : Form) (harith : isArithmetic F = true)
    (hset : 0 ∉ allSetVars F)
    (hns : noShadowingNNF [] [] (.exSet 0 (formCompAll x F)) = true) :
    rwLen (certFormComp x F harith hset hns).1 ≤
      60 + 5 * x + 2 * asciiLen F + 2 * nnfLen (nnf F .pos) + 2 * nnfLen (nnf F .neg) := by
  unfold certFormComp
  rw [certCast_rwLen]
  simp only [rwLen, strLen_CA, seqWidth_nil, seqWidth_one, groupWidth_three,
    compForm, nnf, nnfLen, termLen]
  omega

/-- Forward comprehension for any arithmetic `F` at term `t` with supplied tautology `taut`. -/
def certFormCompFwd (x : Nat) (F : Form) (t : Term)
    (hnsC : noShadowingNNF [] [] (dualNNF (formCompAll x F)) = true)
    (hnsSub : noShadowingNNF [] [] (substNNF x t (nnf F .pos)) = true)
    (hfree : freeForTermNNF x t (dualNNF (formCompBody x F)) = true)
    (taut : CertRW [dualNNF (substNNF x t (nnf F .pos)), substNNF x t (nnf F .pos)]) :
    CertRW [dualNNF (formCompAll x F), dualNNF (substNNF x t (nnf F .pos)), .mem t 0] :=
  let phiT := substNNF x t (nnf F .pos)
  let dphiT := dualNNF phiT
  have hnsD : noShadowingNNF [] [] dphiT = true := noShadowing_dual hnsSub
  let side : List NNFForm := [dphiT, .mem t 0]
  have hside : noShadowSeq side := noShadowSeq_pair hnsD rfl
  let p1 : CertRW [phiT, dphiT, .mem t 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_cons_of hnsSub hside) taut
  let p2 : CertRW [.nmem t 0, dphiT, .mem t 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_cons_of rfl hside) (certLitTaut (.mem t 0) rfl)
  let pAnd : CertRW [.and phiT (.nmem t 0), dphiT, .mem t 0] :=
    certAndIntro hnsSub rfl hside p1 p2
  let pOr : CertRW [.or (.and phiT (.nmem t 0)) (.and (.mem t 0) dphiT), dphiT, .mem t 0] :=
    certOrIntroLeft (.and phiT (.nmem t 0)) (.and (.mem t 0) dphiT)
      (by simp [noShadowingNNF, phiT, hnsSub]) (by simp [noShadowingNNF, hnsD]) hside pAnd
  have hsub : substNNF x t (dualNNF (formCompBody x F)) =
      .or (.and phiT (.nmem t 0)) (.and (.mem t 0) dphiT) := by
    simp only [formCompBody, dualNNF, substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
      nnf_neg_eq_dualNNF, dualNNF_involutive, substNNF_dualNNF, phiT, dphiT]
  let pOr' : CertRW (substNNF x t (dualNNF (formCompBody x F)) :: side) :=
    certCast (by rw [hsub]) pOr
  ⟨.exNum side x (dualNNF (formCompBody x F)) t hfree pOr'.1,
   by exact ⟨noShadowSeq_cons_of hnsC hside, pOr'.2⟩⟩

theorem certFormCompFwd_rwLen_le (x : Nat) (F : Form) (t : Term)
    (hnsC : noShadowingNNF [] [] (dualNNF (formCompAll x F)) = true)
    (hnsSub : noShadowingNNF [] [] (substNNF x t (nnf F .pos)) = true)
    (hfree : freeForTermNNF x t (dualNNF (formCompBody x F)) = true)
    (taut : CertRW [dualNNF (substNNF x t (nnf F .pos)), substNNF x t (nnf F .pos)]) :
    rwLen (certFormCompFwd x F t hnsC hnsSub hfree taut).1 ≤
      200 + 8 * x + 6 * nnfLen (nnf F .pos) + 6 * nnfLen (nnf F .neg) +
        14 * nnfLen (substNNF x t (nnf F .pos)) + 14 * nnfLen (dualNNF (substNNF x t (nnf F .pos))) +
        28 * termLen t + rwLen taut.1 := by
  unfold certFormCompFwd; dsimp only
  simp only [rwLen, strLen_Exists, certCast_rwLen, certOrIntroLeft_rwLen, certAndIntro_rwLen,
    certWk_rwLen, seqWidth_two, seqWidth_three, groupWidth_two]
  have h2 := certLitTaut_rwLen_le (.mem t 0) rfl
  simp only [formCompBody, dualNNF, nnf_neg_eq_dualNNF, dualNNF_involutive,
    nnfLen, termLen] at h2 ⊢
  omega

/-- Backward comprehension for any arithmetic `F` at term `t` with supplied tautology `taut`. -/
def certFormCompBwd (x : Nat) (F : Form) (t : Term)
    (hnsC : noShadowingNNF [] [] (dualNNF (formCompAll x F)) = true)
    (hnsSub : noShadowingNNF [] [] (substNNF x t (nnf F .pos)) = true)
    (hfree : freeForTermNNF x t (dualNNF (formCompBody x F)) = true)
    (taut : CertRW [dualNNF (substNNF x t (nnf F .pos)), substNNF x t (nnf F .pos)]) :
    CertRW [dualNNF (formCompAll x F), .nmem t 0, substNNF x t (nnf F .pos)] :=
  let phiT := substNNF x t (nnf F .pos)
  let dphiT := dualNNF phiT
  have hnsD : noShadowingNNF [] [] dphiT = true := noShadowing_dual hnsSub
  let side : List NNFForm := [.nmem t 0, phiT]
  have hside : noShadowSeq side := noShadowSeq_pair rfl hnsSub
  let p1 : CertRW [.mem t 0, .nmem t 0, phiT] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (noShadowSeq_cons_of rfl hside) (certLitTaut (.nmem t 0) rfl)
  let p2 : CertRW [dphiT, .nmem t 0, phiT] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_cons_of hnsD hside) taut
  let pAnd : CertRW [.and (.mem t 0) dphiT, .nmem t 0, phiT] :=
    certAndIntro rfl hnsD hside p1 p2
  let pOr : CertRW [.or (.and phiT (.nmem t 0)) (.and (.mem t 0) dphiT), .nmem t 0, phiT] :=
    certOrIntroRight (.and phiT (.nmem t 0)) (.and (.mem t 0) dphiT)
      (by simp [noShadowingNNF, phiT, hnsSub]) (by simp [noShadowingNNF, hnsD]) hside pAnd
  have hsub : substNNF x t (dualNNF (formCompBody x F)) =
      .or (.and phiT (.nmem t 0)) (.and (.mem t 0) dphiT) := by
    simp only [formCompBody, dualNNF, substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
      nnf_neg_eq_dualNNF, dualNNF_involutive, substNNF_dualNNF, phiT, dphiT]
  let pOr' : CertRW (substNNF x t (dualNNF (formCompBody x F)) :: side) :=
    certCast (by rw [hsub]) pOr
  ⟨.exNum side x (dualNNF (formCompBody x F)) t hfree pOr'.1,
   by exact ⟨noShadowSeq_cons_of hnsC hside, pOr'.2⟩⟩

theorem certFormCompBwd_rwLen_le (x : Nat) (F : Form) (t : Term)
    (hnsC : noShadowingNNF [] [] (dualNNF (formCompAll x F)) = true)
    (hnsSub : noShadowingNNF [] [] (substNNF x t (nnf F .pos)) = true)
    (hfree : freeForTermNNF x t (dualNNF (formCompBody x F)) = true)
    (taut : CertRW [dualNNF (substNNF x t (nnf F .pos)), substNNF x t (nnf F .pos)]) :
    rwLen (certFormCompBwd x F t hnsC hnsSub hfree taut).1 ≤
      200 + 8 * x + 6 * nnfLen (nnf F .pos) + 6 * nnfLen (nnf F .neg) +
        14 * nnfLen (substNNF x t (nnf F .pos)) + 14 * nnfLen (dualNNF (substNNF x t (nnf F .pos))) +
        28 * termLen t + rwLen taut.1 := by
  unfold certFormCompBwd; dsimp only
  simp only [rwLen, strLen_Exists, certCast_rwLen, certOrIntroRight_rwLen, certAndIntro_rwLen,
    certWk_rwLen, seqWidth_two, seqWidth_three, groupWidth_two]
  have h1 := certLitTaut_rwLen_le (.nmem t 0) rfl
  simp only [formCompBody, dualNNF, nnf_neg_eq_dualNNF, dualNNF_involutive,
    nnfLen, termLen] at h1 ⊢
  omega

/-- **General First-Order Arithmetic Induction Combinator (`certFormInd`):**
    For ANY arithmetic `Form` `F`, derives `CertRW [.all x (nnf F .pos)]` from base, step, and
    supplied closed-form tautologies at `0`, `x`, and `S(x)`! -/
def certFormInd (x : Nat) (F : Form)
    (harith : isArithmetic F = true)
    (hset : 0 ∉ allSetVars F)
    (hsetF : 0 ∉ freeSetVarsNNF (.all x (nnf F .pos)))
    (hnsEx : noShadowingNNF [] [] (.exSet 0 (formCompAll x F)) = true)
    (hnsAll : noShadowingNNF [] [] (.all x (nnf F .pos)) = true)
    (hnsPhi : noShadowingNNF [] [] (nnf F .pos) = true)
    (hfree0 : freeForTermNNF x .zero (dualNNF (formCompBody x F)) = true)
    (hfreeS : freeForTermNNF x (.succ (.var x)) (dualNNF (formCompBody x F)) = true)
    (hsubS : substSetNNF 0 0 (dualNNF (formCompAll x F)) = dualNNF (formCompAll x F))
    (hfreeSet : freeForSetNNF 0 0 (dualNNF (formCompAll x F)) = true)
    (t0 : CertRW [dualNNF (substNNF x .zero (nnf F .pos)), substNNF x .zero (nnf F .pos)])
    (tx : CertRW [dualNNF (nnf F .pos), nnf F .pos])
    (tS : CertRW [dualNNF (substNNF x (.succ (.var x)) (nnf F .pos)), substNNF x (.succ (.var x)) (nnf F .pos)])
    (pBase : CertRW [substNNF x .zero (nnf F .pos)])
    (pStep : CertRW [dualNNF (nnf F .pos), substNNF x (.succ (.var x)) (nnf F .pos)]) :
    CertRW [.all x (nnf F .pos)] :=
  let phi := nnf F .pos
  let dphi := dualNNF phi
  let phi0 := substNNF x .zero phi
  let phiS := substNNF x (.succ (.var x)) phi
  let dC := dualNNF (formCompAll x F)
  have hnsC : noShadowingNNF [] [] dC = true := by
    have h1 := noShadowing_dual hnsEx
    simp only [dualNNF, noShadowingNNF, Bool.and_eq_true] at h1
    exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) h1.2
  have hns0 : noShadowingNNF [] [] phi0 = true := by rw [noShadowingNNF_substNNF]; exact hnsPhi
  have hnsS : noShadowingNNF [] [] phiS = true := by rw [noShadowingNNF_substNNF]; exact hnsPhi
  have hnsD : noShadowingNNF [] [] dphi = true := noShadowing_dual hnsPhi
  have hnsD0 : noShadowingNNF [] [] (dualNNF phi0) = true := noShadowing_dual hns0
  have hnsDS : noShadowingNNF [] [] (dualNNF phiS) = true := noShadowing_dual hnsS
  let pCA : CertRW [.exSet 0 (formCompAll x F)] := certFormComp x F harith hset hnsEx
  let pInd : CertRW [.nmem .zero 0,
                     .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                     .all x (.mem (.var x) 0)] := certIndUnpackS x
  -- Base: `⊢ dC, 0 ∈ V0`
  let pF0 : CertRW [dC, dualNNF phi0, .mem .zero 0] := certFormCompFwd x F .zero hnsC hns0 hfree0 t0
  let pF0' : CertRW [dualNNF phi0, dC, .mem .zero 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple hnsD0 hnsC rfl) pF0
  let pBaseW : CertRW [phi0, dC, .mem .zero 0] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple hns0 hnsC rfl) pBase
  let pMem0 : CertRW [dC, .mem .zero 0] := certCut phi0 (noShadowSeq_pair hnsC rfl) pBaseW pF0'
  -- Step: `⊢ dC, x ∉ V0, S(x) ∈ V0`
  let tx' : CertRW [dualNNF (substNNF x (.var x) phi), substNNF x (.var x) phi] :=
    certCast (by rw [substNNF_self]) tx
  let pBx : CertRW [dC, .nmem (.var x) 0, phi] :=
    certCast (by rw [substNNF_self])
      (certFormCompBwd x F (.var x) hnsC (by rw [substNNF_self]; exact hnsPhi)
        (freeForTermNNF_self x _) tx')
  let pBx' : CertRW [phi, dC, .nmem (.var x) 0, phiS] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inl rfl)
      (noShadowSeq_cons_of hnsPhi (noShadowSeq_triple hnsC rfl hnsS)) pBx
  let pStepW : CertRW [dphi, dC, .nmem (.var x) 0, phiS] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl)))
      (noShadowSeq_cons_of hnsD (noShadowSeq_triple hnsC rfl hnsS)) pStep
  let pToS : CertRW [dC, .nmem (.var x) 0, phiS] :=
    certCut phi (noShadowSeq_triple hnsC rfl hnsS) pBx' pStepW
  let pToS' : CertRW [phiS, dC, .nmem (.var x) 0, .mem (.succ (.var x)) 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of hnsS (noShadowSeq_triple hnsC rfl rfl)) pToS
  let pFS : CertRW [dC, dualNNF phiS, .mem (.succ (.var x)) 0] :=
    certFormCompFwd x F (.succ (.var x)) hnsC hnsS hfreeS tS
  let pFS' : CertRW [dualNNF phiS, dC, .nmem (.var x) 0, .mem (.succ (.var x)) 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of hnsDS (noShadowSeq_triple hnsC rfl rfl)) pFS
  let pMemStep : CertRW [dC, .nmem (.var x) 0, .mem (.succ (.var x)) 0] :=
    certCut phiS (noShadowSeq_triple hnsC rfl rfl) pToS' pFS'
  let stepBody : NNFForm := .or (.nmem (.var x) 0) (.mem (.succ (.var x)) 0)
  let pStepOr1 : CertRW [stepBody, dC, .mem (.succ (.var x)) 0] :=
    certOrIntroLeft (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl (noShadowSeq_pair hnsC rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl hnsC rfl) pMemStep)
  let pStepOr2 : CertRW [stepBody, stepBody, dC] :=
    certOrIntroRight (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl (noShadowSeq_pair rfl hnsC)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl hnsC) pStepOr1)
  let pStepOr : CertRW [stepBody, dC] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_pair rfl hnsC) pStepOr2
  let pStepOr' : CertRW [substNNF x (.var x) stepBody, dC] :=
    certCast (by simp [stepBody, substNNF, substTerm]) pStepOr
  have hx_dC : ∀ q ∈ [dC], x ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp [dC, formCompAll, dualNNF, freeVarsNNF]
  have hx_sb : x ∉ freeVarsNNF (.all x stepBody) := by simp [freeVarsNNF]
  let pAllStep : CertRW [.all x stepBody, dC] :=
    ⟨.allNum [dC] x stepBody x (freeForTermNNF_self x stepBody) hx_dC hx_sb pStepOr'.1,
     ⟨noShadowSeq_pair rfl hnsC, pStepOr'.2⟩⟩
  -- Cut against `pInd`
  let pMem0W : CertRW [.mem .zero 0, dC, .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                       .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hnsC rfl rfl)) pMem0
  let pIndW : CertRW [.nmem .zero 0, dC, .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                      .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple hnsC rfl rfl)) pInd
  let pAfter0 : CertRW [dC, .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                        .all x (.mem (.var x) 0)] :=
    certCut (.mem .zero 0) (noShadowSeq_triple hnsC rfl rfl) pMem0W pIndW
  let pAllStepW : CertRW [.all x stepBody, dC, .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hnsC rfl) pAllStep
  let pAfter0' : CertRW [dualNNF (.all x stepBody), dC, .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp [stepBody, dualNNF] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hnsC rfl) pAfter0
  let pAllMem : CertRW [dC, .all x (.mem (.var x) 0)] :=
    certCut (.all x stepBody) (noShadowSeq_pair hnsC rfl) pAllStepW pAfter0'
  -- Transfer `∀x (x ∈ V0)` to `∀x phi`
  let pBxSw : CertRW [.nmem (.var x) 0, dC, phi] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hnsC hnsPhi) pBx
  let pBxSub : CertRW [substNNF x (.var x) (.nmem (.var x) 0), dC, phi] :=
    certCast (by simp [substNNF, substTerm]) pBxSw
  let pExNmem : CertRW [.ex x (.nmem (.var x) 0), dC, phi] :=
    ⟨.exNum [dC, phi] x (.nmem (.var x) 0) (.var x) rfl pBxSub.1,
     ⟨noShadowSeq_triple rfl hnsC hnsPhi, pBxSub.2⟩⟩
  let pAllMemW : CertRW [.all x (.mem (.var x) 0), dC, phi] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl hnsC hnsPhi) pAllMem
  let pPhiC : CertRW [dC, phi] :=
    certCut (.all x (.mem (.var x) 0)) (noShadowSeq_pair hnsC hnsPhi) pAllMemW pExNmem
  let pPhiC' : CertRW [substNNF x (.var x) phi, dC] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hnsPhi hnsC) pPhiC)
  have hx_phi : x ∉ freeVarsNNF (.all x phi) := by simp [freeVarsNNF]
  let pAllPhiC : CertRW [.all x phi, dC] :=
    ⟨.allNum [dC] x phi x (freeForTermNNF_self x phi) hx_dC hx_phi pPhiC'.1,
     ⟨noShadowSeq_pair hnsAll hnsC, pPhiC'.2⟩⟩
  let pAllPhiC' : CertRW [dC, .all x phi] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hnsC hnsAll) pAllPhiC
  let pAllPhiCSub : CertRW [substSetNNF 0 0 dC, .all x phi] :=
    certCast (by rw [hsubS]) pAllPhiC'
  have h0_side : ∀ q ∈ [.all x phi], 0 ∉ freeSetVarsNNF q := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hsetF
  have h0_f : 0 ∉ freeSetVarsNNF (.allSet 0 dC) := by simp [freeSetVarsNNF]
  let pAllSet : CertRW [.allSet 0 dC, .all x phi] :=
    ⟨.allSet [.all x phi] 0 dC 0 hfreeSet h0_side h0_f pAllPhiCSub.1,
     ⟨noShadowSeq_pair (noShadowing_dual hnsEx) hnsAll, pAllPhiCSub.2⟩⟩
  certMP (A := .exSet 0 (formCompAll x F)) hnsEx hnsAll pAllSet pCA

theorem certFormInd_rwLen_le (x : Nat) (F : Form)
    (harith : isArithmetic F = true) (hset : 0 ∉ allSetVars F)
    (hsetF : 0 ∉ freeSetVarsNNF (.all x (nnf F .pos)))
    (hnsEx : noShadowingNNF [] [] (.exSet 0 (formCompAll x F)) = true)
    (hnsAll : noShadowingNNF [] [] (.all x (nnf F .pos)) = true)
    (hnsPhi : noShadowingNNF [] [] (nnf F .pos) = true)
    (hfree0 : freeForTermNNF x .zero (dualNNF (formCompBody x F)) = true)
    (hfreeS : freeForTermNNF x (.succ (.var x)) (dualNNF (formCompBody x F)) = true)
    (hsubS : substSetNNF 0 0 (dualNNF (formCompAll x F)) = dualNNF (formCompAll x F))
    (hfreeSet : freeForSetNNF 0 0 (dualNNF (formCompAll x F)) = true)
    (t0 : CertRW [dualNNF (substNNF x .zero (nnf F .pos)), substNNF x .zero (nnf F .pos)])
    (tx : CertRW [dualNNF (nnf F .pos), nnf F .pos])
    (tS : CertRW [dualNNF (substNNF x (.succ (.var x)) (nnf F .pos)), substNNF x (.succ (.var x)) (nnf F .pos)])
    (pBase : CertRW [substNNF x .zero (nnf F .pos)])
    (pStep : CertRW [dualNNF (nnf F .pos), substNNF x (.succ (.var x)) (nnf F .pos)]) :
    rwLen (certFormInd x F harith hset hsetF hnsEx hnsAll hnsPhi hfree0 hfreeS hsubS hfreeSet t0 tx tS pBase pStep).1 ≤
      15000 + 1700 * x + 2 * asciiLen F +
        110 * nnfLen (nnf F .pos) + 110 * nnfLen (dualNNF (nnf F .pos)) +
        40 * nnfLen (substNNF x .zero (nnf F .pos)) + 40 * nnfLen (dualNNF (substNNF x .zero (nnf F .pos))) +
        40 * nnfLen (substNNF x (.succ (.var x)) (nnf F .pos)) +
        40 * nnfLen (dualNNF (substNNF x (.succ (.var x)) (nnf F .pos))) +
        rwLen t0.1 + 2 * rwLen tx.1 + rwLen tS.1 + rwLen pBase.1 + rwLen pStep.1 := by
  unfold certFormInd
  dsimp only
  simp only [certMP_rwLen, certCut_rwLen, dualNNF, certWk_rwLen, certCast_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen, rwLen, strLen_All, strLen_Exists,
    seqWidth_one, seqWidth_two, seqWidth_three, groupWidth_two]
  have hnsC : noShadowingNNF [] [] (dualNNF (formCompAll x F)) = true := by
    have h1 := noShadowing_dual hnsEx
    simp only [dualNNF, noShadowingNNF, Bool.and_eq_true] at h1
    exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) h1.2
  have hns0 : noShadowingNNF [] [] (substNNF x .zero (nnf F .pos)) = true := by rw [noShadowingNNF_substNNF]; exact hnsPhi
  have hnsS : noShadowingNNF [] [] (substNNF x (.succ (.var x)) (nnf F .pos)) = true := by rw [noShadowingNNF_substNNF]; exact hnsPhi
  have hnsX : noShadowingNNF [] [] (substNNF x (.var x) (nnf F .pos)) = true := by rw [substNNF_self]; exact hnsPhi
  have h_ca := certFormComp_rwLen_le x F harith hset hnsEx
  have h_ind := certIndUnpackS_rwLen_le x
  have h_f0 := certFormCompFwd_rwLen_le x F .zero hnsC hns0 hfree0 t0
  have h_bx := certFormCompBwd_rwLen_le x F (.var x) hnsC hnsX (freeForTermNNF_self x _) (certCast (by rw [substNNF_self]) tx)
  have h_fs := certFormCompFwd_rwLen_le x F (.succ (.var x)) hnsC hnsS hfreeS tS
  rw [certCast_rwLen] at h_bx
  simp only [substNNF_self] at h_bx
  simp only [formCompAll, formCompBody, dualNNF, nnf_neg_eq_dualNNF, dualNNF_involutive,
    nnfLen, termLen] at h_ca h_ind h_f0 h_bx h_fs ⊢
  omega

/-- Auxiliary case-split lemma `∀ v0, (v0 = 0) ∨ (∃ 5, v0 = S(v5))` (used inside `certLeTotal`!). -/
def zeroOrSuccForm : NNFForm :=
  .all 0 (.or (.eq (.var 0) .zero) (.ex 5 (.eq (.var 0) (.succ (.var 5)))))

private def certZeroOrSucc_F : Form :=
  .or (.eq (.var 0) .zero) (.ex 5 (.eq (.var 0) (.succ (.var 5))))

private def certZeroOrSucc_tBase :
    CertRW [dualNNF (substNNF 0 .zero (nnf certZeroOrSucc_F .pos)),
            substNNF 0 .zero (nnf certZeroOrSucc_F .pos)] :=
  certTautOr rfl rfl (certLitTaut (.eq .zero .zero) rfl)
    (certTautExEq 5 .zero (.succ (.var 5)))

private theorem certZeroOrSucc_tBase_rwLen_lt : rwLen certZeroOrSucc_tBase.1 < 1200 := by
  unfold certZeroOrSucc_tBase
  have h1 := certTautOr_rwLen_le rfl rfl (certLitTaut (.eq .zero .zero) rfl)
    (certTautExEq 5 .zero (.succ (.var 5)))
  have h2 := certLitTaut_rwLen_le (.eq .zero .zero) rfl
  have h3 := certTautExEq_rwLen_le 5 .zero (.succ (.var 5))
  simp only [dualNNF, maxNumVarNNF, maxVarTerm, substTerm, beq_self_eq_true, ↓reduceIte,
    nnfLen, termLen] at h1 h2 h3
  exact Nat.lt_of_le_of_lt h1 (by omega)

private def certZeroOrSucc_tX :
    CertRW [dualNNF (nnf certZeroOrSucc_F .pos), nnf certZeroOrSucc_F .pos] :=
  certTautOr rfl rfl (certLitTaut (.eq (.var 0) .zero) rfl)
    (certTautExEq 5 (.var 0) (.succ (.var 5)))

private theorem certZeroOrSucc_tX_rwLen_lt : rwLen certZeroOrSucc_tX.1 < 1200 := by
  unfold certZeroOrSucc_tX
  have h1 := certTautOr_rwLen_le rfl rfl (certLitTaut (.eq (.var 0) .zero) rfl)
    (certTautExEq 5 (.var 0) (.succ (.var 5)))
  have h2 := certLitTaut_rwLen_le (.eq (.var 0) .zero) rfl
  have h3 := certTautExEq_rwLen_le 5 (.var 0) (.succ (.var 5))
  simp only [dualNNF, maxNumVarNNF, maxVarTerm, substTerm,
    show (0 == 5) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
    nnfLen, termLen] at h1 h2 h3
  exact Nat.lt_of_le_of_lt h1 (by omega)

private def certZeroOrSucc_tS :
    CertRW [dualNNF (substNNF 0 (.succ (.var 0)) (nnf certZeroOrSucc_F .pos)),
            substNNF 0 (.succ (.var 0)) (nnf certZeroOrSucc_F .pos)] :=
  certTautOr rfl rfl (certLitTaut (.eq (.succ (.var 0)) .zero) rfl)
    (certTautExEq 5 (.succ (.var 0)) (.succ (.var 5)))

private theorem certZeroOrSucc_tS_rwLen_lt : rwLen certZeroOrSucc_tS.1 < 1200 := by
  unfold certZeroOrSucc_tS
  have h1 := certTautOr_rwLen_le rfl rfl (certLitTaut (.eq (.succ (.var 0)) .zero) rfl)
    (certTautExEq 5 (.succ (.var 0)) (.succ (.var 5)))
  have h2 := certLitTaut_rwLen_le (.eq (.succ (.var 0)) .zero) rfl
  have h3 := certTautExEq_rwLen_le 5 (.succ (.var 0)) (.succ (.var 5))
  simp only [dualNNF, maxNumVarNNF, maxVarTerm, substTerm,
    show (0 == 5) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
    nnfLen, termLen] at h1 h2 h3
  exact Nat.lt_of_le_of_lt h1 (by omega)

private def certZeroOrSucc_pBase : CertRW [substNNF 0 .zero (nnf certZeroOrSucc_F .pos)] :=
  certOrIntroLeft (.eq .zero .zero) (.ex 5 (.eq .zero (.succ (.var 5)))) rfl rfl noShadowSeq_nil
    (certEqRefl .zero)

private theorem certZeroOrSucc_pBase_rwLen_lt : rwLen certZeroOrSucc_pBase.1 < 500 := by
  unfold certZeroOrSucc_pBase
  change @rwLen [.or (.eq .zero .zero) (.ex 5 (.eq .zero (.succ (.var 5))))] _ < 500
  rw [certOrIntroLeft_rwLen]
  have h2 := certEqRefl_rwLen .zero
  simp only [seqWidth_nil, seqWidth_one, nnfLen, termLen] at h2 ⊢
  omega

private def certZeroOrSucc_pStep0 :
    CertRW [.or (.eq (.succ (.var 0)) .zero) (.ex 5 (.eq (.succ (.var 0)) (.succ (.var 5))))] :=
  let pExS : CertRW [.ex 5 (.eq (.succ (.var 0)) (.succ (.var 5)))] :=
    ⟨.exNum [] 5 (.eq (.succ (.var 0)) (.succ (.var 5))) (.var 0) rfl
      (certCast (by simp [substNNF, substTerm]) (certEqRefl (.succ (.var 0)))).1,
     by exact ⟨noShadowSeq_singleton rfl, (certCast (by simp [substNNF, substTerm]) (certEqRefl (.succ (.var 0)))).2⟩⟩
  certOrIntroRight (.eq (.succ (.var 0)) .zero) (.ex 5 (.eq (.succ (.var 0)) (.succ (.var 5))))
    rfl rfl noShadowSeq_nil pExS

private theorem certZeroOrSucc_pStep0_rwLen_lt : rwLen certZeroOrSucc_pStep0.1 < 300 := by
  unfold certZeroOrSucc_pStep0; dsimp only
  rw [certOrIntroRight_rwLen]
  have h2 := certEqRefl_rwLen (.succ (.var 0))
  simp only [rwLen, strLen_Exists, certCast_rwLen, seqWidth_nil, seqWidth_one,
    groupWidth_two, nnfLen, termLen] at h2 ⊢
  omega

private def certZeroOrSucc_pStep :
    CertRW [dualNNF (nnf certZeroOrSucc_F .pos), substNNF 0 (.succ (.var 0)) (nnf certZeroOrSucc_F .pos)] :=
  certWk (fun f hf => by simp only [List.mem_singleton] at hf; subst hf; exact List.Mem.tail _ (List.Mem.head _))
    (noShadowSeq_pair rfl rfl) certZeroOrSucc_pStep0

private theorem certZeroOrSucc_pStep_rwLen_lt : rwLen certZeroOrSucc_pStep.1 < 500 := by
  unfold certZeroOrSucc_pStep
  rw [certWk_rwLen]
  exact Nat.lt_trans certZeroOrSucc_pStep0_rwLen_lt (by decide)

def certZeroOrSucc : CertRW [zeroOrSuccForm] :=
  certFormInd 0 certZeroOrSucc_F rfl (by simp [certZeroOrSucc_F, allSetVars])
    (by simp [certZeroOrSucc_F, nnf, freeSetVarsNNF])
    rfl rfl rfl rfl rfl
    (by simp [certZeroOrSucc_F, formCompAll, formCompBody, nnf, dualNNF, substSetNNF])
    rfl certZeroOrSucc_tBase certZeroOrSucc_tX certZeroOrSucc_tS certZeroOrSucc_pBase certZeroOrSucc_pStep

theorem certZeroOrSucc_rwLen_lt : rwLen certZeroOrSucc.1 < 2 ^ 15 := by
  unfold certZeroOrSucc
  refine Nat.lt_of_le_of_lt (certFormInd_rwLen_le 0 certZeroOrSucc_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  have h1 := certZeroOrSucc_tBase_rwLen_lt
  have h2 := certZeroOrSucc_tX_rwLen_lt
  have h3 := certZeroOrSucc_tS_rwLen_lt
  have h4 := certZeroOrSucc_pBase_rwLen_lt
  have h5 := certZeroOrSucc_pStep_rwLen_lt
  simp only [certZeroOrSucc_F, nnf, dualNNF, substNNF, substTerm,
    show (5 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
    asciiLen, nnfLen, termLen] at h1 h2 h3 h4 h5 ⊢
  omega

/-- Instantiate `certZeroOrSucc` at `v3`: `⊢ v3 = 0, ∃ 5, v3 = S(v5)`. -/
def certZeroOrSuccAt3 : CertRW [.eq (.var 3) .zero, .ex 5 (.eq (.var 3) (.succ (.var 5)))] :=
  let body0 : NNFForm := .or (.eq (.var 0) .zero) (.ex 5 (.eq (.var 0) (.succ (.var 5))))
  let phi3 : NNFForm := .or (.eq (.var 3) .zero) (.ex 5 (.eq (.var 3) (.succ (.var 5))))
  have hsub : substNNF 0 (.var 3) body0 = phi3 := by simp [body0, phi3, substNNF, substTerm]
  let t3 : CertRW [dualNNF (substNNF 0 (.var 3) body0), substNNF 0 (.var 3) body0] :=
    certCast (by rw [hsub])
      (certTautOr rfl rfl (certLitTaut (.eq (.var 3) .zero) rfl) (certTautExEq 5 (.var 3) (.succ (.var 5))))
  let pOr : CertRW [phi3] :=
    certCast (congrArg (· :: []) hsub) (certAllNumInstWithTaut (.var 3) rfl rfl t3 certZeroOrSucc)
  certOrElimWithTaut rfl rfl noShadowSeq_nil
    (certLitTaut (.eq (.var 3) .zero) rfl) (certTautExEq 5 (.var 3) (.succ (.var 5))) pOr

theorem certZeroOrSuccAt3_rwLen_lt : rwLen certZeroOrSuccAt3.1 < 2 ^ 16 := by
  unfold certZeroOrSuccAt3
  dsimp only
  rw [certOrElimWithTaut_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen, certCast_rwLen]
  have hzos := certZeroOrSucc_rwLen_lt
  have heq_rw : @rwLen [.all 0 (.or (.eq (.var 0) .zero) (.ex 5 (.eq (.var 0) (.succ (.var 5)))))] certZeroOrSucc.1 =
      rwLen certZeroOrSucc.1 := rfl
  rw [heq_rw]
  have ht3 := certTautOr_rwLen_le rfl rfl (certLitTaut (.eq (.var 3) .zero) rfl)
    (certTautExEq 5 (.var 3) (.succ (.var 5)))
  have hta := certLitTaut_rwLen_le (.eq (.var 3) .zero) rfl
  have htb := certTautExEq_rwLen_le 5 (.var 3) (.succ (.var 5))
  simp only [dualNNF, substNNF, substTerm, seqWidth_two, seqWidth_three, maxNumVarNNF, maxVarTerm,
    show (5 == 0) = false from rfl, show (3 == 5) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at ht3 hta htb ⊢
  omega

/-! ## Part 2: Universal Peano Order Laws (`certLeRefl` .. `certMulLeMulLeft`) -/

/-- **Order Law 1 (`certLeRefl`):** `⊢ ∀ v0, ∃ v3, v0 + v3 = v0`. -/
def leReflForm : NNFForm := .all 0 (leF 3 (.var 0) (.var 0))

def certLeRefl : CertRW [leReflForm] :=
  let pEx : CertRW [leF 3 (.var 0) (.var 0)] :=
    ⟨.exNum [] 3 (.eq (.add (.var 0) (.var 3)) (.var 0)) .zero rfl
      (certCast (by simp [substNNF, substTerm]) (certAddZero (.var 0))).1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_singleton rfl, (certCast (by simp [substNNF, substTerm]) (certAddZero (.var 0))).2⟩⟩
  certAllNumIntro 0 rfl pEx

theorem certLeRefl_rwLen_lt : rwLen certLeRefl.1 < 2 ^ 10 := by
  unfold certLeRefl; dsimp only
  change rwLen (certAllNumIntro 0 rfl _).1 < 2 ^ 10
  rw [certAllNumIntro_rwLen]
  have h := certAddZero_rwLen_le (.var 0)
  simp only [rwLen, strLen_Exists, certCast_rwLen, leF, seqWidth_nil, seqWidth_one,
    groupWidth_two, nnfLen, termLen] at h ⊢
  omega

/-- **Order Law 2 (`certLeZero`):** `⊢ ∀ v0, ∃ v3, 0 + v3 = v0`. -/
def leZeroForm : NNFForm := .all 0 (leF 3 .zero (.var 0))

def certLeZero : CertRW [leZeroForm] :=
  let p0 : CertRW [.eq (.add .zero (.var 0)) (.var 0)] :=
    certCast (by simp [substTerm]) (certAllEqInst certAddZeroLeft (.var 0))
  let pEx : CertRW [leF 3 .zero (.var 0)] :=
    ⟨.exNum [] 3 (.eq (.add .zero (.var 3)) (.var 0)) (.var 0) rfl
      (certCast (by simp [substNNF, substTerm]) p0).1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_singleton rfl, (certCast (by simp [substNNF, substTerm]) p0).2⟩⟩
  certAllNumIntro 0 rfl pEx

theorem certLeZero_rwLen_lt : rwLen certLeZero.1 < 2 ^ 17 := by
  unfold certLeZero; dsimp only
  change rwLen (certAllNumIntro 0 rfl _).1 < 2 ^ 17
  rw [certAllNumIntro_rwLen]
  have h1 := Nat.lt_of_le_of_lt (certAllEqInst_rwLen_le_s certAddZeroLeft (.var 0))
    (Nat.add_lt_add_left certAddZeroLeft_rwLen_lt _)
  simp only [rwLen, strLen_Exists, certCast_rwLen, leF, seqWidth_nil, seqWidth_one,
    groupWidth_two, substTerm, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at h1 ⊢
  omega

/-- **Order Law 3 (`certLeTrans`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2, (v0 ≤ v1) → (v1 ≤ v2) → (v0 ≤ v2)`. -/
def leTransForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.or (dualNNF (leF 3 (.var 0) (.var 1)))
                              (.or (dualNNF (leF 4 (.var 1) (.var 2)))
                                   (leF 5 (.var 0) (.var 2))))))

private def certLeTrans_pEq :
    CertRW [.neq (.add (.var 0) (.var 3)) (.var 1),
            .neq (.add (.var 1) (.var 4)) (.var 2),
            .eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 2)] :=
  let a1 : NNFForm := .neq (.add (.var 0) (.var 3)) (.var 1)
  let a2 : NNFForm := .neq (.add (.var 1) (.var 4)) (.var 2)
  let p1 : CertRW [a1, .eq (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4))] :=
    certEqStepPre rfl (certEqSymmApply (certAddAssocAt (.var 0) (.var 3) (.var 4)))
      (certAddCongLeft (.add (.var 0) (.var 3)) (.var 1) (.var 4))
  let p1W : CertRW [.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4)),
                    a1, a2, .eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 2)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p1
  let htrW : CertRW [.neq (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4)),
                     a1, a2, .eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 2)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [a2])
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
      (certEqTrans (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4)) (.var 2))
  certCut (.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4)))
    (noShadowSeq_triple rfl rfl rfl) p1W htrW

private theorem certLeTrans_pEq_rwLen_lt : rwLen certLeTrans_pEq.1 < 100000 := by
  unfold certLeTrans_pEq; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_three]
  have hp1 := certEqStepPre_rwLen_le_s (A := .neq (.add (.var 0) (.var 3)) (.var 1)) rfl
    (certEqSymmApply (certAddAssocAt (.var 0) (.var 3) (.var 4)))
    (certAddCongLeft (.add (.var 0) (.var 3)) (.var 1) (.var 4))
  have hs := certEqSymmApply_rwLen_le_s (certAddAssocAt (.var 0) (.var 3) (.var 4))
  have ha := Nat.lt_of_le_of_lt (certAddAssocAt_rwLen_le (.var 0) (.var 3) (.var 4))
    (Nat.add_lt_add_left certAddAssoc_rwLen_lt _)
  have hc := certAddCongLeft_rwLen_le (.add (.var 0) (.var 3)) (.var 1) (.var 4)
  have htr := certEqTrans_rwLen_le (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4)) (.var 2)
  simp only [nnfLen, termLen] at hp1 hs ha hc htr ⊢
  omega

private def certLeTransCore :
    CertRW [.or (dualNNF (leF 3 (.var 0) (.var 1)))
                (.or (dualNNF (leF 4 (.var 1) (.var 2)))
                     (leF 5 (.var 0) (.var 2)))] :=
  let a1 : NNFForm := .neq (.add (.var 0) (.var 3)) (.var 1)
  let a2 : NNFForm := .neq (.add (.var 1) (.var 4)) (.var 2)
  let pEqSw0 : CertRW [.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 2), a1, a2] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [a1, a2])
      (noShadowSeq_triple rfl rfl rfl) certLeTrans_pEq
  let pEqSw : CertRW [substNNF 5 (.add (.var 3) (.var 4)) (.eq (.add (.var 0) (.var 5)) (.var 2)), a1, a2] :=
    certCast (by simp [substNNF, substTerm]) pEqSw0
  let pEx5 : CertRW [leF 5 (.var 0) (.var 2), a1, a2] :=
    ⟨.exNum [a1, a2] 5 (.eq (.add (.var 0) (.var 5)) (.var 2)) (.add (.var 3) (.var 4)) rfl pEqSw.1,
     by exact ⟨noShadowSeq_triple rfl rfl rfl, pEqSw.2⟩⟩
  let pA20 : CertRW [a2, a1, leF 5 (.var 0) (.var 2)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pEx5
  let pA2 : CertRW [substNNF 4 (.var 4) a2, a1, leF 5 (.var 0) (.var 2)] :=
    certCast (by simp [a2, substNNF, substTerm]) pA20
  let pAll4 : CertRW [dualNNF (leF 4 (.var 1) (.var 2)), a1, leF 5 (.var 0) (.var 2)] :=
    ⟨.allNum [a1, leF 5 (.var 0) (.var 2)] 4 a2 4 rfl
      (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> simp [a1, leF, freeVarsNNF, termVars])
      (by simp [a2, freeVarsNNF]) pA2.1,
     by exact ⟨noShadowSeq_triple rfl rfl rfl, pA2.2⟩⟩
  let tail := NNFForm.or (dualNNF (leF 4 (.var 1) (.var 2))) (leF 5 (.var 0) (.var 2))
  let pOr2 : CertRW [a1, tail] :=
    let pOr2a : CertRW [tail, a1, leF 5 (.var 0) (.var 2)] :=
      certOrIntroLeft (dualNNF (leF 4 (.var 1) (.var 2))) (leF 5 (.var 0) (.var 2)) rfl rfl
        (noShadowSeq_pair rfl rfl) pAll4
    let pOr2b : CertRW [tail, tail, a1] :=
      certOrIntroRight (dualNNF (leF 4 (.var 1) (.var 2))) (leF 5 (.var 0) (.var 2)) rfl rfl
        (noShadowSeq_pair rfl rfl)
        (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_triple rfl rfl rfl) pOr2a)
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_pair rfl rfl) pOr2b
  let pA1 : CertRW [substNNF 3 (.var 3) a1, tail] :=
    certCast (by simp [a1, substNNF, substTerm]) pOr2
  let pAll3 : CertRW [dualNNF (leF 3 (.var 0) (.var 1)), tail] :=
    ⟨.allNum [tail] 3 a1 3 rfl
      (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; simp [tail, leF, dualNNF, freeVarsNNF, termVars])
      (by simp [a1, freeVarsNNF]) pA1.1,
     by exact ⟨noShadowSeq_pair rfl rfl, pA1.2⟩⟩
  certPackOr rfl rfl pAll3

private theorem certLeTransCore_rwLen_lt : rwLen certLeTransCore.1 < 110000 := by
  unfold certLeTransCore; dsimp only
  simp only [certPackOr_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen,
    certWk_rwLen, certCast_rwLen, rwLen, strLen_All, strLen_Exists,
    seqWidth_one, seqWidth_two, seqWidth_three, groupWidth_two]
  have hpeq := certLeTrans_pEq_rwLen_lt
  simp only [leF, dualNNF, nnfLen, termLen] at ⊢
  omega

def certLeTrans : CertRW [leTransForm] :=
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl certLeTransCore))

theorem certLeTrans_rwLen_lt : rwLen certLeTrans.1 < 2 ^ 17 := by
  unfold certLeTrans
  dsimp only [leTransForm]
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  have h := certLeTransCore_rwLen_lt
  simp only [leF, dualNNF, nnfLen, termLen] at h ⊢
  omega

/-- **Order Law 4 (`certLeAntisymm`):**
    `⊢ ∀ v0 ∀ v1, (v0 ≤ v1) → (v1 ≤ v0) → (v0 = v1)` (via `certAddCancelLeft` + `certAddEqZeroLeft`!). -/
def leAntisymmForm : NNFForm :=
  .all 0 (.all 1 (.or (dualNNF (leF 3 (.var 0) (.var 1)))
                      (.or (dualNNF (leF 4 (.var 1) (.var 0)))
                           (.eq (.var 0) (.var 1)))))

private def certLeAntisymm_pToZero :
    CertRW [.neq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0), .eq (.var 3) .zero] :=
  let pAdd0 : CertRW [.neq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0),
                      .eq (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 0) .zero)] :=
    certEqStepPost rfl (certLitTaut (.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0)) rfl)
      (certEqSymmApply (certAddZero (.var 0)))
  certImpCutEq rfl rfl
    (certImpCutEq rfl rfl pAdd0 (certAddCancelLeftAt (.add (.var 3) (.var 4)) .zero (.var 0)))
    (certAddEqZeroLeftAt (.var 3) (.var 4))

private theorem certLeAntisymm_pToZero_rwLen_lt : rwLen certLeAntisymm_pToZero.1 < 1250000 := by
  unfold certLeAntisymm_pToZero; dsimp only
  refine Nat.lt_of_le_of_lt (certImpCutEq_rwLen_le rfl rfl _ _) ?_
  have htz1 := certImpCutEq_rwLen_le rfl rfl
    (certEqStepPost rfl (certLitTaut (.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0)) rfl)
      (certEqSymmApply (certAddZero (.var 0))))
    (certAddCancelLeftAt (.add (.var 3) (.var 4)) .zero (.var 0))
  have ha0p := certEqStepPost_rwLen_le_s (A := .neq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0)) rfl
    (certLitTaut (.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0)) rfl)
    (certEqSymmApply (certAddZero (.var 0)))
  have hlt0 := certLitTaut_rwLen_le (.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0)) rfl
  have ha0p' := Nat.le_trans ha0p (Nat.add_le_add_right (Nat.add_le_add_left hlt0 _) _)
  have hs0 := certEqSymmApply_rwLen_le_s (certAddZero (.var 0))
  have haz0 := certAddZero_rwLen_le (.var 0)
  have hcl := Nat.lt_of_le_of_lt (certAddCancelLeftAt_rwLen_le (.add (.var 3) (.var 4)) .zero (.var 0))
    (Nat.add_lt_add_left certAddCancelLeft_rwLen_lt _)
  have hazl := Nat.lt_of_le_of_lt (certAddEqZeroLeftAt_rwLen_le (.var 3) (.var 4))
    (Nat.add_lt_add_left certAddEqZeroLeft_rwLen_lt _)
  simp only [dualNNF, nnfLen, termLen] at htz1 ha0p' hs0 haz0 hcl hazl ⊢
  omega

private def certLeAntisymm_p3z :
    CertRW [.neq (.add (.var 0) (.var 3)) (.var 1),
            .neq (.add (.var 1) (.var 4)) (.var 0),
            .eq (.var 3) .zero] :=
  let a1 : NNFForm := .neq (.add (.var 0) (.var 3)) (.var 1)
  let a2 : NNFForm := .neq (.add (.var 1) (.var 4)) (.var 0)
  let p1 : CertRW [a1, .eq (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4))] :=
    certEqStepPre rfl (certEqSymmApply (certAddAssocAt (.var 0) (.var 3) (.var 4)))
      (certAddCongLeft (.add (.var 0) (.var 3)) (.var 1) (.var 4))
  let p1W : CertRW [.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4)),
                    a1, a2, .eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p1
  let htrW : CertRW [.neq (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4)),
                     a1, a2, .eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [a2])
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
      (certEqTrans (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4)) (.var 0))
  let pSum0 : CertRW [a1, a2, .eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0)] :=
    certCut (.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4)))
      (noShadowSeq_triple rfl rfl rfl) p1W htrW
  let q1 : CertRW [.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0), a1, a2, .eq (.var 3) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pSum0
  let q2 : CertRW [.neq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0), a1, a2, .eq (.var 3) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) certLeAntisymm_pToZero
  certCut (.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 0))
    (noShadowSeq_triple rfl rfl rfl) q1 q2

private theorem certLeAntisymm_p3z_rwLen_lt : rwLen certLeAntisymm_p3z.1 < 1400000 := by
  unfold certLeAntisymm_p3z; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_three]
  have hp1 := certEqStepPre_rwLen_le_s (A := .neq (.add (.var 0) (.var 3)) (.var 1)) rfl
    (certEqSymmApply (certAddAssocAt (.var 0) (.var 3) (.var 4)))
    (certAddCongLeft (.add (.var 0) (.var 3)) (.var 1) (.var 4))
  have hs1 := certEqSymmApply_rwLen_le_s (certAddAssocAt (.var 0) (.var 3) (.var 4))
  have ha1 := Nat.lt_of_le_of_lt (certAddAssocAt_rwLen_le (.var 0) (.var 3) (.var 4))
    (Nat.add_lt_add_left certAddAssoc_rwLen_lt _)
  have hc1 := certAddCongLeft_rwLen_le (.add (.var 0) (.var 3)) (.var 1) (.var 4)
  have htr1 := certEqTrans_rwLen_le (.add (.var 0) (.add (.var 3) (.var 4))) (.add (.var 1) (.var 4)) (.var 0)
  have htz := certLeAntisymm_pToZero_rwLen_lt
  simp only [nnfLen, termLen] at hp1 hs1 ha1 hc1 htr1 ⊢
  omega

private def certLeAntisymmCore :
    CertRW [.or (dualNNF (leF 3 (.var 0) (.var 1)))
                (.or (dualNNF (leF 4 (.var 1) (.var 0)))
                     (.eq (.var 0) (.var 1)))] :=
  let a1 : NNFForm := .neq (.add (.var 0) (.var 3)) (.var 1)
  let a2 : NNFForm := .neq (.add (.var 1) (.var 4)) (.var 0)
  let pV3Sym : CertRW [.neq (.var 3) .zero, .eq (.var 0) (.add (.var 0) (.var 3))] :=
    certImpCong rfl (certEqSymm (.var 3) .zero)
      (certEqStepPre rfl (certEqSymmApply (certAddZero (.var 0)))
        (certAddCongRight (.var 0) .zero (.var 3)))
  let p0Eq03 : CertRW [a1, a2, .eq (.var 0) (.add (.var 0) (.var 3))] :=
    let q1 : CertRW [.eq (.var 3) .zero, a1, a2, .eq (.var 0) (.add (.var 0) (.var 3))] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [a1, a2])
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) certLeAntisymm_p3z
    let q2 : CertRW [.neq (.var 3) .zero, a1, a2, .eq (.var 0) (.add (.var 0) (.var 3))] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pV3Sym
    certCut (.eq (.var 3) .zero) (noShadowSeq_triple rfl rfl rfl) q1 q2
  let p01 : CertRW [a1, a2, .eq (.var 0) (.var 1)] :=
    let q1 : CertRW [.eq (.var 0) (.add (.var 0) (.var 3)), a1, a2, .eq (.var 0) (.var 1)] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p0Eq03
    let q2 : CertRW [.neq (.var 0) (.add (.var 0) (.var 3)), a1, a2, .eq (.var 0) (.var 1)] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [a1])
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
        (certEqTrans (.var 0) (.add (.var 0) (.var 3)) (.var 1))
    certCut (.eq (.var 0) (.add (.var 0) (.var 3))) (noShadowSeq_triple rfl rfl rfl) q1 q2
  let pA20 : CertRW [a2, a1, .eq (.var 0) (.var 1)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) p01
  let pA2 : CertRW [substNNF 4 (.var 4) a2, a1, .eq (.var 0) (.var 1)] :=
    certCast (by simp [a2, substNNF, substTerm]) pA20
  let pAll4 : CertRW [dualNNF (leF 4 (.var 1) (.var 0)), a1, .eq (.var 0) (.var 1)] :=
    ⟨.allNum [a1, .eq (.var 0) (.var 1)] 4 a2 4 rfl
      (fun q hq => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> simp [a1, freeVarsNNF, termVars])
      (by simp [a2, freeVarsNNF]) pA2.1,
     by exact ⟨noShadowSeq_triple rfl rfl rfl, pA2.2⟩⟩
  let tail := NNFForm.or (dualNNF (leF 4 (.var 1) (.var 0))) (.eq (.var 0) (.var 1))
  let pOr2a : CertRW [tail, a1, .eq (.var 0) (.var 1)] :=
    certOrIntroLeft (dualNNF (leF 4 (.var 1) (.var 0))) (.eq (.var 0) (.var 1)) rfl rfl
      (noShadowSeq_pair rfl rfl) pAll4
  let pOr2b : CertRW [tail, tail, a1] :=
    certOrIntroRight (dualNNF (leF 4 (.var 1) (.var 0))) (.eq (.var 0) (.var 1)) rfl rfl
      (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) pOr2a)
  let pOr2 : CertRW [a1, tail] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_pair rfl rfl) pOr2b
  let pA1 : CertRW [substNNF 3 (.var 3) a1, tail] := certCast (by simp [a1, substNNF, substTerm]) pOr2
  let pAll3 : CertRW [dualNNF (leF 3 (.var 0) (.var 1)), tail] :=
    ⟨.allNum [tail] 3 a1 3 rfl
      (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; simp [tail, leF, dualNNF, freeVarsNNF, termVars])
      (by simp [a1, freeVarsNNF]) pA1.1,
     by exact ⟨noShadowSeq_pair rfl rfl, pA1.2⟩⟩
  certPackOr rfl rfl pAll3

private theorem certLeAntisymmCore_rwLen_lt : rwLen certLeAntisymmCore.1 < 1500000 := by
  unfold certLeAntisymmCore; dsimp only
  simp only [certPackOr_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certCut_rwLen,
    dualNNF, certWk_rwLen, certCast_rwLen, rwLen, strLen_All,
    seqWidth_one, seqWidth_two, seqWidth_three, groupWidth_two]
  have hp3z := certLeAntisymm_p3z_rwLen_lt
  have hv3s := certImpCong_rwLen_le rfl (certEqSymm (.var 3) .zero)
    (certEqStepPre rfl (certEqSymmApply (certAddZero (.var 0))) (certAddCongRight (.var 0) .zero (.var 3)))
  have hv3sy := certEqSymm_rwLen_le (.var 3) .zero
  have hv3p := certEqStepPre_rwLen_le_s (A := .neq .zero (.var 3)) rfl
    (certEqSymmApply (certAddZero (.var 0))) (certAddCongRight (.var 0) .zero (.var 3))
  have hs0 := certEqSymmApply_rwLen_le_s (certAddZero (.var 0))
  have haz0 := certAddZero_rwLen_le (.var 0)
  have hv3c := certAddCongRight_rwLen_le (.var 0) .zero (.var 3)
  have htr2 := certEqTrans_rwLen_le (.var 0) (.add (.var 0) (.var 3)) (.var 1)
  simp only [leF, dualNNF, nnfLen, termLen] at hv3s hv3sy hv3p hs0 haz0 hv3c htr2 ⊢
  omega

def certLeAntisymm : CertRW [leAntisymmForm] :=
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl certLeAntisymmCore)

theorem certLeAntisymm_rwLen_lt : rwLen certLeAntisymm.1 < 2 ^ 21 := by
  unfold certLeAntisymm
  dsimp only [leAntisymmForm]
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  have h := certLeAntisymmCore_rwLen_lt
  simp only [leF, dualNNF, nnfLen, termLen] at h ⊢
  omega

/-- **Order Law 5 (`certLeTotal`):**
    `⊢ ∀ v0 ∀ v1, (∃ v3, v0 + v3 = v1) ∨ (∃ v4, v1 + v4 = v0)` (by `certFormInd` on `v0`!). -/
def leTotalForm : NNFForm :=
  .all 0 (.all 1 (.or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0))))

private def certLeTotal_F : Form :=
  .or (.ex 3 (.eq (.add (.var 0) (.var 3)) (.var 1)))
      (.ex 4 (.eq (.add (.var 1) (.var 4)) (.var 0)))

private def certLeTotal_phiS : NNFForm :=
  .or (leF 3 (.succ (.var 0)) (.var 1)) (leF 4 (.var 1) (.succ (.var 0)))

private def certLeTotal_tBase :
    CertRW [dualNNF (substNNF 0 .zero (nnf certLeTotal_F .pos)),
            substNNF 0 .zero (nnf certLeTotal_F .pos)] :=
  certTautOr rfl rfl (certTautExEq 3 (.add .zero (.var 3)) (.var 1))
    (certTautExEq 4 (.add (.var 1) (.var 4)) .zero)

private theorem certLeTotal_tBase_rwLen_lt : rwLen certLeTotal_tBase.1 < 5000 := by
  unfold certLeTotal_tBase
  have h1 := certTautOr_rwLen_le rfl rfl (certTautExEq 3 (.add .zero (.var 3)) (.var 1))
    (certTautExEq 4 (.add (.var 1) (.var 4)) .zero)
  have h2 := certTautExEq_rwLen_le 3 (.add .zero (.var 3)) (.var 1)
  have h3 := certTautExEq_rwLen_le 4 (.add (.var 1) (.var 4)) .zero
  simp only [dualNNF, maxNumVarNNF, maxVarTerm, substTerm,
    show (1 == 3) = false from rfl, show (1 == 4) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at h1 h2 h3
  exact Nat.lt_of_le_of_lt h1 (by omega)

private def certLeTotal_tX :
    CertRW [dualNNF (nnf certLeTotal_F .pos), nnf certLeTotal_F .pos] :=
  certTautOr rfl rfl (certTautExEq 3 (.add (.var 0) (.var 3)) (.var 1))
    (certTautExEq 4 (.add (.var 1) (.var 4)) (.var 0))

private theorem certLeTotal_tX_rwLen_lt : rwLen certLeTotal_tX.1 < 5000 := by
  unfold certLeTotal_tX
  have h1 := certTautOr_rwLen_le rfl rfl (certTautExEq 3 (.add (.var 0) (.var 3)) (.var 1))
    (certTautExEq 4 (.add (.var 1) (.var 4)) (.var 0))
  have h2 := certTautExEq_rwLen_le 3 (.add (.var 0) (.var 3)) (.var 1)
  have h3 := certTautExEq_rwLen_le 4 (.add (.var 1) (.var 4)) (.var 0)
  simp only [dualNNF, maxNumVarNNF, maxVarTerm, substTerm,
    show (0 == 3) = false from rfl, show (1 == 3) = false from rfl,
    show (0 == 4) = false from rfl, show (1 == 4) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at h1 h2 h3
  exact Nat.lt_of_le_of_lt h1 (by omega)

private def certLeTotal_tS :
    CertRW [dualNNF (substNNF 0 (.succ (.var 0)) (nnf certLeTotal_F .pos)),
            substNNF 0 (.succ (.var 0)) (nnf certLeTotal_F .pos)] :=
  certTautOr rfl rfl (certTautExEq 3 (.add (.succ (.var 0)) (.var 3)) (.var 1))
    (certTautExEq 4 (.add (.var 1) (.var 4)) (.succ (.var 0)))

private theorem certLeTotal_tS_rwLen_lt : rwLen certLeTotal_tS.1 < 5000 := by
  unfold certLeTotal_tS
  have h1 := certTautOr_rwLen_le rfl rfl (certTautExEq 3 (.add (.succ (.var 0)) (.var 3)) (.var 1))
    (certTautExEq 4 (.add (.var 1) (.var 4)) (.succ (.var 0)))
  have h2 := certTautExEq_rwLen_le 3 (.add (.succ (.var 0)) (.var 3)) (.var 1)
  have h3 := certTautExEq_rwLen_le 4 (.add (.var 1) (.var 4)) (.succ (.var 0))
  simp only [dualNNF, maxNumVarNNF, maxVarTerm, substTerm,
    show (0 == 3) = false from rfl, show (1 == 3) = false from rfl,
    show (0 == 4) = false from rfl, show (1 == 4) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at h1 h2 h3
  exact Nat.lt_of_le_of_lt h1 (by omega)

private def certLeTotal_pBase : CertRW [substNNF 0 .zero (nnf certLeTotal_F .pos)] :=
  let pB0 : CertRW [.eq (.add .zero (.var 1)) (.var 1)] :=
    certCast (by simp [substTerm]) (certAllEqInst certAddZeroLeft (.var 1))
  let pBEx : CertRW [leF 3 .zero (.var 1)] :=
    ⟨.exNum [] 3 (.eq (.add .zero (.var 3)) (.var 1)) (.var 1) rfl
      (certCast (by simp [substNNF, substTerm]) pB0).1,
     by exact ⟨noShadowSeq_singleton rfl, (certCast (by simp [substNNF, substTerm]) pB0).2⟩⟩
  certOrIntroLeft (leF 3 .zero (.var 1)) (leF 4 (.var 1) .zero) rfl rfl noShadowSeq_nil pBEx

private theorem certLeTotal_pBase_rwLen_lt : rwLen certLeTotal_pBase.1 < 80000 := by
  unfold certLeTotal_pBase; dsimp only
  change @rwLen [.or (leF 3 .zero (.var 1)) (leF 4 (.var 1) .zero)] _ < 80000
  rw [certOrIntroLeft_rwLen]
  have hpb := Nat.lt_of_le_of_lt (certAllEqInst_rwLen_le_s certAddZeroLeft (.var 1))
    (Nat.add_lt_add_left certAddZeroLeft_rwLen_lt _)
  simp only [rwLen, strLen_Exists, certCast_rwLen, seqWidth_nil, seqWidth_one, groupWidth_two,
    substTerm, beq_self_eq_true, ↓reduceIte, leF, nnfLen, termLen] at hpb ⊢
  omega

private def certLeTotal_b2All : CertRW [dualNNF (leF 4 (.var 1) (.var 0)), certLeTotal_phiS] :=
  let b2Eq : CertRW [.neq (.add (.var 1) (.var 4)) (.var 0),
                     .eq (.add (.var 1) (.succ (.var 4))) (.succ (.var 0))] :=
    certEqStepPre rfl (certAddSuccS (.var 1) (.var 4)) (certSuccCong (.add (.var 1) (.var 4)) (.var 0))
  let b2Ex : CertRW [leF 4 (.var 1) (.succ (.var 0)), .neq (.add (.var 1) (.var 4)) (.var 0)] :=
    let q0 : CertRW [.eq (.add (.var 1) (.succ (.var 4))) (.succ (.var 0)), .neq (.add (.var 1) (.var 4)) (.var 0)] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) b2Eq
    let q : CertRW [substNNF 4 (.succ (.var 4)) (.eq (.add (.var 1) (.var 4)) (.succ (.var 0))), .neq (.add (.var 1) (.var 4)) (.var 0)] :=
      certCast (by simp [substNNF, substTerm]) q0
    ⟨.exNum [.neq (.add (.var 1) (.var 4)) (.var 0)] 4 (.eq (.add (.var 1) (.var 4)) (.succ (.var 0))) (.succ (.var 4)) rfl q.1,
     by exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩
  let b2Or : CertRW [.neq (.add (.var 1) (.var 4)) (.var 0), certLeTotal_phiS] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
      (certOrIntroRight (leF 3 (.succ (.var 0)) (.var 1)) (leF 4 (.var 1) (.succ (.var 0)))
        rfl rfl (noShadowSeq_singleton rfl) b2Ex)
  let q : CertRW [substNNF 4 (.var 4) (.neq (.add (.var 1) (.var 4)) (.var 0)), certLeTotal_phiS] :=
    certCast (by simp [substNNF, substTerm]) b2Or
  ⟨.allNum [certLeTotal_phiS] 4 (.neq (.add (.var 1) (.var 4)) (.var 0)) 4 rfl
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [certLeTotal_phiS, leF, freeVarsNNF, termVars])
    (by simp [freeVarsNNF]) q.1,
   by exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩

private theorem certLeTotal_b2All_rwLen_lt : rwLen certLeTotal_b2All.1 < 5000 := by
  unfold certLeTotal_b2All; dsimp only
  simp only [rwLen, strLen_All, strLen_Exists, certCast_rwLen, certWk_rwLen, certOrIntroRight_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have hb2 := certEqStepPre_rwLen_le_s (A := .neq (.add (.var 1) (.var 4)) (.var 0)) rfl
    (certAddSuccS (.var 1) (.var 4)) (certSuccCong (.add (.var 1) (.var 4)) (.var 0))
  have hb2a := certAddSuccS_rwLen_le (.var 1) (.var 4)
  have hb2c := certSuccCong_rwLen_le (.add (.var 1) (.var 4)) (.var 0)
  simp only [certLeTotal_phiS, leF, nnfLen, termLen] at hb2 hb2a hb2c ⊢
  omega

private def certLeTotal_c1a :
    CertRW [.neq (.var 3) .zero, .neq (.add (.var 0) (.var 3)) (.var 1), certLeTotal_phiS] :=
  let a3 : NNFForm := .neq (.add (.var 0) (.var 3)) (.var 1)
  let c1a_0 : CertRW [.neq (.var 3) .zero, .eq (.add (.var 0) (.var 3)) (.var 0)] :=
    certEqStepPost rfl (certAddCongRight (.var 0) (.var 3) .zero) (certAddZero (.var 0))
  let c1a_1 : CertRW [.neq (.var 3) .zero, a3, .eq (.var 1) (.var 0)] :=
    let q1 : CertRW [.eq (.add (.var 0) (.var 3)) (.var 0), .neq (.var 3) .zero, a3, .eq (.var 1) (.var 0)] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) c1a_0
    let h1s : CertRW [a3, .eq (.var 1) (.add (.var 0) (.var 3))] :=
      certEqSymm (.add (.var 0) (.var 3)) (.var 1)
    let q2 : CertRW [.neq (.add (.var 0) (.var 3)) (.var 0), .neq (.var 3) .zero, a3, .eq (.var 1) (.var 0)] :=
      let htr : CertRW [.neq (.var 1) (.add (.var 0) (.var 3)), .neq (.add (.var 0) (.var 3)) (.var 0), .eq (.var 1) (.var 0)] :=
        certEqTrans (.var 1) (.add (.var 0) (.var 3)) (.var 0)
      let p1w : CertRW [.eq (.var 1) (.add (.var 0) (.var 3)), a3, .neq (.add (.var 0) (.var 3)) (.var 0), .eq (.var 1) (.var 0)] :=
        certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) h1s
      let p2w : CertRW [.neq (.var 1) (.add (.var 0) (.var 3)), a3, .neq (.add (.var 0) (.var 3)) (.var 0), .eq (.var 1) (.var 0)] :=
        certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) htr
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
        (certCut (.eq (.var 1) (.add (.var 0) (.var 3))) (noShadowSeq_triple rfl rfl rfl) p1w p2w)
    certCut (.eq (.add (.var 0) (.var 3)) (.var 0)) (noShadowSeq_triple rfl rfl rfl) q1 q2
  let c1a_step : CertRW [.neq (.var 1) (.var 0), .eq (.add (.var 1) (.succ .zero)) (.succ (.var 0))] :=
    certEqStepPre rfl
      (certEqTransApply (certAddSuccS (.var 1) .zero) (certSuccCongApply (certAddZero (.var 1))))
      (certSuccCong (.var 1) (.var 0))
  let c1a_eq : CertRW [.neq (.var 3) .zero, a3, .eq (.add (.var 1) (.succ .zero)) (.succ (.var 0))] :=
    let q1 : CertRW [.eq (.var 1) (.var 0), .neq (.var 3) .zero, a3, .eq (.add (.var 1) (.succ .zero)) (.succ (.var 0))] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) c1a_1
    let q2 : CertRW [.neq (.var 1) (.var 0), .neq (.var 3) .zero, a3, .eq (.add (.var 1) (.succ .zero)) (.succ (.var 0))] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) c1a_step
    certCut (.eq (.var 1) (.var 0)) (noShadowSeq_triple rfl rfl rfl) q1 q2
  let c1a_ex : CertRW [leF 4 (.var 1) (.succ (.var 0)), .neq (.var 3) .zero, a3] :=
    let q0 : CertRW [.eq (.add (.var 1) (.succ .zero)) (.succ (.var 0)), .neq (.var 3) .zero, a3] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) c1a_eq
    let q : CertRW [substNNF 4 (.succ .zero) (.eq (.add (.var 1) (.var 4)) (.succ (.var 0))), .neq (.var 3) .zero, a3] :=
      certCast (by simp [substNNF, substTerm]) q0
    ⟨.exNum [.neq (.var 3) .zero, a3] 4 (.eq (.add (.var 1) (.var 4)) (.succ (.var 0))) (.succ .zero) rfl q.1,
     by exact ⟨noShadowSeq_triple rfl rfl rfl, q.2⟩⟩
  certWk (fun f hf => by simp [certLeTotal_phiS, a3] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
    (noShadowSeq_triple rfl rfl rfl)
    (certOrIntroRight (leF 3 (.succ (.var 0)) (.var 1)) (leF 4 (.var 1) (.succ (.var 0)))
      rfl rfl (noShadowSeq_pair rfl rfl) c1a_ex)

private theorem certLeTotal_c1a_rwLen_lt : rwLen certLeTotal_c1a.1 < 20000 := by
  unfold certLeTotal_c1a; dsimp only
  simp only [certWk_rwLen, certOrIntroRight_rwLen, certCast_rwLen, certCut_rwLen, dualNNF,
    rwLen, strLen_Exists, seqWidth_two, seqWidth_three, groupWidth_two]
  have hc1a0 := certEqStepPost_rwLen_le_s (A := .neq (.var 3) .zero) rfl
    (certAddCongRight (.var 0) (.var 3) .zero) (certAddZero (.var 0))
  have hc1a0c := certAddCongRight_rwLen_le (.var 0) (.var 3) .zero
  have hc1a0z := certAddZero_rwLen_le (.var 0)
  have h1s := certEqSymm_rwLen_le (.add (.var 0) (.var 3)) (.var 1)
  have htr1 := certEqTrans_rwLen_le (.var 1) (.add (.var 0) (.var 3)) (.var 0)
  have hc1as := certEqStepPre_rwLen_le_s (A := .neq (.var 1) (.var 0)) rfl
    (certEqTransApply (certAddSuccS (.var 1) .zero) (certSuccCongApply (certAddZero (.var 1))))
    (certSuccCong (.var 1) (.var 0))
  have hc1ast := certEqTransApply_rwLen_le (certAddSuccS (.var 1) .zero) (certSuccCongApply (certAddZero (.var 1)))
  have hc1asa := certAddSuccS_rwLen_le (.var 1) .zero
  have hc1asc := certSuccCongApply_rwLen_le (certAddZero (.var 1))
  have hc1asz := certAddZero_rwLen_le (.var 1)
  have hc1asc2 := certSuccCong_rwLen_le (.var 1) (.var 0)
  simp only [leF, nnfLen, termLen] at hc1a0 hc1a0c hc1a0z h1s htr1 hc1as hc1ast hc1asa hc1asc hc1asz hc1asc2 ⊢
  omega

private def certLeTotal_c1b :
    CertRW [dualNNF (.ex 5 (.eq (.var 3) (.succ (.var 5)))),
            .neq (.add (.var 0) (.var 3)) (.var 1), certLeTotal_phiS] :=
  let a3 : NNFForm := .neq (.add (.var 0) (.var 3)) (.var 1)
  let pASL : CertRW [.eq (.add (.succ (.var 0)) (.var 5)) (.succ (.add (.var 0) (.var 5)))] :=
    certCast (by simp [substTerm]) (certInst01Eq certAddSuccLeft (.var 0) (.var 5) (by simp [termVars]))
  let pSv05 : CertRW [.eq (.add (.succ (.var 0)) (.var 5)) (.add (.var 0) (.succ (.var 5)))] :=
    certEqTransApply pASL (certEqSymmApply (certAddSuccS (.var 0) (.var 5)))
  let c1b_0 : CertRW [.neq (.var 3) (.succ (.var 5)), .eq (.add (.succ (.var 0)) (.var 5)) (.add (.var 0) (.var 3))] :=
    certEqStepPre rfl pSv05
      (certImpCong rfl (certEqSymm (.var 3) (.succ (.var 5)))
        (certAddCongRight (.var 0) (.succ (.var 5)) (.var 3)))
  let c1b_eq : CertRW [.neq (.var 3) (.succ (.var 5)), a3, .eq (.add (.succ (.var 0)) (.var 5)) (.var 1)] :=
    let q1 : CertRW [.eq (.add (.succ (.var 0)) (.var 5)) (.add (.var 0) (.var 3)),
                     .neq (.var 3) (.succ (.var 5)), a3, .eq (.add (.succ (.var 0)) (.var 5)) (.var 1)] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) c1b_0
    let q2 : CertRW [.neq (.add (.succ (.var 0)) (.var 5)) (.add (.var 0) (.var 3)),
                     .neq (.var 3) (.succ (.var 5)), a3, .eq (.add (.succ (.var 0)) (.var 5)) (.var 1)] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [a3])
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
        (certEqTrans (.add (.succ (.var 0)) (.var 5)) (.add (.var 0) (.var 3)) (.var 1))
    certCut (.eq (.add (.succ (.var 0)) (.var 5)) (.add (.var 0) (.var 3)))
      (noShadowSeq_triple rfl rfl rfl) q1 q2
  let c1b_ex : CertRW [leF 3 (.succ (.var 0)) (.var 1), .neq (.var 3) (.succ (.var 5)), a3] :=
    let q0 : CertRW [.eq (.add (.succ (.var 0)) (.var 5)) (.var 1), .neq (.var 3) (.succ (.var 5)), a3] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) c1b_eq
    let q : CertRW [substNNF 3 (.var 5) (.eq (.add (.succ (.var 0)) (.var 3)) (.var 1)), .neq (.var 3) (.succ (.var 5)), a3] :=
      certCast (by simp [substNNF, substTerm]) q0
    ⟨.exNum [.neq (.var 3) (.succ (.var 5)), a3] 3 (.eq (.add (.succ (.var 0)) (.var 3)) (.var 1)) (.var 5) rfl q.1,
     by exact ⟨noShadowSeq_triple rfl rfl rfl, q.2⟩⟩
  let c1b_or : CertRW [.neq (.var 3) (.succ (.var 5)), a3, certLeTotal_phiS] :=
    certWk (fun f hf => by simp [certLeTotal_phiS] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl)
      (certOrIntroLeft (leF 3 (.succ (.var 0)) (.var 1)) (leF 4 (.var 1) (.succ (.var 0)))
        rfl rfl (noShadowSeq_pair rfl rfl) c1b_ex)
  let q : CertRW [substNNF 5 (.var 5) (.neq (.var 3) (.succ (.var 5))), a3, certLeTotal_phiS] :=
    certCast (by simp [substNNF, substTerm]) c1b_or
  ⟨.allNum [a3, certLeTotal_phiS] 5 (.neq (.var 3) (.succ (.var 5))) 5 rfl
    (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> simp [a3, certLeTotal_phiS, leF, freeVarsNNF, termVars])
    (by simp [freeVarsNNF]) q.1,
   by exact ⟨noShadowSeq_triple rfl rfl rfl, q.2⟩⟩

private theorem certLeTotal_c1b_rwLen_lt : rwLen certLeTotal_c1b.1 < 90000 := by
  unfold certLeTotal_c1b; dsimp only
  simp only [rwLen, strLen_All, strLen_Exists, certCast_rwLen, certWk_rwLen, certOrIntroLeft_rwLen,
    certCut_rwLen, dualNNF, seqWidth_two, seqWidth_three, groupWidth_two]
  let pASL : CertRW [.eq (.add (.succ (.var 0)) (.var 5)) (.succ (.add (.var 0) (.var 5)))] :=
    certCast (by simp [substTerm]) (certInst01Eq certAddSuccLeft (.var 0) (.var 5) (by simp [termVars]))
  have hc1b0 := certEqStepPre_rwLen_le_s (A := .neq (.var 3) (.succ (.var 5))) rfl
    (certEqTransApply pASL (certEqSymmApply (certAddSuccS (.var 0) (.var 5))))
    (certImpCong rfl (certEqSymm (.var 3) (.succ (.var 5)))
      (certAddCongRight (.var 0) (.succ (.var 5)) (.var 3)))
  have hpSv := certEqTransApply_rwLen_le pASL (certEqSymmApply (certAddSuccS (.var 0) (.var 5)))
  have hpASLc : rwLen pASL.1 = rwLen (certInst01Eq certAddSuccLeft (.var 0) (.var 5) (by simp [termVars])).1 :=
    certCast_rwLen _ _
  have hpASL := Nat.lt_of_le_of_lt (certInst01Eq_rwLen_le certAddSuccLeft (.var 0) (.var 5) (by simp [termVars]))
    (Nat.add_lt_add_left certAddSuccLeft_rwLen_lt _)
  rw [hpASLc] at hpSv
  dsimp only [pASL] at hc1b0 hpSv
  have hpASLs := certEqSymmApply_rwLen_le_s (certAddSuccS (.var 0) (.var 5))
  have hpASLa := certAddSuccS_rwLen_le (.var 0) (.var 5)
  have hc1bc := certImpCong_rwLen_le rfl (certEqSymm (.var 3) (.succ (.var 5)))
    (certAddCongRight (.var 0) (.succ (.var 5)) (.var 3))
  have hc1bsy := certEqSymm_rwLen_le (.var 3) (.succ (.var 5))
  have hc1bcr := certAddCongRight_rwLen_le (.var 0) (.succ (.var 5)) (.var 3)
  have htr2 := certEqTrans_rwLen_le (.add (.succ (.var 0)) (.var 5)) (.add (.var 0) (.var 3)) (.var 1)
  simp only [certLeTotal_phiS, leF, substTerm, maxNumVarNNF, maxVarTerm,
    show (0 == 1) = false from rfl, show (1 == 0) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at hc1b0 hpSv hpASL hpASLs hpASLa hc1bc hc1bsy hc1bcr htr2 ⊢
  omega

private def certLeTotal_b1All : CertRW [dualNNF (leF 3 (.var 0) (.var 1)), certLeTotal_phiS] :=
  let a3 : NNFForm := .neq (.add (.var 0) (.var 3)) (.var 1)
  let pZ1 : CertRW [.ex 5 (.eq (.var 3) (.succ (.var 5))), a3, certLeTotal_phiS] :=
    let q1 : CertRW [.eq (.var 3) .zero, .ex 5 (.eq (.var 3) (.succ (.var 5))), a3, certLeTotal_phiS] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) certZeroOrSuccAt3
    let q2 : CertRW [.neq (.var 3) .zero, .ex 5 (.eq (.var 3) (.succ (.var 5))), a3, certLeTotal_phiS] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [a3])
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) certLeTotal_c1a
    certCut (.eq (.var 3) .zero) (noShadowSeq_triple rfl rfl rfl) q1 q2
  let b1Body : CertRW [a3, certLeTotal_phiS] :=
    certCut (.ex 5 (.eq (.var 3) (.succ (.var 5)))) (noShadowSeq_pair rfl rfl) pZ1 certLeTotal_c1b
  let q : CertRW [substNNF 3 (.var 3) a3, certLeTotal_phiS] := certCast (by simp [a3, substNNF, substTerm]) b1Body
  ⟨.allNum [certLeTotal_phiS] 3 a3 3 rfl
    (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [certLeTotal_phiS, leF, freeVarsNNF, termVars])
    (by simp [a3, freeVarsNNF]) q.1,
   by exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩

private theorem certLeTotal_b1All_rwLen_lt : rwLen certLeTotal_b1All.1 < 190000 := by
  unfold certLeTotal_b1All; dsimp only
  simp only [rwLen, strLen_All, certCast_rwLen, certCut_rwLen, dualNNF, certWk_rwLen,
    seqWidth_one, seqWidth_two, seqWidth_three, groupWidth_two]
  have hzos := certZeroOrSuccAt3_rwLen_lt
  have hc1a := certLeTotal_c1a_rwLen_lt
  have hc1b := certLeTotal_c1b_rwLen_lt
  simp only [certLeTotal_phiS, leF, dualNNF, nnfLen, termLen] at hzos hc1a hc1b ⊢
  omega

private def certLeTotal_pStep :
    CertRW [dualNNF (nnf certLeTotal_F .pos), substNNF 0 (.succ (.var 0)) (nnf certLeTotal_F .pos)] :=
  certAndIntro rfl rfl (noShadowSeq_singleton rfl) certLeTotal_b1All certLeTotal_b2All

private theorem certLeTotal_pStep_rwLen_lt : rwLen certLeTotal_pStep.1 < 200000 := by
  have h := certAndIntro_rwLen rfl rfl (noShadowSeq_singleton rfl) certLeTotal_b1All certLeTotal_b2All
  have heq : rwLen certLeTotal_pStep.1 =
      rwLen (certAndIntro rfl rfl (noShadowSeq_singleton rfl) certLeTotal_b1All certLeTotal_b2All).1 := rfl
  rw [heq, h]
  have hb1 := certLeTotal_b1All_rwLen_lt
  have hb2 := certLeTotal_b2All_rwLen_lt
  simp only [seqWidth_one, seqWidth_two, certLeTotal_phiS, leF, dualNNF, nnfLen, termLen] at hb1 hb2 ⊢
  omega

private def certLeTotal_pAll0 :
    CertRW [.all 0 (.or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0)))] :=
  certFormInd 0 certLeTotal_F rfl (by simp [certLeTotal_F, allSetVars])
    (by simp [certLeTotal_F, nnf, freeSetVarsNNF])
    rfl rfl rfl rfl rfl
    (by simp [certLeTotal_F, formCompAll, formCompBody, nnf, dualNNF, substSetNNF])
    rfl certLeTotal_tBase certLeTotal_tX certLeTotal_tS certLeTotal_pBase certLeTotal_pStep

private theorem certLeTotal_pAll0_rwLen_lt : rwLen certLeTotal_pAll0.1 < 400000 := by
  unfold certLeTotal_pAll0
  refine Nat.lt_of_le_of_lt (certFormInd_rwLen_le 0 certLeTotal_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  have h1 := certLeTotal_tBase_rwLen_lt
  have h2 := certLeTotal_tX_rwLen_lt
  have h3 := certLeTotal_tS_rwLen_lt
  have h4 := certLeTotal_pBase_rwLen_lt
  have h5 := certLeTotal_pStep_rwLen_lt
  simp only [certLeTotal_F, nnf, dualNNF, substNNF, substTerm,
    show (1 == 0) = false from rfl, show (3 == 0) = false from rfl, show (4 == 0) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, asciiLen, nnfLen, termLen] at h1 h2 h3 h4 h5 ⊢
  omega

private def certLeTotal_pBody :
    CertRW [.or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0))] :=
  let tX' : CertRW [dualNNF (substNNF 0 (.var 0) (.or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0)))),
                    substNNF 0 (.var 0) (.or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0)))] :=
    certCast (by rw [substNNF_self]; rfl) certLeTotal_tX
  certCast (by rw [substNNF_self])
    (certAllNumInstWithTaut (.var 0) rfl (freeForTermNNF_self 0 _) tX' certLeTotal_pAll0)

private theorem certLeTotal_pBody_rwLen_lt : rwLen certLeTotal_pBody.1 < 450000 := by
  unfold certLeTotal_pBody; dsimp only
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen, certCast_rwLen]
  have h1 := certLeTotal_pAll0_rwLen_lt
  have h2 := certLeTotal_tX_rwLen_lt
  simp only [certLeTotal_F, leF, nnf, dualNNF, substNNF, substTerm,
    show (1 == 0) = false from rfl, show (3 == 0) = false from rfl, show (4 == 0) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at h1 h2 ⊢
  omega

def certLeTotal : CertRW [leTotalForm] :=
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl certLeTotal_pBody)

theorem certLeTotal_rwLen_lt : rwLen certLeTotal.1 < 2 ^ 19 := by
  unfold certLeTotal
  dsimp only [leTotalForm]
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  have h := certLeTotal_pBody_rwLen_lt
  simp only [leF, nnfLen, termLen] at h ⊢
  omega

/-- **Order Law 6 (`certAddLeAddLeft`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2, (v0 ≤ v1) → (v2 + v0 ≤ v2 + v1)`. -/
def addLeAddLeftForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.or (dualNNF (leF 3 (.var 0) (.var 1)))
                              (leF 4 (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))))))

def certAddLeAddLeft : CertRW [addLeAddLeftForm] :=
  let a3 : NNFForm := .neq (.add (.var 0) (.var 3)) (.var 1)
  let pEq : CertRW [a3, .eq (.add (.add (.var 2) (.var 0)) (.var 3)) (.add (.var 2) (.var 1))] :=
    certEqStepPre rfl (certAddAssocAt (.var 2) (.var 0) (.var 3))
      (certAddCongRight (.var 2) (.add (.var 0) (.var 3)) (.var 1))
  let pEx : CertRW [leF 4 (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1)), a3] :=
    let q0 : CertRW [.eq (.add (.add (.var 2) (.var 0)) (.var 3)) (.add (.var 2) (.var 1)), a3] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEq
    let q : CertRW [substNNF 4 (.var 3) (.eq (.add (.add (.var 2) (.var 0)) (.var 4)) (.add (.var 2) (.var 1))), a3] :=
      certCast (by simp [substNNF, substTerm]) q0
    ⟨.exNum [a3] 4 (.eq (.add (.add (.var 2) (.var 0)) (.var 4)) (.add (.var 2) (.var 1))) (.var 3) rfl q.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩
  let pAll3 : CertRW [dualNNF (leF 3 (.var 0) (.var 1)), leF 4 (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))] :=
    let q0 : CertRW [a3, leF 4 (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEx
    let q : CertRW [substNNF 3 (.var 3) a3, leF 4 (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))] :=
      certCast (by simp [a3, substNNF, substTerm]) q0
    ⟨.allNum [leF 4 (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))] 3 a3 3 rfl
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [leF, freeVarsNNF, termVars])
      (by simp [a3, freeVarsNNF]) q.1,
     by exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl (certPackOr rfl rfl pAll3)))

theorem certAddLeAddLeft_rwLen_lt : rwLen certAddLeAddLeft.1 < 2 ^ 17 := by
  unfold certAddLeAddLeft; dsimp only
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl _))).1 < 2 ^ 17
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  simp only [certPackOr_rwLen, certWk_rwLen, certCast_rwLen, rwLen, strLen_All, strLen_Exists,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have hp := certEqStepPre_rwLen_le_s (A := .neq (.add (.var 0) (.var 3)) (.var 1)) rfl
    (certAddAssocAt (.var 2) (.var 0) (.var 3))
    (certAddCongRight (.var 2) (.add (.var 0) (.var 3)) (.var 1))
  have ha := Nat.lt_of_le_of_lt (certAddAssocAt_rwLen_le (.var 2) (.var 0) (.var 3))
    (Nat.add_lt_add_left certAddAssoc_rwLen_lt _)
  have hc := certAddCongRight_rwLen_le (.var 2) (.add (.var 0) (.var 3)) (.var 1)
  simp only [leF, dualNNF, nnfLen, termLen] at hp ha hc ⊢
  omega

/-- **Order Law 7 (`certAddLeAddRight`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2, (v0 ≤ v1) → (v0 + v2 ≤ v1 + v2)`. -/
def addLeAddRightForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.or (dualNNF (leF 3 (.var 0) (.var 1)))
                              (leF 4 (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))))))

def certAddLeAddRight : CertRW [addLeAddRightForm] :=
  let a3 : NNFForm := .neq (.add (.var 0) (.var 3)) (.var 1)
  -- `(v0 + v2) + v3 = v0 + (v2 + v3) = v0 + (v3 + v2) = (v0 + v3) + v2`
  let pShuf : CertRW [.eq (.add (.add (.var 0) (.var 2)) (.var 3)) (.add (.add (.var 0) (.var 3)) (.var 2))] :=
    certEqTransApply (certAddAssocAt (.var 0) (.var 2) (.var 3))
      (certEqTransApply (certAddCongRightApply (.var 0) (certAddCommAt (.var 2) (.var 3)))
        (certEqSymmApply (certAddAssocAt (.var 0) (.var 3) (.var 2))))
  let pEq : CertRW [a3, .eq (.add (.add (.var 0) (.var 2)) (.var 3)) (.add (.var 1) (.var 2))] :=
    certEqStepPre rfl pShuf (certAddCongLeft (.add (.var 0) (.var 3)) (.var 1) (.var 2))
  let pEx : CertRW [leF 4 (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)), a3] :=
    let q0 : CertRW [.eq (.add (.add (.var 0) (.var 2)) (.var 3)) (.add (.var 1) (.var 2)), a3] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEq
    let q : CertRW [substNNF 4 (.var 3) (.eq (.add (.add (.var 0) (.var 2)) (.var 4)) (.add (.var 1) (.var 2))), a3] :=
      certCast (by simp [substNNF, substTerm]) q0
    ⟨.exNum [a3] 4 (.eq (.add (.add (.var 0) (.var 2)) (.var 4)) (.add (.var 1) (.var 2))) (.var 3) rfl q.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩
  let pAll3 : CertRW [dualNNF (leF 3 (.var 0) (.var 1)), leF 4 (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))] :=
    let q0 : CertRW [a3, leF 4 (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEx
    let q : CertRW [substNNF 3 (.var 3) a3, leF 4 (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))] :=
      certCast (by simp [a3, substNNF, substTerm]) q0
    ⟨.allNum [leF 4 (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))] 3 a3 3 rfl
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [leF, freeVarsNNF, termVars])
      (by simp [a3, freeVarsNNF]) q.1,
     by exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl (certPackOr rfl rfl pAll3)))

theorem certAddLeAddRight_rwLen_lt : rwLen certAddLeAddRight.1 < 2 ^ 19 := by
  unfold certAddLeAddRight; dsimp only
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl _))).1 < 2 ^ 19
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  simp only [certPackOr_rwLen, certWk_rwLen, certCast_rwLen, rwLen, strLen_All, strLen_Exists,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have hp := certEqStepPre_rwLen_le_s (A := .neq (.add (.var 0) (.var 3)) (.var 1)) rfl
    (certEqTransApply (certAddAssocAt (.var 0) (.var 2) (.var 3))
      (certEqTransApply (certAddCongRightApply (.var 0) (certAddCommAt (.var 2) (.var 3)))
        (certEqSymmApply (certAddAssocAt (.var 0) (.var 3) (.var 2)))))
    (certAddCongLeft (.add (.var 0) (.var 3)) (.var 1) (.var 2))
  have ht1 := certEqTransApply_rwLen_le (certAddAssocAt (.var 0) (.var 2) (.var 3))
    (certEqTransApply (certAddCongRightApply (.var 0) (certAddCommAt (.var 2) (.var 3)))
      (certEqSymmApply (certAddAssocAt (.var 0) (.var 3) (.var 2))))
  have ht2 := certEqTransApply_rwLen_le (certAddCongRightApply (.var 0) (certAddCommAt (.var 2) (.var 3)))
    (certEqSymmApply (certAddAssocAt (.var 0) (.var 3) (.var 2)))
  have ha1 := Nat.lt_of_le_of_lt (certAddAssocAt_rwLen_le (.var 0) (.var 2) (.var 3))
    (Nat.add_lt_add_left certAddAssoc_rwLen_lt _)
  have hcr := certAddCongRightApply_rwLen_le (.var 0) (certAddCommAt (.var 2) (.var 3))
  have hcm := Nat.lt_of_le_of_lt (certAddCommAt_rwLen_le (.var 2) (.var 3))
    (Nat.add_lt_add_left certAddComm_rwLen_lt _)
  have hs := certEqSymmApply_rwLen_le_s (certAddAssocAt (.var 0) (.var 3) (.var 2))
  have ha2 := Nat.lt_of_le_of_lt (certAddAssocAt_rwLen_le (.var 0) (.var 3) (.var 2))
    (Nat.add_lt_add_left certAddAssoc_rwLen_lt _)
  have hcl := certAddCongLeft_rwLen_le (.add (.var 0) (.var 3)) (.var 1) (.var 2)
  simp only [leF, dualNNF, nnfLen, termLen] at hp ht1 ht2 ha1 hcr hcm hs ha2 hcl ⊢
  omega

/-- **Order Law 8 (`certMulLeMulLeft`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2, (v0 ≤ v1) → (v2 * v0 ≤ v2 * v1)`. -/
def mulLeMulLeftForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.or (dualNNF (leF 3 (.var 0) (.var 1)))
                              (leF 4 (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1))))))

def certMulLeMulLeft : CertRW [mulLeMulLeftForm] :=
  let a3 : NNFForm := .neq (.add (.var 0) (.var 3)) (.var 1)
  let pEq : CertRW [a3, .eq (.add (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 3))) (.mul (.var 2) (.var 1))] :=
    certEqStepPre rfl (certEqSymmApply (certMulLeftDistribAt (.var 2) (.var 0) (.var 3)))
      (certMulCongRight (.var 2) (.add (.var 0) (.var 3)) (.var 1))
  let pEx : CertRW [leF 4 (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)), a3] :=
    let q0 : CertRW [.eq (.add (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 3))) (.mul (.var 2) (.var 1)), a3] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEq
    let q : CertRW [substNNF 4 (.mul (.var 2) (.var 3)) (.eq (.add (.mul (.var 2) (.var 0)) (.var 4)) (.mul (.var 2) (.var 1))), a3] :=
      certCast (by simp [substNNF, substTerm]) q0
    ⟨.exNum [a3] 4 (.eq (.add (.mul (.var 2) (.var 0)) (.var 4)) (.mul (.var 2) (.var 1))) (.mul (.var 2) (.var 3)) rfl q.1,
     by simp only [checkDomain]; exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩
  let pAll3 : CertRW [dualNNF (leF 3 (.var 0) (.var 1)), leF 4 (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1))] :=
    let q0 : CertRW [a3, leF 4 (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1))] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pEx
    let q : CertRW [substNNF 3 (.var 3) a3, leF 4 (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1))] :=
      certCast (by simp [a3, substNNF, substTerm]) q0
    ⟨.allNum [leF 4 (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1))] 3 a3 3 rfl
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [leF, freeVarsNNF, termVars])
      (by simp [a3, freeVarsNNF]) q.1,
     by exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl (certPackOr rfl rfl pAll3)))

theorem certMulLeMulLeft_rwLen_lt : rwLen certMulLeMulLeft.1 < 2 ^ 19 := by
  unfold certMulLeMulLeft; dsimp only
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl _))).1 < 2 ^ 19
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  simp only [certPackOr_rwLen, certWk_rwLen, certCast_rwLen, rwLen, strLen_All, strLen_Exists,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have hp := certEqStepPre_rwLen_le_s (A := .neq (.add (.var 0) (.var 3)) (.var 1)) rfl
    (certEqSymmApply (certMulLeftDistribAt (.var 2) (.var 0) (.var 3)))
    (certMulCongRight (.var 2) (.add (.var 0) (.var 3)) (.var 1))
  have hs := certEqSymmApply_rwLen_le_s (certMulLeftDistribAt (.var 2) (.var 0) (.var 3))
  have hd := Nat.lt_of_le_of_lt (certMulLeftDistribAt_rwLen_le (.var 2) (.var 0) (.var 3))
    (Nat.add_lt_add_left certMulLeftDistrib_rwLen_lt _)
  have hc := certMulCongRight_rwLen_le (.var 2) (.add (.var 0) (.var 3)) (.var 1)
  simp only [leF, dualNNF, nnfLen, termLen] at hp hs hd hc ⊢
  omega

/-! ## Part 3: Zero-Product (`certMulEqZero`) & Positive Multiplicative Cancellation (`certMulCancelPos`) -/

/-- **Zero-Product Law 9 (`certMulEqZero`):**
    `⊢ ∀ v0 ∀ v1, (v0 * v1 ≠ 0) ∨ (v0 = 0 ∨ v1 = 0)` (by `certFormInd` on `v1`!). -/
def mulEqZeroForm : NNFForm :=
  .all 0 (.all 1 (.or (.neq (.mul (.var 0) (.var 1)) .zero)
                      (.or (.eq (.var 0) .zero) (.eq (.var 1) .zero))))

private def certMulEqZero_F : Form :=
  .or (.neg (.eq (.mul (.var 0) (.var 1)) .zero))
      (.or (.eq (.var 0) .zero) (.eq (.var 1) .zero))

private def certMulEqZero_t0 :
    CertRW [dualNNF (substNNF 1 .zero (nnf certMulEqZero_F .pos)),
            substNNF 1 .zero (nnf certMulEqZero_F .pos)] :=
  certTautOr rfl rfl (certLitTaut (.neq (.mul (.var 0) .zero) .zero) rfl)
    (certTautOrLit (.eq (.var 0) .zero) (.eq .zero .zero) rfl rfl)

private theorem certMulEqZero_t0_rwLen_lt : rwLen certMulEqZero_t0.1 < 2000 := by
  unfold certMulEqZero_t0
  have h1 := certTautOr_rwLen_le rfl rfl (certLitTaut (.neq (.mul (.var 0) .zero) .zero) rfl)
    (certTautOrLit (.eq (.var 0) .zero) (.eq .zero .zero) rfl rfl)
  have h2 := certLitTaut_rwLen_le (.neq (.mul (.var 0) .zero) .zero) rfl
  have h3 := certTautOrLit_rwLen_le (.eq (.var 0) .zero) (.eq .zero .zero) rfl rfl
  simp only [dualNNF, nnfLen, termLen] at h1 h2 h3
  exact Nat.lt_of_le_of_lt h1 (by omega)

private def certMulEqZero_tX :
    CertRW [dualNNF (nnf certMulEqZero_F .pos), nnf certMulEqZero_F .pos] :=
  certTautOr rfl rfl (certLitTaut (.neq (.mul (.var 0) (.var 1)) .zero) rfl)
    (certTautOrLit (.eq (.var 0) .zero) (.eq (.var 1) .zero) rfl rfl)

private theorem certMulEqZero_tX_rwLen_lt : rwLen certMulEqZero_tX.1 < 2000 := by
  unfold certMulEqZero_tX
  have h1 := certTautOr_rwLen_le rfl rfl (certLitTaut (.neq (.mul (.var 0) (.var 1)) .zero) rfl)
    (certTautOrLit (.eq (.var 0) .zero) (.eq (.var 1) .zero) rfl rfl)
  have h2 := certLitTaut_rwLen_le (.neq (.mul (.var 0) (.var 1)) .zero) rfl
  have h3 := certTautOrLit_rwLen_le (.eq (.var 0) .zero) (.eq (.var 1) .zero) rfl rfl
  simp only [dualNNF, nnfLen, termLen] at h1 h2 h3
  exact Nat.lt_of_le_of_lt h1 (by omega)

private def certMulEqZero_tS :
    CertRW [dualNNF (substNNF 1 (.succ (.var 1)) (nnf certMulEqZero_F .pos)),
            substNNF 1 (.succ (.var 1)) (nnf certMulEqZero_F .pos)] :=
  certTautOr rfl rfl (certLitTaut (.neq (.mul (.var 0) (.succ (.var 1))) .zero) rfl)
    (certTautOrLit (.eq (.var 0) .zero) (.eq (.succ (.var 1)) .zero) rfl rfl)

private theorem certMulEqZero_tS_rwLen_lt : rwLen certMulEqZero_tS.1 < 2000 := by
  unfold certMulEqZero_tS
  have h1 := certTautOr_rwLen_le rfl rfl (certLitTaut (.neq (.mul (.var 0) (.succ (.var 1))) .zero) rfl)
    (certTautOrLit (.eq (.var 0) .zero) (.eq (.succ (.var 1)) .zero) rfl rfl)
  have h2 := certLitTaut_rwLen_le (.neq (.mul (.var 0) (.succ (.var 1))) .zero) rfl
  have h3 := certTautOrLit_rwLen_le (.eq (.var 0) .zero) (.eq (.succ (.var 1)) .zero) rfl rfl
  simp only [dualNNF, nnfLen, termLen] at h1 h2 h3
  exact Nat.lt_of_le_of_lt h1 (by omega)

private def certMulEqZero_pBase : CertRW [substNNF 1 .zero (nnf certMulEqZero_F .pos)] :=
  certOrIntroRight (.neq (.mul (.var 0) .zero) .zero) (.or (.eq (.var 0) .zero) (.eq .zero .zero))
    rfl rfl noShadowSeq_nil
    (certOrIntroRight (.eq (.var 0) .zero) (.eq .zero .zero) rfl rfl noShadowSeq_nil (certEqRefl .zero))

private theorem certMulEqZero_pBase_rwLen_lt : rwLen certMulEqZero_pBase.1 < 1000 := by
  unfold certMulEqZero_pBase
  change @rwLen [.or (.neq (.mul (.var 0) .zero) .zero) (.or (.eq (.var 0) .zero) (.eq .zero .zero))] _ < 1000
  rw [certOrIntroRight_rwLen, certOrIntroRight_rwLen]
  have h3 := certEqRefl_rwLen .zero
  simp only [seqWidth_nil, seqWidth_one, nnfLen, termLen] at h3 ⊢
  omega

private def certMulEqZero_pStep :
    CertRW [dualNNF (nnf certMulEqZero_F .pos), substNNF 1 (.succ (.var 1)) (nnf certMulEqZero_F .pos)] :=
  let pComm : CertRW [.eq (.add (.var 0) (.mul (.var 0) (.var 1))) (.mul (.var 0) (.succ (.var 1)))] :=
    certEqSymmApply (certEqTransApply (certMulSuccS (.var 0) (.var 1))
      (certAddCommAt (.mul (.var 0) (.var 1)) (.var 0)))
  let pToSum : CertRW [.neq (.mul (.var 0) (.succ (.var 1))) .zero,
                       .eq (.add (.var 0) (.mul (.var 0) (.var 1))) .zero] :=
    certEqStepPre rfl pComm (certLitTaut (.eq (.mul (.var 0) (.succ (.var 1))) .zero) rfl)
  let pToZero : CertRW [.neq (.mul (.var 0) (.succ (.var 1))) .zero, .eq (.var 0) .zero] :=
    certImpCutEq rfl rfl pToSum (certAddEqZeroLeftAt (.var 0) (.mul (.var 0) (.var 1)))
  let pOr1 : CertRW [.neq (.mul (.var 0) (.succ (.var 1))) .zero,
                     .or (.eq (.var 0) .zero) (.eq (.succ (.var 1)) .zero)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
      (certOrIntroLeft (.eq (.var 0) .zero) (.eq (.succ (.var 1)) .zero) rfl rfl
        (noShadowSeq_singleton rfl)
        (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pToZero))
  certWk (fun f hf => by simp at hf ⊢; exact Or.inr hf) (noShadowSeq_pair rfl rfl)
    (certPackOr rfl rfl pOr1)

private theorem certMulEqZero_pStep_rwLen_lt : rwLen certMulEqZero_pStep.1 < 350000 := by
  unfold certMulEqZero_pStep; dsimp only
  simp only [certWk_rwLen, certPackOr_rwLen, certOrIntroLeft_rwLen, seqWidth_one, seqWidth_two]
  have htz := certImpCutEq_rwLen_le rfl rfl
    (certEqStepPre rfl
      (certEqSymmApply (certEqTransApply (certMulSuccS (.var 0) (.var 1))
        (certAddCommAt (.mul (.var 0) (.var 1)) (.var 0))))
      (certLitTaut (.eq (.mul (.var 0) (.succ (.var 1))) .zero) rfl))
    (certAddEqZeroLeftAt (.var 0) (.mul (.var 0) (.var 1)))
  have hts := certEqStepPre_rwLen_le_s (A := .neq (.mul (.var 0) (.succ (.var 1))) .zero) rfl
    (certEqSymmApply (certEqTransApply (certMulSuccS (.var 0) (.var 1))
      (certAddCommAt (.mul (.var 0) (.var 1)) (.var 0))))
    (certLitTaut (.eq (.mul (.var 0) (.succ (.var 1))) .zero) rfl)
  have hlt := certLitTaut_rwLen_le (.eq (.mul (.var 0) (.succ (.var 1))) .zero) rfl
  have hts' := Nat.le_trans hts (Nat.add_le_add_left hlt _)
  have hcs := certEqSymmApply_rwLen_le_s
    (certEqTransApply (certMulSuccS (.var 0) (.var 1)) (certAddCommAt (.mul (.var 0) (.var 1)) (.var 0)))
  have hct := certEqTransApply_rwLen_le (certMulSuccS (.var 0) (.var 1))
    (certAddCommAt (.mul (.var 0) (.var 1)) (.var 0))
  have hms := certMulSuccS_rwLen_le (.var 0) (.var 1)
  have hcm := Nat.lt_of_le_of_lt (certAddCommAt_rwLen_le (.mul (.var 0) (.var 1)) (.var 0))
    (Nat.add_lt_add_left certAddComm_rwLen_lt _)
  have hazl := Nat.lt_of_le_of_lt (certAddEqZeroLeftAt_rwLen_le (.var 0) (.mul (.var 0) (.var 1)))
    (Nat.add_lt_add_left certAddEqZeroLeft_rwLen_lt _)
  simp only [dualNNF, nnfLen, termLen] at htz hts' hcs hct hms hcm hazl ⊢
  omega

private def certMulEqZero_pAll1 :
    CertRW [.all 1 (.or (.neq (.mul (.var 0) (.var 1)) .zero)
                        (.or (.eq (.var 0) .zero) (.eq (.var 1) .zero)))] :=
  certFormInd 1 certMulEqZero_F rfl (by simp [certMulEqZero_F, allSetVars])
    (by simp [certMulEqZero_F, nnf, Polarity.flip, freeSetVarsNNF])
    rfl rfl rfl rfl rfl
    (by simp [certMulEqZero_F, formCompAll, formCompBody, nnf, Polarity.flip, dualNNF, substSetNNF])
    rfl certMulEqZero_t0 certMulEqZero_tX certMulEqZero_tS certMulEqZero_pBase certMulEqZero_pStep

private theorem certMulEqZero_pAll1_rwLen_lt : rwLen certMulEqZero_pAll1.1 < 450000 := by
  unfold certMulEqZero_pAll1
  refine Nat.lt_of_le_of_lt (certFormInd_rwLen_le 1 certMulEqZero_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) ?_
  have h1 := certMulEqZero_t0_rwLen_lt
  have h2 := certMulEqZero_tX_rwLen_lt
  have h3 := certMulEqZero_tS_rwLen_lt
  have h4 := certMulEqZero_pBase_rwLen_lt
  have h5 := certMulEqZero_pStep_rwLen_lt
  simp only [certMulEqZero_F, nnf, Polarity.flip, dualNNF, substNNF, substTerm,
    show (0 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
    asciiLen, nnfLen, termLen] at h1 h2 h3 h4 h5 ⊢
  omega

def certMulEqZero : CertRW [mulEqZeroForm] :=
  certAllNumIntro 0 rfl certMulEqZero_pAll1

theorem certMulEqZero_rwLen_lt : rwLen certMulEqZero.1 < 2 ^ 19 := by
  unfold certMulEqZero
  dsimp only [mulEqZeroForm]
  rw [certAllNumIntro_rwLen]
  have h := certMulEqZero_pAll1_rwLen_lt
  simp only [nnfLen, termLen] at ⊢
  omega

/-- Capture-free instantiation of `certMulEqZero` at ANY terms `a, b`:
    `⊢ a * b ≠ 0, a = 0 ∨ b = 0`. -/
def certMulEqZeroAt (a b : Term) : CertRW [.neq (.mul a b) .zero, .or (.eq a .zero) (.eq b .zero)] :=
  let w := max 2 (max (maxVarTerm a) (maxVarTerm b)) + 1
  have h1w : 1 ∉ termVars (.var w) := by simp [termVars]; omega
  have hw1 : (w == 1) = false := beq_false_of_ne (by omega)
  have hsub_wb : substTerm w a b = b := substTerm_of_gt_maxVar_o (by omega)
  let body0 : NNFForm := .all 1 (.or (.neq (.mul (.var 0) (.var 1)) .zero) (.or (.eq (.var 0) .zero) (.eq (.var 1) .zero)))
  have hfree0 : freeForTermNNF 0 (.var w) body0 = true := by simp [body0, freeForTermNNF, h1w]
  let bodyW : NNFForm := .all 1 (.or (.neq (.mul (.var w) (.var 1)) .zero) (.or (.eq (.var w) .zero) (.eq (.var 1) .zero)))
  have hsub0 : substNNF 0 (.var w) body0 = bodyW := by simp [body0, bodyW, substNNF, substTerm]
  let eW := maxNumVarNNF bodyW + 1
  let tWSub : CertRW [dualNNF (substNNF 1 (.var eW) (.or (.neq (.mul (.var w) (.var 1)) .zero) (.or (.eq (.var w) .zero) (.eq (.var 1) .zero)))),
                      substNNF 1 (.var eW) (.or (.neq (.mul (.var w) (.var 1)) .zero) (.or (.eq (.var w) .zero) (.eq (.var 1) .zero)))] :=
    certTautOr rfl rfl
      (certLitTaut (.neq (.mul (substTerm 1 (.var eW) (.var w)) (.var eW)) .zero) rfl)
      (certTautOrLit (.eq (substTerm 1 (.var eW) (.var w)) .zero) (.eq (.var eW) .zero) rfl rfl)
  let t0 : CertRW [dualNNF (substNNF 0 (.var w) body0), substNNF 0 (.var w) body0] :=
    certCast (by rw [hsub0]) (certTautAll 1 _ rfl tWSub)
  let p1 : CertRW [bodyW] :=
    certCast (congrArg (· :: []) hsub0) (certAllNumInstWithTaut (.var w) rfl hfree0 t0 certMulEqZero)
  let phiWb : NNFForm := .or (.neq (.mul (.var w) b) .zero) (.or (.eq (.var w) .zero) (.eq b .zero))
  have hsub1 : substNNF 1 b (.or (.neq (.mul (.var w) (.var 1)) .zero) (.or (.eq (.var w) .zero) (.eq (.var 1) .zero))) = phiWb := by
    simp [phiWb, substNNF, substTerm, hw1]
  let t1 : CertRW [dualNNF (substNNF 1 b (.or (.neq (.mul (.var w) (.var 1)) .zero) (.or (.eq (.var w) .zero) (.eq (.var 1) .zero)))),
                   substNNF 1 b (.or (.neq (.mul (.var w) (.var 1)) .zero) (.or (.eq (.var w) .zero) (.eq (.var 1) .zero)))] :=
    certCast (by rw [hsub1])
      (certTautOr rfl rfl (certLitTaut (.neq (.mul (.var w) b) .zero) rfl)
        (certTautOrLit (.eq (.var w) .zero) (.eq b .zero) rfl rfl))
  let pWb : CertRW [phiWb] :=
    certCast (congrArg (· :: []) hsub1) (certAllNumInstWithTaut b rfl rfl t1 p1)
  let pAllW : CertRW [.all w phiWb] := certAllNumIntro w rfl pWb
  let phiAb : NNFForm := .or (.neq (.mul a b) .zero) (.or (.eq a .zero) (.eq b .zero))
  have hsubW : substNNF w a phiWb = phiAb := by simp [phiWb, phiAb, substNNF, substTerm, hsub_wb]
  let tW : CertRW [dualNNF (substNNF w a phiWb), substNNF w a phiWb] :=
    certCast (by rw [hsubW])
      (certTautOr rfl rfl (certLitTaut (.neq (.mul a b) .zero) rfl)
        (certTautOrLit (.eq a .zero) (.eq b .zero) rfl rfl))
  let pAb : CertRW [phiAb] :=
    certCast (congrArg (· :: []) hsubW) (certAllNumInstWithTaut a rfl rfl tW pAllW)
  certOrElimWithTaut rfl rfl noShadowSeq_nil
    (certLitTaut (.neq (.mul a b) .zero) rfl) (certTautOrLit (.eq a .zero) (.eq b .zero) rfl rfl) pAb

theorem certMulEqZeroAt_rwLen_le (a b : Term) :
    rwLen (certMulEqZeroAt a b).1 ≤
      7500 + 700 * termLen a + 700 * termLen b + rwLen certMulEqZero.1 := by
  unfold certMulEqZeroAt; dsimp only
  rw [certOrElimWithTaut_rwLen]
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  let w := max 2 (max (maxVarTerm a) (maxVarTerm b)) + 1
  have hw1 : (w == 1) = false := beq_false_of_ne (by omega)
  have hsub_wb : substTerm w a b = b := substTerm_of_gt_maxVar_o (by omega)
  have hma := maxVarTerm_le_termLen a
  have hmb := maxVarTerm_le_termLen b
  let bodyW : NNFForm := .all 1 (.or (.neq (.mul (.var w) (.var 1)) .zero) (.or (.eq (.var w) .zero) (.eq (.var 1) .zero)))
  let eW := maxNumVarNNF bodyW + 1
  have ht0 := certTautAll_rwLen_le 1 (.or (.neq (.mul (.var w) (.var 1)) .zero) (.or (.eq (.var w) .zero) (.eq (.var 1) .zero))) rfl
    (certTautOr rfl rfl
      (certLitTaut (.neq (.mul (substTerm 1 (.var eW) (.var w)) (.var eW)) .zero) rfl)
      (certTautOrLit (.eq (substTerm 1 (.var eW) (.var w)) .zero) (.eq (.var eW) .zero) rfl rfl))
  have ht0o := certTautOr_rwLen_le rfl rfl
    (certLitTaut (.neq (.mul (substTerm 1 (.var eW) (.var w)) (.var eW)) .zero) rfl)
    (certTautOrLit (.eq (substTerm 1 (.var eW) (.var w)) .zero) (.eq (.var eW) .zero) rfl rfl)
  have ht0' : rwLen (certTautAll 1 (.or (.neq (.mul (.var w) (.var 1)) .zero) (.or (.eq (.var w) .zero) (.eq (.var 1) .zero))) rfl
      (certTautOr rfl rfl
        (certLitTaut (.neq (.mul (substTerm 1 (.var eW) (.var w)) (.var eW)) .zero) rfl)
        (certTautOrLit (.eq (substTerm 1 (.var eW) (.var w)) .zero) (.eq (.var eW) .zero) rfl rfl))).1 ≤
      _ := Nat.le_trans ht0 (Nat.add_le_add_left ht0o _)
  have ht0a := certLitTaut_rwLen_le (.neq (.mul (substTerm 1 (.var eW) (.var w)) (.var eW)) .zero) rfl
  have ht0b := certTautOrLit_rwLen_le (.eq (substTerm 1 (.var eW) (.var w)) .zero) (.eq (.var eW) .zero) rfl rfl
  have ht1 := certTautOr_rwLen_le rfl rfl (certLitTaut (.neq (.mul (.var w) b) .zero) rfl)
    (certTautOrLit (.eq (.var w) .zero) (.eq b .zero) rfl rfl)
  have ht1a := certLitTaut_rwLen_le (.neq (.mul (.var w) b) .zero) rfl
  have ht1b := certTautOrLit_rwLen_le (.eq (.var w) .zero) (.eq b .zero) rfl rfl
  have htW := certTautOr_rwLen_le rfl rfl (certLitTaut (.neq (.mul a b) .zero) rfl)
    (certTautOrLit (.eq a .zero) (.eq b .zero) rfl rfl)
  have htWa := certLitTaut_rwLen_le (.neq (.mul a b) .zero) rfl
  have htWb := certTautOrLit_rwLen_le (.eq a .zero) (.eq b .zero) rfl rfl
  have heq_rw : @rwLen [.all 0 (.all 1 (.or (.neq (.mul (.var 0) (.var 1)) .zero) (.or (.eq (.var 0) .zero) (.eq (.var 1) .zero))))] certMulEqZero.1 =
      rwLen certMulEqZero.1 := rfl
  rw [heq_rw]
  dsimp only [eW, bodyW] at ht0' ht0a ht0b
  dsimp only [w] at ht0' ht0a ht0b ht1 ht1a ht1b htW htWa htWb hw1 hsub_wb
  simp only [substNNF, substTerm, dualNNF, hw1, hsub_wb, show (1 == 0) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, maxNumVarNNF, maxVarTerm,
    seqWidth_two, seqWidth_three, nnfLen, termLen] at ht0' ht0a ht0b ht1 ht1a ht1b htW htWa htWb ⊢
  omega

/-- Helper: one-sided multiplicative cancellation (`x + k = y ∧ z * x = z * y → z = 0 ∨ x = y`). -/
def certMulCancelOneSide (x y z : Term) (k : Nat)
    (hkx : k ∉ termVars x) (hky : k ∉ termVars y) (hkz : k ∉ termVars z) :
    CertRW [dualNNF (leF k x y), .or (.eq z .zero) (.or (.neq (.mul z x) (.mul z y)) (.eq x y))] :=
  let ak : NNFForm := .neq (.add x (.var k)) y
  let az : NNFForm := .neq (.mul z x) (.mul z y)
  let goal : NNFForm := .or (.eq z .zero) (.or az (.eq x y))
  -- From `x + k = y`: `z * x + z * k = z * (x + k) = z * y`
  let p1 : CertRW [ak, .eq (.add (.mul z x) (.mul z (.var k))) (.mul z y)] :=
    certEqStepPre rfl (certEqSymmApply (certMulLeftDistribAt z x (.var k)))
      (certMulCongRight z (.add x (.var k)) y)
  -- Combined with `z * x = z * y` (`az`): `z * x + z * k = z * x + 0`
  let p2a : CertRW [.neq (.mul z x) (.mul z y), .eq (.mul z y) (.add (.mul z x) .zero)] :=
    certEqStepPost rfl (certEqSymm (.mul z x) (.mul z y)) (certEqSymmApply (certAddZero (.mul z x)))
  let p2 : CertRW [ak, az, .eq (.add (.mul z x) (.mul z (.var k))) (.add (.mul z x) .zero)] :=
    let q1 : CertRW [.eq (.add (.mul z x) (.mul z (.var k))) (.mul z y), ak, az,
                     .eq (.add (.mul z x) (.mul z (.var k))) (.add (.mul z x) .zero)] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p1
    let p2tr : CertRW [.neq (.add (.mul z x) (.mul z (.var k))) (.mul z y), az,
                       .eq (.add (.mul z x) (.mul z (.var k))) (.add (.mul z x) .zero)] :=
      let q2a : CertRW [.eq (.mul z y) (.add (.mul z x) .zero), az,
                        .neq (.add (.mul z x) (.mul z (.var k))) (.mul z y),
                        .eq (.add (.mul z x) (.mul z (.var k))) (.add (.mul z x) .zero)] :=
        certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp [az])
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p2a
      let q2b : CertRW [.neq (.mul z y) (.add (.mul z x) .zero), az,
                        .neq (.add (.mul z x) (.mul z (.var k))) (.mul z y),
                        .eq (.add (.mul z x) (.mul z (.var k))) (.add (.mul z x) .zero)] :=
        certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
          (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))
          (certEqTrans (.add (.mul z x) (.mul z (.var k))) (.mul z y) (.add (.mul z x) .zero))
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl)
        (certCut (.eq (.mul z y) (.add (.mul z x) .zero)) (noShadowSeq_triple rfl rfl rfl) q2a q2b)
    let q2 : CertRW [.neq (.add (.mul z x) (.mul z (.var k))) (.mul z y), ak, az,
                     .eq (.add (.mul z x) (.mul z (.var k))) (.add (.mul z x) .zero)] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p2tr
    certCut (.eq (.add (.mul z x) (.mul z (.var k))) (.mul z y))
      (noShadowSeq_triple rfl rfl rfl) q1 q2
  -- Cancel `z * x` on left + apply `certMulEqZeroAt z v_k` → `z = 0 ∨ v_k = 0`
  let pToOr : CertRW [.neq (.add (.mul z x) (.mul z (.var k))) (.add (.mul z x) .zero),
                      .or (.eq z .zero) (.eq (.var k) .zero)] :=
    certImpCutEq rfl rfl
      (certAddCancelLeftAt (.mul z (.var k)) .zero (.mul z x))
      (certMulEqZeroAt z (.var k))
  let pZkOr : CertRW [ak, az, .or (.eq z .zero) (.eq (.var k) .zero)] :=
    let q1 : CertRW [.eq (.add (.mul z x) (.mul z (.var k))) (.add (.mul z x) .zero),
                     ak, az, .or (.eq z .zero) (.eq (.var k) .zero)] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) p2
    let q2 : CertRW [.neq (.add (.mul z x) (.mul z (.var k))) (.add (.mul z x) .zero),
                     ak, az, .or (.eq z .zero) (.eq (.var k) .zero)] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pToOr
    certCut (.eq (.add (.mul z x) (.mul z (.var k))) (.add (.mul z x) .zero))
      (noShadowSeq_triple rfl rfl rfl) q1 q2
  let pZkSplit : CertRW [.eq z .zero, .eq (.var k) .zero, ak, az] :=
    certOrElimWithTaut rfl rfl (noShadowSeq_pair rfl rfl)
      (certLitTaut (.eq z .zero) rfl) (certLitTaut (.eq (.var k) .zero) rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) pZkOr)
  -- From `v_k = 0` and `x + v_k = y`: `x = x + 0 = x + v_k = y`
  let pk0 : CertRW [.neq (.var k) .zero, .eq x (.add x (.var k))] :=
    certImpCong rfl (certEqSymm (.var k) .zero)
      (certEqStepPre rfl (certEqSymmApply (certAddZero x)) (certAddCongRight x .zero (.var k)))
  let pkToEq : CertRW [.neq (.var k) .zero, ak, .eq x y] :=
    let q1 : CertRW [.eq x (.add x (.var k)), .neq (.var k) .zero, ak, .eq x y] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pk0
    let q2 : CertRW [.neq x (.add x (.var k)), .neq (.var k) .zero, ak, .eq x y] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp [ak])
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) (certEqTrans x (.add x (.var k)) y)
    certCut (.eq x (.add x (.var k))) (noShadowSeq_triple rfl rfl rfl) q1 q2
  -- Cut `v_k = 0`
  let pFinal : CertRW [.eq z .zero, ak, az, .eq x y] :=
    let q1 : CertRW [.eq (.var k) .zero, .eq z .zero, ak, az, .eq x y] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pZkSplit
    let q2 : CertRW [.neq (.var k) .zero, .eq z .zero, ak, az, .eq x y] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) pkToEq
    certCut (.eq (.var k) .zero) (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) q1 q2
  -- Pack into `[ak, goal]`
  let pOr1 : CertRW [.or az (.eq x y), .eq z .zero, ak] :=
    let pFinalW : CertRW [az, .eq x y, .eq z .zero, ak] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pFinal
    let pA : CertRW [.or az (.eq x y), .eq x y, .eq z .zero, ak] :=
      certOrIntroLeft az (.eq x y) rfl rfl (noShadowSeq_triple rfl rfl rfl) pFinalW
    let pAW : CertRW [.eq x y, .or az (.eq x y), .eq z .zero, ak] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pA
    let pB : CertRW [.or az (.eq x y), .or az (.eq x y), .eq z .zero, ak] :=
      certOrIntroRight az (.eq x y) rfl rfl (noShadowSeq_triple rfl rfl rfl) pAW
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pB
  let pPack : CertRW [ak, goal] :=
    let pOr1W : CertRW [.eq z .zero, .or az (.eq x y), ak] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) pOr1
    let pA : CertRW [goal, .or az (.eq x y), ak] :=
      certOrIntroLeft (.eq z .zero) (.or az (.eq x y)) rfl rfl (noShadowSeq_pair rfl rfl) pOr1W
    let pAW : CertRW [.or az (.eq x y), goal, ak] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) pA
    let pB : CertRW [goal, goal, ak] :=
      certOrIntroRight (.eq z .zero) (.or az (.eq x y)) rfl rfl (noShadowSeq_pair rfl rfl) pAW
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_pair rfl rfl) pB
  -- Generalize `∀k`
  let pPackSub : CertRW [substNNF k (.var k) ak, goal] :=
    certCast (by rw [substNNF_self]) pPack
  have hk_goal : ∀ q ∈ [goal], k ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq
    simp [goal, az, freeVarsNNF, termVars, hkx, hky, hkz]
  ⟨.allNum [goal] k ak k (freeForTermNNF_self k ak) hk_goal (by simp [ak, freeVarsNNF]) pPackSub.1,
   by exact ⟨noShadowSeq_pair rfl rfl, pPackSub.2⟩⟩

theorem certMulCancelOneSide_rwLen_le (x y z : Term) (k : Nat)
    (hkx : k ∉ termVars x) (hky : k ∉ termVars y) (hkz : k ∉ termVars z) :
    rwLen (certMulCancelOneSide x y z k hkx hky hkz).1 ≤
      36000 + 3200 * k + 4000 * termLen x + 4000 * termLen y + 4500 * termLen z +
        rwLen certMulLeftDistrib.1 + rwLen certAddCancelLeft.1 + rwLen certMulEqZero.1 := by
  unfold certMulCancelOneSide; dsimp only
  simp only [certOrIntroLeft_rwLen, certOrIntroRight_rwLen, certOrElimWithTaut_rwLen,
    certCut_rwLen, dualNNF, certWk_rwLen, certCast_rwLen, rwLen, strLen_All,
    seqWidth_one, seqWidth_two, seqWidth_three, groupWidth_two]
  have hp1 := certEqStepPre_rwLen_le_s (A := .neq (.add x (.var k)) y) rfl
    (certEqSymmApply (certMulLeftDistribAt z x (.var k)))
    (certMulCongRight z (.add x (.var k)) y)
  have hp1s := certEqSymmApply_rwLen_le_s (certMulLeftDistribAt z x (.var k))
  have hp1d := certMulLeftDistribAt_rwLen_le z x (.var k)
  have hp1c := certMulCongRight_rwLen_le z (.add x (.var k)) y
  have hp2a := certEqStepPost_rwLen_le_s (A := .neq (.mul z x) (.mul z y)) rfl
    (certEqSymm (.mul z x) (.mul z y)) (certEqSymmApply (certAddZero (.mul z x)))
  have hp2sy := certEqSymm_rwLen_le (.mul z x) (.mul z y)
  have hp2s0 := certEqSymmApply_rwLen_le_s (certAddZero (.mul z x))
  have hp2z0 := certAddZero_rwLen_le (.mul z x)
  have htr1 := certEqTrans_rwLen_le (.add (.mul z x) (.mul z (.var k))) (.mul z y) (.add (.mul z x) .zero)
  have hpto := certImpCutEq_rwLen_le rfl rfl
    (certAddCancelLeftAt (.mul z (.var k)) .zero (.mul z x)) (certMulEqZeroAt z (.var k))
  have hcl := certAddCancelLeftAt_rwLen_le (.mul z (.var k)) .zero (.mul z x)
  have hmz := certMulEqZeroAt_rwLen_le z (.var k)
  have hlt1 := certLitTaut_rwLen_le (.eq z .zero) rfl
  have hlt2 := certLitTaut_rwLen_le (.eq (.var k) .zero) rfl
  have hpk0 := certImpCong_rwLen_le rfl (certEqSymm (.var k) .zero)
    (certEqStepPre rfl (certEqSymmApply (certAddZero x)) (certAddCongRight x .zero (.var k)))
  have hpksy := certEqSymm_rwLen_le (.var k) .zero
  have hpkp := certEqStepPre_rwLen_le_s (A := .neq .zero (.var k)) rfl
    (certEqSymmApply (certAddZero x)) (certAddCongRight x .zero (.var k))
  have hpks0 := certEqSymmApply_rwLen_le_s (certAddZero x)
  have hpkz0 := certAddZero_rwLen_le x
  have hpkc := certAddCongRight_rwLen_le x .zero (.var k)
  have htr2 := certEqTrans_rwLen_le x (.add x (.var k)) y
  have hseq4 : ∀ a b c d : NNFForm,
      seqWidth [a, b, c, d] = 5 + nnfLen a + nnfLen b + nnfLen c + nnfLen d := by
    intro a b c d; simp [seqWidth, groupWidth]; omega
  have hseq5 : ∀ a b c d e : NNFForm,
      seqWidth [a, b, c, d, e] = 6 + nnfLen a + nnfLen b + nnfLen c + nnfLen d + nnfLen e := by
    intro a b c d e; simp [seqWidth, groupWidth]; omega
  simp only [hseq4, hseq5, dualNNF, nnfLen, termLen] at hp1 hp1s hp1d hp1c hp2a hp2sy hp2s0 hp2z0 htr1 hpto hcl hmz hlt1 hlt2 hpk0 hpksy hpkp hpks0 hpkz0 hpkc htr2 ⊢
  omega

/-- Instantiate `certLeTotal` at `(v0, v1)`: `⊢ leF 3 v0 v1, leF 4 v1 v0`. -/
def certLeTotal01 : CertRW [leF 3 (.var 0) (.var 1), leF 4 (.var 1) (.var 0)] :=
  let phi : NNFForm := .or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0))
  let t1 : CertRW [dualNNF phi, phi] :=
    certTautOr rfl rfl (certTautExEq 3 (.add (.var 0) (.var 3)) (.var 1))
      (certTautExEq 4 (.add (.var 1) (.var 4)) (.var 0))
  let t0 : CertRW [dualNNF (.all 1 phi), .all 1 phi] :=
    certTautAll 1 phi rfl
      (certTautOr rfl rfl
        (certTautExEq 3 (.add (.var 0) (.var 3)) (.var 5))
        (certTautExEq 4 (.add (.var 5) (.var 4)) (.var 0)))
  let p1 : CertRW [.all 1 phi] :=
    certCast (by rw [substNNF_self])
      (certAllNumInstWithTaut (.var 0) rfl (freeForTermNNF_self 0 _)
        (certCast (by rw [substNNF_self]) t0) certLeTotal)
  let pOr : CertRW [phi] :=
    certCast (by rw [substNNF_self])
      (certAllNumInstWithTaut (.var 1) rfl (freeForTermNNF_self 1 _)
        (certCast (by rw [substNNF_self]) t1) p1)
  certOrElimWithTaut rfl rfl noShadowSeq_nil
    (certTautExEq 3 (.add (.var 0) (.var 3)) (.var 1))
    (certTautExEq 4 (.add (.var 1) (.var 4)) (.var 0)) pOr

theorem certLeTotal01_rwLen_lt : rwLen certLeTotal01.1 < 2 ^ 20 := by
  unfold certLeTotal01; dsimp only
  rw [certOrElimWithTaut_rwLen]
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen]
  let phi : NNFForm := .or (leF 3 (.var 0) (.var 1)) (leF 4 (.var 1) (.var 0))
  have ht0 := certTautAll_rwLen_le 1 phi rfl
    (certTautOr rfl rfl (certTautExEq 3 (.add (.var 0) (.var 3)) (.var 5))
      (certTautExEq 4 (.add (.var 5) (.var 4)) (.var 0)))
  have ht0o := certTautOr_rwLen_le rfl rfl (certTautExEq 3 (.add (.var 0) (.var 3)) (.var 5))
    (certTautExEq 4 (.add (.var 5) (.var 4)) (.var 0))
  have ht0' := Nat.le_trans ht0 (Nat.add_le_add_left ht0o _)
  have ht0a := certTautExEq_rwLen_le 3 (.add (.var 0) (.var 3)) (.var 5)
  have ht0b := certTautExEq_rwLen_le 4 (.add (.var 5) (.var 4)) (.var 0)
  have ht1 := certTautOr_rwLen_le rfl rfl (certTautExEq 3 (.add (.var 0) (.var 3)) (.var 1))
    (certTautExEq 4 (.add (.var 1) (.var 4)) (.var 0))
  have ht1a := certTautExEq_rwLen_le 3 (.add (.var 0) (.var 3)) (.var 1)
  have ht1b := certTautExEq_rwLen_le 4 (.add (.var 1) (.var 4)) (.var 0)
  have hlt := certLeTotal_rwLen_lt
  have heq_rw : @rwLen [.all 0 (.all 1 phi)] certLeTotal.1 = rwLen certLeTotal.1 := rfl
  rw [heq_rw]
  dsimp only [phi] at ht0' ht0a ht0b ht1 ht1a ht1b ⊢
  simp only [leF, dualNNF, substNNF, substTerm, maxNumVarNNF, maxVarTerm,
    show (0 == 1) = false from rfl, show (1 == 0) = false from rfl,
    show (0 == 3) = false from rfl, show (3 == 0) = false from rfl,
    show (0 == 4) = false from rfl, show (4 == 0) = false from rfl,
    show (1 == 3) = false from rfl, show (3 == 1) = false from rfl,
    show (1 == 4) = false from rfl, show (4 == 1) = false from rfl,
    show (5 == 3) = false from rfl, show (5 == 4) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
    seqWidth_two, seqWidth_three, nnfLen, termLen] at ht0' ht0a ht0b ht1 ht1a ht1b ⊢
  omega

/-- **Multiplicative Cancellation Law 10 (`certMulCancelPos`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2, (v2 = 0) ∨ ((v2 * v0 ≠ v2 * v1) ∨ (v0 = v1))`
    (using `certLeTotal` + `certMulLeftDistrib` + `certAddCancelLeft` + `certMulEqZero`!). -/
def mulCancelPosForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.or (.eq (.var 2) .zero)
                              (.or (.neq (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)))
                                   (.eq (.var 0) (.var 1))))))

private def certMulCancel_goal : NNFForm :=
  .or (.eq (.var 2) .zero)
    (.or (.neq (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1))) (.eq (.var 0) (.var 1)))

private def certMulCancel_c2 :
    CertRW [dualNNF (leF 4 (.var 1) (.var 0)), certMulCancel_goal] :=
  let c2raw : CertRW [dualNNF (leF 4 (.var 1) (.var 0)),
                      .or (.eq (.var 2) .zero) (.or (.neq (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 0))) (.eq (.var 1) (.var 0)))] :=
    certMulCancelOneSide (.var 1) (.var 0) (.var 2) 4 (by simp [termVars]) (by simp [termVars]) (by simp [termVars])
  let c2s1 : CertRW [.eq (.var 2) .zero,
                     .or (.neq (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 0))) (.eq (.var 1) (.var 0)),
                     dualNNF (leF 4 (.var 1) (.var 0))] :=
    certOrElimWithTaut rfl rfl (noShadowSeq_singleton rfl)
      (certLitTaut (.eq (.var 2) .zero) rfl)
      (certTautOrLit (.neq (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 0))) (.eq (.var 1) (.var 0)) rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) c2raw)
  let c2s2 : CertRW [.neq (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 0)),
                     .eq (.var 1) (.var 0), .eq (.var 2) .zero, dualNNF (leF 4 (.var 1) (.var 0))] :=
    certOrElimWithTaut rfl rfl (noShadowSeq_pair rfl rfl)
      (certLitTaut (.neq (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 0))) rfl)
      (certLitTaut (.eq (.var 1) (.var 0)) rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) c2s1)
  let c2f1 : CertRW [.neq (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)),
                     .eq (.var 1) (.var 0), .eq (.var 2) .zero, dualNNF (leF 4 (.var 1) (.var 0))] :=
    let q1 : CertRW [.eq (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 0)),
                     .neq (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)),
                     .eq (.var 1) (.var 0), .eq (.var 2) .zero, dualNNF (leF 4 (.var 1) (.var 0))] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)))
        (certEqSymm (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)))
    let q2 : CertRW [.neq (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 0)),
                     .neq (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)),
                     .eq (.var 1) (.var 0), .eq (.var 2) .zero, dualNNF (leF 4 (.var 1) (.var 0))] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) c2s2
    certCut (.eq (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 0)))
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) q1 q2
  let c2f2 : CertRW [.neq (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)),
                     .eq (.var 0) (.var 1), .eq (.var 2) .zero, dualNNF (leF 4 (.var 1) (.var 0))] :=
    let q1 : CertRW [.eq (.var 1) (.var 0),
                     .neq (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)),
                     .eq (.var 0) (.var 1), .eq (.var 2) .zero, dualNNF (leF 4 (.var 1) (.var 0))] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl))) c2f1
    let q2 : CertRW [.neq (.var 1) (.var 0),
                     .neq (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)),
                     .eq (.var 0) (.var 1), .eq (.var 2) .zero, dualNNF (leF 4 (.var 1) (.var 0))] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)))
        (certEqSymm (.var 1) (.var 0))
    certCut (.eq (.var 1) (.var 0))
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) q1 q2
  let az : NNFForm := .neq (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1))
  let c2or1 : CertRW [.or az (.eq (.var 0) (.var 1)), .eq (.var 2) .zero, dualNNF (leF 4 (.var 1) (.var 0))] :=
    let pA : CertRW [.or az (.eq (.var 0) (.var 1)), .eq (.var 0) (.var 1), .eq (.var 2) .zero, dualNNF (leF 4 (.var 1) (.var 0))] :=
      certOrIntroLeft az (.eq (.var 0) (.var 1)) rfl rfl (noShadowSeq_triple rfl rfl rfl) c2f2
    let pAW : CertRW [.eq (.var 0) (.var 1), .or az (.eq (.var 0) (.var 1)), .eq (.var 2) .zero, dualNNF (leF 4 (.var 1) (.var 0))] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
        (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pA
    let pB : CertRW [.or az (.eq (.var 0) (.var 1)), .or az (.eq (.var 0) (.var 1)), .eq (.var 2) .zero, dualNNF (leF 4 (.var 1) (.var 0))] :=
      certOrIntroRight az (.eq (.var 0) (.var 1)) rfl rfl (noShadowSeq_triple rfl rfl rfl) pAW
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pB
  let c2or1W : CertRW [.eq (.var 2) .zero, .or az (.eq (.var 0) (.var 1)), dualNNF (leF 4 (.var 1) (.var 0))] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) c2or1
  let pA : CertRW [certMulCancel_goal, .or az (.eq (.var 0) (.var 1)), dualNNF (leF 4 (.var 1) (.var 0))] :=
    certOrIntroLeft (.eq (.var 2) .zero) (.or az (.eq (.var 0) (.var 1))) rfl rfl (noShadowSeq_pair rfl rfl) c2or1W
  let pAW : CertRW [.or az (.eq (.var 0) (.var 1)), certMulCancel_goal, dualNNF (leF 4 (.var 1) (.var 0))] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pA
  let pB : CertRW [certMulCancel_goal, certMulCancel_goal, dualNNF (leF 4 (.var 1) (.var 0))] :=
    certOrIntroRight (.eq (.var 2) .zero) (.or az (.eq (.var 0) (.var 1))) rfl rfl (noShadowSeq_pair rfl rfl) pAW
  certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
    (noShadowSeq_pair rfl rfl) pB

private theorem certMulCancel_c2_rwLen_lt : rwLen certMulCancel_c2.1 < 2 ^ 21 := by
  unfold certMulCancel_c2; dsimp only [certMulCancel_goal]
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen,
    certOrElimWithTaut_rwLen, seqWidth_two, seqWidth_three]
  have hc2 := certMulCancelOneSide_rwLen_le (.var 1) (.var 0) (.var 2) 4 (by simp [termVars]) (by simp [termVars]) (by simp [termVars])
  have hmd := certMulLeftDistrib_rwLen_lt
  have hcl := certAddCancelLeft_rwLen_lt
  have hmz := certMulEqZero_rwLen_lt
  have ht1 := certLitTaut_rwLen_le (.eq (.var 2) .zero) rfl
  have ht2 := certTautOrLit_rwLen_le (.neq (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 0))) (.eq (.var 1) (.var 0)) rfl rfl
  have ht3 := certLitTaut_rwLen_le (.neq (.mul (.var 2) (.var 1)) (.mul (.var 2) (.var 0))) rfl
  have ht4 := certLitTaut_rwLen_le (.eq (.var 1) (.var 0)) rfl
  have hs1 := certEqSymm_rwLen_le (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1))
  have hs2 := certEqSymm_rwLen_le (.var 1) (.var 0)
  have hseq4 : ∀ a b c d : NNFForm,
      seqWidth [a, b, c, d] = 5 + nnfLen a + nnfLen b + nnfLen c + nnfLen d := by
    intro a b c d; simp [seqWidth, groupWidth]; omega
  have hseq5 : ∀ a b c d e : NNFForm,
      seqWidth [a, b, c, d, e] = 6 + nnfLen a + nnfLen b + nnfLen c + nnfLen d + nnfLen e := by
    intro a b c d e; simp [seqWidth, groupWidth]; omega
  simp only [hseq4, hseq5, leF, dualNNF, nnfLen, termLen] at hc2 ht1 ht2 ht3 ht4 hs1 hs2 ⊢
  omega

private def certMulCancel_pDone : CertRW [certMulCancel_goal] :=
  let c1 : CertRW [dualNNF (leF 3 (.var 0) (.var 1)), certMulCancel_goal] :=
    certMulCancelOneSide (.var 0) (.var 1) (.var 2) 3 (by simp [termVars]) (by simp [termVars]) (by simp [termVars])
  let pStep1 : CertRW [leF 4 (.var 1) (.var 0), certMulCancel_goal] :=
    let q1 : CertRW [leF 3 (.var 0) (.var 1), leF 4 (.var 1) (.var 0), certMulCancel_goal] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) certLeTotal01
    let q2 : CertRW [dualNNF (leF 3 (.var 0) (.var 1)), leF 4 (.var 1) (.var 0), certMulCancel_goal] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) c1
    certCut (leF 3 (.var 0) (.var 1)) (noShadowSeq_pair rfl rfl) q1 q2
  certCut (leF 4 (.var 1) (.var 0)) (noShadowSeq_singleton rfl) pStep1 certMulCancel_c2

private theorem certMulCancel_pDone_rwLen_lt : rwLen certMulCancel_pDone.1 < 2 ^ 22 + 2 ^ 21 := by
  unfold certMulCancel_pDone; dsimp only
  simp only [certCut_rwLen, certWk_rwLen, seqWidth_one, seqWidth_two]
  have hc1 := certMulCancelOneSide_rwLen_le (.var 0) (.var 1) (.var 2) 3 (by simp [termVars]) (by simp [termVars]) (by simp [termVars])
  have hc2 := certMulCancel_c2_rwLen_lt
  have hlt := certLeTotal01_rwLen_lt
  have hmd := certMulLeftDistrib_rwLen_lt
  have hcl := certAddCancelLeft_rwLen_lt
  have hmz := certMulEqZero_rwLen_lt
  simp only [certMulCancel_goal, leF, dualNNF, nnfLen, termLen] at hc1 hc2 hlt ⊢
  omega

def certMulCancelPos : CertRW [mulCancelPosForm] :=
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl certMulCancel_pDone))

theorem certMulCancelPos_rwLen_lt : rwLen certMulCancelPos.1 < 2 ^ 23 := by
  unfold certMulCancelPos
  dsimp only [mulCancelPosForm]
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  have h := certMulCancel_pDone_rwLen_lt
  simp only [certMulCancel_goal, nnfLen, termLen] at h ⊢
  omega

/-! ## Part 4: Binomial Square (`certBinomialSq`) & AM-GM Inequality (`certTwoMulLeSqSum`) -/

/-- Pure semiring identity: `⊢ (a + b) * (a + b) = (a * a + (a * b + a * b)) + b * b`
    for arbitrary terms `a, b`! -/
def certBinomialSqAt (a b : Term) :
    CertRW [.eq (.mul (.add a b) (.add a b))
                (.add (.add (.mul a a) (.add (.mul a b) (.mul a b))) (.mul b b))] :=
  -- `(a + b) * (a + b) = (a + b) * a + (a + b) * b`
  let p1 : CertRW [.eq (.mul (.add a b) (.add a b))
                       (.add (.mul (.add a b) a) (.mul (.add a b) b))] :=
    certMulLeftDistribAt (.add a b) a b
  -- `(a + b) * a = a * (a + b) = a * a + a * b`
  let pL : CertRW [.eq (.mul (.add a b) a) (.add (.mul a a) (.mul a b))] :=
    certEqTransApply (certMulCommAt (.add a b) a) (certMulLeftDistribAt a a b)
  -- `(a + b) * b = b * (a + b) = b * a + b * b = a * b + b * b`
  let pR : CertRW [.eq (.mul (.add a b) b) (.add (.mul a b) (.mul b b))] :=
    certEqTransApply (certMulCommAt (.add a b) b)
      (certEqTransApply (certMulLeftDistribAt b a b)
        (certAddCongLeftApply (certMulCommAt b a) (.mul b b)))
  let p2 : CertRW [.eq (.add (.mul (.add a b) a) (.mul (.add a b) b))
                       (.add (.add (.mul a a) (.mul a b)) (.add (.mul a b) (.mul b b)))] :=
    certEqTransApply (certAddCongLeftApply pL (.mul (.add a b) b))
      (certAddCongRightApply (.add (.mul a a) (.mul a b)) pR)
  -- Reassociate: `(a*a + a*b) + (a*b + b*b) = ((a*a + a*b) + a*b) + b*b = (a*a + (a*b + a*b)) + b*b`
  let p3 : CertRW [.eq (.add (.add (.mul a a) (.mul a b)) (.add (.mul a b) (.mul b b)))
                       (.add (.add (.mul a a) (.add (.mul a b) (.mul a b))) (.mul b b))] :=
    certEqTransApply (certEqSymmApply (certAddAssocAt (.add (.mul a a) (.mul a b)) (.mul a b) (.mul b b)))
      (certAddCongLeftApply (certAddAssocAt (.mul a a) (.mul a b) (.mul a b)) (.mul b b))
  certEqTransApply p1 (certEqTransApply p2 p3)

theorem certBinomialSqAt_rwLen_le (a b : Term) :
    rwLen (certBinomialSqAt a b).1 ≤
      50000 + 11000 * termLen a + 11000 * termLen b +
        3 * rwLen certMulLeftDistrib.1 + 3 * rwLen certMulComm.1 + 2 * rwLen certAddAssoc.1 := by
  unfold certBinomialSqAt; dsimp only
  let p1 := certMulLeftDistribAt (.add a b) a b
  let pL := certEqTransApply (certMulCommAt (.add a b) a) (certMulLeftDistribAt a a b)
  let pR := certEqTransApply (certMulCommAt (.add a b) b)
    (certEqTransApply (certMulLeftDistribAt b a b)
      (certAddCongLeftApply (certMulCommAt b a) (.mul b b)))
  let p2 := certEqTransApply (certAddCongLeftApply pL (.mul (.add a b) b))
    (certAddCongRightApply (.add (.mul a a) (.mul a b)) pR)
  let p3 := certEqTransApply (certEqSymmApply (certAddAssocAt (.add (.mul a a) (.mul a b)) (.mul a b) (.mul b b)))
    (certAddCongLeftApply (certAddAssocAt (.mul a a) (.mul a b) (.mul a b)) (.mul b b))
  have ht0 := certEqTransApply_rwLen_le p1 (certEqTransApply p2 p3)
  have ht1 := certEqTransApply_rwLen_le p2 p3
  have hp1 := certMulLeftDistribAt_rwLen_le (.add a b) a b
  have hp2 := certEqTransApply_rwLen_le (certAddCongLeftApply pL (.mul (.add a b) b))
    (certAddCongRightApply (.add (.mul a a) (.mul a b)) pR)
  have hp2l := certAddCongLeftApply_rwLen_le pL (.mul (.add a b) b)
  have hp2r := certAddCongRightApply_rwLen_le (.add (.mul a a) (.mul a b)) pR
  have hpL := certEqTransApply_rwLen_le (certMulCommAt (.add a b) a) (certMulLeftDistribAt a a b)
  have hpLc := certMulCommAt_rwLen_le (.add a b) a
  have hpLd := certMulLeftDistribAt_rwLen_le a a b
  have hpR1 := certEqTransApply_rwLen_le (certMulCommAt (.add a b) b)
    (certEqTransApply (certMulLeftDistribAt b a b) (certAddCongLeftApply (certMulCommAt b a) (.mul b b)))
  have hpR2 := certEqTransApply_rwLen_le (certMulLeftDistribAt b a b)
    (certAddCongLeftApply (certMulCommAt b a) (.mul b b))
  have hpRc1 := certMulCommAt_rwLen_le (.add a b) b
  have hpRd := certMulLeftDistribAt_rwLen_le b a b
  have hpRcl := certAddCongLeftApply_rwLen_le (certMulCommAt b a) (.mul b b)
  have hpRc2 := certMulCommAt_rwLen_le b a
  have hp3 := certEqTransApply_rwLen_le
    (certEqSymmApply (certAddAssocAt (.add (.mul a a) (.mul a b)) (.mul a b) (.mul b b)))
    (certAddCongLeftApply (certAddAssocAt (.mul a a) (.mul a b) (.mul a b)) (.mul b b))
  have hp3s := certEqSymmApply_rwLen_le_s (certAddAssocAt (.add (.mul a a) (.mul a b)) (.mul a b) (.mul b b))
  have hp3a1 := certAddAssocAt_rwLen_le (.add (.mul a a) (.mul a b)) (.mul a b) (.mul b b)
  have hp3cl := certAddCongLeftApply_rwLen_le (certAddAssocAt (.mul a a) (.mul a b) (.mul a b)) (.mul b b)
  have hp3a2 := certAddAssocAt_rwLen_le (.mul a a) (.mul a b) (.mul a b)
  refine Nat.le_trans ht0 ?_
  dsimp only [p1, pL, pR, p2, p3] at ht1 hp2 hp2l hp2r hp3 ⊢
  simp only [termLen] at ht1 hp1 hp2 hp2l hp2r hpL hpLc hpLd hpR1 hpR2 hpRc1 hpRd hpRcl hpRc2 hp3 hp3s hp3a1 hp3cl hp3a2 ⊢
  omega

/-- **Binomial Square Identity 11 (`certBinomialSq`):**
    `⊢ ∀ v0 ∀ v1, (v0 + v1) * (v0 + v1) = (v0 * v0 + (v0 * v1 + v0 * v1)) + v1 * v1`. -/
def binomialSqForm : NNFForm :=
  .all 0 (.all 1 (.eq (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
                      (.add (.add (.mul (.var 0) (.var 0)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
                            (.mul (.var 1) (.var 1)))))

def certBinomialSq : CertRW [binomialSqForm] :=
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certBinomialSqAt (.var 0) (.var 1)))

theorem certBinomialSq_rwLen_lt : rwLen certBinomialSq.1 < 2 ^ 22 := by
  unfold certBinomialSq
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl _)).1 < 2 ^ 22
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  have hb := certBinomialSqAt_rwLen_le (.var 0) (.var 1)
  have h1 := certMulLeftDistrib_rwLen_lt
  have h2 := certMulComm_rwLen_lt
  have h3 := certAddAssoc_rwLen_lt
  simp only [nnfLen, termLen] at hb ⊢
  omega

/-- Pure additive shuffle: `((A + B) + (A + B)) + C = A + ((A + (B + B)) + C)`. -/
def certSqShuffle (A B C : Term) :
    CertRW [.eq (.add (.add (.add A B) (.add A B)) C)
                (.add A (.add (.add A (.add B B)) C))] :=
  -- `(A + B) + (A + B) = A + (B + (A + B)) = A + ((B + A) + B) = A + ((A + B) + B) = A + (A + (B + B))`
  let s1 : CertRW [.eq (.add (.add A B) (.add A B)) (.add A (.add B (.add A B)))] :=
    certAddAssocAt A B (.add A B)
  let s2 : CertRW [.eq (.add A (.add B (.add A B))) (.add A (.add (.add B A) B))] :=
    certAddCongRightApply A (certEqSymmApply (certAddAssocAt B A B))
  let s3 : CertRW [.eq (.add A (.add (.add B A) B)) (.add A (.add (.add A B) B))] :=
    certAddCongRightApply A (certAddCongLeftApply (certAddCommAt B A) B)
  let s4 : CertRW [.eq (.add A (.add (.add A B) B)) (.add A (.add A (.add B B)))] :=
    certAddCongRightApply A (certAddAssocAt A B B)
  let s14 : CertRW [.eq (.add (.add A B) (.add A B)) (.add A (.add A (.add B B)))] :=
    certEqTransApply s1 (certEqTransApply s2 (certEqTransApply s3 s4))
  certEqTransApply (certAddCongLeftApply s14 C) (certAddAssocAt A (.add A (.add B B)) C)

theorem certSqShuffle_rwLen_le (A B C : Term) :
    rwLen (certSqShuffle A B C).1 ≤
      28000 + 6000 * termLen A + 6000 * termLen B + 3000 * termLen C +
        4 * rwLen certAddAssoc.1 + rwLen certAddComm.1 := by
  unfold certSqShuffle; dsimp only
  let s1 := certAddAssocAt A B (.add A B)
  let s2 := certAddCongRightApply A (certEqSymmApply (certAddAssocAt B A B))
  let s3 := certAddCongRightApply A (certAddCongLeftApply (certAddCommAt B A) B)
  let s4 := certAddCongRightApply A (certAddAssocAt A B B)
  let s14 := certEqTransApply s1 (certEqTransApply s2 (certEqTransApply s3 s4))
  have ht0 := certEqTransApply_rwLen_le (certAddCongLeftApply s14 C) (certAddAssocAt A (.add A (.add B B)) C)
  have hcl := certAddCongLeftApply_rwLen_le s14 C
  have ha4 := certAddAssocAt_rwLen_le A (.add A (.add B B)) C
  have ht1 := certEqTransApply_rwLen_le s1 (certEqTransApply s2 (certEqTransApply s3 s4))
  have ht2 := certEqTransApply_rwLen_le s2 (certEqTransApply s3 s4)
  have ht3 := certEqTransApply_rwLen_le s3 s4
  have hs1 := certAddAssocAt_rwLen_le A B (.add A B)
  have hs2 := certAddCongRightApply_rwLen_le A (certEqSymmApply (certAddAssocAt B A B))
  have hs2s := certEqSymmApply_rwLen_le_s (certAddAssocAt B A B)
  have hs2a := certAddAssocAt_rwLen_le B A B
  have hs3 := certAddCongRightApply_rwLen_le A (certAddCongLeftApply (certAddCommAt B A) B)
  have hs3l := certAddCongLeftApply_rwLen_le (certAddCommAt B A) B
  have hs3c := certAddCommAt_rwLen_le B A
  have hs4 := certAddCongRightApply_rwLen_le A (certAddAssocAt A B B)
  have hs4a := certAddAssocAt_rwLen_le A B B
  refine Nat.le_trans ht0 ?_
  dsimp only [s1, s2, s3, s4, s14] at hcl ht1 ht2 ht3 ⊢
  simp only [termLen] at hcl ha4 ht1 ht2 ht3 hs1 hs2 hs2s hs2a hs3 hs3l hs3c hs4 hs4a ⊢
  omega

/-- One-sided AM-GM witness: from `x + v_k = y`, derive
    `⊢ x + v_k ≠ y, (x * y + x * y) + v_k * v_k = x * x + y * y`! -/
def certTwoMulLeSqOneSideEq (x y : Term) (k : Nat) :
    CertRW [.neq (.add x (.var k)) y,
            .eq (.add (.add (.mul x y) (.mul x y)) (.mul (.var k) (.var k)))
                (.add (.mul x x) (.mul y y))] :=
  let A : NNFForm := .neq (.add x (.var k)) y
  let xd : Term := .add x (.var k)
  -- 1. `⊢ A, x * y = x * (x + v_k)`
  let h_xy : CertRW [A, .eq (.mul x y) (.mul x xd)] :=
    certImpCong rfl (certEqSymm xd y) (certMulCongRight x y xd)
  let h_2xy : CertRW [A, .eq (.add (.mul x y) (.mul x y)) (.add (.mul x xd) (.mul x xd))] :=
    certImpTrans rfl
      (certImpCong rfl h_xy (certAddCongLeft (.mul x y) (.mul x xd) (.mul x y)))
      (certImpCong rfl h_xy (certAddCongRight (.mul x xd) (.mul x y) (.mul x xd)))
  let h1 : CertRW [A, .eq (.add (.add (.mul x y) (.mul x y)) (.mul (.var k) (.var k)))
                          (.add (.add (.mul x xd) (.mul x xd)) (.mul (.var k) (.var k)))] :=
    certImpCong rfl h_2xy (certAddCongLeft (.add (.mul x y) (.mul x y)) (.add (.mul x xd) (.mul x xd)) (.mul (.var k) (.var k)))
  -- 2. Unconditional identity: `(x*(x+d) + x*(x+d)) + d*d = x*x + (x+d)*(x+d)`
  let p_d : CertRW [.eq (.mul x xd) (.add (.mul x x) (.mul x (.var k)))] :=
    certMulLeftDistribAt x x (.var k)
  let p_2d : CertRW [.eq (.add (.add (.mul x xd) (.mul x xd)) (.mul (.var k) (.var k)))
                         (.add (.add (.add (.mul x x) (.mul x (.var k)))
                                     (.add (.mul x x) (.mul x (.var k))))
                               (.mul (.var k) (.var k)))] :=
    certAddCongLeftApply
      (certEqTransApply (certAddCongLeftApply p_d (.mul x xd))
        (certAddCongRightApply (.add (.mul x x) (.mul x (.var k))) p_d))
      (.mul (.var k) (.var k))
  let p_sh : CertRW [.eq (.add (.add (.add (.mul x x) (.mul x (.var k)))
                                     (.add (.mul x x) (.mul x (.var k))))
                               (.mul (.var k) (.var k)))
                         (.add (.mul x x) (.add (.add (.mul x x) (.add (.mul x (.var k)) (.mul x (.var k))))
                                                (.mul (.var k) (.var k))))] :=
    certSqShuffle (.mul x x) (.mul x (.var k)) (.mul (.var k) (.var k))
  let p_bs : CertRW [.eq (.add (.mul x x) (.add (.add (.mul x x) (.add (.mul x (.var k)) (.mul x (.var k))))
                                                (.mul (.var k) (.var k))))
                         (.add (.mul x x) (.mul xd xd))] :=
    certAddCongRightApply (.mul x x) (certEqSymmApply (certBinomialSqAt x (.var k)))
  let h2 : CertRW [.eq (.add (.add (.mul x xd) (.mul x xd)) (.mul (.var k) (.var k)))
                       (.add (.mul x x) (.mul xd xd))] :=
    certEqTransApply p_2d (certEqTransApply p_sh p_bs)
  -- 3. `⊢ A, x*x + (x+d)*(x+d) = x*x + y*y`
  let h_sq : CertRW [A, .eq (.mul xd xd) (.mul y y)] :=
    certImpTrans rfl (certMulCongLeft xd y xd) (certMulCongRight y xd y)
  let h3 : CertRW [A, .eq (.add (.mul x x) (.mul xd xd)) (.add (.mul x x) (.mul y y))] :=
    certImpCong rfl h_sq (certAddCongRight (.mul x x) (.mul xd xd) (.mul y y))
  certImpTrans rfl (certEqStepPost rfl h1 h2) h3

theorem certTwoMulLeSqOneSideEq_rwLen_le (x y : Term) (k : Nat) :
    rwLen (certTwoMulLeSqOneSideEq x y k).1 ≤
      165000 + 35000 * k + 35000 * termLen x + 15000 * termLen y +
        5 * rwLen certMulLeftDistrib.1 + 3 * rwLen certMulComm.1 +
        6 * rwLen certAddAssoc.1 + rwLen certAddComm.1 := by
  unfold certTwoMulLeSqOneSideEq; dsimp only
  let A : NNFForm := .neq (.add x (.var k)) y
  let xd : Term := .add x (.var k)
  let h_xy := certImpCong (A := A) rfl (certEqSymm xd y) (certMulCongRight x y xd)
  let h_2xy := certImpTrans rfl
    (certImpCong rfl h_xy (certAddCongLeft (.mul x y) (.mul x xd) (.mul x y)))
    (certImpCong rfl h_xy (certAddCongRight (.mul x xd) (.mul x y) (.mul x xd)))
  let h1 := certImpCong rfl h_2xy (certAddCongLeft (.add (.mul x y) (.mul x y)) (.add (.mul x xd) (.mul x xd)) (.mul (.var k) (.var k)))
  let p_d := certMulLeftDistribAt x x (.var k)
  let p_2d := certAddCongLeftApply
    (certEqTransApply (certAddCongLeftApply p_d (.mul x xd))
      (certAddCongRightApply (.add (.mul x x) (.mul x (.var k))) p_d))
    (.mul (.var k) (.var k))
  let p_sh := certSqShuffle (.mul x x) (.mul x (.var k)) (.mul (.var k) (.var k))
  let p_bs := certAddCongRightApply (.mul x x) (certEqSymmApply (certBinomialSqAt x (.var k)))
  let h2 := certEqTransApply p_2d (certEqTransApply p_sh p_bs)
  let h_sq := certImpTrans (A := A) rfl (certMulCongLeft xd y xd) (certMulCongRight y xd y)
  let h3 := certImpCong rfl h_sq (certAddCongRight (.mul x x) (.mul xd xd) (.mul y y))
  have ht_all := certImpTrans_rwLen_le rfl (certEqStepPost rfl h1 h2) h3
  have h12 := certEqStepPost_rwLen_le_s rfl h1 h2
  have hh1 := certImpCong_rwLen_le rfl h_2xy (certAddCongLeft (.add (.mul x y) (.mul x y)) (.add (.mul x xd) (.mul x xd)) (.mul (.var k) (.var k)))
  have hh1c := certAddCongLeft_rwLen_le (.add (.mul x y) (.mul x y)) (.add (.mul x xd) (.mul x xd)) (.mul (.var k) (.var k))
  have hh2xy := certImpTrans_rwLen_le rfl
    (certImpCong rfl h_xy (certAddCongLeft (.mul x y) (.mul x xd) (.mul x y)))
    (certImpCong rfl h_xy (certAddCongRight (.mul x xd) (.mul x y) (.mul x xd)))
  have hh2l := certImpCong_rwLen_le rfl h_xy (certAddCongLeft (.mul x y) (.mul x xd) (.mul x y))
  have hh2lc := certAddCongLeft_rwLen_le (.mul x y) (.mul x xd) (.mul x y)
  have hh2r := certImpCong_rwLen_le rfl h_xy (certAddCongRight (.mul x xd) (.mul x y) (.mul x xd))
  have hh2rc := certAddCongRight_rwLen_le (.mul x xd) (.mul x y) (.mul x xd)
  have hhxy := certImpCong_rwLen_le rfl (certEqSymm xd y) (certMulCongRight x y xd)
  have hhxys := certEqSymm_rwLen_le xd y
  have hhxyc := certMulCongRight_rwLen_le x y xd
  have hh2 := certEqTransApply_rwLen_le p_2d (certEqTransApply p_sh p_bs)
  have hh2b := certEqTransApply_rwLen_le p_sh p_bs
  have hp2d := certAddCongLeftApply_rwLen_le
    (certEqTransApply (certAddCongLeftApply p_d (.mul x xd))
      (certAddCongRightApply (.add (.mul x x) (.mul x (.var k))) p_d))
    (.mul (.var k) (.var k))
  have hp2dt := certEqTransApply_rwLen_le (certAddCongLeftApply p_d (.mul x xd))
    (certAddCongRightApply (.add (.mul x x) (.mul x (.var k))) p_d)
  have hp2dl := certAddCongLeftApply_rwLen_le p_d (.mul x xd)
  have hp2dr := certAddCongRightApply_rwLen_le (.add (.mul x x) (.mul x (.var k))) p_d
  have hpd := certMulLeftDistribAt_rwLen_le x x (.var k)
  have hpsh := certSqShuffle_rwLen_le (.mul x x) (.mul x (.var k)) (.mul (.var k) (.var k))
  have hpbs := certAddCongRightApply_rwLen_le (.mul x x) (certEqSymmApply (certBinomialSqAt x (.var k)))
  have hpbss := certEqSymmApply_rwLen_le_s (certBinomialSqAt x (.var k))
  have hpbsb := certBinomialSqAt_rwLen_le x (.var k)
  have hh3 := certImpCong_rwLen_le rfl h_sq (certAddCongRight (.mul x x) (.mul xd xd) (.mul y y))
  have hh3c := certAddCongRight_rwLen_le (.mul x x) (.mul xd xd) (.mul y y)
  have hhsq := certImpTrans_rwLen_le (A := A) rfl (certMulCongLeft xd y xd) (certMulCongRight y xd y)
  have hhsql := certMulCongLeft_rwLen_le xd y xd
  have hhsqr := certMulCongRight_rwLen_le y xd y
  refine Nat.le_trans ht_all ?_
  dsimp only [h1, h2, h3, h_2xy, h_xy, h_sq, p_2d, p_d, p_sh, p_bs] at h12 hh1 hh2xy hh2l hh2r hh2 hh2b hp2d hp2dt hp2dl hp2dr hh3 ⊢
  simp only [A, xd, nnfLen, termLen] at h12 hh1 hh1c hh2xy hh2l hh2lc hh2r hh2rc hhxy hhxys hhxyc hh2 hh2b hp2d hp2dt hp2dl hp2dr hpd hpsh hpbs hpbss hpbsb hh3 hh3c hhsq hhsql hhsqr ⊢
  omega

/-- **AM-GM / Cauchy–Schwarz Inequality 12 (`certTwoMulLeSqSum`):**
    `⊢ ∀ v0 ∀ v1, ∃ v3, (v0 * v1 + v0 * v1) + v3 = v0 * v0 + v1 * v1`! -/
def twoMulLeSqSumForm : NNFForm :=
  .all 0 (.all 1 (leF 3 (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                        (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))

def certTwoMulLeSqSum : CertRW [twoMulLeSqSumForm] :=
  let goal : NNFForm := leF 3 (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
                              (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
  -- Case 1 (`v0 + v3 = v1`): witness `v3 * v3`!
  let c1eq := certTwoMulLeSqOneSideEq (.var 0) (.var 1) 3
  let c1ex : CertRW [goal, .neq (.add (.var 0) (.var 3)) (.var 1)] :=
    let q0 : CertRW [.eq (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 3) (.var 3)))
                         (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))),
                     .neq (.add (.var 0) (.var 3)) (.var 1)] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) c1eq
    let q : CertRW [substNNF 3 (.mul (.var 3) (.var 3))
      (.eq (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.var 3))
           (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))),
      .neq (.add (.var 0) (.var 3)) (.var 1)] :=
      certCast (by simp [substNNF, substTerm]) q0
    ⟨.exNum [.neq (.add (.var 0) (.var 3)) (.var 1)] 3
      (.eq (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.var 3))
           (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
      (.mul (.var 3) (.var 3)) rfl q.1,
     by exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩
  let c1 : CertRW [dualNNF (leF 3 (.var 0) (.var 1)), goal] :=
    let q0 : CertRW [.neq (.add (.var 0) (.var 3)) (.var 1), goal] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) c1ex
    let q : CertRW [substNNF 3 (.var 3) (.neq (.add (.var 0) (.var 3)) (.var 1)), goal] :=
      certCast (by simp [substNNF, substTerm]) q0
    ⟨.allNum [goal] 3 (.neq (.add (.var 0) (.var 3)) (.var 1)) 3 rfl
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [goal, leF, freeVarsNNF, termVars])
      (by simp [freeVarsNNF]) q.1,
     by exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩
  -- Case 2 (`v1 + v4 = v0`): witness `v4 * v4`, commuting `v0 * v1 = v1 * v0` and `v1^2 + v0^2 = v0^2 + v1^2`!
  let c2raw := certTwoMulLeSqOneSideEq (.var 1) (.var 0) 4
  let pFlipL : CertRW [.eq (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 4) (.var 4)))
                           (.add (.add (.mul (.var 1) (.var 0)) (.mul (.var 1) (.var 0))) (.mul (.var 4) (.var 4)))] :=
    certAddCongLeftApply
      (certEqTransApply (certAddCongLeftApply (certMulCommAt (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
        (certAddCongRightApply (.mul (.var 1) (.var 0)) (certMulCommAt (.var 0) (.var 1))))
      (.mul (.var 4) (.var 4))
  let pFlipR : CertRW [.eq (.add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
                           (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))] :=
    certAddCommAt (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))
  let c2eq : CertRW [.neq (.add (.var 1) (.var 4)) (.var 0),
                     .eq (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 4) (.var 4)))
                         (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))] :=
    certEqStepPost rfl (certEqStepPre rfl pFlipL c2raw) pFlipR
  let c2ex : CertRW [goal, .neq (.add (.var 1) (.var 4)) (.var 0)] :=
    let q0 : CertRW [.eq (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 4) (.var 4)))
                         (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))),
                     .neq (.add (.var 1) (.var 4)) (.var 0)] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) c2eq
    let q : CertRW [substNNF 3 (.mul (.var 4) (.var 4))
      (.eq (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.var 3))
           (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))),
      .neq (.add (.var 1) (.var 4)) (.var 0)] :=
      certCast (by simp [substNNF, substTerm]) q0
    ⟨.exNum [.neq (.add (.var 1) (.var 4)) (.var 0)] 3
      (.eq (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.var 3))
           (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
      (.mul (.var 4) (.var 4)) rfl q.1,
     by exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩
  let c2 : CertRW [dualNNF (leF 4 (.var 1) (.var 0)), goal] :=
    let q0 : CertRW [.neq (.add (.var 1) (.var 4)) (.var 0), goal] :=
      certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) c2ex
    let q : CertRW [substNNF 4 (.var 4) (.neq (.add (.var 1) (.var 4)) (.var 0)), goal] :=
      certCast (by simp [substNNF, substTerm]) q0
    ⟨.allNum [goal] 4 (.neq (.add (.var 1) (.var 4)) (.var 0)) 4 rfl
      (fun r hr => by simp only [List.mem_singleton] at hr; subst hr; simp [goal, leF, freeVarsNNF, termVars])
      (by simp [freeVarsNNF]) q.1,
     by exact ⟨noShadowSeq_pair rfl rfl, q.2⟩⟩
  -- Combine with `certLeTotal01`!
  let pStep1 : CertRW [leF 4 (.var 1) (.var 0), goal] :=
    let q1 : CertRW [leF 3 (.var 0) (.var 1), leF 4 (.var 1) (.var 0), goal] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) certLeTotal01
    let q2 : CertRW [dualNNF (leF 3 (.var 0) (.var 1)), leF 4 (.var 1) (.var 0), goal] :=
      certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) c1
    certCut (leF 3 (.var 0) (.var 1)) (noShadowSeq_pair rfl rfl) q1 q2
  let pDone : CertRW [goal] := certCut (leF 4 (.var 1) (.var 0)) (noShadowSeq_singleton rfl) pStep1 c2
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl pDone)

theorem certTwoMulLeSqSum_rwLen_lt : rwLen certTwoMulLeSqSum.1 < 2 ^ 24 := by
  unfold certTwoMulLeSqSum; dsimp only
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl _)).1 < 2 ^ 24
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  simp only [certCut_rwLen, certWk_rwLen, certCast_rwLen, rwLen, strLen_All, strLen_Exists,
    seqWidth_one, seqWidth_two, groupWidth_two]
  have hc1 := certTwoMulLeSqOneSideEq_rwLen_le (.var 0) (.var 1) 3
  have hc2 := certTwoMulLeSqOneSideEq_rwLen_le (.var 1) (.var 0) 4
  have hlt := certLeTotal01_rwLen_lt
  have hmd := certMulLeftDistrib_rwLen_lt
  have hmc := certMulComm_rwLen_lt
  have haa := certAddAssoc_rwLen_lt
  have hac := certAddComm_rwLen_lt
  let pFlipL := certAddCongLeftApply
    (certEqTransApply (certAddCongLeftApply (certMulCommAt (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (certAddCongRightApply (.mul (.var 1) (.var 0)) (certMulCommAt (.var 0) (.var 1))))
    (.mul (.var 4) (.var 4))
  let pFlipR := certAddCommAt (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))
  have hpost := certEqStepPost_rwLen_le_s (A := .neq (.add (.var 1) (.var 4)) (.var 0)) rfl
    (certEqStepPre rfl pFlipL (certTwoMulLeSqOneSideEq (.var 1) (.var 0) 4)) pFlipR
  have hpre := certEqStepPre_rwLen_le_s (A := .neq (.add (.var 1) (.var 4)) (.var 0)) rfl
    pFlipL (certTwoMulLeSqOneSideEq (.var 1) (.var 0) 4)
  have hfl := certAddCongLeftApply_rwLen_le
    (certEqTransApply (certAddCongLeftApply (certMulCommAt (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (certAddCongRightApply (.mul (.var 1) (.var 0)) (certMulCommAt (.var 0) (.var 1))))
    (.mul (.var 4) (.var 4))
  have hflt := certEqTransApply_rwLen_le
    (certAddCongLeftApply (certMulCommAt (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
    (certAddCongRightApply (.mul (.var 1) (.var 0)) (certMulCommAt (.var 0) (.var 1)))
  have hfl1 := certAddCongLeftApply_rwLen_le (certMulCommAt (.var 0) (.var 1)) (.mul (.var 0) (.var 1))
  have hfl2 := certAddCongRightApply_rwLen_le (.mul (.var 1) (.var 0)) (certMulCommAt (.var 0) (.var 1))
  have hfmc := certMulCommAt_rwLen_le (.var 0) (.var 1)
  have hfr := certAddCommAt_rwLen_le (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0))
  dsimp only [pFlipL, pFlipR] at hpost hpre
  simp only [leF, nnfLen, termLen] at hc1 hc2 hpost hpre hfl hflt hfl1 hfl2 hfmc hfr ⊢
  have heq_lt : @rwLen [.ex 3 (.eq (.add (.var 0) (.var 3)) (.var 1)),
                        .ex 4 (.eq (.add (.var 1) (.var 4)) (.var 0))] certLeTotal01.1 =
      rwLen certLeTotal01.1 := rfl
  rw [heq_lt]
  omega

/-! ## Part 5: Conjoined 12-Law Order, Cancellation & AM-GM Certificate (`certPAOrderFull`) -/

/-- Conjunction of all 12 universal Peano order, cancellation, zero-product, binomial-square,
    and AM-GM laws! -/
def paOrderFullForm : NNFForm :=
  .and leReflForm
    (.and leZeroForm
      (.and leTransForm
        (.and leAntisymmForm
          (.and leTotalForm
            (.and addLeAddLeftForm
              (.and addLeAddRightForm
                (.and mulLeMulLeftForm
                  (.and mulEqZeroForm
                    (.and mulCancelPosForm
                      (.and binomialSqForm twoMulLeSqSumForm))))))))))

theorem certPAOrderFull_noShadowing :
    noShadowingNNF [] [] paOrderFullForm = true := rfl

private theorem certAndNil_rwLen_lt_o {φ ψ : NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (p : CertRW [φ]) (q : CertRW [ψ]) {bp bq bl : Nat}
    (hp : rwLen p.1 < bp) (hq : rwLen q.1 < bq) (hl : nnfLen (.and φ ψ) < bl) :
    rwLen (certAndIntro hφ hψ noShadowSeq_nil p q).1 < 20 + 2 * bl + bp + bq := by
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  omega

/-- **Literal `checkDomain`-Certified `TargetCalculus.RWProof` Conjoining ALL 12 Universal
    Peano Order, Multiplicative Cancellation, Zero-Product, Binomial-Square & AM-GM Laws!** -/
def certPAOrderFull : CertRW [paOrderFullForm] :=
  certAndIntro rfl rfl noShadowSeq_nil certLeRefl
    (certAndIntro rfl rfl noShadowSeq_nil certLeZero
      (certAndIntro rfl rfl noShadowSeq_nil certLeTrans
        (certAndIntro rfl rfl noShadowSeq_nil certLeAntisymm
          (certAndIntro rfl rfl noShadowSeq_nil certLeTotal
            (certAndIntro rfl rfl noShadowSeq_nil certAddLeAddLeft
              (certAndIntro rfl rfl noShadowSeq_nil certAddLeAddRight
                (certAndIntro rfl rfl noShadowSeq_nil certMulLeMulLeft
                  (certAndIntro rfl rfl noShadowSeq_nil certMulEqZero
                    (certAndIntro rfl rfl noShadowSeq_nil certMulCancelPos
                      (certAndIntro rfl rfl noShadowSeq_nil certBinomialSq certTwoMulLeSqSum))))))))))

theorem certPAOrderFull_checkDomain : checkDomain certPAOrderFull.1 :=
  certPAOrderFull.2

/-- **Proved Explicit Upper Bound:** `rwLen certPAOrderFull.1 < 2 ^ 26`! -/
theorem certPAOrderFull_rwLen_bound : rwLen certPAOrderFull.1 < 2 ^ 26 := by
  have h10 := certAndNil_rwLen_lt_o rfl rfl certBinomialSq certTwoMulLeSqSum
    certBinomialSq_rwLen_lt certTwoMulLeSqSum_rwLen_lt (bl := 3000) (by decide)
  have h9 := certAndNil_rwLen_lt_o rfl rfl certMulCancelPos _
    certMulCancelPos_rwLen_lt h10 (bl := 3000) (by decide)
  have h8 := certAndNil_rwLen_lt_o rfl rfl certMulEqZero _
    certMulEqZero_rwLen_lt h9 (bl := 3000) (by decide)
  have h7 := certAndNil_rwLen_lt_o rfl rfl certMulLeMulLeft _
    certMulLeMulLeft_rwLen_lt h8 (bl := 3000) (by decide)
  have h6 := certAndNil_rwLen_lt_o rfl rfl certAddLeAddRight _
    certAddLeAddRight_rwLen_lt h7 (bl := 3000) (by decide)
  have h5 := certAndNil_rwLen_lt_o rfl rfl certAddLeAddLeft _
    certAddLeAddLeft_rwLen_lt h6 (bl := 3000) (by decide)
  have h4 := certAndNil_rwLen_lt_o rfl rfl certLeTotal _
    certLeTotal_rwLen_lt h5 (bl := 3000) (by decide)
  have h3 := certAndNil_rwLen_lt_o rfl rfl certLeAntisymm _
    certLeAntisymm_rwLen_lt h4 (bl := 3000) (by decide)
  have h2 := certAndNil_rwLen_lt_o rfl rfl certLeTrans _
    certLeTrans_rwLen_lt h3 (bl := 3000) (by decide)
  have h1 := certAndNil_rwLen_lt_o rfl rfl certLeZero _
    certLeZero_rwLen_lt h2 (bl := 3000) (by decide)
  have h0 := certAndNil_rwLen_lt_o rfl rfl certLeRefl _
    certLeRefl_rwLen_lt h1 (bl := 3000) (by decide)
  exact Nat.lt_trans h0 (by decide)

/-- Standard-model soundness of `certPAOrderFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certPAOrderFull_sound (env : Env) :
    holdsNNF env paOrderFullForm := by
  have h := rwProof_sound_sequent certPAOrderFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Extract all 12 standard `Nat` order, cancellation, zero-product, binomial-square, and AM-GM
    theorems directly from the kernel-checked `TargetCalculus.RWProof` term `certPAOrderFull`! -/
theorem certPAOrderFull_extract_laws (env : Env) :
    (∀ x : Nat, ∃ k : Nat, x + k = x) ∧
    (∀ x : Nat, ∃ k : Nat, 0 + k = x) ∧
    (∀ x y z : Nat, (∃ k, x + k = y) → (∃ k, y + k = z) → ∃ k, x + k = z) ∧
    (∀ x y : Nat, (∃ k, x + k = y) → (∃ k, y + k = x) → x = y) ∧
    (∀ x y : Nat, (∃ k, x + k = y) ∨ (∃ k, y + k = x)) ∧
    (∀ x y z : Nat, (∃ k, x + k = y) → ∃ k, (z + x) + k = z + y) ∧
    (∀ x y z : Nat, (∃ k, x + k = y) → ∃ k, (x + z) + k = y + z) ∧
    (∀ x y z : Nat, (∃ k, x + k = y) → ∃ k, z * x + k = z * y) ∧
    (∀ x y : Nat, x * y = 0 → x = 0 ∨ y = 0) ∧
    (∀ x y z : Nat, z ≠ 0 → z * x = z * y → x = y) ∧
    (∀ x y : Nat, (x + y) * (x + y) = (x * x + (x * y + x * y)) + y * y) ∧
    (∀ x y : Nat, ∃ k : Nat, (x * y + x * y) + k = x * x + y * y) := by
  have h := certPAOrderFull_sound env
  simp only [paOrderFullForm, leReflForm, leZeroForm, leTransForm, leAntisymmForm, leTotalForm,
    addLeAddLeftForm, addLeAddRightForm, mulLeMulLeftForm, mulEqZeroForm, mulCancelPosForm,
    binomialSqForm, twoMulLeSqSumForm, leF, dualNNF, holdsNNF, evalTerm, envUpdateNum, updateNum,
    ↓reduceIte,
    show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide,
    show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 5 by decide, show (1 : Nat) ≠ 2 by decide,
    show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 4 by decide,
    show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 5 by decide] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨h1, h2, ?_, ?_, h5, ?_, ?_, ?_, ?_, ?_, h11, h12⟩
  · intro x y z ⟨k1, hk1⟩ ⟨k2, hk2⟩
    rcases h3 x y z with hne1 | hne2 | hok
    · exact False.elim (hne1 k1 hk1)
    · exact False.elim (hne2 k2 hk2)
    · exact hok
  · intro x y ⟨k1, hk1⟩ ⟨k2, hk2⟩
    rcases h4 x y with hne1 | hne2 | hok
    · exact False.elim (hne1 k1 hk1)
    · exact False.elim (hne2 k2 hk2)
    · exact hok
  · intro x y z ⟨k1, hk1⟩
    rcases h6 x y z with hne | hok
    · exact False.elim (hne k1 hk1)
    · exact hok
  · intro x y z ⟨k1, hk1⟩
    rcases h7 x y z with hne | hok
    · exact False.elim (hne k1 hk1)
    · exact hok
  · intro x y z ⟨k1, hk1⟩
    rcases h8 x y z with hne | hok
    · exact False.elim (hne k1 hk1)
    · exact hok
  · intro x y heq
    rcases h9 x y with hne | hok
    · exact False.elim (hne heq)
    · exact hok
  · intro x y z hz heq
    rcases h10 x y z with hz0 | hne | hok
    · exact False.elim (hz hz0)
    · exact False.elim (hne heq)
    · exact hok

end ProtocolC.PAOrderAndInequalityLawsRW
