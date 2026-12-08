import ProtocolC.TargetCalculus
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.Phase19DistinctnessAndPAAxiomsRW

/-!
# Protocol C (`PC-PA-RING-RW`): Complete Peano Commutative Semiring & Cancellation Library in Literal `TargetCalculus.RWProof`

Pure-`Init` Lean 4 (`v4.30.0-rc2`, zero Mathlib, `100%` kernel-checked and computable).

Extends `ProtocolC.Phase19DistinctnessAndPAAxiomsRW` (`certPAArithCore6`) with **10 new actual,
literal, `checkDomain`-certified `TargetCalculus.RWProof` terms** (`CertRW`) completing the full
Peano commutative semiring and additive cancellation library:

1. `certMulSuccLeft`:     `∀ v0 ∀ v1, S(v0) * v1 = v0 * v1 + v1`
2. `certMulComm`:         `∀ v0 ∀ v1, v0 * v1 = v1 * v0`
3. `certMulOneRight`:     `∀ v0, v0 * S(0) = v0`
4. `certMulOneLeft`:      `∀ v0, S(0) * v0 = v0`
5. `certMulLeftDistrib`:  `∀ v0 ∀ v1 ∀ v2, v0 * (v1 + v2) = v0 * v1 + v0 * v2`
6. `certMulRightDistrib`: `∀ v0 ∀ v1 ∀ v2, (v0 + v1) * v2 = v0 * v2 + v1 * v2`
7. `certMulAssoc`:        `∀ v0 ∀ v1 ∀ v2, (v0 * v1) * v2 = v0 * (v1 * v2)`
8. `certAddCancelRight`:  `∀ v0 ∀ v1 ∀ v2, (v0 + v2 ≠ v1 + v2) ∨ (v0 = v1)`
9. `certAddCancelLeft`:   `∀ v0 ∀ v1 ∀ v2, (v2 + v0 ≠ v2 + v1) ∨ (v0 = v1)`
10. `certAddEqZeroLeft`:  `∀ v0 ∀ v1, (v0 + v1 ≠ 0) ∨ (v0 = 0)`

All 16 universal PA laws (`certPAArithCore6` + 10 semiring/cancellation laws) are conjoined into
`certPASemiringFull : CertRW [paSemiringFullForm]`, with kernel-proved `noShadowingNNF`,
`checkDomain`, semantic soundness (`evalNNF`), `Nat` law extraction, and proved explicit upper
bound `rwLen certPASemiringFull.1 < 2 ^ 26` (zero `F-COST-01`/`F-COST-02` proxy gap).
-/

namespace ProtocolC.PASemiringLawsRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW

/-! ## Part 1: Closed-Form Tautologies, Local `rwLen` Bounds & Multi-Var Instantiators -/

private theorem strLen_All : "All".length = 3 := rfl
private theorem strLen_Exists : "Exists".length = 6 := rfl
private theorem strLen_CA : "CA".length = 2 := rfl
private theorem strLen_addsucc : "addsucc".length = 7 := rfl
private theorem strLen_mulsucc : "mulsucc".length = 7 := rfl
private theorem strLen_succinj : "succinj".length = 7 := rfl

private theorem substTerm_of_gt_maxVar_s {x : Nat} {s t : Term} (h : maxVarTerm t < x) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hmem => by have := termVars_le_maxVarTerm hmem; omega)

/-- Closed-form tautology for a disjunction `a ∨ b` from tautologies for `a` and `b`. -/
def certTautOr {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [dualNNF a, a]) (pb : CertRW [dualNNF b, b]) :
    CertRW [dualNNF (.or a b), .or a b] :=
  have hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let paSw : CertRW [a, dualNNF a] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair ha (noShadowing_dual ha)) pa
  let q1 : CertRW [.or a b, dualNNF a] :=
    certOrIntroLeft a b ha hb (noShadowSeq_singleton (noShadowing_dual ha)) paSw
  let q1' : CertRW [dualNNF a, .or a b] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair (noShadowing_dual ha) hOr) q1
  let pbSw : CertRW [b, dualNNF b] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair hb (noShadowing_dual hb)) pb
  let q2 : CertRW [.or a b, dualNNF b] :=
    certOrIntroRight a b ha hb (noShadowSeq_singleton (noShadowing_dual hb)) pbSw
  let q2' : CertRW [dualNNF b, .or a b] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm)
      (noShadowSeq_pair (noShadowing_dual hb) hOr) q2
  certAndIntro (noShadowing_dual ha) (noShadowing_dual hb) (noShadowSeq_singleton hOr) q1' q2'

theorem certTautOr_rwLen_le {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [dualNNF a, a]) (pb : CertRW [dualNNF b, b]) :
    rwLen (certTautOr ha hb pa pb).1 ≤
      60 + 8 * nnfLen a + 8 * nnfLen b + 8 * nnfLen (dualNNF a) + 8 * nnfLen (dualNNF b) +
        rwLen pa.1 + rwLen pb.1 := by
  unfold certTautOr
  dsimp only
  simp only [dualNNF, certAndIntro_rwLen, certWk_rwLen, certOrIntroLeft_rwLen,
    certOrIntroRight_rwLen, seqWidth_one, seqWidth_two, nnfLen]
  omega

/-- Closed-form tautology for a disjunction of two literals `a ∨ b`. -/
def certTautOrLit (a b : NNFForm) (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true) :
    CertRW [dualNNF (.or a b), .or a b] :=
  have hnsa : noShadowingNNF [] [] a = true := by cases a <;> simp [isLiteralNNF] at ha <;> rfl
  have hnsb : noShadowingNNF [] [] b = true := by cases b <;> simp [isLiteralNNF] at hb <;> rfl
  certTautOr hnsa hnsb (certLitTaut a ha) (certLitTaut b hb)

theorem certTautOrLit_rwLen_le (a b : NNFForm)
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true) :
    rwLen (certTautOrLit a b ha hb).1 ≤ 110 + 20 * nnfLen a + 20 * nnfLen b := by
  unfold certTautOrLit
  refine Nat.le_trans (certTautOr_rwLen_le _ _ _ _) ?_
  have h1 := certLitTaut_rwLen_le a ha
  have h2 := certLitTaut_rwLen_le b hb
  have hd1 := nnfLen_dualNNF_lit_le ha
  have hd2 := nnfLen_dualNNF_lit_le hb
  omega

/-- Closed-form tautology for `∀y φ` from a supplied tautology at the fresh eigenvariable
    `e := maxNumVarNNF (.all y φ) + 1`. -/
def certTautAll (y : Nat) (φ : NNFForm) (hns : noShadowingNNF [] [] (.all y φ) = true)
    (tSub : CertRW [dualNNF (substNNF y (.var (maxNumVarNNF (.all y φ) + 1)) φ),
                    substNNF y (.var (maxNumVarNNF (.all y φ) + 1)) φ]) :
    CertRW [dualNNF (.all y φ), .all y φ] :=
  let e := maxNumVarNNF (.all y φ) + 1
  have hlt : maxNumVarNNF φ < e := by simp only [e, maxNumVarNNF]; omega
  have hns_body : noShadowingNNF [] [] φ = true := by
    simp only [noShadowingNNF, Bool.and_eq_true] at hns
    exact noShadowingNNF_mono (fun _ h => by cases h) (fun _ h => by cases h) hns.2
  have hns_sub : noShadowingNNF [] [] (substNNF y (.var e) φ) = true := by
    rw [noShadowingNNF_substNNF]; exact hns_body
  have hns_ex : noShadowingNNF [] [] (.ex y (dualNNF φ)) = true := noShadowing_dual hns
  let t1 : CertRW [substNNF y (.var e) (dualNNF φ), substNNF y (.var e) φ] :=
    certCast (by rw [substNNF_dualNNF]) tSub
  have hfree_d : freeForTermNNF y (.var e) (dualNNF φ) = true :=
    freeForTermNNF_var_of_gt_maxNumVar (by rw [maxNumVarNNF_dualNNF]; exact hlt)
  let pEx : CertRW [.ex y (dualNNF φ), substNNF y (.var e) φ] :=
    ⟨.exNum [substNNF y (.var e) φ] y (dualNNF φ) (.var e) hfree_d t1.1,
     ⟨noShadowSeq_pair hns_ex hns_sub, t1.2⟩⟩
  let pEx' : CertRW [substNNF y (.var e) φ, .ex y (dualNNF φ)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hns_sub hns_ex) pEx
  have hfree_a : freeForTermNNF y (.var e) φ = true := freeForTermNNF_var_of_gt_maxNumVar hlt
  have he_side : ∀ q ∈ [.ex y (dualNNF φ)], e ∉ freeVarsNNF q := by
    intro q hq hmem
    simp only [List.mem_singleton] at hq; subst hq
    have hle := freeVarsNNF_le_maxNumVarNNF hmem
    change maxNumVarNNF (dualNNF (.all y φ)) ≥ e at hle
    rw [maxNumVarNNF_dualNNF] at hle; simp only [e] at hle; omega
  have he_f : e ∉ freeVarsNNF (.all y φ) := by
    intro hmem
    have hle := freeVarsNNF_le_maxNumVarNNF hmem
    simp only [e] at hle; omega
  let pAll : CertRW [.all y φ, .ex y (dualNNF φ)] :=
    ⟨.allNum [.ex y (dualNNF φ)] y φ e hfree_a he_side he_f pEx'.1,
     ⟨noShadowSeq_pair hns hns_ex, pEx'.2⟩⟩
  certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair hns_ex hns) pAll

theorem certTautAll_rwLen_le (y : Nat) (φ : NNFForm) (hns : noShadowingNNF [] [] (.all y φ) = true)
    (tSub : CertRW [dualNNF (substNNF y (.var (maxNumVarNNF (.all y φ) + 1)) φ),
                    substNNF y (.var (maxNumVarNNF (.all y φ) + 1)) φ]) :
    rwLen (certTautAll y φ hns tSub).1 ≤
      60 + 8 * y + 2 * (maxNumVarNNF (.all y φ) + 1) +
        4 * nnfLen φ + 6 * nnfLen (dualNNF φ) +
        4 * nnfLen (substNNF y (.var (maxNumVarNNF (.all y φ) + 1)) φ) + rwLen tSub.1 := by
  unfold certTautAll
  dsimp only
  simp only [rwLen, strLen_All, strLen_Exists, certWk_rwLen, certCast_rwLen,
    seqWidth_one, seqWidth_two, groupWidth_two, dualNNF, nnfLen, termLen]
  omega

/-- Closed-form tautology for `∀y (l = r)`. -/
def certTautAllEqS (y : Nat) (l r : Term) :
    CertRW [dualNNF (.all y (.eq l r)), .all y (.eq l r)] :=
  certTautAll y (.eq l r) rfl
    (certLitTaut (substNNF y (.var (maxNumVarNNF (.all y (.eq l r)) + 1)) (.eq l r)) rfl)

theorem certTautAllEqS_rwLen_le (y : Nat) (l r : Term) :
    rwLen (certTautAllEqS y l r).1 ≤
      120 + 10 * y + 12 * termLen l + 12 * termLen r +
        2 * (maxNumVarNNF (.all y (.eq l r)) + 1) +
        10 * termLen (substTerm y (.var (maxNumVarNNF (.all y (.eq l r)) + 1)) l) +
        10 * termLen (substTerm y (.var (maxNumVarNNF (.all y (.eq l r)) + 1)) r) := by
  unfold certTautAllEqS
  refine Nat.le_trans (certTautAll_rwLen_le y (.eq l r) rfl _) ?_
  have ht := certLitTaut_rwLen_le
    (substNNF y (.var (maxNumVarNNF (.all y (.eq l r)) + 1)) (.eq l r)) rfl
  simp only [substNNF, dualNNF, nnfLen] at ht ⊢
  omega

/-- Closed-form tautology for `∀y ∀z (l = r)` (`y ≠ z`). -/
def certTautAll2EqS (y z : Nat) (hyz : (z == y) = false) (l r : Term) :
    CertRW [dualNNF (.all y (.all z (.eq l r))), .all y (.all z (.eq l r))] :=
  have hns : noShadowingNNF [] [] (.all y (.all z (.eq l r))) = true := by
    simp [noShadowingNNF, beq_eq_false_iff_ne.mp hyz]
  let e := maxNumVarNNF (.all y (.all z (.eq l r))) + 1
  have hsub : substNNF y (.var e) (.all z (.eq l r)) =
      .all z (.eq (substTerm y (.var e) l) (substTerm y (.var e) r)) := by
    simp [substNNF, hyz]
  certTautAll y (.all z (.eq l r)) hns
    (certCast (by rw [hsub])
      (certTautAllEqS z (substTerm y (.var e) l) (substTerm y (.var e) r)))

theorem certTautAll2EqS_rwLen_le (y z : Nat) (hyz : (z == y) = false) (l r : Term) :
    rwLen (certTautAll2EqS y z hyz l r).1 ≤
      260 + 20 * y + 25 * z + 15 * termLen l + 15 * termLen r +
        4 * (maxNumVarNNF (.all y (.all z (.eq l r))) + 1) +
        2 * (maxNumVarNNF (.all z (.eq (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) l)
                                        (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) r))) + 1) +
        20 * termLen (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) l) +
        20 * termLen (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) r) +
        10 * termLen (substTerm z (.var (maxNumVarNNF (.all z (.eq (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) l)
                                                                     (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) r))) + 1))
                        (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) l)) +
        10 * termLen (substTerm z (.var (maxNumVarNNF (.all z (.eq (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) l)
                                                                     (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) r))) + 1))
                        (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) r)) := by
  unfold certTautAll2EqS
  dsimp only
  refine Nat.le_trans (certTautAll_rwLen_le y (.all z (.eq l r)) _ _) ?_
  rw [certCast_rwLen]
  have ht := certTautAllEqS_rwLen_le z
    (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) l)
    (substTerm y (.var (maxNumVarNNF (.all y (.all z (.eq l r))) + 1)) r)
  simp only [substNNF, hyz, Bool.false_eq_true, ↓reduceIte, dualNNF, nnfLen] at ht ⊢
  omega

/-- Closed-form tautology for `∀y (a ∨ b)` where `a, b` are literals. -/
def certTautAllOrLitS (y : Nat) (a b : NNFForm)
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true) :
    CertRW [dualNNF (.all y (.or a b)), .all y (.or a b)] :=
  have hnsa : ∀ ns, noShadowingNNF ns [] a = true := by
    intro ns; cases a <;> simp [isLiteralNNF] at ha <;> rfl
  have hnsb : ∀ ns, noShadowingNNF ns [] b = true := by
    intro ns; cases b <;> simp [isLiteralNNF] at hb <;> rfl
  have hns : noShadowingNNF [] [] (.all y (.or a b)) = true := by simp [noShadowingNNF, hnsa, hnsb]
  let e := maxNumVarNNF (.all y (.or a b)) + 1
  have ha' : isLiteralNNF (substNNF y (.var e) a) = true := by
    cases a <;> simp [isLiteralNNF] at ha <;> rfl
  have hb' : isLiteralNNF (substNNF y (.var e) b) = true := by
    cases b <;> simp [isLiteralNNF] at hb <;> rfl
  certTautAll y (.or a b) hns
    (certTautOrLit (substNNF y (.var e) a) (substNNF y (.var e) b) ha' hb')

theorem certTautAllOrLitS_rwLen_le (y : Nat) (a b : NNFForm)
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true) :
    rwLen (certTautAllOrLitS y a b ha hb).1 ≤
      220 + 10 * y + 2 * (maxNumVarNNF (.all y (.or a b)) + 1) +
        12 * nnfLen a + 12 * nnfLen b +
        24 * nnfLen (substNNF y (.var (maxNumVarNNF (.all y (.or a b)) + 1)) a) +
        24 * nnfLen (substNNF y (.var (maxNumVarNNF (.all y (.or a b)) + 1)) b) := by
  unfold certTautAllOrLitS
  dsimp only
  refine Nat.le_trans (certTautAll_rwLen_le y (.or a b) _ _) ?_
  have ht := certTautOrLit_rwLen_le
    (substNNF y (.var (maxNumVarNNF (.all y (.or a b)) + 1)) a)
    (substNNF y (.var (maxNumVarNNF (.all y (.or a b)) + 1)) b)
    (by cases a <;> simp [isLiteralNNF] at ha <;> rfl)
    (by cases b <;> simp [isLiteralNNF] at hb <;> rfl)
  have hd1 := nnfLen_dualNNF_lit_le ha
  have hd2 := nnfLen_dualNNF_lit_le hb
  simp only [substNNF, dualNNF, nnfLen] at ht hd1 hd2 ⊢
  omega

/-- Closed-form tautology for `∀y ∀z (a ∨ b)` (`y ≠ z`) where `a, b` are literals. -/
def certTautAll2OrLitS (y z : Nat) (hyz : (z == y) = false) (a b : NNFForm)
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true) :
    CertRW [dualNNF (.all y (.all z (.or a b))), .all y (.all z (.or a b))] :=
  have hnsa : ∀ ns, noShadowingNNF ns [] a = true := by
    intro ns; cases a <;> simp [isLiteralNNF] at ha <;> rfl
  have hnsb : ∀ ns, noShadowingNNF ns [] b = true := by
    intro ns; cases b <;> simp [isLiteralNNF] at hb <;> rfl
  have hns : noShadowingNNF [] [] (.all y (.all z (.or a b))) = true := by
    simp [noShadowingNNF, beq_eq_false_iff_ne.mp hyz, hnsa, hnsb]
  let e := maxNumVarNNF (.all y (.all z (.or a b))) + 1
  have ha' : isLiteralNNF (substNNF y (.var e) a) = true := by
    cases a <;> simp [isLiteralNNF] at ha <;> rfl
  have hb' : isLiteralNNF (substNNF y (.var e) b) = true := by
    cases b <;> simp [isLiteralNNF] at hb <;> rfl
  have hsub : substNNF y (.var e) (.all z (.or a b)) =
      .all z (.or (substNNF y (.var e) a) (substNNF y (.var e) b)) := by
    simp [substNNF, hyz]
  certTautAll y (.all z (.or a b)) hns
    (certCast (by rw [hsub])
      (certTautAllOrLitS z (substNNF y (.var e) a) (substNNF y (.var e) b) ha' hb'))

theorem certTautAll2OrLitS_rwLen_le (y z : Nat) (hyz : (z == y) = false) (a b : NNFForm)
    (ha : isLiteralNNF a = true) (hb : isLiteralNNF b = true) :
    rwLen (certTautAll2OrLitS y z hyz a b ha hb).1 ≤
      360 + 20 * y + 25 * z + 15 * nnfLen a + 15 * nnfLen b +
        4 * (maxNumVarNNF (.all y (.all z (.or a b))) + 1) +
        2 * (maxNumVarNNF (.all z (.or (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) a)
                                       (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) b))) + 1) +
        20 * nnfLen (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) a) +
        20 * nnfLen (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) b) +
        24 * nnfLen (substNNF z (.var (maxNumVarNNF (.all z (.or (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) a)
                                                                  (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) b))) + 1))
                       (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) a)) +
        24 * nnfLen (substNNF z (.var (maxNumVarNNF (.all z (.or (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) a)
                                                                  (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) b))) + 1))
                       (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) b)) := by
  unfold certTautAll2OrLitS
  dsimp only
  refine Nat.le_trans (certTautAll_rwLen_le y (.all z (.or a b)) _ _) ?_
  rw [certCast_rwLen]
  have ht := certTautAllOrLitS_rwLen_le z
    (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) a)
    (substNNF y (.var (maxNumVarNNF (.all y (.all z (.or a b))) + 1)) b)
    (by cases a <;> simp [isLiteralNNF] at ha <;> rfl)
    (by cases b <;> simp [isLiteralNNF] at hb <;> rfl)
  have hd1 := nnfLen_dualNNF_lit_le ha
  have hd2 := nnfLen_dualNNF_lit_le hb
  simp only [substNNF, hyz, Bool.false_eq_true, ↓reduceIte, dualNNF, nnfLen] at ht hd1 hd2 ⊢
  omega

/-! ### Local Algebraic `rwLen` Lemmas for Reused Combinators & Congruence Application -/

theorem certEqSymmApply_rwLen_le_s {s t : Term} (p : CertRW [.eq s t]) :
    rwLen (certEqSymmApply p).1 ≤ 110 + 20 * termLen s + 12 * termLen t + rwLen p.1 := by
  unfold certEqSymmApply
  rw [certMP_rwLen]
  have hs := certEqSymm_rwLen_le s t
  simp only [dualNNF, nnfLen] at *
  omega

theorem certEqStepPre_rwLen_le_s {r s t : Term} {A : NNFForm}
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

theorem certEqStepPost_rwLen_le_s {r s t : Term} {A : NNFForm}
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

theorem certAllEqInst_rwLen_le_s {x : Nat} {l r : Term} (p : CertRW [.all x (.eq l r)]) (t : Term) :
    rwLen (certAllEqInst p t).1 ≤
      80 + 5 * x + 4 * termLen l + 4 * termLen r +
        8 * termLen (substTerm x t l) + 8 * termLen (substTerm x t r) + termLen t + rwLen p.1 := by
  unfold certAllEqInst
  dsimp only
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen]
  have ht := certLitTaut_rwLen_le (.eq (substTerm x t l) (substTerm x t r)) rfl
  simp only [substNNF, dualNNF, nnfLen] at ht ⊢
  omega

/-- Congruence application helpers (`⊢ s = t` → `⊢ f(s) = f(t)`). -/
def certSuccCongApply {s t : Term} (p : CertRW [.eq s t]) : CertRW [.eq (.succ s) (.succ t)] :=
  certMP (A := .eq s t) rfl rfl (certSuccCong s t) p

theorem certSuccCongApply_rwLen_le {s t : Term} (p : CertRW [.eq s t]) :
    rwLen (certSuccCongApply p).1 ≤ 140 + 25 * termLen s + 15 * termLen t + rwLen p.1 := by
  unfold certSuccCongApply; rw [certMP_rwLen]
  have h := certSuccCong_rwLen_le s t
  simp only [dualNNF, nnfLen, termLen] at *; omega

def certAddCongLeftApply {s t : Term} (p : CertRW [.eq s t]) (u : Term) :
    CertRW [.eq (.add s u) (.add t u)] :=
  certMP (A := .eq s t) rfl rfl (certAddCongLeft s t u) p

theorem certAddCongLeftApply_rwLen_le {s t : Term} (p : CertRW [.eq s t]) (u : Term) :
    rwLen (certAddCongLeftApply p u).1 ≤ 150 + 26 * termLen s + 16 * termLen t + 26 * termLen u + rwLen p.1 := by
  unfold certAddCongLeftApply; rw [certMP_rwLen]
  have h := certAddCongLeft_rwLen_le s t u
  simp only [dualNNF, nnfLen, termLen] at *; omega

def certAddCongRightApply (u : Term) {s t : Term} (p : CertRW [.eq s t]) :
    CertRW [.eq (.add u s) (.add u t)] :=
  certMP (A := .eq s t) rfl rfl (certAddCongRight u s t) p

theorem certAddCongRightApply_rwLen_le (u : Term) {s t : Term} (p : CertRW [.eq s t]) :
    rwLen (certAddCongRightApply u p).1 ≤ 150 + 26 * termLen s + 16 * termLen t + 26 * termLen u + rwLen p.1 := by
  unfold certAddCongRightApply; rw [certMP_rwLen]
  have h := certAddCongRight_rwLen_le u s t
  simp only [dualNNF, nnfLen, termLen] at *; omega

def certMulCongLeftApply {s t : Term} (p : CertRW [.eq s t]) (u : Term) :
    CertRW [.eq (.mul s u) (.mul t u)] :=
  certMP (A := .eq s t) rfl rfl (certMulCongLeft s t u) p

theorem certMulCongLeftApply_rwLen_le {s t : Term} (p : CertRW [.eq s t]) (u : Term) :
    rwLen (certMulCongLeftApply p u).1 ≤ 150 + 26 * termLen s + 16 * termLen t + 26 * termLen u + rwLen p.1 := by
  unfold certMulCongLeftApply; rw [certMP_rwLen]
  have h := certMulCongLeft_rwLen_le s t u
  simp only [dualNNF, nnfLen, termLen] at *; omega

def certMulCongRightApply (u : Term) {s t : Term} (p : CertRW [.eq s t]) :
    CertRW [.eq (.mul u s) (.mul u t)] :=
  certMP (A := .eq s t) rfl rfl (certMulCongRight u s t) p

theorem certMulCongRightApply_rwLen_le (u : Term) {s t : Term} (p : CertRW [.eq s t]) :
    rwLen (certMulCongRightApply u p).1 ≤ 150 + 26 * termLen s + 16 * termLen t + 26 * termLen u + rwLen p.1 := by
  unfold certMulCongRightApply; rw [certMP_rwLen]
  have h := certMulCongRight_rwLen_le u s t
  simp only [dualNNF, nnfLen, termLen] at *; omega

/-- Local PA `addsucc` with public algebraic `rwLen` bound for arbitrary terms `s, t`. -/
def certAddSuccS (s t : Term) : CertRW [.eq (.add s (.succ t)) (.succ (.add s t))] :=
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
      (certTautAllEqS y (.add s (.succ (.var y))) (.succ (.add s (.var y))))
  let p1 : CertRW [.all y (.eq (.add s (.succ (.var y))) (.succ (.add s (.var y))))] :=
    certCast (congrArg (· :: []) heq1) (certAllNumInstWithTaut s hnsXY hfree0 taut1 pXY)
  certCast (by simp [substTerm, hsub_ys]) (certAllEqInst p1 t)

theorem certAddSuccS_rwLen_le (s t : Term) :
    rwLen (certAddSuccS s t).1 ≤ 1200 + 280 * termLen s + 40 * termLen t := by
  unfold certAddSuccS
  dsimp only
  rw [certCast_rwLen]
  refine Nat.le_trans (certAllEqInst_rwLen_le_s _ t) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  have ht1 := certTautAllEqS_rwLen_le (maxVarTerm s + 1)
    (.add s (.succ (.var (maxVarTerm s + 1)))) (.succ (.add s (.var (maxVarTerm s + 1))))
  have hms := maxVarTerm_le_termLen s
  have hsub1 : substTerm (maxVarTerm s + 1) t s = s := substTerm_of_gt_maxVar_s (by omega)
  have hsub2 : ∀ z, substTerm (maxVarTerm s + 1) (.var z) s = s :=
    fun _ => substTerm_of_gt_maxVar_s (by omega)
  have hne : (maxVarTerm s + 1 == 0) = false := beq_false_of_ne (by omega)
  simp only [rwLen, strLen_addsucc, seqWidth_nil, seqWidth_one, groupWidth_two, substNNF, substTerm,
    dualNNF, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hsub1, hsub2,
    maxNumVarNNF, maxVarTerm, nnfLen, termLen] at ht1 ⊢
  omega

/-- Local PA `mulsucc` with public algebraic `rwLen` bound for arbitrary terms `s, t`. -/
def certMulSuccS (s t : Term) : CertRW [.eq (.mul s (.succ t)) (.add (.mul s t) s)] :=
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
    certCast (by rw [heq1])
      (certTautAllEqS y (.mul s (.succ (.var y))) (.add (.mul s (.var y)) s))
  let p1 : CertRW [.all y (.eq (.mul s (.succ (.var y))) (.add (.mul s (.var y)) s))] :=
    certCast (congrArg (· :: []) heq1) (certAllNumInstWithTaut s hnsXY hfree0 taut1 pXY)
  certCast (by simp [substTerm, hsub_ys]) (certAllEqInst p1 t)

theorem certMulSuccS_rwLen_le (s t : Term) :
    rwLen (certMulSuccS s t).1 ≤ 1200 + 380 * termLen s + 40 * termLen t := by
  unfold certMulSuccS
  dsimp only
  rw [certCast_rwLen]
  refine Nat.le_trans (certAllEqInst_rwLen_le_s _ t) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen]
  have ht1 := certTautAllEqS_rwLen_le (maxVarTerm s + 1)
    (.mul s (.succ (.var (maxVarTerm s + 1)))) (.add (.mul s (.var (maxVarTerm s + 1))) s)
  have hms := maxVarTerm_le_termLen s
  have hsub1 : substTerm (maxVarTerm s + 1) t s = s := substTerm_of_gt_maxVar_s (by omega)
  have hsub2 : ∀ z, substTerm (maxVarTerm s + 1) (.var z) s = s :=
    fun _ => substTerm_of_gt_maxVar_s (by omega)
  have hne : (maxVarTerm s + 1 == 0) = false := beq_false_of_ne (by omega)
  simp only [rwLen, strLen_mulsucc, seqWidth_nil, seqWidth_one, groupWidth_two, substNNF, substTerm,
    dualNNF, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hsub1, hsub2,
    maxNumVarNNF, maxVarTerm, nnfLen, termLen] at ht1 ⊢
  omega

/-- Local PA `succinj` with public algebraic `rwLen` bound for arbitrary terms `s, t`. -/
def certSuccInjS (s t : Term) : CertRW [.neq (.succ s) (.succ t), .eq s t] :=
  let y := maxVarTerm s + 1
  have hy0 : (y == 0) = false := beq_false_of_ne (by omega)
  have hy_not_s : y ∉ termVars s := fun h => by have := termVars_le_maxVarTerm h; omega
  have hsub_ys : substTerm y t s = s := substTerm_of_not_mem hy_not_s
  let p0 : CertRW [.neq (.succ (.var 0)) (.succ (.var y)), .eq (.var 0) (.var y)] :=
    ⟨.succinj [] 0 y, noShadowSeq_pair rfl rfl⟩
  let body : NNFForm := .or (.neq (.succ (.var 0)) (.succ (.var y))) (.eq (.var 0) (.var y))
  let pOr : CertRW [body] := certPackOr rfl rfl p0
  let pY : CertRW [.all y body] := certAllNumIntro y rfl pOr
  have hnsXY : noShadowingNNF [] [] (.all 0 (.all y body)) = true := by simp [body, noShadowingNNF]
  let pXY : CertRW [.all 0 (.all y body)] := certAllNumIntro 0 hnsXY pY
  have hfree0 : freeForTermNNF 0 s (.all y body) = true := by simp [body, freeForTermNNF, hy0, hy_not_s]
  let bodyS : NNFForm := .or (.neq (.succ s) (.succ (.var y))) (.eq s (.var y))
  have heq1 : substNNF 0 s (.all y body) = .all y bodyS := by
    simp [body, bodyS, substNNF, substTerm, hy0]
  let taut1 : CertRW [dualNNF (substNNF 0 s (.all y body)), substNNF 0 s (.all y body)] :=
    certCast (by rw [heq1])
      (certTautAllOrLitS y (.neq (.succ s) (.succ (.var y))) (.eq s (.var y)) rfl rfl)
  let p1 : CertRW [.all y bodyS] :=
    certCast (congrArg (· :: []) heq1) (certAllNumInstWithTaut s hnsXY hfree0 taut1 pXY)
  have heq2 : substNNF y t bodyS = .or (.neq (.succ s) (.succ t)) (.eq s t) := by
    simp [bodyS, substNNF, substTerm, hsub_ys]
  let taut2 : CertRW [dualNNF (substNNF y t bodyS), substNNF y t bodyS] :=
    certCast (by rw [heq2]) (certTautOrLit (.neq (.succ s) (.succ t)) (.eq s t) rfl rfl)
  let p2 : CertRW [.or (.neq (.succ s) (.succ t)) (.eq s t)] :=
    certCast (congrArg (· :: []) heq2) (certAllNumInstWithTaut t rfl rfl taut2 p1)
  certOrElimLit rfl rfl p2

theorem certSuccInjS_rwLen_le (s t : Term) :
    rwLen (certSuccInjS s t).1 ≤ 1800 + 450 * termLen s + 120 * termLen t := by
  unfold certSuccInjS
  dsimp only
  refine Nat.le_trans (certOrElimLit_rwLen_le rfl rfl _) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen, certAllNumIntro_rwLen, certPackOr_rwLen]
  have ht1 := certTautAllOrLitS_rwLen_le (maxVarTerm s + 1)
    (.neq (.succ s) (.succ (.var (maxVarTerm s + 1)))) (.eq s (.var (maxVarTerm s + 1))) rfl rfl
  have ht2 := certTautOrLit_rwLen_le (.neq (.succ s) (.succ t)) (.eq s t) rfl rfl
  have hms := maxVarTerm_le_termLen s
  have hsub1 : substTerm (maxVarTerm s + 1) t s = s := substTerm_of_gt_maxVar_s (by omega)
  have hsub2 : ∀ z, substTerm (maxVarTerm s + 1) (.var z) s = s :=
    fun _ => substTerm_of_gt_maxVar_s (by omega)
  have hne : (maxVarTerm s + 1 == 0) = false := beq_false_of_ne (by omega)
  simp only [rwLen, strLen_succinj, seqWidth_nil, seqWidth_two, groupWidth_two,
    substNNF, substTerm, dualNNF, hne, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte,
    hsub1, hsub2, maxNumVarNNF, maxVarTerm, nnfLen, termLen] at ht1 ht2 ⊢
  omega

/-! ### Capture-Free 2-Variable and 3-Variable Universal Equality Instantiators -/

/-- Instantiate `∀0 ∀1 (l = r)` at `(s, t)` when `1 ∉ termVars s`. -/
def certInst01Eq {l r : Term} (p : CertRW [.all 0 (.all 1 (.eq l r))]) (s t : Term)
    (h1 : 1 ∉ termVars s) :
    CertRW [.eq (substTerm 1 t (substTerm 0 s l)) (substTerm 1 t (substTerm 0 s r))] :=
  have hfree0 : freeForTermNNF 0 s (.all 1 (.eq l r)) = true := by simp [freeForTermNNF, h1]
  have hsub0 : substNNF 0 s (.all 1 (.eq l r)) = .all 1 (.eq (substTerm 0 s l) (substTerm 0 s r)) := by
    simp [substNNF]
  let taut0 : CertRW [dualNNF (substNNF 0 s (.all 1 (.eq l r))), substNNF 0 s (.all 1 (.eq l r))] :=
    certCast (by rw [hsub0]) (certTautAllEqS 1 (substTerm 0 s l) (substTerm 0 s r))
  let p1 : CertRW [.all 1 (.eq (substTerm 0 s l) (substTerm 0 s r))] :=
    certCast (congrArg (· :: []) hsub0) (certAllNumInstWithTaut s rfl hfree0 taut0 p)
  certAllEqInst p1 t

theorem certInst01Eq_rwLen_le {l r : Term} (p : CertRW [.all 0 (.all 1 (.eq l r))]) (s t : Term)
    (h1 : 1 ∉ termVars s) :
    rwLen (certInst01Eq p s t h1).1 ≤
      460 + 6 * termLen l + 6 * termLen r + 42 * termLen (substTerm 0 s l) +
        42 * termLen (substTerm 0 s r) +
        2 * (maxNumVarNNF (.all 1 (.eq (substTerm 0 s l) (substTerm 0 s r))) + 1) +
        10 * termLen (substTerm 1 (.var (maxNumVarNNF (.all 1 (.eq (substTerm 0 s l) (substTerm 0 s r))) + 1)) (substTerm 0 s l)) +
        10 * termLen (substTerm 1 (.var (maxNumVarNNF (.all 1 (.eq (substTerm 0 s l) (substTerm 0 s r))) + 1)) (substTerm 0 s r)) +
        10 * termLen (substTerm 1 t (substTerm 0 s l)) +
        10 * termLen (substTerm 1 t (substTerm 0 s r)) +
        termLen s + termLen t + rwLen p.1 := by
  unfold certInst01Eq
  dsimp only
  refine Nat.le_trans (certAllEqInst_rwLen_le_s _ t) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen]
  have ht0 := certTautAllEqS_rwLen_le 1 (substTerm 0 s l) (substTerm 0 s r)
  simp only [substNNF, dualNNF, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    nnfLen] at ht0 ⊢
  omega

/-- Instantiate `∀0 ∀1 ∀2 (l = r)` at `(a, b, c)` when `1 ∉ termVars a`, `2 ∉ termVars a`,
    `2 ∉ termVars b`. -/
def certInst012Eq {l r : Term} (p : CertRW [.all 0 (.all 1 (.all 2 (.eq l r)))])
    (a b c : Term) (h1a : 1 ∉ termVars a) (h2a : 2 ∉ termVars a) (h2b : 2 ∉ termVars b) :
    CertRW [.eq (substTerm 2 c (substTerm 1 b (substTerm 0 a l)))
                (substTerm 2 c (substTerm 1 b (substTerm 0 a r)))] :=
  have hfree0 : freeForTermNNF 0 a (.all 1 (.all 2 (.eq l r))) = true := by
    simp [freeForTermNNF, h1a, h2a]
  have hsub0 : substNNF 0 a (.all 1 (.all 2 (.eq l r))) =
      .all 1 (.all 2 (.eq (substTerm 0 a l) (substTerm 0 a r))) := by
    simp [substNNF]
  let taut0 : CertRW [dualNNF (substNNF 0 a (.all 1 (.all 2 (.eq l r)))),
                      substNNF 0 a (.all 1 (.all 2 (.eq l r)))] :=
    certCast (by rw [hsub0])
      (certTautAll2EqS 1 2 rfl (substTerm 0 a l) (substTerm 0 a r))
  let p12 : CertRW [.all 1 (.all 2 (.eq (substTerm 0 a l) (substTerm 0 a r)))] :=
    certCast (congrArg (· :: []) hsub0) (certAllNumInstWithTaut a rfl hfree0 taut0 p)
  have hfree1 : freeForTermNNF 1 b (.all 2 (.eq (substTerm 0 a l) (substTerm 0 a r))) = true := by
    simp [freeForTermNNF, h2b]
  have hsub1 : substNNF 1 b (.all 2 (.eq (substTerm 0 a l) (substTerm 0 a r))) =
      .all 2 (.eq (substTerm 1 b (substTerm 0 a l)) (substTerm 1 b (substTerm 0 a r))) := by
    simp [substNNF]
  let taut1 : CertRW [dualNNF (substNNF 1 b (.all 2 (.eq (substTerm 0 a l) (substTerm 0 a r)))),
                      substNNF 1 b (.all 2 (.eq (substTerm 0 a l) (substTerm 0 a r)))] :=
    certCast (by rw [hsub1])
      (certTautAllEqS 2 (substTerm 1 b (substTerm 0 a l)) (substTerm 1 b (substTerm 0 a r)))
  let p2 : CertRW [.all 2 (.eq (substTerm 1 b (substTerm 0 a l)) (substTerm 1 b (substTerm 0 a r)))] :=
    certCast (congrArg (· :: []) hsub1) (certAllNumInstWithTaut b rfl hfree1 taut1 p12)
  certAllEqInst p2 c

/-- Capture-free instantiation of `certAddComm` at ANY terms `s, t`: `⊢ s + t = t + s`. -/
def certAddCommAt (s t : Term) : CertRW [.eq (.add s t) (.add t s)] :=
  let w := max 2 (max (maxVarTerm s) (maxVarTerm t)) + 1
  have h1w : 1 ∉ termVars (.var w) := by simp [termVars]; omega
  have hsub_wt : substTerm w s t = t := substTerm_of_gt_maxVar_s (by omega)
  have hw1 : (w == 1) = false := beq_false_of_ne (by omega)
  let p_wt : CertRW [.eq (.add (.var w) t) (.add t (.var w))] :=
    certCast (by simp [substTerm, hw1]) (certInst01Eq certAddComm (.var w) t h1w)
  let p_allw : CertRW [.all w (.eq (.add (.var w) t) (.add t (.var w)))] :=
    certAllNumIntro w rfl p_wt
  certCast (by simp [substTerm, hsub_wt]) (certAllEqInst p_allw s)

theorem certAddCommAt_rwLen_le (s t : Term) :
    rwLen (certAddCommAt s t).1 ≤ 2000 + 250 * termLen s + 250 * termLen t + rwLen certAddComm.1 := by
  unfold certAddCommAt
  dsimp only
  rw [certCast_rwLen]
  refine Nat.le_trans (certAllEqInst_rwLen_le_s _ s) ?_
  rw [certAllNumIntro_rwLen, certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (certInst01Eq_rwLen_le certAddComm _ t _) _) _) ?_
  have hms := maxVarTerm_le_termLen s
  have hmt := maxVarTerm_le_termLen t
  have hsub_wt : substTerm (max 2 (max (maxVarTerm s) (maxVarTerm t)) + 1) s t = t :=
    substTerm_of_gt_maxVar_s (by omega)
  have hw1 : (max 2 (max (maxVarTerm s) (maxVarTerm t)) + 1 == 1) = false := beq_false_of_ne (by omega)
  have heq_rw : @rwLen [.all 0 (.all 1 (.eq (.add (.var 0) (.var 1)) (.add (.var 1) (.var 0))))] certAddComm.1 =
      rwLen certAddComm.1 := rfl
  rw [heq_rw]
  simp only [substTerm, hw1, show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true,
    ↓reduceIte, hsub_wt, maxNumVarNNF, maxVarTerm, nnfLen, termLen]
  omega

/-- Capture-free instantiation of `certAddAssoc` at ANY terms `a, b, c`:
    `⊢ (a + b) + c = a + (b + c)`. -/
def certAddAssocAt (a b c : Term) : CertRW [.eq (.add (.add a b) c) (.add a (.add b c))] :=
  let w1 := max 3 (max (maxVarTerm a) (max (maxVarTerm b) (maxVarTerm c))) + 1
  let w2 := w1 + 1
  have h1w1 : 1 ∉ termVars (.var w1) := by simp [termVars]; omega
  have h2w1 : 2 ∉ termVars (.var w1) := by simp [termVars]; omega
  have h2w2 : 2 ∉ termVars (.var w2) := by simp [termVars]; omega
  have hw11 : (w1 == 1) = false := beq_false_of_ne (by omega)
  have hw12 : (w1 == 2) = false := beq_false_of_ne (by omega)
  have hw22 : (w2 == 2) = false := beq_false_of_ne (by omega)
  have hw1w2 : (w1 == w2) = false := beq_false_of_ne (by omega)
  have hsub_w2c : substTerm w2 b c = c := substTerm_of_gt_maxVar_s (by omega)
  have hsub_w1b : substTerm w1 a b = b := substTerm_of_gt_maxVar_s (by omega)
  have hsub_w1c : substTerm w1 a c = c := substTerm_of_gt_maxVar_s (by omega)
  let p_w1w2c : CertRW [.eq (.add (.add (.var w1) (.var w2)) c) (.add (.var w1) (.add (.var w2) c))] :=
    certCast (by simp [substTerm, hw11, hw12, hw22])
      (certInst012Eq certAddAssoc (.var w1) (.var w2) c h1w1 h2w1 h2w2)
  let p_allw2 : CertRW [.all w2 (.eq (.add (.add (.var w1) (.var w2)) c)
                                     (.add (.var w1) (.add (.var w2) c)))] :=
    certAllNumIntro w2 rfl p_w1w2c
  let p_w1bc : CertRW [.eq (.add (.add (.var w1) b) c) (.add (.var w1) (.add b c))] :=
    certCast (by simp [substTerm, hw1w2, hsub_w2c]) (certAllEqInst p_allw2 b)
  let p_allw1 : CertRW [.all w1 (.eq (.add (.add (.var w1) b) c) (.add (.var w1) (.add b c)))] :=
    certAllNumIntro w1 rfl p_w1bc
  certCast (by simp [substTerm, hsub_w1b, hsub_w1c]) (certAllEqInst p_allw1 a)

theorem certAddAssocAt_rwLen_le (a b c : Term) :
    rwLen (certAddAssocAt a b c).1 ≤
      5500 + 600 * termLen a + 600 * termLen b + 600 * termLen c + rwLen certAddAssoc.1 := by
  unfold certAddAssocAt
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
  have hsub_w2c : substTerm w2 b c = c := substTerm_of_gt_maxVar_s (by omega)
  have hsub_w1b : substTerm w1 a b = b := substTerm_of_gt_maxVar_s (by omega)
  have hsub_w1c : substTerm w1 a c = c := substTerm_of_gt_maxVar_s (by omega)
  have hma := maxVarTerm_le_termLen a
  have hmb := maxVarTerm_le_termLen b
  have hmc := maxVarTerm_le_termLen c
  have ht0 := certTautAll2EqS_rwLen_le 1 2 rfl
    (substTerm 0 (.var w1) (.add (.add (.var 0) (.var 1)) (.var 2)))
    (substTerm 0 (.var w1) (.add (.var 0) (.add (.var 1) (.var 2))))
  have ht1 := certTautAllEqS_rwLen_le 2
    (substTerm 1 (.var w2) (substTerm 0 (.var w1) (.add (.add (.var 0) (.var 1)) (.var 2))))
    (substTerm 1 (.var w2) (substTerm 0 (.var w1) (.add (.var 0) (.add (.var 1) (.var 2)))))
  have hmax1 : max (max (max w1 1) 2) (max w1 (max 1 2)) = w1 := by omega
  have hmax2 : max 2 w1 = w1 := by omega
  have hmax3 : max 1 w1 = w1 := by omega
  have heq_rw : @rwLen [.all 0 (.all 1 (.all 2 (.eq (.add (.add (.var 0) (.var 1)) (.var 2))
      (.add (.var 0) (.add (.var 1) (.var 2))))))] certAddAssoc.1 = rwLen certAddAssoc.1 := rfl
  rw [heq_rw]
  dsimp only [w2] at ht0 ht1 hw22 hw1w2 hsub_w2c
  dsimp only [w1] at ht0 ht1 hw11 hw12 hw22 hw1w2 hsub_w2c hsub_w1b hsub_w1c hmax1 hmax2 hmax3
  simp only [substNNF, substTerm, dualNNF, hw11, hw12, hw22, hw1w2, hsub_w2c, hsub_w1b, hsub_w1c,
    show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, maxNumVarNNF, maxVarTerm,
    hmax1, hmax2, hmax3, nnfLen, termLen] at ht0 ht1 ⊢
  omega

/-! ## Part 2: Multiplicative Semiring Laws (`certMulSuccLeft` .. `certMulAssoc`) -/

/-- **Semiring Law 1 (`certMulSuccLeft`):** `⊢ ∀ v0 ∀ v1, S(v0) * v1 = v0 * v1 + v1`. -/
def mulSuccLeftForm : NNFForm :=
  .all 0 (.all 1 (.eq (.mul (.succ (.var 0)) (.var 1)) (.add (.mul (.var 0) (.var 1)) (.var 1))))

def certMulSuccLeft : CertRW [mulSuccLeftForm] :=
  let lhs : Term := .mul (.succ (.var 0)) (.var 1)
  let rhs : Term := .add (.mul (.var 0) (.var 1)) (.var 1)
  -- Base (`v1 := 0`): `S(v0) * 0 = v0 * 0 + 0`
  let b1 : CertRW [.eq (.mul (.succ (.var 0)) .zero) .zero] := certMulZero (.succ (.var 0))
  let b2 : CertRW [.eq (.add (.mul (.var 0) .zero) .zero) (.mul (.var 0) .zero)] :=
    certAddZero (.mul (.var 0) .zero)
  let b3 : CertRW [.eq (.add (.mul (.var 0) .zero) .zero) .zero] :=
    certEqTransApply b2 (certMulZero (.var 0))
  let pBase : CertRW [.eq (substTerm 1 .zero lhs) (substTerm 1 .zero rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) (certEqTransApply b1 (certEqSymmApply b3))
  -- Step (`S(v0) * v1 = v0 * v1 + v1 → S(v0) * S(v1) = v0 * S(v1) + S(v1)`)
  let s1 : CertRW [.eq (.mul (.succ (.var 0)) (.succ (.var 1))) (.add lhs (.succ (.var 0)))] :=
    certMulSuccS (.succ (.var 0)) (.var 1)
  let s2 : CertRW [.neq lhs rhs, .eq (.add lhs (.succ (.var 0))) (.add rhs (.succ (.var 0)))] :=
    certAddCongLeft lhs rhs (.succ (.var 0))
  -- Algebraic shuffle: `(v0 * v1 + v1) + S(v0) = (v0 * v1 + v0) + S(v1) = v0 * S(v1) + S(v1)`
  let e1 : CertRW [.eq (.add rhs (.succ (.var 0))) (.succ (.add rhs (.var 0)))] :=
    certAddSuccS rhs (.var 0)
  let e2 : CertRW [.eq (.succ (.add rhs (.var 0)))
                       (.succ (.add (.mul (.var 0) (.var 1)) (.add (.var 1) (.var 0))))] :=
    certSuccCongApply (certAddAssocAt (.mul (.var 0) (.var 1)) (.var 1) (.var 0))
  let e3 : CertRW [.eq (.succ (.add (.mul (.var 0) (.var 1)) (.add (.var 1) (.var 0))))
                       (.succ (.add (.mul (.var 0) (.var 1)) (.add (.var 0) (.var 1))))] :=
    certSuccCongApply (certAddCongRightApply (.mul (.var 0) (.var 1)) (certAddCommAt (.var 1) (.var 0)))
  let e4 : CertRW [.eq (.succ (.add (.mul (.var 0) (.var 1)) (.add (.var 0) (.var 1))))
                       (.succ (.add (.add (.mul (.var 0) (.var 1)) (.var 0)) (.var 1)))] :=
    certSuccCongApply (certEqSymmApply (certAddAssocAt (.mul (.var 0) (.var 1)) (.var 0) (.var 1)))
  let e5 : CertRW [.eq (.succ (.add (.add (.mul (.var 0) (.var 1)) (.var 0)) (.var 1)))
                       (.add (.add (.mul (.var 0) (.var 1)) (.var 0)) (.succ (.var 1)))] :=
    certEqSymmApply (certAddSuccS (.add (.mul (.var 0) (.var 1)) (.var 0)) (.var 1))
  let e6 : CertRW [.eq (.add (.add (.mul (.var 0) (.var 1)) (.var 0)) (.succ (.var 1)))
                       (.add (.mul (.var 0) (.succ (.var 1))) (.succ (.var 1)))] :=
    certAddCongLeftApply (certEqSymmApply (certMulSuccS (.var 0) (.var 1))) (.succ (.var 1))
  let e16 : CertRW [.eq (.add rhs (.succ (.var 0)))
                        (.add (.mul (.var 0) (.succ (.var 1))) (.succ (.var 1)))] :=
    certEqTransApply e1 (certEqTransApply e2 (certEqTransApply e3
      (certEqTransApply e4 (certEqTransApply e5 e6))))
  let pStep0 : CertRW [.neq lhs rhs,
                       .eq (.mul (.succ (.var 0)) (.succ (.var 1)))
                           (.add (.mul (.var 0) (.succ (.var 1))) (.succ (.var 1)))] :=
    certEqStepPost rfl (certEqStepPre rfl s1 s2) e16
  let pStep : CertRW [.neq lhs rhs,
                      .eq (substTerm 1 (.succ (.var 1)) lhs) (substTerm 1 (.succ (.var 1)) rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) pStep0
  certAllNumIntro 0 rfl (certEqInd 1 lhs rhs pBase pStep)

theorem certMulSuccLeft_rwLen_lt : rwLen certMulSuccLeft.1 < 2 ^ 19 := by
  unfold certMulSuccLeft
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certEqInd 1 _ _ _ _)).1 < 2 ^ 19
  rw [certAllNumIntro_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (certEqInd_rwLen_le _ _ _ _ _) _) ?_
  simp only [certCast_rwLen, substTerm, beq_self_eq_true, show (0 == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  let lhs : Term := .mul (.succ (.var 0)) (.var 1)
  let rhs : Term := .add (.mul (.var 0) (.var 1)) (.var 1)
  let b1 := certMulZero (.succ (.var 0))
  let b2 := certAddZero (.mul (.var 0) .zero)
  let b3 := certEqTransApply b2 (certMulZero (.var 0))
  let s1 := certMulSuccS (.succ (.var 0)) (.var 1)
  let s2 := certAddCongLeft lhs rhs (.succ (.var 0))
  let e1 := certAddSuccS rhs (.var 0)
  let e2 := certSuccCongApply (certAddAssocAt (.mul (.var 0) (.var 1)) (.var 1) (.var 0))
  let e3 := certSuccCongApply (certAddCongRightApply (.mul (.var 0) (.var 1)) (certAddCommAt (.var 1) (.var 0)))
  let e4 := certSuccCongApply (certEqSymmApply (certAddAssocAt (.mul (.var 0) (.var 1)) (.var 0) (.var 1)))
  let e5 := certEqSymmApply (certAddSuccS (.add (.mul (.var 0) (.var 1)) (.var 0)) (.var 1))
  let e6 := certAddCongLeftApply (certEqSymmApply (certMulSuccS (.var 0) (.var 1))) (.succ (.var 1))
  let e16 := certEqTransApply e1 (certEqTransApply e2 (certEqTransApply e3
    (certEqTransApply e4 (certEqTransApply e5 e6))))
  have hb_tr := certEqTransApply_rwLen_le b1 (certEqSymmApply b3)
  have hb1 := certMulZero_rwLen_le (.succ (.var 0))
  have hb3s := certEqSymmApply_rwLen_le_s b3
  have hb3t := certEqTransApply_rwLen_le b2 (certMulZero (.var 0))
  have hb2 := certAddZero_rwLen_le (.mul (.var 0) .zero)
  have hb3m := certMulZero_rwLen_le (.var 0)
  have hsp := certEqStepPost_rwLen_le_s (A := .neq lhs rhs) rfl (certEqStepPre rfl s1 s2) e16
  have hspr := certEqStepPre_rwLen_le_s (A := .neq lhs rhs) rfl s1 s2
  have hs1 := certMulSuccS_rwLen_le (.succ (.var 0)) (.var 1)
  have hs2 := certAddCongLeft_rwLen_le lhs rhs (.succ (.var 0))
  have ht1 := certEqTransApply_rwLen_le e1 (certEqTransApply e2 (certEqTransApply e3 (certEqTransApply e4 (certEqTransApply e5 e6))))
  have ht2 := certEqTransApply_rwLen_le e2 (certEqTransApply e3 (certEqTransApply e4 (certEqTransApply e5 e6)))
  have ht3 := certEqTransApply_rwLen_le e3 (certEqTransApply e4 (certEqTransApply e5 e6))
  have ht4 := certEqTransApply_rwLen_le e4 (certEqTransApply e5 e6)
  have ht5 := certEqTransApply_rwLen_le e5 e6
  have he1 := certAddSuccS_rwLen_le rhs (.var 0)
  have he2 := certSuccCongApply_rwLen_le (certAddAssocAt (.mul (.var 0) (.var 1)) (.var 1) (.var 0))
  have he2a := Nat.lt_of_le_of_lt (certAddAssocAt_rwLen_le (.mul (.var 0) (.var 1)) (.var 1) (.var 0))
    (Nat.add_lt_add_left certAddAssoc_rwLen_lt _)
  have he3 := certSuccCongApply_rwLen_le (certAddCongRightApply (.mul (.var 0) (.var 1)) (certAddCommAt (.var 1) (.var 0)))
  have he3r := certAddCongRightApply_rwLen_le (.mul (.var 0) (.var 1)) (certAddCommAt (.var 1) (.var 0))
  have he3c := Nat.lt_of_le_of_lt (certAddCommAt_rwLen_le (.var 1) (.var 0))
    (Nat.add_lt_add_left certAddComm_rwLen_lt _)
  have he4 := certSuccCongApply_rwLen_le (certEqSymmApply (certAddAssocAt (.mul (.var 0) (.var 1)) (.var 0) (.var 1)))
  have he4s := certEqSymmApply_rwLen_le_s (certAddAssocAt (.mul (.var 0) (.var 1)) (.var 0) (.var 1))
  have he4a := Nat.lt_of_le_of_lt (certAddAssocAt_rwLen_le (.mul (.var 0) (.var 1)) (.var 0) (.var 1))
    (Nat.add_lt_add_left certAddAssoc_rwLen_lt _)
  have he5 := certEqSymmApply_rwLen_le_s (certAddSuccS (.add (.mul (.var 0) (.var 1)) (.var 0)) (.var 1))
  have he5a := certAddSuccS_rwLen_le (.add (.mul (.var 0) (.var 1)) (.var 0)) (.var 1)
  have he6 := certAddCongLeftApply_rwLen_le (certEqSymmApply (certMulSuccS (.var 0) (.var 1))) (.succ (.var 1))
  have he6s := certEqSymmApply_rwLen_le_s (certMulSuccS (.var 0) (.var 1))
  have he6m := certMulSuccS_rwLen_le (.var 0) (.var 1)
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hb_tr _) hsp) _) ?_
  dsimp only [b1, b2, b3, s1, s2, e1, e2, e3, e4, e5, e6, e16] at hb3s hb3t hspr ht1 ht2 ht3 ht4 ht5 ⊢
  simp only [lhs, rhs, nnfLen, termLen] at hb1 hb3s hb3t hb2 hb3m hspr hs1 hs2 ht1 ht2 ht3 ht4 ht5 he1 he2 he2a he3 he3r he3c he4 he4s he4a he5 he5a he6 he6s he6m ⊢
  omega

/-- Capture-free instantiation of `certMulSuccLeft` at ANY terms `s, t`:
    `⊢ S(s) * t = s * t + t`. -/
def certMulSuccLeftAt (s t : Term) : CertRW [.eq (.mul (.succ s) t) (.add (.mul s t) t)] :=
  let w := max 2 (max (maxVarTerm s) (maxVarTerm t)) + 1
  have h1w : 1 ∉ termVars (.var w) := by simp [termVars]; omega
  have hsub_wt : substTerm w s t = t := substTerm_of_gt_maxVar_s (by omega)
  have hw1 : (w == 1) = false := beq_false_of_ne (by omega)
  let p_wt : CertRW [.eq (.mul (.succ (.var w)) t) (.add (.mul (.var w) t) t)] :=
    certCast (by simp [substTerm, hw1]) (certInst01Eq certMulSuccLeft (.var w) t h1w)
  let p_allw : CertRW [.all w (.eq (.mul (.succ (.var w)) t) (.add (.mul (.var w) t) t))] :=
    certAllNumIntro w rfl p_wt
  certCast (by simp [substTerm, hsub_wt]) (certAllEqInst p_allw s)

theorem certMulSuccLeftAt_rwLen_le (s t : Term) :
    rwLen (certMulSuccLeftAt s t).1 ≤ 2300 + 280 * termLen s + 280 * termLen t + rwLen certMulSuccLeft.1 := by
  unfold certMulSuccLeftAt
  dsimp only
  rw [certCast_rwLen]
  refine Nat.le_trans (certAllEqInst_rwLen_le_s _ s) ?_
  rw [certAllNumIntro_rwLen, certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (certInst01Eq_rwLen_le certMulSuccLeft _ t _) _) _) ?_
  have hms := maxVarTerm_le_termLen s
  have hmt := maxVarTerm_le_termLen t
  have hsub_wt : substTerm (max 2 (max (maxVarTerm s) (maxVarTerm t)) + 1) s t = t :=
    substTerm_of_gt_maxVar_s (by omega)
  have hw1 : (max 2 (max (maxVarTerm s) (maxVarTerm t)) + 1 == 1) = false := beq_false_of_ne (by omega)
  have heq_rw : @rwLen [.all 0 (.all 1 (.eq (.mul (.succ (.var 0)) (.var 1)) (.add (.mul (.var 0) (.var 1)) (.var 1))))] certMulSuccLeft.1 =
      rwLen certMulSuccLeft.1 := rfl
  rw [heq_rw]
  simp only [substTerm, hw1, show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true,
    ↓reduceIte, hsub_wt, maxNumVarNNF, maxVarTerm, nnfLen, termLen]
  omega

/-- **Semiring Law 2 (`certMulComm`):** `⊢ ∀ v0 ∀ v1, v0 * v1 = v1 * v0`. -/
def mulCommForm : NNFForm :=
  .all 0 (.all 1 (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))

def certMulComm : CertRW [mulCommForm] :=
  let lhs : Term := .mul (.var 0) (.var 1)
  let rhs : Term := .mul (.var 1) (.var 0)
  -- Base (`v1 := 0`): `v0 * 0 = 0 * v0`
  let b1 : CertRW [.eq (.mul (.var 0) .zero) .zero] := certMulZero (.var 0)
  let b2 : CertRW [.eq (.mul .zero (.var 0)) .zero] :=
    certCast (by simp [substTerm]) (certAllEqInst certMulZeroLeft (.var 0))
  let pBase : CertRW [.eq (substTerm 1 .zero lhs) (substTerm 1 .zero rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) (certEqTransApply b1 (certEqSymmApply b2))
  -- Step (`v0 * v1 = v1 * v0 → v0 * S(v1) = S(v1) * v0`)
  let s1 : CertRW [.eq (.mul (.var 0) (.succ (.var 1))) (.add lhs (.var 0))] :=
    certMulSuccS (.var 0) (.var 1)
  let s2 : CertRW [.neq lhs rhs, .eq (.add lhs (.var 0)) (.add rhs (.var 0))] :=
    certAddCongLeft lhs rhs (.var 0)
  let s3 : CertRW [.eq (.add rhs (.var 0)) (.mul (.succ (.var 1)) (.var 0))] :=
    certEqSymmApply (certMulSuccLeftAt (.var 1) (.var 0))
  let pStep0 : CertRW [.neq lhs rhs, .eq (.mul (.var 0) (.succ (.var 1))) (.mul (.succ (.var 1)) (.var 0))] :=
    certEqStepPost rfl (certEqStepPre rfl s1 s2) s3
  let pStep : CertRW [.neq lhs rhs,
                      .eq (substTerm 1 (.succ (.var 1)) lhs) (substTerm 1 (.succ (.var 1)) rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) pStep0
  certAllNumIntro 0 rfl (certEqInd 1 lhs rhs pBase pStep)

theorem certMulComm_rwLen_lt : rwLen certMulComm.1 < 2 ^ 20 := by
  unfold certMulComm
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certEqInd 1 _ _ _ _)).1 < 2 ^ 20
  rw [certAllNumIntro_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (certEqInd_rwLen_le _ _ _ _ _) _) ?_
  simp only [certCast_rwLen, substTerm, beq_self_eq_true, show (0 == 1) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  let lhs : Term := .mul (.var 0) (.var 1)
  let rhs : Term := .mul (.var 1) (.var 0)
  let b2 : CertRW [.eq (.mul .zero (.var 0)) .zero] :=
    certCast (by simp [substTerm]) (certAllEqInst certMulZeroLeft (.var 0))
  let s1 := certMulSuccS (.var 0) (.var 1)
  let s2 := certAddCongLeft lhs rhs (.var 0)
  let s3 := certEqSymmApply (certMulSuccLeftAt (.var 1) (.var 0))
  have hb_tr := certEqTransApply_rwLen_le (certMulZero (.var 0)) (certEqSymmApply b2)
  have hb1 := certMulZero_rwLen_le (.var 0)
  have hb2s := certEqSymmApply_rwLen_le_s b2
  have hb2c : rwLen b2.1 = rwLen (certAllEqInst certMulZeroLeft (.var 0)).1 := certCast_rwLen _ _
  have hb2i := Nat.lt_of_le_of_lt (certAllEqInst_rwLen_le_s certMulZeroLeft (.var 0))
    (Nat.add_lt_add_left certMulZeroLeft_rwLen_lt _)
  have hsp := certEqStepPost_rwLen_le_s (A := .neq lhs rhs) rfl (certEqStepPre rfl s1 s2) s3
  have hspr := certEqStepPre_rwLen_le_s (A := .neq lhs rhs) rfl s1 s2
  have hs1 := certMulSuccS_rwLen_le (.var 0) (.var 1)
  have hs2 := certAddCongLeft_rwLen_le lhs rhs (.var 0)
  have hs3 := certEqSymmApply_rwLen_le_s (certMulSuccLeftAt (.var 1) (.var 0))
  have hs3m := Nat.lt_of_le_of_lt (certMulSuccLeftAt_rwLen_le (.var 1) (.var 0))
    (Nat.add_lt_add_left certMulSuccLeft_rwLen_lt _)
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_left hb_tr _) hsp) _) ?_
  dsimp only [s1, s2, s3] at hspr ⊢
  simp only [lhs, rhs, substTerm, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at hb1 hb2s hb2c hb2i hspr hs1 hs2 hs3 hs3m ⊢
  omega

/-- Capture-free instantiation of `certMulComm` at ANY terms `s, t`: `⊢ s * t = t * s`. -/
def certMulCommAt (s t : Term) : CertRW [.eq (.mul s t) (.mul t s)] :=
  let w := max 2 (max (maxVarTerm s) (maxVarTerm t)) + 1
  have h1w : 1 ∉ termVars (.var w) := by simp [termVars]; omega
  have hsub_wt : substTerm w s t = t := substTerm_of_gt_maxVar_s (by omega)
  have hw1 : (w == 1) = false := beq_false_of_ne (by omega)
  let p_wt : CertRW [.eq (.mul (.var w) t) (.mul t (.var w))] :=
    certCast (by simp [substTerm, hw1]) (certInst01Eq certMulComm (.var w) t h1w)
  let p_allw : CertRW [.all w (.eq (.mul (.var w) t) (.mul t (.var w)))] :=
    certAllNumIntro w rfl p_wt
  certCast (by simp [substTerm, hsub_wt]) (certAllEqInst p_allw s)

theorem certMulCommAt_rwLen_le (s t : Term) :
    rwLen (certMulCommAt s t).1 ≤ 2000 + 250 * termLen s + 250 * termLen t + rwLen certMulComm.1 := by
  unfold certMulCommAt
  dsimp only
  rw [certCast_rwLen]
  refine Nat.le_trans (certAllEqInst_rwLen_le_s _ s) ?_
  rw [certAllNumIntro_rwLen, certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left (certInst01Eq_rwLen_le certMulComm _ t _) _) _) ?_
  have hms := maxVarTerm_le_termLen s
  have hmt := maxVarTerm_le_termLen t
  have hsub_wt : substTerm (max 2 (max (maxVarTerm s) (maxVarTerm t)) + 1) s t = t :=
    substTerm_of_gt_maxVar_s (by omega)
  have hw1 : (max 2 (max (maxVarTerm s) (maxVarTerm t)) + 1 == 1) = false := beq_false_of_ne (by omega)
  have heq_rw : @rwLen [.all 0 (.all 1 (.eq (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))] certMulComm.1 =
      rwLen certMulComm.1 := rfl
  rw [heq_rw]
  simp only [substTerm, hw1, show (1 == 0) = false from rfl, Bool.false_eq_true, beq_self_eq_true,
    ↓reduceIte, hsub_wt, maxNumVarNNF, maxVarTerm, nnfLen, termLen]
  omega

/-- **Semiring Law 3 (`certMulOneRight`):** `⊢ ∀ v0, v0 * S(0) = v0`. -/
def mulOneRightForm : NNFForm :=
  .all 0 (.eq (.mul (.var 0) (.succ .zero)) (.var 0))

def certMulOneRight : CertRW [mulOneRightForm] :=
  let p1 : CertRW [.eq (.mul (.var 0) (.succ .zero)) (.add (.mul (.var 0) .zero) (.var 0))] :=
    certMulSuccS (.var 0) .zero
  let p2 : CertRW [.eq (.add (.mul (.var 0) .zero) (.var 0)) (.add .zero (.var 0))] :=
    certAddCongLeftApply (certMulZero (.var 0)) (.var 0)
  let p3 : CertRW [.eq (.add .zero (.var 0)) (.var 0)] :=
    certCast (by simp [substTerm]) (certAllEqInst certAddZeroLeft (.var 0))
  certAllNumIntro 0 rfl (certEqTransApply p1 (certEqTransApply p2 p3))

theorem certMulOneRight_rwLen_lt : rwLen certMulOneRight.1 < 2 ^ 17 := by
  unfold certMulOneRight
  dsimp only
  change rwLen (certAllNumIntro 0 rfl _).1 < 2 ^ 17
  rw [certAllNumIntro_rwLen]
  let p1 := certMulSuccS (.var 0) .zero
  let p2 := certAddCongLeftApply (certMulZero (.var 0)) (.var 0)
  let p3 : CertRW [.eq (.add .zero (.var 0)) (.var 0)] :=
    certCast (by simp [substTerm]) (certAllEqInst certAddZeroLeft (.var 0))
  have ht1 := certEqTransApply_rwLen_le p1 (certEqTransApply p2 p3)
  have ht2 := certEqTransApply_rwLen_le p2 p3
  have hp1 := certMulSuccS_rwLen_le (.var 0) .zero
  have hp2 := certAddCongLeftApply_rwLen_le (certMulZero (.var 0)) (.var 0)
  have hp2m := certMulZero_rwLen_le (.var 0)
  have hp3c : rwLen p3.1 = rwLen (certAllEqInst certAddZeroLeft (.var 0)).1 := certCast_rwLen _ _
  have hp3i := Nat.lt_of_le_of_lt (certAllEqInst_rwLen_le_s certAddZeroLeft (.var 0))
    (Nat.add_lt_add_left certAddZeroLeft_rwLen_lt _)
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left ht1 _) ?_
  dsimp only [p1, p2] at ht2 ⊢
  simp only [substTerm, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at ht2 hp1 hp2 hp2m hp3c hp3i ⊢
  omega

/-- **Semiring Law 4 (`certMulOneLeft`):** `⊢ ∀ v0, S(0) * v0 = v0`. -/
def mulOneLeftForm : NNFForm :=
  .all 0 (.eq (.mul (.succ .zero) (.var 0)) (.var 0))

def certMulOneLeft : CertRW [mulOneLeftForm] :=
  let p1 : CertRW [.eq (.mul (.succ .zero) (.var 0)) (.mul (.var 0) (.succ .zero))] :=
    certMulCommAt (.succ .zero) (.var 0)
  let p2 : CertRW [.eq (.mul (.var 0) (.succ .zero)) (.var 0)] :=
    certCast (by simp [substTerm]) (certAllEqInst certMulOneRight (.var 0))
  certAllNumIntro 0 rfl (certEqTransApply p1 p2)

theorem certMulOneLeft_rwLen_lt : rwLen certMulOneLeft.1 < 2 ^ 21 := by
  unfold certMulOneLeft
  dsimp only
  change rwLen (certAllNumIntro 0 rfl _).1 < 2 ^ 21
  rw [certAllNumIntro_rwLen]
  let p1 := certMulCommAt (.succ .zero) (.var 0)
  let p2 : CertRW [.eq (.mul (.var 0) (.succ .zero)) (.var 0)] :=
    certCast (by simp [substTerm]) (certAllEqInst certMulOneRight (.var 0))
  have ht := certEqTransApply_rwLen_le p1 p2
  have hp1 := Nat.lt_of_le_of_lt (certMulCommAt_rwLen_le (.succ .zero) (.var 0))
    (Nat.add_lt_add_left certMulComm_rwLen_lt _)
  have hp2c : rwLen p2.1 = rwLen (certAllEqInst certMulOneRight (.var 0)).1 := certCast_rwLen _ _
  have hp2i := Nat.lt_of_le_of_lt (certAllEqInst_rwLen_le_s certMulOneRight (.var 0))
    (Nat.add_lt_add_left certMulOneRight_rwLen_lt _)
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left ht _) ?_
  dsimp only [p1]
  simp only [substTerm, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at hp1 hp2c hp2i ⊢
  omega

/-- **Semiring Law 5 (`certMulLeftDistrib`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2, v0 * (v1 + v2) = v0 * v1 + v0 * v2` (by `certEqInd` on `v2`!). -/
def mulLeftDistribForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.eq (.mul (.var 0) (.add (.var 1) (.var 2)))
                              (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))))

def certMulLeftDistrib : CertRW [mulLeftDistribForm] :=
  let lhs : Term := .mul (.var 0) (.add (.var 1) (.var 2))
  let rhs : Term := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))
  -- Base (`v2 := 0`): `v0 * (v1 + 0) = v0 * v1 + v0 * 0`
  let b1 : CertRW [.eq (.mul (.var 0) (.add (.var 1) .zero)) (.mul (.var 0) (.var 1))] :=
    certMulCongRightApply (.var 0) (certAddZero (.var 1))
  let b2 : CertRW [.eq (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 1)) .zero)] :=
    certEqSymmApply (certAddZero (.mul (.var 0) (.var 1)))
  let b3 : CertRW [.eq (.add (.mul (.var 0) (.var 1)) .zero)
                       (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) .zero))] :=
    certAddCongRightApply (.mul (.var 0) (.var 1)) (certEqSymmApply (certMulZero (.var 0)))
  let pBase : CertRW [.eq (substTerm 2 .zero lhs) (substTerm 2 .zero rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) (certEqTransApply b1 (certEqTransApply b2 b3))
  -- Step (`v0 * (v1 + v2) = v0 * v1 + v0 * v2 → v0 * (v1 + S(v2)) = v0 * v1 + v0 * S(v2)`)
  let s1a : CertRW [.eq (.mul (.var 0) (.add (.var 1) (.succ (.var 2))))
                        (.mul (.var 0) (.succ (.add (.var 1) (.var 2))))] :=
    certMulCongRightApply (.var 0) (certAddSuccS (.var 1) (.var 2))
  let s1b : CertRW [.eq (.mul (.var 0) (.succ (.add (.var 1) (.var 2)))) (.add lhs (.var 0))] :=
    certMulSuccS (.var 0) (.add (.var 1) (.var 2))
  let s1 : CertRW [.eq (.mul (.var 0) (.add (.var 1) (.succ (.var 2)))) (.add lhs (.var 0))] :=
    certEqTransApply s1a s1b
  let s2 : CertRW [.neq lhs rhs, .eq (.add lhs (.var 0)) (.add rhs (.var 0))] :=
    certAddCongLeft lhs rhs (.var 0)
  let s3a : CertRW [.eq (.add rhs (.var 0))
                        (.add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2)) (.var 0)))] :=
    certAddAssocAt (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)) (.var 0)
  let s3b : CertRW [.eq (.add (.mul (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2)) (.var 0)))
                        (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.succ (.var 2))))] :=
    certAddCongRightApply (.mul (.var 0) (.var 1)) (certEqSymmApply (certMulSuccS (.var 0) (.var 2)))
  let s3 : CertRW [.eq (.add rhs (.var 0))
                       (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.succ (.var 2))))] :=
    certEqTransApply s3a s3b
  let pStep0 : CertRW [.neq lhs rhs,
                       .eq (.mul (.var 0) (.add (.var 1) (.succ (.var 2))))
                           (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.succ (.var 2))))] :=
    certEqStepPost rfl (certEqStepPre rfl s1 s2) s3
  let pStep : CertRW [.neq lhs rhs,
                      .eq (substTerm 2 (.succ (.var 2)) lhs) (substTerm 2 (.succ (.var 2)) rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) pStep0
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certEqInd 2 lhs rhs pBase pStep))

theorem certMulLeftDistrib_rwLen_lt : rwLen certMulLeftDistrib.1 < 2 ^ 18 := by
  unfold certMulLeftDistrib
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certEqInd 2 _ _ _ _))).1 < 2 ^ 18
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left (certEqInd_rwLen_le _ _ _ _ _) _) _) ?_
  simp only [certCast_rwLen, substTerm, beq_self_eq_true, show (0 == 2) = false from rfl,
    show (1 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  let lhs : Term := .mul (.var 0) (.add (.var 1) (.var 2))
  let rhs : Term := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))
  let b1 := certMulCongRightApply (.var 0) (certAddZero (.var 1))
  let b2 := certEqSymmApply (certAddZero (.mul (.var 0) (.var 1)))
  let b3 := certAddCongRightApply (.mul (.var 0) (.var 1)) (certEqSymmApply (certMulZero (.var 0)))
  let s1a := certMulCongRightApply (.var 0) (certAddSuccS (.var 1) (.var 2))
  let s1b := certMulSuccS (.var 0) (.add (.var 1) (.var 2))
  let s1 := certEqTransApply s1a s1b
  let s2 := certAddCongLeft lhs rhs (.var 0)
  let s3a := certAddAssocAt (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)) (.var 0)
  let s3b := certAddCongRightApply (.mul (.var 0) (.var 1)) (certEqSymmApply (certMulSuccS (.var 0) (.var 2)))
  let s3 := certEqTransApply s3a s3b
  have hb_t1 := certEqTransApply_rwLen_le b1 (certEqTransApply b2 b3)
  have hb_t2 := certEqTransApply_rwLen_le b2 b3
  have hb1 := certMulCongRightApply_rwLen_le (.var 0) (certAddZero (.var 1))
  have hb1a := certAddZero_rwLen_le (.var 1)
  have hb2 := certEqSymmApply_rwLen_le_s (certAddZero (.mul (.var 0) (.var 1)))
  have hb2a := certAddZero_rwLen_le (.mul (.var 0) (.var 1))
  have hb3 := certAddCongRightApply_rwLen_le (.mul (.var 0) (.var 1)) (certEqSymmApply (certMulZero (.var 0)))
  have hb3s := certEqSymmApply_rwLen_le_s (certMulZero (.var 0))
  have hb3m := certMulZero_rwLen_le (.var 0)
  have hsp := certEqStepPost_rwLen_le_s (A := .neq lhs rhs) rfl (certEqStepPre rfl s1 s2) s3
  have hspr := certEqStepPre_rwLen_le_s (A := .neq lhs rhs) rfl s1 s2
  have hs1 := certEqTransApply_rwLen_le s1a s1b
  have hs1a := certMulCongRightApply_rwLen_le (.var 0) (certAddSuccS (.var 1) (.var 2))
  have hs1aa := certAddSuccS_rwLen_le (.var 1) (.var 2)
  have hs1b := certMulSuccS_rwLen_le (.var 0) (.add (.var 1) (.var 2))
  have hs2 := certAddCongLeft_rwLen_le lhs rhs (.var 0)
  have hs3 := certEqTransApply_rwLen_le s3a s3b
  have hs3a := Nat.lt_of_le_of_lt (certAddAssocAt_rwLen_le (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)) (.var 0))
    (Nat.add_lt_add_left certAddAssoc_rwLen_lt _)
  have hs3b := certAddCongRightApply_rwLen_le (.mul (.var 0) (.var 1)) (certEqSymmApply (certMulSuccS (.var 0) (.var 2)))
  have hs3bs := certEqSymmApply_rwLen_le_s (certMulSuccS (.var 0) (.var 2))
  have hs3bm := certMulSuccS_rwLen_le (.var 0) (.var 2)
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add (Nat.add_le_add_left hb_t1 _) hsp) _) _) ?_
  dsimp only [b1, b2, b3, s1, s1a, s1b, s2, s3, s3a, s3b] at hb_t2 hspr hs1 hs3 ⊢
  simp only [lhs, rhs, nnfLen, termLen] at hb_t2 hb1 hb1a hb2 hb2a hb3 hb3s hb3m hspr hs1 hs1a hs1aa hs1b hs2 hs3 hs3a hs3b hs3bs hs3bm ⊢
  omega

/-- Capture-free instantiation of `certMulLeftDistrib` at ANY terms `a, b, c`:
    `⊢ a * (b + c) = a * b + a * c`. -/
def certMulLeftDistribAt (a b c : Term) :
    CertRW [.eq (.mul a (.add b c)) (.add (.mul a b) (.mul a c))] :=
  let w1 := max 3 (max (maxVarTerm a) (max (maxVarTerm b) (maxVarTerm c))) + 1
  let w2 := w1 + 1
  have h1w1 : 1 ∉ termVars (.var w1) := by simp [termVars]; omega
  have h2w1 : 2 ∉ termVars (.var w1) := by simp [termVars]; omega
  have h2w2 : 2 ∉ termVars (.var w2) := by simp [termVars]; omega
  have hw11 : (w1 == 1) = false := beq_false_of_ne (by omega)
  have hw12 : (w1 == 2) = false := beq_false_of_ne (by omega)
  have hw22 : (w2 == 2) = false := beq_false_of_ne (by omega)
  have hw1w2 : (w1 == w2) = false := beq_false_of_ne (by omega)
  have hsub_w2c : substTerm w2 b c = c := substTerm_of_gt_maxVar_s (by omega)
  have hsub_w1b : substTerm w1 a b = b := substTerm_of_gt_maxVar_s (by omega)
  have hsub_w1c : substTerm w1 a c = c := substTerm_of_gt_maxVar_s (by omega)
  let p_w1w2c : CertRW [.eq (.mul (.var w1) (.add (.var w2) c))
                            (.add (.mul (.var w1) (.var w2)) (.mul (.var w1) c))] :=
    certCast (by simp [substTerm, hw11, hw12, hw22])
      (certInst012Eq certMulLeftDistrib (.var w1) (.var w2) c h1w1 h2w1 h2w2)
  let p_allw2 : CertRW [.all w2 (.eq (.mul (.var w1) (.add (.var w2) c))
                                     (.add (.mul (.var w1) (.var w2)) (.mul (.var w1) c)))] :=
    certAllNumIntro w2 rfl p_w1w2c
  let p_w1bc : CertRW [.eq (.mul (.var w1) (.add b c))
                           (.add (.mul (.var w1) b) (.mul (.var w1) c))] :=
    certCast (by simp [substTerm, hw1w2, hsub_w2c]) (certAllEqInst p_allw2 b)
  let p_allw1 : CertRW [.all w1 (.eq (.mul (.var w1) (.add b c))
                                     (.add (.mul (.var w1) b) (.mul (.var w1) c)))] :=
    certAllNumIntro w1 rfl p_w1bc
  certCast (by simp [substTerm, hsub_w1b, hsub_w1c]) (certAllEqInst p_allw1 a)

theorem certMulLeftDistribAt_rwLen_le (a b c : Term) :
    rwLen (certMulLeftDistribAt a b c).1 ≤
      6000 + 800 * termLen a + 800 * termLen b + 800 * termLen c + rwLen certMulLeftDistrib.1 := by
  unfold certMulLeftDistribAt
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
  have hsub_w2c : substTerm w2 b c = c := substTerm_of_gt_maxVar_s (by omega)
  have hsub_w1b : substTerm w1 a b = b := substTerm_of_gt_maxVar_s (by omega)
  have hsub_w1c : substTerm w1 a c = c := substTerm_of_gt_maxVar_s (by omega)
  have hma := maxVarTerm_le_termLen a
  have hmb := maxVarTerm_le_termLen b
  have hmc := maxVarTerm_le_termLen c
  have ht0 := certTautAll2EqS_rwLen_le 1 2 rfl
    (substTerm 0 (.var w1) (.mul (.var 0) (.add (.var 1) (.var 2))))
    (substTerm 0 (.var w1) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))
  have ht1 := certTautAllEqS_rwLen_le 2
    (substTerm 1 (.var w2) (substTerm 0 (.var w1) (.mul (.var 0) (.add (.var 1) (.var 2)))))
    (substTerm 1 (.var w2) (substTerm 0 (.var w1) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))))
  have hmax1 : max (max w1 (max 1 2)) (max (max w1 1) (max w1 2)) = w1 := by omega
  have hmax2 : max 2 w1 = w1 := by omega
  have hmax3 : max 1 w1 = w1 := by omega
  have heq_rw : @rwLen [.all 0 (.all 1 (.all 2 (.eq (.mul (.var 0) (.add (.var 1) (.var 2)))
      (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))))] certMulLeftDistrib.1 =
      rwLen certMulLeftDistrib.1 := rfl
  rw [heq_rw]
  dsimp only [w2] at ht0 ht1 hw22 hw1w2 hsub_w2c
  dsimp only [w1] at ht0 ht1 hw11 hw12 hw22 hw1w2 hsub_w2c hsub_w1b hsub_w1c hmax1 hmax2 hmax3
  simp only [substNNF, substTerm, dualNNF, hw11, hw12, hw22, hw1w2, hsub_w2c, hsub_w1b, hsub_w1c,
    show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, maxNumVarNNF, maxVarTerm,
    hmax1, hmax2, hmax3, nnfLen, termLen] at ht0 ht1 ⊢
  omega

/-- **Semiring Law 6 (`certMulRightDistrib`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2, (v0 + v1) * v2 = v0 * v2 + v1 * v2` (via `certMulComm` + `certMulLeftDistrib`!). -/
def mulRightDistribForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.eq (.mul (.add (.var 0) (.var 1)) (.var 2))
                              (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))))

def certMulRightDistrib : CertRW [mulRightDistribForm] :=
  let p1 : CertRW [.eq (.mul (.add (.var 0) (.var 1)) (.var 2))
                       (.mul (.var 2) (.add (.var 0) (.var 1)))] :=
    certMulCommAt (.add (.var 0) (.var 1)) (.var 2)
  let p2 : CertRW [.eq (.mul (.var 2) (.add (.var 0) (.var 1)))
                       (.add (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)))] :=
    certMulLeftDistribAt (.var 2) (.var 0) (.var 1)
  let p3 : CertRW [.eq (.add (.mul (.var 2) (.var 0)) (.mul (.var 2) (.var 1)))
                       (.add (.mul (.var 0) (.var 2)) (.mul (.var 2) (.var 1)))] :=
    certAddCongLeftApply (certMulCommAt (.var 2) (.var 0)) (.mul (.var 2) (.var 1))
  let p4 : CertRW [.eq (.add (.mul (.var 0) (.var 2)) (.mul (.var 2) (.var 1)))
                       (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))] :=
    certAddCongRightApply (.mul (.var 0) (.var 2)) (certMulCommAt (.var 2) (.var 1))
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl
    (certEqTransApply p1 (certEqTransApply p2 (certEqTransApply p3 p4)))))

theorem certMulRightDistrib_rwLen_lt : rwLen certMulRightDistrib.1 < 2 ^ 23 := by
  unfold certMulRightDistrib
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl _))).1 < 2 ^ 23
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  let p1 := certMulCommAt (.add (.var 0) (.var 1)) (.var 2)
  let p2 := certMulLeftDistribAt (.var 2) (.var 0) (.var 1)
  let p3 := certAddCongLeftApply (certMulCommAt (.var 2) (.var 0)) (.mul (.var 2) (.var 1))
  let p4 := certAddCongRightApply (.mul (.var 0) (.var 2)) (certMulCommAt (.var 2) (.var 1))
  have ht1 := certEqTransApply_rwLen_le p1 (certEqTransApply p2 (certEqTransApply p3 p4))
  have ht2 := certEqTransApply_rwLen_le p2 (certEqTransApply p3 p4)
  have ht3 := certEqTransApply_rwLen_le p3 p4
  have hp1 := Nat.lt_of_le_of_lt (certMulCommAt_rwLen_le (.add (.var 0) (.var 1)) (.var 2))
    (Nat.add_lt_add_left certMulComm_rwLen_lt _)
  have hp2 := Nat.lt_of_le_of_lt (certMulLeftDistribAt_rwLen_le (.var 2) (.var 0) (.var 1))
    (Nat.add_lt_add_left certMulLeftDistrib_rwLen_lt _)
  have hp3 := certAddCongLeftApply_rwLen_le (certMulCommAt (.var 2) (.var 0)) (.mul (.var 2) (.var 1))
  have hp3c := Nat.lt_of_le_of_lt (certMulCommAt_rwLen_le (.var 2) (.var 0))
    (Nat.add_lt_add_left certMulComm_rwLen_lt _)
  have hp4 := certAddCongRightApply_rwLen_le (.mul (.var 0) (.var 2)) (certMulCommAt (.var 2) (.var 1))
  have hp4c := Nat.lt_of_le_of_lt (certMulCommAt_rwLen_le (.var 2) (.var 1))
    (Nat.add_lt_add_left certMulComm_rwLen_lt _)
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left ht1 _) _) _) ?_
  dsimp only [p1, p2, p3, p4] at ht2 ht3 ⊢
  simp only [nnfLen, termLen] at ht2 ht3 hp1 hp2 hp3 hp3c hp4 hp4c ⊢
  omega

/-- **Semiring Law 7 (`certMulAssoc`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2, (v0 * v1) * v2 = v0 * (v1 * v2)` (by `certEqInd` on `v2`!). -/
def mulAssocForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.eq (.mul (.mul (.var 0) (.var 1)) (.var 2))
                              (.mul (.var 0) (.mul (.var 1) (.var 2))))))

def certMulAssoc : CertRW [mulAssocForm] :=
  let lhs : Term := .mul (.mul (.var 0) (.var 1)) (.var 2)
  let rhs : Term := .mul (.var 0) (.mul (.var 1) (.var 2))
  -- Base (`v2 := 0`): `(v0 * v1) * 0 = v0 * (v1 * 0)`
  let b1 : CertRW [.eq (.mul (.mul (.var 0) (.var 1)) .zero) .zero] :=
    certMulZero (.mul (.var 0) (.var 1))
  let b2 : CertRW [.eq .zero (.mul (.var 0) .zero)] := certEqSymmApply (certMulZero (.var 0))
  let b3 : CertRW [.eq (.mul (.var 0) .zero) (.mul (.var 0) (.mul (.var 1) .zero))] :=
    certMulCongRightApply (.var 0) (certEqSymmApply (certMulZero (.var 1)))
  let pBase : CertRW [.eq (substTerm 2 .zero lhs) (substTerm 2 .zero rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) (certEqTransApply b1 (certEqTransApply b2 b3))
  -- Step (`(v0 * v1) * v2 = v0 * (v1 * v2) → (v0 * v1) * S(v2) = v0 * (v1 * S(v2))`)
  let s1 : CertRW [.eq (.mul (.mul (.var 0) (.var 1)) (.succ (.var 2)))
                       (.add lhs (.mul (.var 0) (.var 1)))] :=
    certMulSuccS (.mul (.var 0) (.var 1)) (.var 2)
  let s2 : CertRW [.neq lhs rhs,
                   .eq (.add lhs (.mul (.var 0) (.var 1))) (.add rhs (.mul (.var 0) (.var 1)))] :=
    certAddCongLeft lhs rhs (.mul (.var 0) (.var 1))
  let s3a : CertRW [.eq (.add rhs (.mul (.var 0) (.var 1)))
                        (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 1)))] :=
    certEqSymmApply (certMulLeftDistribAt (.var 0) (.mul (.var 1) (.var 2)) (.var 1))
  let s3b : CertRW [.eq (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 1)))
                        (.mul (.var 0) (.mul (.var 1) (.succ (.var 2))))] :=
    certMulCongRightApply (.var 0) (certEqSymmApply (certMulSuccS (.var 1) (.var 2)))
  let s3 : CertRW [.eq (.add rhs (.mul (.var 0) (.var 1)))
                       (.mul (.var 0) (.mul (.var 1) (.succ (.var 2))))] :=
    certEqTransApply s3a s3b
  let pStep0 : CertRW [.neq lhs rhs,
                       .eq (.mul (.mul (.var 0) (.var 1)) (.succ (.var 2)))
                           (.mul (.var 0) (.mul (.var 1) (.succ (.var 2))))] :=
    certEqStepPost rfl (certEqStepPre rfl s1 s2) s3
  let pStep : CertRW [.neq lhs rhs,
                      .eq (substTerm 2 (.succ (.var 2)) lhs) (substTerm 2 (.succ (.var 2)) rhs)] :=
    certCast (by simp [lhs, rhs, substTerm]) pStep0
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certEqInd 2 lhs rhs pBase pStep))

theorem certMulAssoc_rwLen_lt : rwLen certMulAssoc.1 < 2 ^ 19 := by
  unfold certMulAssoc
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certEqInd 2 _ _ _ _))).1 < 2 ^ 19
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left (certEqInd_rwLen_le _ _ _ _ _) _) _) ?_
  simp only [certCast_rwLen, substTerm, beq_self_eq_true, show (0 == 2) = false from rfl,
    show (1 == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  let lhs : Term := .mul (.mul (.var 0) (.var 1)) (.var 2)
  let rhs : Term := .mul (.var 0) (.mul (.var 1) (.var 2))
  let b1 := certMulZero (.mul (.var 0) (.var 1))
  let b2 := certEqSymmApply (certMulZero (.var 0))
  let b3 := certMulCongRightApply (.var 0) (certEqSymmApply (certMulZero (.var 1)))
  let s1 := certMulSuccS (.mul (.var 0) (.var 1)) (.var 2)
  let s2 := certAddCongLeft lhs rhs (.mul (.var 0) (.var 1))
  let s3a := certEqSymmApply (certMulLeftDistribAt (.var 0) (.mul (.var 1) (.var 2)) (.var 1))
  let s3b := certMulCongRightApply (.var 0) (certEqSymmApply (certMulSuccS (.var 1) (.var 2)))
  let s3 := certEqTransApply s3a s3b
  have hb_t1 := certEqTransApply_rwLen_le b1 (certEqTransApply b2 b3)
  have hb_t2 := certEqTransApply_rwLen_le b2 b3
  have hb1 := certMulZero_rwLen_le (.mul (.var 0) (.var 1))
  have hb2 := certEqSymmApply_rwLen_le_s (certMulZero (.var 0))
  have hb2m := certMulZero_rwLen_le (.var 0)
  have hb3 := certMulCongRightApply_rwLen_le (.var 0) (certEqSymmApply (certMulZero (.var 1)))
  have hb3s := certEqSymmApply_rwLen_le_s (certMulZero (.var 1))
  have hb3m := certMulZero_rwLen_le (.var 1)
  have hsp := certEqStepPost_rwLen_le_s (A := .neq lhs rhs) rfl (certEqStepPre rfl s1 s2) s3
  have hspr := certEqStepPre_rwLen_le_s (A := .neq lhs rhs) rfl s1 s2
  have hs1 := certMulSuccS_rwLen_le (.mul (.var 0) (.var 1)) (.var 2)
  have hs2 := certAddCongLeft_rwLen_le lhs rhs (.mul (.var 0) (.var 1))
  have hs3 := certEqTransApply_rwLen_le s3a s3b
  have hs3a := certEqSymmApply_rwLen_le_s (certMulLeftDistribAt (.var 0) (.mul (.var 1) (.var 2)) (.var 1))
  have hs3am := Nat.lt_of_le_of_lt (certMulLeftDistribAt_rwLen_le (.var 0) (.mul (.var 1) (.var 2)) (.var 1))
    (Nat.add_lt_add_left certMulLeftDistrib_rwLen_lt _)
  have hs3b := certMulCongRightApply_rwLen_le (.var 0) (certEqSymmApply (certMulSuccS (.var 1) (.var 2)))
  have hs3bs := certEqSymmApply_rwLen_le_s (certMulSuccS (.var 1) (.var 2))
  have hs3bm := certMulSuccS_rwLen_le (.var 1) (.var 2)
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add (Nat.add_le_add_left hb_t1 _) hsp) _) _) ?_
  dsimp only [b1, b2, b3, s1, s2, s3, s3a, s3b] at hb_t2 hspr hs3 ⊢
  simp only [lhs, rhs, nnfLen, termLen] at hb_t2 hb1 hb2 hb2m hb3 hb3s hb3m hspr hs1 hs2 hs3 hs3a hs3am hs3b hs3bs hs3bm ⊢
  omega

/-! ## Part 3: Implication-Equality Induction (`certImpEqInd`) & Additive Cancellation / Zero-Sum Laws -/

/-- Comprehension matrix body for `x ∈ V0 ↔ (l1 ≠ r1 ∨ l2 = r2)`. -/
def impEqCompBody (x : Nat) (l1 r1 l2 r2 : Term) : NNFForm :=
  .and (.or (.and (.eq l1 r1) (.neq l2 r2)) (.mem (.var x) 0))
       (.or (.nmem (.var x) 0) (.or (.neq l1 r1) (.eq l2 r2)))

/-- Universal comprehension equivalence for `(l1 = r1) → (l2 = r2)`. -/
def impEqCompAll (x : Nat) (l1 r1 l2 r2 : Term) : NNFForm :=
  .all x (impEqCompBody x l1 r1 l2 r2)

/-- Certified ACA₀ comprehension axiom for `(l1 = r1) → (l2 = r2)` via `Form.imp`. -/
def certImpEqComp (x : Nat) (l1 r1 l2 r2 : Term) :
    CertRW [.exSet 0 (impEqCompAll x l1 r1 l2 r2)] :=
  have heq : [nnf (compForm x (.imp (.eq l1 r1) (.eq l2 r2)) 0) .pos] =
      [.exSet 0 (impEqCompAll x l1 r1 l2 r2)] := rfl
  certCast heq ⟨.ca [] x (.imp (.eq l1 r1) (.eq l2 r2)) 0 rfl (by simp [allSetVars]),
    by simp only [checkDomain]; exact noShadowSeq_singleton rfl⟩

theorem certImpEqComp_rwLen_le (x : Nat) (l1 r1 l2 r2 : Term) :
    rwLen (certImpEqComp x l1 r1 l2 r2).1 ≤
      90 + 5 * x + 6 * termLen l1 + 6 * termLen r1 + 6 * termLen l2 + 6 * termLen r2 := by
  unfold certImpEqComp
  rw [certCast_rwLen]
  simp only [rwLen, strLen_CA, seqWidth_nil, seqWidth_one, groupWidth_three,
    compForm, nnf, asciiLen, nnfLen, termLen]
  omega

/-- Forward comprehension direction for `(l1 ≠ r1 ∨ l2 = r2)` at term `t`:
    `⊢ dualNNF (impEqCompAll x l1 r1 l2 r2), dualNNF ((l1 ≠ r1 ∨ l2 = r2)[x:=t]), t ∈ V0`. -/
def certImpEqCompFwd (x : Nat) (l1 r1 l2 r2 t : Term) :
    CertRW [dualNNF (impEqCompAll x l1 r1 l2 r2),
            .and (.eq (substTerm x t l1) (substTerm x t r1))
                 (.neq (substTerm x t l2) (substTerm x t r2)),
            .mem t 0] :=
  let a := NNFForm.neq (substTerm x t l1) (substTerm x t r1)
  let b := NNFForm.eq (substTerm x t l2) (substTerm x t r2)
  let phi : NNFForm := .or a b
  let dphi : NNFForm := .and (.eq (substTerm x t l1) (substTerm x t r1))
                             (.neq (substTerm x t l2) (substTerm x t r2))
  let side : List NNFForm := [dphi, .mem t 0]
  have hside : noShadowSeq side := noShadowSeq_pair rfl rfl
  let p1 : CertRW [phi, dphi, .mem t 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inr (Or.inl rfl); exact Or.inl rfl)
      (noShadowSeq_cons_of rfl hside) (certTautOrLit a b rfl rfl)
  let p2 : CertRW [.nmem t 0, dphi, .mem t 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_cons_of rfl hside) (certLitTaut (.mem t 0) rfl)
  let pAnd : CertRW [.and phi (.nmem t 0), dphi, .mem t 0] :=
    certAndIntro rfl rfl hside p1 p2
  let pOr : CertRW [.or (.and phi (.nmem t 0)) (.and (.mem t 0) dphi), dphi, .mem t 0] :=
    certOrIntroLeft (.and phi (.nmem t 0)) (.and (.mem t 0) dphi) rfl rfl hside pAnd
  have hsub : substNNF x t (dualNNF (impEqCompBody x l1 r1 l2 r2)) =
      .or (.and phi (.nmem t 0)) (.and (.mem t 0) dphi) := by
    change substNNF x t (.or (.and (.or (.neq l1 r1) (.eq l2 r2)) (.nmem (.var x) 0))
                             (.and (.mem (.var x) 0) (.and (.eq l1 r1) (.neq l2 r2)))) =
      .or (.and phi (.nmem t 0)) (.and (.mem t 0) dphi)
    simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, phi, dphi, a, b]
  let pOr' : CertRW (substNNF x t (dualNNF (impEqCompBody x l1 r1 l2 r2)) :: side) :=
    certCast (by rw [hsub]) pOr
  ⟨.exNum side x (dualNNF (impEqCompBody x l1 r1 l2 r2)) t rfl pOr'.1,
   ⟨noShadowSeq_cons_of rfl hside, pOr'.2⟩⟩

theorem certImpEqCompFwd_rwLen_le (x : Nat) (l1 r1 l2 r2 t : Term) :
    rwLen (certImpEqCompFwd x l1 r1 l2 r2 t).1 ≤
      420 + 12 * x + 30 * termLen l1 + 30 * termLen r1 + 30 * termLen l2 + 30 * termLen r2 +
        70 * termLen (substTerm x t l1) + 70 * termLen (substTerm x t r1) +
        70 * termLen (substTerm x t l2) + 70 * termLen (substTerm x t r2) + 40 * termLen t := by
  unfold certImpEqCompFwd
  dsimp only
  simp only [rwLen, strLen_Exists, certCast_rwLen, certOrIntroLeft_rwLen, certAndIntro_rwLen,
    certWk_rwLen, seqWidth_two, seqWidth_three, groupWidth_two]
  have h1 := certTautOrLit_rwLen_le (.neq (substTerm x t l1) (substTerm x t r1))
    (.eq (substTerm x t l2) (substTerm x t r2)) rfl rfl
  have h2 := certLitTaut_rwLen_le (.mem t 0) rfl
  simp only [impEqCompBody, dualNNF, nnfLen, termLen] at h1 h2 ⊢
  omega

/-- Backward comprehension direction for `(l1 ≠ r1 ∨ l2 = r2)` at term `t`:
    `⊢ dualNNF (impEqCompAll x l1 r1 l2 r2), t ∉ V0, (l1 ≠ r1 ∨ l2 = r2)[x:=t]`. -/
def certImpEqCompBwd (x : Nat) (l1 r1 l2 r2 t : Term) :
    CertRW [dualNNF (impEqCompAll x l1 r1 l2 r2),
            .nmem t 0,
            .or (.neq (substTerm x t l1) (substTerm x t r1))
                (.eq (substTerm x t l2) (substTerm x t r2))] :=
  let a := NNFForm.neq (substTerm x t l1) (substTerm x t r1)
  let b := NNFForm.eq (substTerm x t l2) (substTerm x t r2)
  let phi : NNFForm := .or a b
  let dphi : NNFForm := .and (.eq (substTerm x t l1) (substTerm x t r1))
                             (.neq (substTerm x t l2) (substTerm x t r2))
  let side : List NNFForm := [.nmem t 0, phi]
  have hside : noShadowSeq side := noShadowSeq_pair rfl rfl
  let p1 : CertRW [.mem t 0, .nmem t 0, phi] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl))
      (noShadowSeq_cons_of rfl hside) (certLitTaut (.nmem t 0) rfl)
  let p2 : CertRW [dphi, .nmem t 0, phi] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_cons_of rfl hside) (certTautOrLit a b rfl rfl)
  let pAnd : CertRW [.and (.mem t 0) dphi, .nmem t 0, phi] :=
    certAndIntro rfl rfl hside p1 p2
  let pOr : CertRW [.or (.and phi (.nmem t 0)) (.and (.mem t 0) dphi), .nmem t 0, phi] :=
    certOrIntroRight (.and phi (.nmem t 0)) (.and (.mem t 0) dphi) rfl rfl hside pAnd
  have hsub : substNNF x t (dualNNF (impEqCompBody x l1 r1 l2 r2)) =
      .or (.and phi (.nmem t 0)) (.and (.mem t 0) dphi) := by
    change substNNF x t (.or (.and (.or (.neq l1 r1) (.eq l2 r2)) (.nmem (.var x) 0))
                             (.and (.mem (.var x) 0) (.and (.eq l1 r1) (.neq l2 r2)))) =
      .or (.and phi (.nmem t 0)) (.and (.mem t 0) dphi)
    simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte, phi, dphi, a, b]
  let pOr' : CertRW (substNNF x t (dualNNF (impEqCompBody x l1 r1 l2 r2)) :: side) :=
    certCast (by rw [hsub]) pOr
  ⟨.exNum side x (dualNNF (impEqCompBody x l1 r1 l2 r2)) t rfl pOr'.1,
   ⟨noShadowSeq_cons_of rfl hside, pOr'.2⟩⟩

theorem certImpEqCompBwd_rwLen_le (x : Nat) (l1 r1 l2 r2 t : Term) :
    rwLen (certImpEqCompBwd x l1 r1 l2 r2 t).1 ≤
      420 + 12 * x + 30 * termLen l1 + 30 * termLen r1 + 30 * termLen l2 + 30 * termLen r2 +
        70 * termLen (substTerm x t l1) + 70 * termLen (substTerm x t r1) +
        70 * termLen (substTerm x t l2) + 70 * termLen (substTerm x t r2) + 40 * termLen t := by
  unfold certImpEqCompBwd
  dsimp only
  simp only [rwLen, strLen_Exists, certCast_rwLen, certOrIntroRight_rwLen, certAndIntro_rwLen,
    certWk_rwLen, seqWidth_two, seqWidth_three, groupWidth_two]
  have h1 := certLitTaut_rwLen_le (.nmem t 0) rfl
  have h2 := certTautOrLit_rwLen_le (.neq (substTerm x t l1) (substTerm x t r1))
    (.eq (substTerm x t l2) (substTerm x t r2)) rfl rfl
  simp only [impEqCompBody, dualNNF, nnfLen, termLen] at h1 h2 ⊢
  omega

/-- Local closed-form induction unpacker using `certTautOr`, `certTautAll`, and `certTautAllOrLitS`,
    with a public closed-form linear `rwLen` bound. -/
def certIndUnpackS (x : Nat) :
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
  let tStep : CertRW [dualNNF fStep, fStep] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
      (certTautAllOrLitS x (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl)
  let tAll : CertRW [dualNNF fAll, fAll] :=
    certTautAll x (.mem (.var x) 0) rfl
      (certLitTaut (substNNF x (.var (maxNumVarNNF (.all x (.mem (.var x) 0)) + 1)) (.mem (.var x) 0)) rfl)
  let tOr1 : CertRW [dualNNF (.or f0 fStep), .or f0 fStep] := certTautOr rfl rfl t0 tStep
  let tBody : CertRW [dualNNF indBody, indBody] := certTautOr rfl rfl tOr1 tAll
  let tBody' : CertRW [dualNNF (substSetNNF 0 0 indBody), substSetNNF 0 0 indBody] :=
    certCast (by rw [hsub]) tBody
  let pInst : CertRW [indBody] :=
    certCast (congrArg (· :: []) hsub)
      (certAllSetInstWithTaut 0 (inductionForm_noShadowing x 0) hfree tBody' pIA)
  let pU1 : CertRW [.or f0 fStep, fAll] :=
    certOrElimWithTaut rfl rfl noShadowSeq_nil tOr1 tAll pInst
  certOrElimWithTaut rfl rfl (noShadowSeq_singleton rfl) t0 tStep pU1

theorem certIndUnpackS_rwLen_le (x : Nat) :
    rwLen (certIndUnpackS x).1 ≤ 9500 + 1000 * x := by
  unfold certIndUnpackS
  dsimp only
  simp only [certOrElimWithTaut_rwLen, certCast_rwLen, certAllSetInstWithTaut_rwLen,
    certIndWrap_nil_rwLen, certWk_rwLen, seqWidth_two, seqWidth_three]
  have h_all := certTautAll_rwLen_le x (.mem (.var x) 0) rfl
    (certLitTaut (substNNF x (.var (maxNumVarNNF (.all x (.mem (.var x) 0)) + 1)) (.mem (.var x) 0)) rfl)
  have h_all_lit := certLitTaut_rwLen_le
    (substNNF x (.var (maxNumVarNNF (.all x (.mem (.var x) 0)) + 1)) (.mem (.var x) 0)) rfl
  have h_step := certTautAllOrLitS_rwLen_le x (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl
  have h_f0 := certLitTaut_rwLen_le (.nmem .zero 0) rfl
  have h_or1 := certTautOr_rwLen_le (a := .nmem .zero 0)
    (b := .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))) rfl rfl
    (certLitTaut (.nmem .zero 0) rfl)
    (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
      (certTautAllOrLitS x (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl))
  have h_body := certTautOr_rwLen_le
    (a := .or (.nmem .zero 0) (.ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))))
    (b := .all x (.mem (.var x) 0)) rfl rfl
    (certTautOr rfl rfl (certLitTaut (.nmem .zero 0) rfl)
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
        (certTautAllOrLitS x (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl)))
    (certTautAll x (.mem (.var x) 0) rfl
      (certLitTaut (substNNF x (.var (maxNumVarNNF (.all x (.mem (.var x) 0)) + 1)) (.mem (.var x) 0)) rfl))
  have hsub : substSetNNF 0 0
      (.or (.or (.nmem .zero 0) (.ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))))
           (.all x (.mem (.var x) 0))) =
      (.or (.or (.nmem .zero 0) (.ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0))))
           (.all x (.mem (.var x) 0))) := by
    simp [substSetNNF]
  have hseq4 : ∀ a b c d : NNFForm,
      seqWidth [a, b, c, d] = 5 + nnfLen a + nnfLen b + nnfLen c + nnfLen d := by
    intro a b c d; simp [seqWidth, groupWidth]; omega
  simp only [hsub, hseq4, certWk_rwLen, inductionForm, nnf, dualNNF,
    substNNF, substTerm, beq_self_eq_true, ↓reduceIte, maxNumVarNNF, maxVarTerm,
    nnfLen, termLen] at h_all h_all_lit h_step h_f0 h_or1 h_body ⊢
  omega

/-- **First-Order Equality-Implication Induction Combinator (`certImpEqInd`):**
    From base `⊢ (l1 ≠ r1 ∨ l2 = r2)[x:=0]` and step
    `⊢ (l1 = r1 ∧ l2 ≠ r2), (l1 ≠ r1 ∨ l2 = r2)[x:=S(x)]`,
    derives `⊢ ∀x (l1 ≠ r1 ∨ l2 = r2)` via `certIndUnpackS` + `certImpEqComp`! -/
def certImpEqInd (x : Nat) (l1 r1 l2 r2 : Term)
    (pBase : CertRW [.or (.neq (substTerm x .zero l1) (substTerm x .zero r1))
                         (.eq (substTerm x .zero l2) (substTerm x .zero r2))])
    (pStep : CertRW [.and (.eq l1 r1) (.neq l2 r2),
                     .or (.neq (substTerm x (.succ (.var x)) l1) (substTerm x (.succ (.var x)) r1))
                         (.eq (substTerm x (.succ (.var x)) l2) (substTerm x (.succ (.var x)) r2))]) :
    CertRW [.all x (.or (.neq l1 r1) (.eq l2 r2))] :=
  let dC := dualNNF (impEqCompAll x l1 r1 l2 r2)
  let phi : NNFForm := .or (.neq l1 r1) (.eq l2 r2)
  let dphi : NNFForm := .and (.eq l1 r1) (.neq l2 r2)
  let phi0 : NNFForm := .or (.neq (substTerm x .zero l1) (substTerm x .zero r1))
                            (.eq (substTerm x .zero l2) (substTerm x .zero r2))
  let phiS : NNFForm := .or (.neq (substTerm x (.succ (.var x)) l1) (substTerm x (.succ (.var x)) r1))
                            (.eq (substTerm x (.succ (.var x)) l2) (substTerm x (.succ (.var x)) r2))
  let pCA : CertRW [.exSet 0 (impEqCompAll x l1 r1 l2 r2)] := certImpEqComp x l1 r1 l2 r2
  let pInd : CertRW [.nmem .zero 0,
                     .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                     .all x (.mem (.var x) 0)] := certIndUnpackS x
  -- Base transfer: `⊢ dC, 0 ∈ V0`
  let pF0 : CertRW [dC, dualNNF phi0, .mem .zero 0] := certImpEqCompFwd x l1 r1 l2 r2 .zero
  let pF0' : CertRW [dualNNF phi0, dC, .mem .zero 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pF0
  let pBaseW : CertRW [phi0, dC, .mem .zero 0] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_triple rfl rfl rfl) pBase
  let pMem0 : CertRW [dC, .mem .zero 0] := certCut phi0 (noShadowSeq_pair rfl rfl) pBaseW pF0'
  -- Step transfer: `⊢ dC, x ∉ V0, S(x) ∈ V0`
  let pBx : CertRW [dC, .nmem (.var x) 0, phi] :=
    certCast (by simp only [dC, phi, substTerm_self]) (certImpEqCompBwd x l1 r1 l2 r2 (.var x))
  let pBx' : CertRW [phi, dC, .nmem (.var x) 0, phiS] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pBx
  let pStepW : CertRW [dphi, dC, .nmem (.var x) 0, phiS] :=
    certWk (fun f hf => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢; rcases hf with rfl | rfl <;> simp [dphi, phiS])
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pStep
  let pToS : CertRW [dC, .nmem (.var x) 0, phiS] :=
    certCut phi (noShadowSeq_triple rfl rfl rfl) pBx' pStepW
  let pToS' : CertRW [phiS, dC, .nmem (.var x) 0, .mem (.succ (.var x)) 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pToS
  let pFS : CertRW [dC, dualNNF phiS, .mem (.succ (.var x)) 0] :=
    certImpEqCompFwd x l1 r1 l2 r2 (.succ (.var x))
  let pFS' : CertRW [dualNNF phiS, dC, .nmem (.var x) 0, .mem (.succ (.var x)) 0] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pFS
  let pMemStep : CertRW [dC, .nmem (.var x) 0, .mem (.succ (.var x)) 0] :=
    certCut phiS (noShadowSeq_triple rfl rfl rfl) pToS' pFS'
  let pStepOr1 : CertRW [.or (.nmem (.var x) 0) (.mem (.succ (.var x)) 0), dC, .mem (.succ (.var x)) 0] :=
    certOrIntroLeft (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) pMemStep)
  let pStepOr2 : CertRW [.or (.nmem (.var x) 0) (.mem (.succ (.var x)) 0),
                         .or (.nmem (.var x) 0) (.mem (.succ (.var x)) 0), dC] :=
    certOrIntroRight (.nmem (.var x) 0) (.mem (.succ (.var x)) 0) rfl rfl (noShadowSeq_pair rfl rfl)
      (certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
        (noShadowSeq_triple rfl rfl rfl) pStepOr1)
  let pStepOr : CertRW [.or (.nmem (.var x) 0) (.mem (.succ (.var x)) 0), dC] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_pair rfl rfl) pStepOr2
  let stepBody : NNFForm := .or (.nmem (.var x) 0) (.mem (.succ (.var x)) 0)
  let pStepOr' : CertRW [substNNF x (.var x) stepBody, dC] :=
    certCast (by simp [stepBody, substNNF, substTerm]) pStepOr
  have hx_dC : ∀ q ∈ [dC], x ∉ freeVarsNNF q := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp [dC, impEqCompAll, dualNNF, freeVarsNNF]
  have hx_sb : x ∉ freeVarsNNF (.all x stepBody) := by simp [freeVarsNNF]
  let pAllStep : CertRW [.all x stepBody, dC] :=
    ⟨.allNum [dC] x stepBody x (freeForTermNNF_self x stepBody) hx_dC hx_sb pStepOr'.1,
     ⟨noShadowSeq_pair rfl rfl, pStepOr'.2⟩⟩
  -- Cut base and step against `pInd` to get `⊢ dC, ∀x (x ∈ V0)`
  let pMem0W : CertRW [.mem .zero 0, dC, .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                       .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pMem0
  let pIndW : CertRW [.nmem .zero 0, dC, .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                      .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_cons_of rfl (noShadowSeq_triple rfl rfl rfl)) pInd
  let pAfter0 : CertRW [dC, .ex x (.and (.mem (.var x) 0) (.nmem (.succ (.var x)) 0)),
                        .all x (.mem (.var x) 0)] :=
    certCut (.mem .zero 0) (noShadowSeq_triple rfl rfl rfl) pMem0W pIndW
  let pAllStepW : CertRW [.all x stepBody, dC, .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pAllStep
  let pAfter0' : CertRW [dualNNF (.all x stepBody), dC, .all x (.mem (.var x) 0)] :=
    certWk (fun f hf => by simp [stepBody, dualNNF] at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pAfter0
  let pAllMem : CertRW [dC, .all x (.mem (.var x) 0)] :=
    certCut (.all x stepBody) (noShadowSeq_pair rfl rfl) pAllStepW pAfter0'
  -- Transfer `∀x (x ∈ V0)` back to `∀x phi`
  let pBxSw : CertRW [.nmem (.var x) 0, dC, phi] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pBx
  let pBxSub : CertRW [substNNF x (.var x) (.nmem (.var x) 0), dC, phi] :=
    certCast (by simp [substNNF, substTerm]) pBxSw
  let pExNmem : CertRW [.ex x (.nmem (.var x) 0), dC, phi] :=
    ⟨.exNum [dC, phi] x (.nmem (.var x) 0) (.var x) rfl pBxSub.1,
     ⟨noShadowSeq_triple rfl rfl rfl, pBxSub.2⟩⟩
  let pAllMemW : CertRW [.all x (.mem (.var x) 0), dC, phi] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pAllMem
  let pPhiC : CertRW [dC, phi] :=
    certCut (.all x (.mem (.var x) 0)) (noShadowSeq_pair rfl rfl) pAllMemW pExNmem
  let pPhiC' : CertRW [substNNF x (.var x) phi, dC] :=
    certCast (by rw [substNNF_self])
      (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pPhiC)
  have hx_phi : x ∉ freeVarsNNF (.all x phi) := by simp [freeVarsNNF]
  let pAllPhiC : CertRW [.all x phi, dC] :=
    ⟨.allNum [dC] x phi x (freeForTermNNF_self x phi) hx_dC hx_phi pPhiC'.1,
     ⟨noShadowSeq_pair rfl rfl, pPhiC'.2⟩⟩
  let pAllPhiC' : CertRW [dC, .all x phi] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) pAllPhiC
  have hsubS : substSetNNF 0 0 dC = dC := by
    simp [dC, impEqCompAll, impEqCompBody, dualNNF, substSetNNF]
  have hfreeS : freeForSetNNF 0 0 dC = true := by
    simp [dC, impEqCompAll, impEqCompBody, dualNNF, freeForSetNNF]
  have h0_side : ∀ q ∈ [.all x phi], 0 ∉ freeSetVarsNNF q := by
    intro q hq; simp only [List.mem_singleton] at hq; subst hq; simp [phi, freeSetVarsNNF]
  have h0_f : 0 ∉ freeSetVarsNNF (.allSet 0 dC) := by simp [freeSetVarsNNF]
  let pAllPhiCSub : CertRW [substSetNNF 0 0 dC, .all x phi] :=
    certCast (by rw [hsubS]) pAllPhiC'
  let pAllSet : CertRW [.allSet 0 dC, .all x phi] :=
    ⟨.allSet [.all x phi] 0 dC 0 hfreeS h0_side h0_f pAllPhiCSub.1,
     ⟨noShadowSeq_pair rfl rfl, pAllPhiCSub.2⟩⟩
  certMP (A := .exSet 0 (impEqCompAll x l1 r1 l2 r2)) rfl rfl pAllSet pCA

theorem certImpEqInd_rwLen_le (x : Nat) (l1 r1 l2 r2 : Term)
    (pBase : CertRW [.or (.neq (substTerm x .zero l1) (substTerm x .zero r1))
                         (.eq (substTerm x .zero l2) (substTerm x .zero r2))])
    (pStep : CertRW [.and (.eq l1 r1) (.neq l2 r2),
                     .or (.neq (substTerm x (.succ (.var x)) l1) (substTerm x (.succ (.var x)) r1))
                         (.eq (substTerm x (.succ (.var x)) l2) (substTerm x (.succ (.var x)) r2))]) :
    rwLen (certImpEqInd x l1 r1 l2 r2 pBase pStep).1 ≤
      15000 + 1700 * x +
        420 * termLen l1 + 420 * termLen r1 + 420 * termLen l2 + 420 * termLen r2 +
        140 * termLen (substTerm x .zero l1) + 140 * termLen (substTerm x .zero r1) +
        140 * termLen (substTerm x .zero l2) + 140 * termLen (substTerm x .zero r2) +
        140 * termLen (substTerm x (.succ (.var x)) l1) +
        140 * termLen (substTerm x (.succ (.var x)) r1) +
        140 * termLen (substTerm x (.succ (.var x)) l2) +
        140 * termLen (substTerm x (.succ (.var x)) r2) +
        rwLen pBase.1 + rwLen pStep.1 := by
  unfold certImpEqInd
  dsimp only
  simp only [certMP_rwLen, certCut_rwLen, dualNNF, certWk_rwLen, certCast_rwLen,
    certOrIntroLeft_rwLen, certOrIntroRight_rwLen, rwLen, strLen_All, strLen_Exists,
    seqWidth_one, seqWidth_two, seqWidth_three, groupWidth_two]
  have h_ca := certImpEqComp_rwLen_le x l1 r1 l2 r2
  have h_ind := certIndUnpackS_rwLen_le x
  have h_f0 := certImpEqCompFwd_rwLen_le x l1 r1 l2 r2 .zero
  have h_bx := certImpEqCompBwd_rwLen_le x l1 r1 l2 r2 (.var x)
  have h_fs := certImpEqCompFwd_rwLen_le x l1 r1 l2 r2 (.succ (.var x))
  have hl1 := substTerm_self x l1
  have hr1 := substTerm_self x r1
  have hl2 := substTerm_self x l2
  have hr2 := substTerm_self x r2
  simp only [hl1, hr1, hl2, hr2] at h_bx
  simp only [impEqCompAll, impEqCompBody, dualNNF, nnfLen, termLen] at h_ca h_ind h_f0 h_bx h_fs ⊢
  omega

/-- **Cancellation Law 8 (`certAddCancelRight`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2, (v0 + v2 ≠ v1 + v2) ∨ (v0 = v1)` (by `certImpEqInd` on `v2` + `succinj`!). -/
def addCancelRightForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.or (.neq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)))
                              (.eq (.var 0) (.var 1)))))

def certAddCancelRight : CertRW [addCancelRightForm] :=
  let l1 : Term := .add (.var 0) (.var 2)
  let r1 : Term := .add (.var 1) (.var 2)
  let l2 : Term := .var 0
  let r2 : Term := .var 1
  -- Base (`v2 := 0`): `⊢ (v0 + 0 ≠ v1 + 0) ∨ (v0 = v1)`
  let b_eq : CertRW [.neq (.add (.var 0) .zero) (.add (.var 1) .zero), .eq (.var 0) (.var 1)] :=
    certEqStepPost rfl
      (certEqStepPre rfl (certEqSymmApply (certAddZero (.var 0)))
        (certLitTaut (.eq (.add (.var 0) .zero) (.add (.var 1) .zero)) rfl))
      (certAddZero (.var 1))
  let pBase : CertRW [.or (.neq (substTerm 2 .zero l1) (substTerm 2 .zero r1))
                          (.eq (substTerm 2 .zero l2) (substTerm 2 .zero r2))] :=
    certCast (by simp [l1, r1, l2, r2, substTerm]) (certPackOr rfl rfl b_eq)
  -- Step: `⊢ (v0 + v2 = v1 + v2) ∧ (v0 ≠ v1), (v0 + S(v2) ≠ v1 + S(v2)) ∨ (v0 = v1)`
  let s1 : CertRW [.neq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2))),
                   .eq (.succ l1) (.succ r1)] :=
    certEqStepPost rfl
      (certEqStepPre rfl (certEqSymmApply (certAddSuccS (.var 0) (.var 2)))
        (certLitTaut (.eq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2)))) rfl))
      (certAddSuccS (.var 1) (.var 2))
  let s1W : CertRW [.eq (.succ l1) (.succ r1),
                    .neq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2))),
                    .eq l1 r1] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) s1
  let sInjW : CertRW [.neq (.succ l1) (.succ r1),
                      .neq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2))),
                      .eq l1 r1] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) (certSuccInjS l1 r1)
  let sCancel : CertRW [.neq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2))),
                        .eq l1 r1] :=
    certCut (.eq (.succ l1) (.succ r1)) (noShadowSeq_pair rfl rfl) s1W sInjW
  let sBranch1 : CertRW [.eq l1 r1,
                         .or (.neq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2))))
                             (.eq l2 r2)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
      (certOrIntroLeft (.neq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2))))
        (.eq l2 r2) rfl rfl (noShadowSeq_singleton rfl) sCancel)
  let sBranch2 : CertRW [.neq l2 r2,
                         .or (.neq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2))))
                             (.eq l2 r2)] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
      (certOrIntroRight (.neq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2))))
        (.eq l2 r2) rfl rfl (noShadowSeq_singleton rfl)
        (certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl)
          (certLitTaut (.eq l2 r2) rfl)))
  let pStep0 : CertRW [.and (.eq l1 r1) (.neq l2 r2),
                       .or (.neq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2))))
                           (.eq l2 r2)] :=
    certAndIntro rfl rfl (noShadowSeq_singleton rfl) sBranch1 sBranch2
  let pStep : CertRW [.and (.eq l1 r1) (.neq l2 r2),
                      .or (.neq (substTerm 2 (.succ (.var 2)) l1) (substTerm 2 (.succ (.var 2)) r1))
                          (.eq (substTerm 2 (.succ (.var 2)) l2) (substTerm 2 (.succ (.var 2)) r2))] :=
    certCast (by simp [l1, r1, l2, r2, substTerm]) pStep0
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certImpEqInd 2 l1 r1 l2 r2 pBase pStep))

theorem certAddCancelRight_rwLen_lt : rwLen certAddCancelRight.1 < 2 ^ 17 := by
  unfold certAddCancelRight
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certImpEqInd 2 _ _ _ _ _ _))).1 < 2 ^ 17
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.add_le_add_left (certImpEqInd_rwLen_le _ _ _ _ _ _ _) _) _) ?_
  simp only [certCast_rwLen, certPackOr_rwLen, certAndIntro_rwLen, certCut_rwLen, dualNNF,
    certWk_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen, seqWidth_one, seqWidth_two,
    substTerm, beq_self_eq_true, show (0 == 2) = false from rfl, show (1 == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte]
  let l1 : Term := .add (.var 0) (.var 2)
  let r1 : Term := .add (.var 1) (.var 2)
  let l2 : Term := .var 0
  let r2 : Term := .var 1
  have hb_post := certEqStepPost_rwLen_le_s (A := .neq (.add (.var 0) .zero) (.add (.var 1) .zero)) rfl
    (certEqStepPre rfl (certEqSymmApply (certAddZero (.var 0)))
      (certLitTaut (.eq (.add (.var 0) .zero) (.add (.var 1) .zero)) rfl))
    (certAddZero (.var 1))
  have hb_pre := certEqStepPre_rwLen_le_s (A := .neq (.add (.var 0) .zero) (.add (.var 1) .zero)) rfl
    (certEqSymmApply (certAddZero (.var 0)))
    (certLitTaut (.eq (.add (.var 0) .zero) (.add (.var 1) .zero)) rfl)
  have hb1 := certEqSymmApply_rwLen_le_s (certAddZero (.var 0))
  have hb1a := certAddZero_rwLen_le (.var 0)
  have hb2 := certLitTaut_rwLen_le (.eq (.add (.var 0) .zero) (.add (.var 1) .zero)) rfl
  have hb3 := certAddZero_rwLen_le (.var 1)
  have hs_post := certEqStepPost_rwLen_le_s
    (A := .neq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2)))) rfl
    (certEqStepPre rfl (certEqSymmApply (certAddSuccS (.var 0) (.var 2)))
      (certLitTaut (.eq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2)))) rfl))
    (certAddSuccS (.var 1) (.var 2))
  have hs_pre := certEqStepPre_rwLen_le_s
    (A := .neq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2)))) rfl
    (certEqSymmApply (certAddSuccS (.var 0) (.var 2)))
    (certLitTaut (.eq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2)))) rfl)
  have hs1 := certEqSymmApply_rwLen_le_s (certAddSuccS (.var 0) (.var 2))
  have hs1a := certAddSuccS_rwLen_le (.var 0) (.var 2)
  have hs2 := certLitTaut_rwLen_le (.eq (.add (.var 0) (.succ (.var 2))) (.add (.var 1) (.succ (.var 2)))) rfl
  have hs3 := certAddSuccS_rwLen_le (.var 1) (.var 2)
  have hsi := certSuccInjS_rwLen_le l1 r1
  have hlt := certLitTaut_rwLen_le (.eq l2 r2) rfl
  simp only [l1, r1, l2, r2, dualNNF, nnfLen, termLen] at hb_post hb_pre hb1 hb1a hb2 hb3 hs_post hs_pre hs1 hs1a hs2 hs3 hsi hlt ⊢
  omega

/-- Instantiated right-cancellation sequent `⊢ v0 + v2 ≠ v1 + v2, v0 = v1`. -/
def certCancelRInst :
    CertRW [.neq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)), .eq (.var 0) (.var 1)] :=
  let a : NNFForm := .neq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))
  let b : NNFForm := .eq (.var 0) (.var 1)
  let t0 : CertRW [dualNNF (substNNF 0 (.var 0) (.all 1 (.all 2 (.or a b)))),
                   substNNF 0 (.var 0) (.all 1 (.all 2 (.or a b)))] :=
    certCast (by rw [substNNF_self]) (certTautAll2OrLitS 1 2 rfl a b rfl rfl)
  let p12 : CertRW [.all 1 (.all 2 (.or a b))] :=
    certCast (by rw [substNNF_self]) (certAllNumInstWithTaut (.var 0) rfl (freeForTermNNF_self 0 _) t0 certAddCancelRight)
  let t1 : CertRW [dualNNF (substNNF 1 (.var 1) (.all 2 (.or a b))),
                   substNNF 1 (.var 1) (.all 2 (.or a b))] :=
    certCast (by rw [substNNF_self]) (certTautAllOrLitS 2 a b rfl rfl)
  let p2 : CertRW [.all 2 (.or a b)] :=
    certCast (by rw [substNNF_self]) (certAllNumInstWithTaut (.var 1) rfl (freeForTermNNF_self 1 _) t1 p12)
  let t2 : CertRW [dualNNF (substNNF 2 (.var 2) (.or a b)), substNNF 2 (.var 2) (.or a b)] :=
    certCast (by rw [substNNF_self]) (certTautOrLit a b rfl rfl)
  let pOr : CertRW [.or a b] :=
    certCast (by rw [substNNF_self]) (certAllNumInstWithTaut (.var 2) rfl (freeForTermNNF_self 2 _) t2 p2)
  certOrElimLit rfl rfl pOr

theorem certCancelRInst_rwLen_lt : rwLen certCancelRInst.1 < 2 ^ 18 := by
  unfold certCancelRInst
  dsimp only
  refine Nat.lt_of_le_of_lt (certOrElimLit_rwLen_le rfl rfl _) ?_
  simp only [certCast_rwLen, certAllNumInstWithTaut_rwLen]
  let a : NNFForm := .neq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))
  let b : NNFForm := .eq (.var 0) (.var 1)
  have ht0 := certTautAll2OrLitS_rwLen_le 1 2 rfl a b rfl rfl
  have ht1 := certTautAllOrLitS_rwLen_le 2 a b rfl rfl
  have ht2 := certTautOrLit_rwLen_le a b rfl rfl
  have hcr := certAddCancelRight_rwLen_lt
  have heq_rw : @rwLen [.all 0 (.all 1 (.all 2 (.or a b)))] certAddCancelRight.1 =
      rwLen certAddCancelRight.1 := rfl
  rw [heq_rw]
  have hmax : max 1 (max 2 (max (max (max 0 2) (max 1 2)) (max 0 1))) = 2 := rfl
  simp only [a, b, dualNNF, substNNF, substTerm, maxNumVarNNF, maxVarTerm, hmax,
    show (0 == 1) = false from rfl, show (1 == 0) = false from rfl,
    show (0 == 2) = false from rfl, show (2 == 0) = false from rfl,
    show (1 == 2) = false from rfl, show (2 == 1) = false from rfl,
    show (2 + 1 == 2) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, nnfLen, termLen] at ht0 ht1 ht2 ⊢
  omega

/-- **Cancellation Law 9 (`certAddCancelLeft`):**
    `⊢ ∀ v0 ∀ v1 ∀ v2, (v2 + v0 ≠ v2 + v1) ∨ (v0 = v1)` (via `certAddComm` + `certAddCancelRight`!). -/
def addCancelLeftForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.or (.neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1)))
                              (.eq (.var 0) (.var 1)))))

def certAddCancelLeft : CertRW [addCancelLeftForm] :=
  let a : NNFForm := .neq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))
  let b : NNFForm := .eq (.var 0) (.var 1)
  -- Bridge `v2 + v0 = v2 + v1 → v0 + v2 = v1 + v2` via `certAddCommAt`
  let pBridge : CertRW [.neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1)),
                        .eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2))] :=
    certEqStepPost rfl
      (certEqStepPre rfl (certAddCommAt (.var 0) (.var 2))
        (certLitTaut (.eq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))) rfl))
      (certAddCommAt (.var 2) (.var 1))
  let pBridgeW : CertRW [.eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)),
                         .neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1)), b] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp)
      (noShadowSeq_triple rfl rfl rfl) pBridge
  let pCancelRW : CertRW [a, .neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1)), b] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl <;> simp [a, b])
      (noShadowSeq_triple rfl rfl rfl) certCancelRInst
  let pCancelL : CertRW [.neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1)), b] :=
    certCut (.eq (.add (.var 0) (.var 2)) (.add (.var 1) (.var 2)))
      (noShadowSeq_pair rfl rfl) pBridgeW pCancelRW
  certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl (certPackOr rfl rfl pCancelL)))

theorem certAddCancelLeft_rwLen_lt : rwLen certAddCancelLeft.1 < 2 ^ 20 := by
  unfold certAddCancelLeft
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certAllNumIntro 1 rfl (certAllNumIntro 2 rfl _))).1 < 2 ^ 20
  rw [certAllNumIntro_rwLen, certAllNumIntro_rwLen, certAllNumIntro_rwLen]
  simp only [certPackOr_rwLen, certCut_rwLen, dualNNF, certWk_rwLen, seqWidth_two]
  have hcr := certCancelRInst_rwLen_lt
  have hbp := certEqStepPost_rwLen_le_s (A := .neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))) rfl
    (certEqStepPre rfl (certAddCommAt (.var 0) (.var 2))
      (certLitTaut (.eq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))) rfl))
    (certAddCommAt (.var 2) (.var 1))
  have hbpr := certEqStepPre_rwLen_le_s (A := .neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))) rfl
    (certAddCommAt (.var 0) (.var 2))
    (certLitTaut (.eq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))) rfl)
  have hc1 := Nat.lt_of_le_of_lt (certAddCommAt_rwLen_le (.var 0) (.var 2))
    (Nat.add_lt_add_left certAddComm_rwLen_lt _)
  have hc2 := Nat.lt_of_le_of_lt (certAddCommAt_rwLen_le (.var 2) (.var 1))
    (Nat.add_lt_add_left certAddComm_rwLen_lt _)
  have hlt := certLitTaut_rwLen_le (.eq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))) rfl
  have hbpr' := Nat.le_trans hbpr (Nat.add_le_add_left hlt _)
  simp only [nnfLen, termLen] at hbp hbpr' hc1 hc2 ⊢
  omega

/-- **Zero-Sum Law 10 (`certAddEqZeroLeft`):**
    `⊢ ∀ v0 ∀ v1, (v0 + v1 ≠ 0) ∨ (v0 = 0)` (by `certImpEqInd` on `v1` + `succnonzero`!). -/
def addEqZeroLeftForm : NNFForm :=
  .all 0 (.all 1 (.or (.neq (.add (.var 0) (.var 1)) .zero) (.eq (.var 0) .zero)))

def certAddEqZeroLeft : CertRW [addEqZeroLeftForm] :=
  let l1 : Term := .add (.var 0) (.var 1)
  let r1 : Term := .zero
  let l2 : Term := .var 0
  let r2 : Term := .zero
  -- Base (`v1 := 0`): `⊢ (v0 + 0 ≠ 0) ∨ (v0 = 0)`
  let b_eq : CertRW [.neq (.add (.var 0) .zero) .zero, .eq (.var 0) .zero] :=
    certEqStepPre rfl (certEqSymmApply (certAddZero (.var 0)))
      (certLitTaut (.eq (.add (.var 0) .zero) .zero) rfl)
  let pBase : CertRW [.or (.neq (substTerm 1 .zero l1) (substTerm 1 .zero r1))
                          (.eq (substTerm 1 .zero l2) (substTerm 1 .zero r2))] :=
    certCast (by simp [l1, r1, l2, r2, substTerm]) (certPackOr rfl rfl b_eq)
  -- Step (`v1 → S(v1)`): `v0 + S(v1) = S(v0 + v1) ≠ 0`, so `⊢ v0 + S(v1) ≠ 0` directly!
  let s1 : CertRW [.neq (.add (.var 0) (.succ (.var 1))) .zero,
                   .eq (.succ (.add (.var 0) (.var 1))) .zero] :=
    certEqStepPre rfl (certEqSymmApply (certAddSuccS (.var 0) (.var 1)))
      (certLitTaut (.eq (.add (.var 0) (.succ (.var 1))) .zero) rfl)
  let s1W : CertRW [.eq (.succ (.add (.var 0) (.var 1))) .zero,
                    .neq (.add (.var 0) (.succ (.var 1))) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact hf.symm) (noShadowSeq_pair rfl rfl) s1
  let sNZ : CertRW [.neq (.succ (.add (.var 0) (.var 1))) .zero,
                    .neq (.add (.var 0) (.succ (.var 1))) .zero] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inl hf) (noShadowSeq_pair rfl rfl)
      (certSuccNonZero (.add (.var 0) (.var 1)))
  let sNe : CertRW [.neq (.add (.var 0) (.succ (.var 1))) .zero] :=
    certCut (.eq (.succ (.add (.var 0) (.var 1))) .zero) (noShadowSeq_singleton rfl) s1W sNZ
  let sOr : CertRW [.or (.neq (.add (.var 0) (.succ (.var 1))) .zero) (.eq (.var 0) .zero)] :=
    certOrIntroLeft (.neq (.add (.var 0) (.succ (.var 1))) .zero) (.eq (.var 0) .zero)
      rfl rfl noShadowSeq_nil sNe
  let pStep0 : CertRW [.and (.eq l1 r1) (.neq l2 r2),
                       .or (.neq (.add (.var 0) (.succ (.var 1))) .zero) (.eq (.var 0) .zero)] :=
    certWk (fun f hf => by simp at hf ⊢; exact Or.inr hf) (noShadowSeq_pair rfl rfl) sOr
  let pStep : CertRW [.and (.eq l1 r1) (.neq l2 r2),
                      .or (.neq (substTerm 1 (.succ (.var 1)) l1) (substTerm 1 (.succ (.var 1)) r1))
                          (.eq (substTerm 1 (.succ (.var 1)) l2) (substTerm 1 (.succ (.var 1)) r2))] :=
    certCast (by simp [l1, r1, l2, r2, substTerm]) pStep0
  certAllNumIntro 0 rfl (certImpEqInd 1 l1 r1 l2 r2 pBase pStep)

theorem certAddEqZeroLeft_rwLen_lt : rwLen certAddEqZeroLeft.1 < 2 ^ 16 := by
  unfold certAddEqZeroLeft
  dsimp only
  change rwLen (certAllNumIntro 0 rfl (certImpEqInd 1 _ _ _ _ _ _)).1 < 2 ^ 16
  rw [certAllNumIntro_rwLen]
  refine Nat.lt_of_le_of_lt (Nat.add_le_add_left (certImpEqInd_rwLen_le _ _ _ _ _ _ _) _) ?_
  simp only [certCast_rwLen, certPackOr_rwLen, certCut_rwLen, dualNNF, certWk_rwLen,
    certOrIntroLeft_rwLen, seqWidth_nil, seqWidth_one,
    substTerm, beq_self_eq_true, show (0 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hb_pre := certEqStepPre_rwLen_le_s (A := .neq (.add (.var 0) .zero) .zero) rfl
    (certEqSymmApply (certAddZero (.var 0)))
    (certLitTaut (.eq (.add (.var 0) .zero) .zero) rfl)
  have hb1 := certEqSymmApply_rwLen_le_s (certAddZero (.var 0))
  have hb1a := certAddZero_rwLen_le (.var 0)
  have hb2 := certLitTaut_rwLen_le (.eq (.add (.var 0) .zero) .zero) rfl
  have hs_pre := certEqStepPre_rwLen_le_s (A := .neq (.add (.var 0) (.succ (.var 1))) .zero) rfl
    (certEqSymmApply (certAddSuccS (.var 0) (.var 1)))
    (certLitTaut (.eq (.add (.var 0) (.succ (.var 1))) .zero) rfl)
  have hs1 := certEqSymmApply_rwLen_le_s (certAddSuccS (.var 0) (.var 1))
  have hs1a := certAddSuccS_rwLen_le (.var 0) (.var 1)
  have hs2 := certLitTaut_rwLen_le (.eq (.add (.var 0) (.succ (.var 1))) .zero) rfl
  have hnz := certSuccNonZero_rwLen_le (.add (.var 0) (.var 1))
  simp only [dualNNF, nnfLen, termLen] at hb_pre hb1 hb1a hb2 hs_pre hs1 hs1a hs2 hnz ⊢
  omega

/-! ## Part 4: Conjoined 16-Law Complete Peano Semiring Certificate (`certPASemiringFull`) -/

/-- Conjunction of `paArithCore6Form` (6 base laws) + all 10 semiring & cancellation laws
    (`16` universal PA laws total!). -/
def paSemiringFullForm : NNFForm :=
  .and paArithCore6Form
    (.and mulSuccLeftForm
      (.and mulCommForm
        (.and mulOneRightForm
          (.and mulOneLeftForm
            (.and mulLeftDistribForm
              (.and mulRightDistribForm
                (.and mulAssocForm
                  (.and addCancelRightForm
                    (.and addCancelLeftForm addEqZeroLeftForm)))))))))

theorem certPASemiringFull_noShadowing :
    noShadowingNNF [] [] paSemiringFullForm = true := rfl

private theorem certAndNil_rwLen_lt {φ ψ : NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (p : CertRW [φ]) (q : CertRW [ψ]) {bp bq bl : Nat}
    (hp : rwLen p.1 < bp) (hq : rwLen q.1 < bq) (hl : nnfLen (.and φ ψ) < bl) :
    rwLen (certAndIntro hφ hψ noShadowSeq_nil p q).1 < 20 + 2 * bl + bp + bq := by
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  omega

/-- **Literal `checkDomain`-Certified `TargetCalculus.RWProof` Conjoining ALL 16 Universal
    Peano Commutative Semiring & Cancellation Laws!** -/
def certPASemiringFull : CertRW [paSemiringFullForm] :=
  certAndIntro rfl rfl noShadowSeq_nil certPAArithCore6
    (certAndIntro rfl rfl noShadowSeq_nil certMulSuccLeft
      (certAndIntro rfl rfl noShadowSeq_nil certMulComm
        (certAndIntro rfl rfl noShadowSeq_nil certMulOneRight
          (certAndIntro rfl rfl noShadowSeq_nil certMulOneLeft
            (certAndIntro rfl rfl noShadowSeq_nil certMulLeftDistrib
              (certAndIntro rfl rfl noShadowSeq_nil certMulRightDistrib
                (certAndIntro rfl rfl noShadowSeq_nil certMulAssoc
                  (certAndIntro rfl rfl noShadowSeq_nil certAddCancelRight
                    (certAndIntro rfl rfl noShadowSeq_nil certAddCancelLeft certAddEqZeroLeft)))))))))

theorem certPASemiringFull_checkDomain : checkDomain certPASemiringFull.1 :=
  certPASemiringFull.2

/-- **Proved Explicit Upper Bound:** `rwLen certPASemiringFull.1 < 2 ^ 26`! -/
theorem certPASemiringFull_rwLen_bound : rwLen certPASemiringFull.1 < 2 ^ 26 := by
  have h9 := certAndNil_rwLen_lt rfl rfl certAddCancelLeft certAddEqZeroLeft
    certAddCancelLeft_rwLen_lt certAddEqZeroLeft_rwLen_lt (bl := 2000) (by decide)
  have h8 := certAndNil_rwLen_lt rfl rfl certAddCancelRight _
    certAddCancelRight_rwLen_lt h9 (bl := 2000) (by decide)
  have h7 := certAndNil_rwLen_lt rfl rfl certMulAssoc _
    certMulAssoc_rwLen_lt h8 (bl := 2000) (by decide)
  have h6 := certAndNil_rwLen_lt rfl rfl certMulRightDistrib _
    certMulRightDistrib_rwLen_lt h7 (bl := 2000) (by decide)
  have h5 := certAndNil_rwLen_lt rfl rfl certMulLeftDistrib _
    certMulLeftDistrib_rwLen_lt h6 (bl := 2000) (by decide)
  have h4 := certAndNil_rwLen_lt rfl rfl certMulOneLeft _
    certMulOneLeft_rwLen_lt h5 (bl := 2000) (by decide)
  have h3 := certAndNil_rwLen_lt rfl rfl certMulOneRight _
    certMulOneRight_rwLen_lt h4 (bl := 2000) (by decide)
  have h2 := certAndNil_rwLen_lt rfl rfl certMulComm _
    certMulComm_rwLen_lt h3 (bl := 2000) (by decide)
  have h1 := certAndNil_rwLen_lt rfl rfl certMulSuccLeft _
    certMulSuccLeft_rwLen_lt h2 (bl := 2000) (by decide)
  have h0 := certAndNil_rwLen_lt rfl rfl certPAArithCore6 _
    certPAArithCore6_rwLen_bound h1 (bl := 2000) (by decide)
  exact Nat.lt_trans h0 (by decide)

/-- Standard-model soundness of `certPASemiringFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certPASemiringFull_sound (env : Env) :
    holdsNNF env paSemiringFullForm := by
  have h := rwProof_sound_sequent certPASemiringFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Extract all 10 new standard `Nat` commutative-semiring and cancellation laws directly
    from the kernel-checked `TargetCalculus.RWProof` term `certPASemiringFull`! -/
theorem certPASemiringFull_extract_laws (env : Env) :
    (∀ a b : Nat, (a + 1) * b = a * b + b) ∧
    (∀ a b : Nat, a * b = b * a) ∧
    (∀ a : Nat, a * 1 = a) ∧
    (∀ a : Nat, 1 * a = a) ∧
    (∀ a b c : Nat, a * (b + c) = a * b + a * c) ∧
    (∀ a b c : Nat, (a + b) * c = a * c + b * c) ∧
    (∀ a b c : Nat, (a * b) * c = a * (b * c)) ∧
    (∀ a b c : Nat, a + c = b + c → a = b) ∧
    (∀ a b c : Nat, c + a = c + b → a = b) ∧
    (∀ a b : Nat, a + b = 0 → a = 0) := by
  have h := certPASemiringFull_sound env
  simp only [paSemiringFullForm, mulSuccLeftForm, mulCommForm, mulOneRightForm, mulOneLeftForm,
    mulLeftDistribForm, mulRightDistribForm, mulAssocForm, addCancelRightForm, addCancelLeftForm,
    addEqZeroLeftForm, holdsNNF, evalTerm, envUpdateNum, updateNum, ↓reduceIte,
    show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 2 by decide] at h
  rcases h with ⟨_, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_⟩
  · intro a b c heq; rcases h8 a b c with hne | hok; exact False.elim (hne heq); exact hok
  · intro a b c heq; rcases h9 a b c with hne | hok; exact False.elim (hne heq); exact hok
  · intro a b heq; rcases h10 a b with hne | hok; exact False.elim (hne heq); exact hok

end ProtocolC.PASemiringLawsRW
