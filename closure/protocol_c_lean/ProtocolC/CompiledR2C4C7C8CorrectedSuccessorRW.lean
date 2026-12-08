/-
  Protocol C — R2 C4/C7 Corrected Wild Successor & C8 Finite Template Bank
  Pure-Arithmetic Core (`4663c034` + `70834e7a`):
  Literal, `checkDomain`-Certified `TargetCalculus.RWProof` Construction with
  Proved Explicit Concrete `rwLen < 2 ^ 25 < tower 5` Upper Bound
  (Zero Proxy Gap, Pure `Init` + `ProtocolC.*` ONLY):

  Pinned Read-Only Receipt & Module Digests (commits `4663c034` & `70834e7a`):
  - `tree3-d4-r2-corrected-successor.json` (`4663c034`):
      SHA-256 `a714e44679e2d515b0cd88cc6fcac9d0f9ae1c3a52cd30f0791728625d8ec886`
      * `Tree3D4C4MajorityLocation.lean`:
        `dc2139547f22f92a57752136fe42606ac13f0cc22727a508fdf8edf6d76bd506`
      * `Tree3D4C4CorrectedEnergy.lean`:
        `16cf1772691e240324f338c007b366e64230689e22f245eb71f035a5fd4c482b`
      * `Tree3D4C4SuccessorPackage.lean`:
        `4e8be24ab767e65fcb63fdd5df008117438528a1e803639c66a5970c0db4ccbb`
      * `Tree3D4C4CorrectedQuadrature.lean`:
        `e223c45d222c9c6eaa55fad8a712bc0a867c73dda68e989f1bd8cdef593ca6e6`
  - `tree3-gram-c8-weighted-receipt.json` (`70834e7a`):
      SHA-256 `069d913c01308d3a76a83312589cd0bfb9df02642bac3070f06bcb5d1cf9b1b3`
      * `Tree3GramC8PolynomialBank.lean`:
        `754ef7003927313fda0b8b955af52663a72fbc794dc997271b32a6a0a4b95c82`

  Honest Scope & Conditional Boundary (Zero Overclaim):
  This module compiles ONLY the pure subtraction-free Peano Arithmetic laws backing:
    Group A (`Tree3D4C4CorrectedQuadrature`, `4663c034`):
      1. `cosetEqualMassBoundForm`:
           `∀ m c M, 1 ≤ m → m * c = M → c ≤ M`
      2. `cosetPartialSubsetMassForm`:
           `∀ m k c M, k ≤ m → m * c = M → k * c ≤ M`
      3. `cosetUniformQuadMonoForm`:
           `∀ m S A B, S = m * A → A ≤ B → S ≤ m * B`
      4. `cosetUniformQuadStrictForm`:
           `∀ m S A B, 1 ≤ m → S = m * A → A < B → S < m * B`
    Group B (`Tree3D4C4MajorityLocation`, `Tree3D4C4CorrectedEnergy`,
             `Tree3D4C4SuccessorPackage`, `4663c034`):
      5. `majorityBallOverlapRefuteForm`:
           `∀ D a b, D < 2 * a → D < 2 * b → a + b ≤ D → False`
      6. `majorityBallRadiusSumForm`:
           `∀ dx dy n, dx < n → dy < n → dx + dy < 2 * n`
      7. `majorityCenterAvgDistForm`:
           `∀ M S N n, S ≤ M * (N + n) → S ≤ M * N + M * n`
      8. `correctedFourierSumSquaresDomForm`:
           `∀ R I E, E = R * R + I * I → R * R ≤ E ∧ I * I ≤ E`
      9. `correctedFourierRectSplitForm`:
           `∀ R1 R2 I1 I2, (R1 + R2) * (R1 + R2) + (I1 + I2) * (I1 + I2) =
              (R1 * R1 + I1 * I1) + ((R2 * R2 + I2 * I2) + 2 * (R1 * R2 + I1 * I2))`
    Group C (`Tree3GramC8PolynomialBank.available`, `70834e7a`):
     10. `templateBankCardPosForm`:
           `∀ N1 N2, 1 ≤ N1 → 1 ≤ N2 → 1 ≤ N1 * N2`
     11. `templateSlopeScaleForm`:
           `∀ s d e, (1 + s) * d ≤ e → s * d ≤ e`
     12. `templatePolyErrorTransferForm`:
           `∀ errH errG s d eta eps, errH ≤ s * d → (1 + s) * d ≤ eta → errG ≤ eta →
              3 * eta ≤ eps → errH + errG ≤ eps`
     13. `templatePolyErrorStrictForm`:
           `∀ eSum eta eps, 1 ≤ eta → eSum ≤ 2 * eta → 3 * eta ≤ eps → eSum < eps`
     14. `templateUnitClipBoundForm`:
           `∀ c v u M, c ≤ v → v ≤ M → u ≤ M → c + u ≤ 2 * M`

  Remaining analytic R2 closure milestones — specifically the full C8 collision
  contradiction (joining the polynomial template bank with the Fejer/Cauchy-Schwarz
  argument) and the two-stage C5 subtraction step — remain STRICTLY CONDITIONAL
  outside this pure-arithmetic certificate.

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
import ProtocolC.CompiledR2Phase27ErgodicAndBandsRW

namespace ProtocolC.CompiledR2C4C7C8CorrectedSuccessorRW

set_option Elab.async false
set_option maxRecDepth 4096

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.PAOrderAndInequalityLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.CompiledR2Phase27ErgodicAndBandsRW

/-! ## Part 1: Compact Local Helpers Reusing `CompiledR2Phase27ErgodicAndBandsRW.RWB` -/

private theorem not_mem_termVars_of_gt {v : Nat} {t : Term} (h : maxVarTerm t < v) :
    v ∉ termVars t :=
  fun hm => by have := termVars_le_maxVarTerm hm; omega

private theorem not_mem_fv_leW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (leFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt hb h2

private theorem not_mem_fv_notLeW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLeFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt hb h2

private theorem not_mem_fv_ltW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (ltFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt hb h2

private theorem not_mem_fv_notLtW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLtFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_of_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_of_gt hb h2

private theorem not_mem_fv_neq {v : Nat} {a b : Term}
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (.neq a b) := by
  simp only [freeVarsNNF, List.mem_append]
  rintro (h1 | h2)
  · exact not_mem_termVars_of_gt ha h1
  · exact not_mem_termVars_of_gt hb h2

private theorem substTerm_binTerm_any (x : Nat) (s : Term) (n : Nat) :
    substTerm x s (binTerm n) = binTerm n :=
  substTerm_of_not_mem (by rw [termVars_binTerm]; simp)

/-- Pull `.eq s t` from depth-3 `φ1 :: φ2 :: φ3 :: .neq s t :: side`. -/
private def bLitHyp3 {φ1 φ2 φ3 : NNFForm} {s t : Term} {side : List NNFForm}
    (h1 : noShadowingNNF [] [] φ1 = true) (h2 : noShadowingNNF [] [] φ2 = true)
    (h3 : noShadowingNNF [] [] φ3 = true) (hside : noShadowSeq side) :
    RWB (.eq s t :: φ1 :: φ2 :: φ3 :: .neq s t :: side) :=
  bWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact List.mem_cons_self)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of h1
      (noShadowSeq_cons_of h2 (noShadowSeq_cons_of h3 (noShadowSeq_cons_of rfl hside)))))
    (bLitTaut (.eq s t) rfl)

/-- `a + (b + c) = b + (a + c)`. -/
private def bAddLeftComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    RWB (.eq (.add a (.add b c)) (.add b (.add a c)) :: side) :=
  bTrans hside (bSymm hside (bAddAssoc hside hr a b c ha hb))
    (bTrans hside (bAddCongL hside c (bAddComm hside hr a b ha))
      (bAddAssoc hside hr b a c hb ha))

/-- `(a + b) + (c + d) = (a + c) + (b + d)`. -/
private def bAdd4Mid {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hc : maxVarTerm c < 20) :
    RWB (.eq (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) :: side) :=
  bTrans hside (bAddAssoc hside hr a b (.add c d) ha hb)
    (bTrans hside (bAddCongR hside a (bAddLeftComm hside hr b c d hb hc))
      (bSymm hside (bAddAssoc hside hr a c (.add b d) ha hc)))

/-- `2 * t = t + t` for literal `.succ (.succ .zero)`. -/
private def bMulTwoL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : maxVarTerm t < 20) :
    RWB (.eq (.mul (.succ (.succ .zero)) t) (.add t t) :: side) :=
  bTrans hside (bMulComm hside hr (.succ (.succ .zero)) t (by decide))
    (bTrans hside (bMulSuccR hside t (.succ .zero))
      (bAddCongL hside t (bMulOneR hside hr t ht)))

/-- `binTerm 2 * t = t + t`. -/
private def bMulTwoBinL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : maxVarTerm t < 20) :
    RWB (.eq (.mul (binTerm 2) t) (.add t t) :: side) :=
  bTrans hside (bMulCongL hside t (bMulOneR hside hr (.succ (.succ .zero)) (by decide)))
    (bMulTwoL hside hr t ht)

/-- `binTerm 3 * t = (binTerm 2 * t) + t`. -/
private def bMulThreeBinL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : maxVarTerm t < 20) :
    RWB (.eq (.mul (binTerm 3) t) (.add (.mul (binTerm 2) t) t) :: side) :=
  let t2 : Term := binTerm 2
  have h3eq : binTerm 3 = .succ t2 := rfl
  have h2lt : maxVarTerm t2 < 20 := by rw [maxVarTerm_binTerm]; omega
  bCast (by rw [h3eq])
    (bTrans hside (bMulComm hside hr (.succ t2) t (by simp [maxVarTerm]; omega))
      (bTrans hside (bMulSuccR hside t t2)
        (bAddCongL hside t (bMulComm hside hr t t2 ht))))

/-- From `1 + k = ps` and `a + S(d) = b`, derive `ps * a + S(ps * d + k) = ps * b`. -/
private def bStrictScaleEqLocal {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {ps a b k d : Term} (hps : maxVarTerm ps < 20) (ha : maxVarTerm a < 20)
    (pPs : RWB (.eq (.add (.succ .zero) k) ps :: side))
    (pLt : RWB (.eq (.add a (.succ d)) b :: side)) :
    RWB (.eq (.add (.mul ps a) (.succ (.add (.mul ps d) k))) (.mul ps b) :: side) :=
  let pSkEqPs : RWB (.eq (.succ k) ps :: side) :=
    bTrans hside (bSuccCong hside (bSymm hside (bAddZeroL hside hr k)))
      (bTrans hside (bSymm hside (bAddSuccL hside hr .zero k (by decide))) pPs)
  let pS : RWB (.eq (.succ (.add (.mul ps d) k)) (.mul ps (.succ d)) :: side) :=
    bTrans hside (bSymm hside (bAddSuccR hside (.mul ps d) k))
      (bTrans hside (bAddCongR hside (.mul ps d) pSkEqPs)
        (bSymm hside (bMulSuccR hside ps d)))
  bTrans hside (bAddCongR hside (.mul ps a) pS)
    (bTrans hside (bSymm hside (bMulLDist hside hr ps a (.succ d) hps ha))
      (bMulCongR hside ps pLt))

/-- From `1 + w1 = a` and `1 + w2 = b`, derive `1 + (w2 + w1 * b) = a * b`. -/
private def bPosMulPosLocal {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b w1 w2 : Term} (hw1 : maxVarTerm w1 < 20) (hb : maxVarTerm b < 20) (hw2 : maxVarTerm w2 < 20)
    (pa : RWB (.eq (.add (.succ .zero) w1) a :: side))
    (pb : RWB (.eq (.add (.succ .zero) w2) b :: side)) :
    RWB (.eq (.add (.succ .zero) (.add w2 (.mul w1 b))) (.mul a b) :: side) :=
  let p1 := bSymm hside (bAddAssoc hside hr (.succ .zero) w2 (.mul w1 b) (by decide) hw2)
  let p2 := bAddCongL hside (.mul w1 b) pb
  let p3 := bAddCongL hside (.mul w1 b) (bSymm hside (bMulOneL hside hr b))
  let p4 := bSymm hside (bMulRDist hside hr (.succ .zero) w1 b (by decide) hw1 hb)
  let p5 := bMulCongL hside b pa
  bTrans hside p1 (bTrans hside p2 (bTrans hside p3 (bTrans hside p4 p5)))

/-! ## Part 2: Group A — `m`-Coset Uniform Quadrature & `1/m` Equal-Mass Weighting (`Tree3D4C4CorrectedQuadrature`, `4663c034`) -/

/-! ### Theorem 1: Equal Coset Mass Bound (`1 ≤ m → m * c = M → c ≤ M`) -/

/-- `∀ m c M, 1 ≤ m → m * c = M → c ≤ M`. -/
def cosetEqualMassBoundForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.succ .zero) (.var 0))
      (.or (.neq (.mul (.var 0) (.var 1)) (.var 2))
           (leFormW 11 (.var 1) (.var 2))))))

def bCosetEqualMassBoundInRing : RWB (cosetEqualMassBoundForm :: ringCtx) :=
  let m : Term := .var 0
  let c : Term := .var 1
  let M : Term := .var 2
  let w : Term := .var 10
  let h0 : NNFForm := .neq (.add (.succ .zero) w) m
  let h1 : NNFForm := .neq (.mul m c) M
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let pM : RWB (.eq (.add (.succ .zero) w) m :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pEq : RWB (.eq (.mul m c) M :: side) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let wOut : Term := .mul w c
  let pStep : RWB (.eq (.add c wOut) M :: side) :=
    bTrans hside (bAddCongL hside wOut (bSymm hside (bMulOneL hside hr c)))
      (bTrans hside (bSymm hside (bMulRDist hside hr (.succ .zero) w c (by decide) (by decide) (by decide)))
        (bTrans hside (bMulCongL hside c pM) pEq))
  let gGoal := leFormW 11 c M
  let pSub : RWB (substNNF 11 wOut (.eq (.add c (.var 11)) M) :: side) :=
    bCast (by simp [substNNF, substTerm, c, M, wOut, w]) pStep
  let pEx := bExNum 11 (.eq (.add c (.var 11)) M) wOut rfl rfl hside pSub
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx)
  let g1 := NNFForm.or h1 gGoal
  let s10 := g1 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) m :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g1, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_neq (by decide) (by decide) ha
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hb
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bCosetEqualMassBoundInRing_bound_lt :
    bCosetEqualMassBoundInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 2: Partial Coset Subset Mass Bound (`k ≤ m → m * c = M → k * c ≤ M`) -/

/-- `∀ m k c M, k ≤ m → m * c = M → k * c ≤ M`. -/
def cosetPartialSubsetMassForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (notLeFormW 10 (.var 1) (.var 0))
      (.or (.neq (.mul (.var 0) (.var 2)) (.var 3))
           (leFormW 11 (.mul (.var 1) (.var 2)) (.var 3)))))))

def bCosetPartialSubsetMassInRing : RWB (cosetPartialSubsetMassForm :: ringCtx) :=
  let m : Term := .var 0
  let k : Term := .var 1
  let c : Term := .var 2
  let M : Term := .var 3
  let w : Term := .var 10
  let h0 : NNFForm := .neq (.add k w) m
  let h1 : NNFForm := .neq (.mul m c) M
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let pKm : RWB (.eq (.add k w) m :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pMc : RWB (.eq (.mul m c) M :: side) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let wOut : Term := .mul w c
  let pStep : RWB (.eq (.add (.mul k c) wOut) M :: side) :=
    bTrans hside (bSymm hside (bMulRDist hside hr k w c (by decide) (by decide) (by decide)))
      (bTrans hside (bMulCongL hside c pKm) pMc)
  let gGoal := leFormW 11 (.mul k c) M
  let pSub : RWB (substNNF 11 wOut (.eq (.add (.mul k c) (.var 11)) M) :: side) :=
    bCast (by simp [substNNF, substTerm, k, c, M, wOut, w]) pStep
  let pEx := bExNum 11 (.eq (.add (.mul k c) (.var 11)) M) wOut rfl rfl hside pSub
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx)
  let g1 := NNFForm.or h1 gGoal
  let s10 := g1 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 k m :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g1, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_neq (by decide) (by decide) ha
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hb
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pBody)))

theorem bCosetPartialSubsetMassInRing_bound_lt :
    bCosetPartialSubsetMassInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 3: Uniform `m`-Coset Quadrature Monotonicity (`S = m * A → A ≤ B → S ≤ m * B`) -/

/-- `∀ m S A B, S = m * A → A ≤ B → S ≤ m * B`. -/
def cosetUniformQuadMonoForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (.neq (.var 1) (.mul (.var 0) (.var 2)))
      (.or (notLeFormW 10 (.var 2) (.var 3))
           (leFormW 11 (.var 1) (.mul (.var 0) (.var 3))))))))

def bCosetUniformQuadMonoInRing : RWB (cosetUniformQuadMonoForm :: ringCtx) :=
  let m : Term := .var 0
  let S : Term := .var 1
  let A : Term := .var 2
  let B : Term := .var 3
  let w : Term := .var 10
  let h0 : NNFForm := .neq S (.mul m A)
  let h1 : NNFForm := .neq (.add A w) B
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let pS : RWB (.eq S (.mul m A) :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pAB : RWB (.eq (.add A w) B :: side) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let wOut : Term := .mul m w
  let pStep : RWB (.eq (.add S wOut) (.mul m B) :: side) :=
    bTrans hside (bAddCongL hside wOut pS)
      (bTrans hside (bSymm hside (bMulLDist hside hr m A w (by decide) (by decide)))
        (bMulCongR hside m pAB))
  let gGoal := leFormW 11 S (.mul m B)
  let pSub : RWB (substNNF 11 wOut (.eq (.add S (.var 11)) (.mul m B)) :: side) :=
    bCast (by simp [substNNF, substTerm, S, m, B, wOut, w]) pStep
  let pEx := bExNum 11 (.eq (.add S (.var 11)) (.mul m B)) wOut rfl rfl hside pSub
  let s10 := gGoal :: h0 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll10 : RWB (notLeFormW 10 A B :: s10) :=
    bAllNum 10 h1 10 (freeForTermNNF_self 10 h1)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h1, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll10
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pBody)))

theorem bCosetUniformQuadMonoInRing_bound_lt :
    bCosetUniformQuadMonoInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 4: Strict Uniform `m`-Coset Quadrature Bound (`1 ≤ m → S = m * A → A < B → S < m * B`) -/

/-- `∀ m S A B, 1 ≤ m → S = m * A → A < B → S < m * B`. -/
def cosetUniformQuadStrictForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (notLeFormW 10 (.succ .zero) (.var 0))
      (.or (.neq (.var 1) (.mul (.var 0) (.var 2)))
        (.or (notLtFormW 11 (.var 2) (.var 3))
             (ltFormW 12 (.var 1) (.mul (.var 0) (.var 3)))))))))

def bCosetUniformQuadStrictInRing : RWB (cosetUniformQuadStrictForm :: ringCtx) :=
  let m : Term := .var 0
  let S : Term := .var 1
  let A : Term := .var 2
  let B : Term := .var 3
  let k : Term := .var 10
  let d : Term := .var 11
  let h0 : NNFForm := .neq (.add (.succ .zero) k) m
  let h1 : NNFForm := .neq S (.mul m A)
  let h2 : NNFForm := .neq (.add A (.succ d)) B
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let pM : RWB (.eq (.add (.succ .zero) k) m :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let pS : RWB (.eq S (.mul m A) :: side) := bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pLt : RWB (.eq (.add A (.succ d)) B :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let wOut : Term := .add (.mul m d) k
  let pScaled : RWB (.eq (.add (.mul m A) (.succ wOut)) (.mul m B) :: side) :=
    bStrictScaleEqLocal hside hr (by decide) (by decide) pM pLt
  let pStep : RWB (.eq (.add S (.succ wOut)) (.mul m B) :: side) :=
    bTrans hside (bAddCongL hside (.succ wOut) pS) pScaled
  let gGoal := ltFormW 12 S (.mul m B)
  let pSub : RWB (substNNF 12 wOut (.eq (.add S (.succ (.var 12))) (.mul m B)) :: side) :=
    bCast (by simp [substNNF, substTerm, S, m, B, wOut, d, k]) pStep
  let pEx := bExNum 12 (.eq (.add S (.succ (.var 12))) (.mul m B)) wOut rfl rfl hside pSub
  let s11 := gGoal :: h1 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll11 : RWB (notLtFormW 11 A B :: s11) :=
    bAllNum 11 h2 11 (freeForTermNNF_self 11 h2)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h2, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pEx))
  let pOr2 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll11
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr2)
  let g1 := NNFForm.or h1 (.or (notLtFormW 11 A B) gGoal)
  let s10 := g1 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) m :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g1, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc)
          · exact not_mem_fv_neq (by decide) (by decide) ha
          · exact not_mem_fv_notLtW (by decide) (by decide) (by decide) hb
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hc
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pBody)))

theorem bCosetUniformQuadStrictInRing_bound_lt :
    bCosetUniformQuadStrictInRing.bound < 2 ^ 20 := by decide

/-! ## Part 3: Group B — Majority-Ball Centre Averaging & Sum-of-Two-Squares Fourier Moment Identity (`4663c034`) -/

/-! ### Theorem 5: Majority-Ball Overlap Contradiction (`D < 2 * a → D < 2 * b → a + b ≤ D → False`) -/

/-- `∀ D a b, D < 2 * a → D < 2 * b → a + b ≤ D → False`
    (exact cleared-denominator `μ(ball 0 N) > 1/2 ∧ μ(ball t n) > 1/2 ⇒ nonempty intersection`
    contradiction in `Tree3D4C4MajorityLocation.integrable`). -/
def majorityBallOverlapRefuteForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLtFormW 10 (.var 0) (.mul (binTerm 2) (.var 1)))
      (.or (notLtFormW 11 (.var 0) (.mul (binTerm 2) (.var 2)))
           (notLeFormW 12 (.add (.var 1) (.var 2)) (.var 0))))))

def bMajorityBallOverlapRefuteInRing : RWB (majorityBallOverlapRefuteForm :: ringCtx) :=
  let D : Term := .var 0
  let a : Term := .var 1
  let b : Term := .var 2
  let u : Term := .var 10
  let v : Term := .var 11
  let w : Term := .var 12
  let t2a : Term := .mul (binTerm 2) a
  let t2b : Term := .mul (binTerm 2) b
  let h0 : NNFForm := .neq (.add D (.succ u)) t2a
  let h1 : NNFForm := .neq (.add D (.succ v)) t2b
  let h2 : NNFForm := .neq (.add (.add a b) w) D
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have h2lt : maxVarTerm (binTerm 2) < 20 := by rw [maxVarTerm_binTerm]; omega
  let p0 : RWB (.eq (.add D (.succ u)) t2a :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add D (.succ v)) t2b :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add (.add a b) w) D :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let t2ab : Term := .mul (binTerm 2) (.add a b)
  let t2w : Term := .mul (binTerm 2) w
  let t2D : Term := .mul (binTerm 2) D
  let pSum : RWB (.eq (.add (.add D D) (.add (.succ u) (.succ v))) t2ab :: side) :=
    bTrans hside (bSymm hside (bAdd4Mid hside hr D (.succ u) D (.succ v) (by decide) (by decide) (by decide)))
      (bTrans hside (bAddCong hside p0 p1)
        (bSymm hside (bMulLDist hside hr (binTerm 2) a b h2lt (by decide))))
  let p2D : RWB (.eq (.add t2ab t2w) (.add D D) :: side) :=
    bTrans hside (bSymm hside (bMulLDist hside hr (binTerm 2) (.add a b) w h2lt (by decide)))
      (bTrans hside (bMulCongR hside (binTerm 2) p2)
        (bMulTwoBinL hside hr D (by decide)))
  let delta : Term := .add (.add (.succ u) (.succ v)) t2w
  let pLoop : RWB (.eq (.add (.add D D) delta) (.add (.add D D) .zero) :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr (.add D D) (.add (.succ u) (.succ v)) t2w
        (by decide) (by decide)))
      (bTrans hside (bAddCongL hside t2w pSum)
        (bTrans hside p2D (bSymm hside (bAddZeroR hside (.add D D)))))
  let pDelta0 : RWB (.eq delta .zero :: side) :=
    bAddCancelL hside hr (by decide) (by decide) pLoop
  let pSucc0 : RWB (.eq (.succ (.add (.add u (.succ v)) t2w)) .zero :: side) :=
    bTrans hside (bSymm hside (bAddSuccL hside hr (.add u (.succ v)) t2w (by decide)))
      (bTrans hside (bAddCongL hside t2w (bSymm hside (bAddSuccL hside hr u (.succ v) (by decide))))
        pDelta0)
  let pContr : RWB side := bSuccEqZeroElim hside pSucc0
  let s12 := h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll12 : RWB (notLeFormW 12 (.add a b) D :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun f hf => by
        simp only [s12, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · exact not_mem_fv_neq (by decide) (by simp [maxVarTerm, t2b, b, maxVarTerm_binTerm])
        · exact not_mem_fv_neq (by decide) (by simp [maxVarTerm, t2a, a, maxVarTerm_binTerm])
        · exact ringCtx_freeVars_nil f hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12 (bCast (by rw [substNNF_self]) pContr)
  let g12 := notLeFormW 12 (.add a b) D
  let s11 := g12 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLtFormW 11 D t2b :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · exact not_mem_fv_notLeW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by simp [maxVarTerm, t2a, a, maxVarTerm_binTerm])
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll12))
  let g11 := NNFForm.or (notLtFormW 11 D t2b) g12
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLtFormW 10 D t2a :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g11, g12, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLtW (by decide) (by decide) (by simp [maxVarTerm, t2b, b, maxVarTerm_binTerm]) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hb
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bMajorityBallOverlapRefuteInRing_bound_lt :
    bMajorityBallOverlapRefuteInRing.bound < 2 ^ 20 := by decide

/-! ### Theorem 6: Majority-Ball Diameter Triangle Bound (`dx < n → dy < n → dx + dy < 2 * n`) -/

/-- `∀ dx dy n, dx < n → dy < n → dx + dy < 2 * n`
    (exact `dist x 0 < n ∧ dist y 0 < n ⇒ dist y x < 2 * n` step in `Tree3D4C4MajorityLocation.available`). -/
def majorityBallRadiusSumForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLtFormW 10 (.var 0) (.var 2))
      (.or (notLtFormW 11 (.var 1) (.var 2))
           (ltFormW 12 (.add (.var 0) (.var 1)) (.mul (binTerm 2) (.var 2)))))))

def bMajorityBallRadiusSumInRing : RWB (majorityBallRadiusSumForm :: ringCtx) :=
  let dx : Term := .var 0
  let dy : Term := .var 1
  let n : Term := .var 2
  let u : Term := .var 10
  let v : Term := .var 11
  let h0 : NNFForm := .neq (.add dx (.succ u)) n
  let h1 : NNFForm := .neq (.add dy (.succ v)) n
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let p0 : RWB (.eq (.add dx (.succ u)) n :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add dy (.succ v)) n :: side) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let wOut : Term := .add u (.succ v)
  let pStep : RWB (.eq (.add (.add dx dy) (.succ wOut)) (.mul (binTerm 2) n) :: side) :=
    bTrans hside (bAddCongR hside (.add dx dy) (bSymm hside (bAddSuccL hside hr u (.succ v) (by decide))))
      (bTrans hside (bSymm hside (bAdd4Mid hside hr dx (.succ u) dy (.succ v) (by decide) (by decide) (by decide)))
        (bTrans hside (bAddCong hside p0 p1)
          (bSymm hside (bMulTwoBinL hside hr n (by decide)))))
  let gGoal := ltFormW 12 (.add dx dy) (.mul (binTerm 2) n)
  let pSub : RWB (substNNF 12 wOut (.eq (.add (.add dx dy) (.succ (.var 12))) (.mul (binTerm 2) n)) :: side) :=
    bCast (by simp [substNNF, substTerm, dx, dy, n, wOut, u, v, substTerm_binTerm_any]) pStep
  let pEx := bExNum 12 (.eq (.add (.add dx dy) (.succ (.var 12))) (.mul (binTerm 2) n)) wOut rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLtFormW 11 dy n :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide) (by decide) (by simp [maxVarTerm, n, maxVarTerm_binTerm])
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let g1 := NNFForm.or (notLtFormW 11 dy n) gGoal
  let s10 := g1 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLtFormW 10 dx n :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g1, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLtW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_ltW (by decide) (by decide) (by simp [maxVarTerm, n, maxVarTerm_binTerm]) hb
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bMajorityBallRadiusSumInRing_bound_lt :
    bMajorityBallRadiusSumInRing.bound < 2 ^ 20 := by decide

/-! ### Theorem 7: Majority-Ball Centre Average Bound (`S ≤ M * (N + n) → S ≤ M * N + M * n`) -/

/-- `∀ M S N n, S ≤ M * (N + n) → S ≤ M * N + M * n`. -/
def majorityCenterAvgDistForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (notLeFormW 10 (.var 1) (.mul (.var 0) (.add (.var 2) (.var 3))))
         (leFormW 11 (.var 1) (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 3))))))))

def bMajorityCenterAvgDistInRing : RWB (majorityCenterAvgDistForm :: ringCtx) :=
  let M : Term := .var 0
  let S : Term := .var 1
  let N : Term := .var 2
  let n : Term := .var 3
  let w : Term := .var 10
  let h0 : NNFForm := .neq (.add S w) (.mul M (.add N n))
  let side : List NNFForm := h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  let p0 : RWB (.eq (.add S w) (.mul M (.add N n)) :: side) := bLitHyp0 noShadowSeq_ringCtx
  let pStep : RWB (.eq (.add S w) (.add (.mul M N) (.mul M n)) :: side) :=
    bTrans hside p0 (bMulLDist hside hr M N n (by decide) (by decide))
  let gGoal := leFormW 11 S (.add (.mul M N) (.mul M n))
  let pSub : RWB (substNNF 11 w (.eq (.add S (.var 11)) (.add (.mul M N) (.mul M n))) :: side) :=
    bCast (by simp [substNNF, substTerm, S, M, N, n, w]) pStep
  let pEx := bExNum 11 (.eq (.add S (.var 11)) (.add (.mul M N) (.mul M n))) w rfl rfl hside pSub
  let s10 := gGoal :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 S (.mul M (.add N n)) :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pEx))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pBody)))

theorem bMajorityCenterAvgDistInRing_bound_lt :
    bMajorityCenterAvgDistInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 8: Corrected Fourier Sum-of-Two-Squares Component Domination (`E = R^2 + I^2 → R^2 ≤ E ∧ I^2 ≤ E`) -/

/-- `∀ R I E, E = R * R + I * I → R * R ≤ E ∧ I * I ≤ E`
    (backs `Tree3D4C4CorrectedEnergy.energy`: `moment ν z = square true + square false`). -/
def correctedFourierSumSquaresDomForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (.neq (.var 2) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
         (.and (leFormW 10 (.mul (.var 0) (.var 0)) (.var 2))
               (leFormW 11 (.mul (.var 1) (.var 1)) (.var 2))))))

def bCorrectedFourierSumSquaresDomInRing : RWB (correctedFourierSumSquaresDomForm :: ringCtx) :=
  let R : Term := .var 0
  let I : Term := .var 1
  let E : Term := .var 2
  let R2 : Term := .mul R R
  let I2 : Term := .mul I I
  let h0 : NNFForm := .neq E (.add R2 I2)
  let side : List NNFForm := h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  let pE : RWB (.eq E (.add R2 I2) :: side) := bLitHyp0 noShadowSeq_ringCtx
  let pSym : RWB (.eq (.add R2 I2) E :: side) := bSymm hside pE
  let pSubR : RWB (substNNF 10 I2 (.eq (.add R2 (.var 10)) E) :: side) :=
    bCast (by simp [substNNF, substTerm, R2, I2, R, I, E]) pSym
  let pExR : RWB (leFormW 10 R2 E :: side) :=
    bExNum 10 (.eq (.add R2 (.var 10)) E) I2 rfl rfl hside pSubR
  let pI : RWB (.eq (.add I2 R2) E :: side) :=
    bTrans hside (bAddComm hside hr I2 R2 (by decide)) pSym
  let pSubI : RWB (substNNF 11 R2 (.eq (.add I2 (.var 11)) E) :: side) :=
    bCast (by simp [substNNF, substTerm, R2, I2, R, I, E]) pI
  let pExI : RWB (leFormW 11 I2 E :: side) :=
    bExNum 11 (.eq (.add I2 (.var 11)) E) R2 rfl rfl hside pSubI
  let pAnd := bAndIntro rfl rfl hside pExR pExI
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pAnd)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bCorrectedFourierSumSquaresDomInRing_bound_lt :
    bCorrectedFourierSumSquaresDomInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 9: Sum-of-Two-Squares Complex Expansion (`|z1 + z2|^2 = |z1|^2 + |z2|^2 + 2(R1 R2 + I1 I2)`) -/

/-- `∀ R1 R2 I1 I2, (R1 + R2) * (R1 + R2) + (I1 + I2) * (I1 + I2) =
       (R1 * R1 + I1 * I1) + ((R2 * R2 + I2 * I2) + 2 * (R1 * R2 + I1 * I2))`
    (exact real/imaginary inner-product identity backing `Tree3D4C4CorrectedEnergy.energy`). -/
def correctedFourierRectSplitForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.eq (.add (.mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1)))
               (.mul (.add (.var 2) (.var 3)) (.add (.var 2) (.var 3))))
         (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 2) (.var 2)))
               (.add (.add (.mul (.var 1) (.var 1)) (.mul (.var 3) (.var 3)))
                     (.mul (binTerm 2) (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))))))))

/-- Helper: `(a + b) * (a + b) = a * a + (b * b + 2 * (a * b))`. -/
private def bSquareSum {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    RWB (.eq (.mul (.add a b) (.add a b))
             (.add (.mul a a) (.add (.mul b b) (.mul (binTerm 2) (.mul a b)))) :: side) :=
  have hab : maxVarTerm (.add a b) < 20 := by simp [maxVarTerm]; omega
  have haa : maxVarTerm (.mul a a) < 20 := by simp [maxVarTerm]; omega
  have habm : maxVarTerm (.mul a b) < 20 := by simp [maxVarTerm]; omega
  have hbam : maxVarTerm (.mul b a) < 20 := by simp [maxVarTerm]; omega
  have hbb : maxVarTerm (.mul b b) < 20 := by simp [maxVarTerm]; omega
  let p1 := bMulRDist hside hr a b (.add a b) ha hb hab
  let p2 := bAddCong hside (bMulLDist hside hr a a b ha ha) (bMulLDist hside hr b a b hb ha)
  let p3 := bAddAssoc hside hr (.mul a a) (.mul a b) (.add (.mul b a) (.mul b b)) haa habm
  let p4 := bAddCongR hside (.mul a a)
    (bTrans hside (bAddCongR hside (.mul a b) (bAddComm hside hr (.mul b a) (.mul b b) hbam))
      (bTrans hside (bAddLeftComm hside hr (.mul a b) (.mul b b) (.mul b a) habm hbb)
        (bAddCongR hside (.mul b b)
          (bTrans hside (bAddCongR hside (.mul a b) (bMulComm hside hr b a hb))
            (bSymm hside (bMulTwoBinL hside hr (.mul a b) habm))))))
  bTrans hside p1 (bTrans hside p2 (bTrans hside p3 p4))

def bCorrectedFourierRectSplitInRing : RWB (correctedFourierRectSplitForm :: ringCtx) :=
  let R1 : Term := .var 0
  let R2 : Term := .var 1
  let I1 : Term := .var 2
  let I2 : Term := .var 3
  let hside := noShadowSeq_ringCtx
  let hr := hasRing_self
  have h2lt : maxVarTerm (binTerm 2) < 20 := by rw [maxVarTerm_binTerm]; omega
  let pR := bSquareSum hside hr R1 R2 (by decide) (by decide)
  let pI := bSquareSum hside hr I1 I2 (by decide) (by decide)
  let t2R : Term := .mul (binTerm 2) (.mul R1 R2)
  let t2I : Term := .mul (binTerm 2) (.mul I1 I2)
  let pMid := bAdd4Mid hside hr (.mul R1 R1) (.add (.mul R2 R2) t2R)
    (.mul I1 I1) (.add (.mul I2 I2) t2I)
    (by decide) (by simp [maxVarTerm, R2, t2R, R1, maxVarTerm_binTerm]) (by decide)
  let pTail := bTrans hside (bAdd4Mid hside hr (.mul R2 R2) t2R (.mul I2 I2) t2I
      (by decide) (by simp [maxVarTerm, t2R, R1, R2, maxVarTerm_binTerm]) (by decide))
    (bAddCongR hside (.add (.mul R2 R2) (.mul I2 I2))
      (bSymm hside (bMulLDist hside hr (binTerm 2) (.mul R1 R2) (.mul I1 I2) h2lt (by decide))))
  let pBody := bTrans hside (bAddCong hside pR pI)
    (bTrans hside pMid (bAddCongR hside (.add (.mul R1 R1) (.mul I1 I1)) pTail))
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pBody)))

theorem bCorrectedFourierRectSplitInRing_bound_lt :
    bCorrectedFourierRectSplitInRing.bound < 2 ^ 20 := by decide

/-! ## Part 4: Group C — Finite Template-Bank Cardinality, `[0,1]`-Boundedness & Error Transfer (`Tree3GramC8PolynomialBank.available`, `70834e7a`) -/

/-! ### Theorem 10: Finite Product Index Cardinality Positivity (`1 ≤ N1 → 1 ≤ N2 → 1 ≤ N1 * N2`) -/

/-- `∀ N1 N2, 1 ≤ N1 → 1 ≤ N2 → 1 ≤ N1 * N2`
    (product index bank cardinality `∏ (B j).N ≥ 1` in `Tree3GramC8PolynomialBank.available`). -/
def templateBankCardPosForm : NNFForm :=
  .all 0 (.all 1
    (.or (notLeFormW 10 (.succ .zero) (.var 0))
      (.or (notLeFormW 11 (.succ .zero) (.var 1))
           (leFormW 12 (.succ .zero) (.mul (.var 0) (.var 1))))))

def bTemplateBankCardPosInRing : RWB (templateBankCardPosForm :: ringCtx) :=
  let N1 : Term := .var 0
  let N2 : Term := .var 1
  let w1 : Term := .var 10
  let w2 : Term := .var 11
  let h0 : NNFForm := .neq (.add (.succ .zero) w1) N1
  let h1 : NNFForm := .neq (.add (.succ .zero) w2) N2
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let p1 : RWB (.eq (.add (.succ .zero) w1) N1 :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let p2 : RWB (.eq (.add (.succ .zero) w2) N2 :: side) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let wOut : Term := .add w2 (.mul w1 N2)
  let pStep : RWB (.eq (.add (.succ .zero) wOut) (.mul N1 N2) :: side) :=
    bPosMulPosLocal hside hr (by decide) (by decide) (by decide) p1 p2
  let gGoal := leFormW 12 (.succ .zero) (.mul N1 N2)
  let pSub : RWB (substNNF 12 wOut (.eq (.add (.succ .zero) (.var 12)) (.mul N1 N2)) :: side) :=
    bCast (by simp [substNNF, substTerm, N1, N2, wOut, w1, w2]) pStep
  let pEx := bExNum 12 (.eq (.add (.succ .zero) (.var 12)) (.mul N1 N2)) wOut rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 (.succ .zero) N2 :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let g1 := NNFForm.or (notLeFormW 11 (.succ .zero) N2) gGoal
  let s10 := g1 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) N1 :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g1, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hb
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl pBody)

theorem bTemplateBankCardPosInRing_bound_lt :
    bTemplateBankCardPosInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 11: Template Bank Lipschitz-Slope Step (`(1 + s) * d ≤ e → s * d ≤ e`) -/

/-- `∀ s d e, (1 + s) * d ≤ e → s * d ≤ e`
    (exact `δ = η / (1 + s) ⇒ s * δ ≤ η` step in `Tree3GramC8PolynomialBank.available`). -/
def templateSlopeScaleForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.mul (.add (.succ .zero) (.var 0)) (.var 1)) (.var 2))
         (leFormW 11 (.mul (.var 0) (.var 1)) (.var 2)))))

def bTemplateSlopeScaleInRing : RWB (templateSlopeScaleForm :: ringCtx) :=
  let s : Term := .var 0
  let d : Term := .var 1
  let e : Term := .var 2
  let w : Term := .var 10
  let h0 : NNFForm := .neq (.add (.mul (.add (.succ .zero) s) d) w) e
  let side : List NNFForm := h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  let p0 : RWB (.eq (.add (.mul (.add (.succ .zero) s) d) w) e :: side) :=
    bLitHyp0 noShadowSeq_ringCtx
  let p1sd : RWB (.eq (.add (.mul s d) d) (.mul (.add (.succ .zero) s) d) :: side) :=
    bTrans hside (bAddComm hside hr (.mul s d) d (by decide))
      (bTrans hside (bAddCongL hside (.mul s d) (bSymm hside (bMulOneL hside hr d)))
        (bSymm hside (bMulRDist hside hr (.succ .zero) s d (by decide) (by decide) (by decide))))
  let wOut : Term := .add d w
  let pStep : RWB (.eq (.add (.mul s d) wOut) e :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr (.mul s d) d w (by decide) (by decide)))
      (bTrans hside (bAddCongL hside w p1sd) p0)
  let gGoal := leFormW 11 (.mul s d) e
  let pSub : RWB (substNNF 11 wOut (.eq (.add (.mul s d) (.var 11)) e) :: side) :=
    bCast (by simp [substNNF, substTerm, s, d, e, wOut, w]) pStep
  let pEx := bExNum 11 (.eq (.add (.mul s d) (.var 11)) e) wOut rfl rfl hside pSub
  let s10 := gGoal :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.mul (.add (.succ .zero) s) d) e :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pEx))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bTemplateSlopeScaleInRing_bound_lt :
    bTemplateSlopeScaleInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 12: Full Polynomial Template-Bank Error Transfer (`errH ≤ s*d → (1+s)*d ≤ η → errG ≤ η → 3*η ≤ ε → errH + errG ≤ ε`) -/

/-- `∀ errH errG s d eta eps, errH ≤ s * d → (1 + s) * d ≤ eta → errG ≤ eta →
       3 * eta ≤ eps → errH + errG ≤ eps`
    (exact cleared-denominator `|V(pick x) x - f(move x)| ≤ |h - g| + |g - f(move x)| ≤ s*δ + η ≤ 2η ≤ ε`
    approximation transfer from `Tree3GramC8PolynomialBank.available`). -/
def templatePolyErrorTransferForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
    (.or (notLeFormW 10 (.var 0) (.mul (.var 2) (.var 3)))
      (.or (notLeFormW 11 (.mul (.add (.succ .zero) (.var 2)) (.var 3)) (.var 4))
        (.or (notLeFormW 12 (.var 1) (.var 4))
          (.or (notLeFormW 13 (.mul (binTerm 3) (.var 4)) (.var 5))
               (leFormW 14 (.add (.var 0) (.var 1)) (.var 5)))))))))))

def bTemplatePolyErrorTransferInRing : RWB (templatePolyErrorTransferForm :: ringCtx) :=
  let errH : Term := .var 0
  let errG : Term := .var 1
  let s : Term := .var 2
  let d : Term := .var 3
  let eta : Term := .var 4
  let eps : Term := .var 5
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let w2 : Term := .var 12
  let w3 : Term := .var 13
  let h0 : NNFForm := .neq (.add errH w0) (.mul s d)
  let h1 : NNFForm := .neq (.add (.mul (.add (.succ .zero) s) d) w1) eta
  let h2 : NNFForm := .neq (.add errG w2) eta
  let h3 : NNFForm := .neq (.add (.mul (binTerm 3) eta) w3) eps
  let side : List NNFForm := h3 :: h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let p0 : RWB (.eq (.add errH w0) (.mul s d) :: side) :=
    bLitHyp3 rfl rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add (.mul (.add (.succ .zero) s) d) w1) eta :: side) :=
    bLitHyp2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add errG w2) eta :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let p3 : RWB (.eq (.add (.mul (binTerm 3) eta) w3) eps :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  -- Step 1: errH + (w0 + (d + w1)) = eta
  let p1sd : RWB (.eq (.add (.mul s d) d) (.mul (.add (.succ .zero) s) d) :: side) :=
    bTrans hside (bAddComm hside hr (.mul s d) d (by decide))
      (bTrans hside (bAddCongL hside (.mul s d) (bSymm hside (bMulOneL hside hr d)))
        (bSymm hside (bMulRDist hside hr (.succ .zero) s d (by decide) (by decide) (by decide))))
  let pSdEta : RWB (.eq (.add (.mul s d) (.add d w1)) eta :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr (.mul s d) d w1 (by decide) (by decide)))
      (bTrans hside (bAddCongL hside w1 p1sd) p1)
  let rH : Term := .add w0 (.add d w1)
  let pHEta : RWB (.eq (.add errH rH) eta :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr errH w0 (.add d w1) (by decide) (by decide)))
      (bTrans hside (bAddCongL hside (.add d w1) p0) pSdEta)
  -- Step 2: (errH + errG) + (rH + w2) = 2 * eta
  let pSum2 : RWB (.eq (.add (.add errH errG) (.add rH w2)) (.mul (binTerm 2) eta) :: side) :=
    bTrans hside (bSymm hside (bAdd4Mid hside hr errH rH errG w2 (by decide) (by decide) (by decide)))
      (bTrans hside (bAddCong hside pHEta p2) (bSymm hside (bMulTwoBinL hside hr eta (by decide))))
  -- Step 3: (errH + errG) + ((rH + w2) + (eta + w3)) = 3 * eta + w3 = eps
  let wOut : Term := .add (.add rH w2) (.add eta w3)
  let pStep : RWB (.eq (.add (.add errH errG) wOut) eps :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr (.add errH errG) (.add rH w2) (.add eta w3)
        (by decide) (by decide)))
      (bTrans hside (bAddCongL hside (.add eta w3) pSum2)
        (bTrans hside (bSymm hside (bAddAssoc hside hr (.mul (binTerm 2) eta) eta w3
            (by simp [maxVarTerm, eta, maxVarTerm_binTerm]) (by decide)))
          (bTrans hside (bAddCongL hside w3 (bSymm hside (bMulThreeBinL hside hr eta (by decide)))) p3)))
  let gGoal := leFormW 14 (.add errH errG) eps
  let pSub : RWB (substNNF 14 wOut (.eq (.add (.add errH errG) (.var 14)) eps) :: side) :=
    bCast (by simp [substNNF, substTerm, errH, errG, eps, wOut, rH, w0, d, w1, w2, eta, w3]) pStep
  let pEx := bExNum 14 (.eq (.add (.add errH errG) (.var 14)) eps) wOut rfl rfl hside pSub
  -- Close quantifiers 13, 12, 11, 10
  let s13 := gGoal :: h2 :: h1 :: h0 :: ringCtx
  have hs13 : noShadowSeq s13 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  let pAll13 : RWB (notLeFormW 13 (.mul (binTerm 3) eta) eps :: s13) :=
    bAllNum 13 h3 13 (freeForTermNNF_self 13 h3)
      (fun f hf => by
        simp only [s13, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 13)
      (by simp [h3, freeVarsNNF]) rfl hs13
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pEx))
  let pOr3 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll13
  let g3 := NNFForm.or (notLeFormW 13 (.mul (binTerm 3) eta) eps) gGoal
  let s12 := g3 :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 errG eta :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun f hf => by
        simp only [s12, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | hrc
        · simp only [g3, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by simp [maxVarTerm, eta, maxVarTerm_binTerm]) (by decide) ha
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hb
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pOr3))
  let pOr2 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  let g2 := NNFForm.or (notLeFormW 12 errG eta) g3
  let s11 := g2 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 (.mul (.add (.succ .zero) s) d) eta :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · simp only [g2, g3, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_notLeW (by decide) (by simp [maxVarTerm, eta, maxVarTerm_binTerm]) (by decide) hb
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hc
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr2))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let g1 := NNFForm.or (notLeFormW 11 (.mul (.add (.succ .zero) s) d) eta) g2
  let s10 := g1 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 errH (.mul s d) :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g1, g2, g3, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc | hd)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hb
          · exact not_mem_fv_notLeW (by decide) (by simp [maxVarTerm, eta, maxVarTerm_binTerm]) (by decide) hc
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hd
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl (bAllRing 5 rfl pBody)))))

theorem bTemplatePolyErrorTransferInRing_bound_lt :
    bTemplatePolyErrorTransferInRing.bound < 2 ^ 21 := by decide

/-! ### Theorem 13: Strict Template-Bank Margin (`1 ≤ eta → eSum ≤ 2 * eta → 3 * eta ≤ eps → eSum < eps`) -/

/-- `∀ eSum eta eps, 1 ≤ eta → eSum ≤ 2 * eta → 3 * eta ≤ eps → eSum < eps`
    (exact strict `2η < ε` margin in `Tree3GramC8PolynomialBank.available`). -/
def templatePolyErrorStrictForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.succ .zero) (.var 1))
      (.or (notLeFormW 11 (.var 0) (.mul (binTerm 2) (.var 1)))
        (.or (notLeFormW 12 (.mul (binTerm 3) (.var 1)) (.var 2))
             (ltFormW 13 (.var 0) (.var 2)))))))

def bTemplatePolyErrorStrictInRing : RWB (templatePolyErrorStrictForm :: ringCtx) :=
  let eSum : Term := .var 0
  let eta : Term := .var 1
  let eps : Term := .var 2
  let k : Term := .var 10
  let w1 : Term := .var 11
  let w2 : Term := .var 12
  let h0 : NNFForm := .neq (.add (.succ .zero) k) eta
  let h1 : NNFForm := .neq (.add eSum w1) (.mul (binTerm 2) eta)
  let h2 : NNFForm := .neq (.add (.mul (binTerm 3) eta) w2) eps
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let p0 : RWB (.eq (.add (.succ .zero) k) eta :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add eSum w1) (.mul (binTerm 2) eta) :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add (.mul (binTerm 3) eta) w2) eps :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pSkEqEta : RWB (.eq (.succ k) eta :: side) :=
    bTrans hside (bSuccCong hside (bSymm hside (bAddZeroL hside hr k)))
      (bTrans hside (bSymm hside (bAddSuccL hside hr .zero k (by decide))) p0)
  let wOut : Term := .add (.add w1 k) w2
  let pStep : RWB (.eq (.add eSum (.succ wOut)) eps :: side) :=
    bTrans hside (bAddCongR hside eSum
        (bTrans hside (bSymm hside (bAddSuccL hside hr (.add w1 k) w2 (by decide)))
          (bAddCongL hside w2 (bSymm hside (bAddSuccR hside w1 k)))))
      (bTrans hside (bSymm hside (bAddAssoc hside hr eSum (.add w1 (.succ k)) w2 (by decide) (by decide)))
        (bTrans hside (bAddCongL hside w2
            (bTrans hside (bSymm hside (bAddAssoc hside hr eSum w1 (.succ k) (by decide) (by decide)))
              (bTrans hside (bAddCong hside p1 pSkEqEta)
                (bSymm hside (bMulThreeBinL hside hr eta (by decide))))))
          p2))
  let gGoal := ltFormW 13 eSum eps
  let pSub : RWB (substNNF 13 wOut (.eq (.add eSum (.succ (.var 13))) eps) :: side) :=
    bCast (by simp [substNNF, substTerm, eSum, eps, wOut, w1, k, w2]) pStep
  let pEx := bExNum 13 (.eq (.add eSum (.succ (.var 13))) eps) wOut rfl rfl hside pSub
  let s12 := gGoal :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 (.mul (binTerm 3) eta) eps :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun f hf => by
        simp only [s12, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by simp [maxVarTerm, eta, maxVarTerm_binTerm])
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pEx))
  let pOr2 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  let g2 := NNFForm.or (notLeFormW 12 (.mul (binTerm 3) eta) eps) gGoal
  let s11 := g2 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 eSum (.mul (binTerm 2) eta) :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · simp only [g2, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by simp [maxVarTerm, eta, maxVarTerm_binTerm]) (by decide) ha
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hb
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr2))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let g1 := NNFForm.or (notLeFormW 11 eSum (.mul (binTerm 2) eta)) g2
  let s10 := g1 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) eta :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g1, g2, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by simp [maxVarTerm, eta, maxVarTerm_binTerm]) ha
          · exact not_mem_fv_notLeW (by decide) (by simp [maxVarTerm, eta, maxVarTerm_binTerm]) (by decide) hb
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hc
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bTemplatePolyErrorStrictInRing_bound_lt :
    bTemplatePolyErrorStrictInRing.bound < 2 ^ 20 := by decide

/-! ### Theorem 14: Clipped `[0,1]` Bounded-Sum Transfer (`c ≤ v → v ≤ M → u ≤ M → c + u ≤ 2 * M`) -/

/-- `∀ c v u M, c ≤ v → v ≤ M → u ≤ M → c + u ≤ 2 * M`
    (clipped `[0,1]` template-value transitivity & bounded sum in `Tree3GramC8PolynomialBank`). -/
def templateUnitClipBoundForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (notLeFormW 10 (.var 0) (.var 1))
      (.or (notLeFormW 11 (.var 1) (.var 3))
        (.or (notLeFormW 12 (.var 2) (.var 3))
             (leFormW 13 (.add (.var 0) (.var 2)) (.mul (binTerm 2) (.var 3)))))))))

def bTemplateUnitClipBoundInRing : RWB (templateUnitClipBoundForm :: ringCtx) :=
  let c : Term := .var 0
  let v : Term := .var 1
  let u : Term := .var 2
  let M : Term := .var 3
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let w2 : Term := .var 12
  let h0 : NNFForm := .neq (.add c w0) v
  let h1 : NNFForm := .neq (.add v w1) M
  let h2 : NNFForm := .neq (.add u w2) M
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let p0 : RWB (.eq (.add c w0) v :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add v w1) M :: side) := bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add u w2) M :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pCM : RWB (.eq (.add c (.add w0 w1)) M :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr c w0 w1 (by decide) (by decide)))
      (bTrans hside (bAddCongL hside w1 p0) p1)
  let wOut : Term := .add (.add w0 w1) w2
  let pStep : RWB (.eq (.add (.add c u) wOut) (.mul (binTerm 2) M) :: side) :=
    bTrans hside (bSymm hside (bAdd4Mid hside hr c (.add w0 w1) u w2 (by decide) (by decide) (by decide)))
      (bTrans hside (bAddCong hside pCM p2) (bSymm hside (bMulTwoBinL hside hr M (by decide))))
  let gGoal := leFormW 13 (.add c u) (.mul (binTerm 2) M)
  let pSub : RWB (substNNF 13 wOut (.eq (.add (.add c u) (.var 13)) (.mul (binTerm 2) M)) :: side) :=
    bCast (by simp [substNNF, substTerm, c, u, M, wOut, w0, w1, w2, substTerm_binTerm_any]) pStep
  let pEx := bExNum 13 (.eq (.add (.add c u) (.var 13)) (.mul (binTerm 2) M)) wOut rfl rfl hside pSub
  let s12 := gGoal :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 u M :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun f hf => by
        simp only [s12, List.mem_cons] at hf
        rcases hf with rfl | rfl | rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by simp [maxVarTerm, M, maxVarTerm_binTerm])
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pEx))
  let pOr2 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  let g2 := NNFForm.or (notLeFormW 12 u M) gGoal
  let s11 := g2 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 v M :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun f hf => by
        simp only [s11, List.mem_cons] at hf
        rcases hf with rfl | rfl | hrc
        · simp only [g2, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_leW (by decide) (by decide) (by simp [maxVarTerm, M, maxVarTerm_binTerm]) hb
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil f hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr2))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let g1 := NNFForm.or (notLeFormW 11 v M) g2
  let s10 := g1 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 c v :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun f hf => by
        simp only [s10, List.mem_cons] at hf
        rcases hf with rfl | hrc
        · simp only [g1, g2, gGoal, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hb
          · exact not_mem_fv_leW (by decide) (by decide) (by simp [maxVarTerm, M, maxVarTerm_binTerm]) hc
        · exact ringCtx_freeVars_nil f hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pBody)))

theorem bTemplateUnitClipBoundInRing_bound_lt :
    bTemplateUnitClipBoundInRing.bound < 2 ^ 20 := by decide

/-! ## Part 5: Single Closed, Zero-Shadowing Master `CertRW` (< 2^25 < tower 5) & `Nat` Extraction -/

/-- Single conjoined closed zero-shadowing NNF sentence containing ALL 14 pure-arithmetic
    `4663c034` (C4/C7 corrected successor) + `70834e7a` (C8 finite polynomial template bank) laws. -/
def r2C4C7C8CorrectedSuccessorFullForm : NNFForm :=
  .and cosetEqualMassBoundForm
    (.and cosetPartialSubsetMassForm
      (.and cosetUniformQuadMonoForm
        (.and cosetUniformQuadStrictForm
          (.and majorityBallOverlapRefuteForm
            (.and majorityBallRadiusSumForm
              (.and majorityCenterAvgDistForm
                (.and correctedFourierSumSquaresDomForm
                  (.and correctedFourierRectSplitForm
                    (.and templateBankCardPosForm
                      (.and templateSlopeScaleForm
                        (.and templatePolyErrorTransferForm
                          (.and templatePolyErrorStrictForm
                                templateUnitClipBoundForm))))))))))))

theorem r2C4C7C8CorrectedSuccessorFull_noShadowing :
    noShadowingNNF [] [] r2C4C7C8CorrectedSuccessorFullForm = true := rfl

/-- Single bundled proof inside `ringCtx`. -/
def bR2C4C7C8CorrectedSuccessorInRing :
    RWB (r2C4C7C8CorrectedSuccessorFullForm :: ringCtx) :=
  bAndIntro rfl rfl noShadowSeq_ringCtx bCosetEqualMassBoundInRing
    (bAndIntro rfl rfl noShadowSeq_ringCtx bCosetPartialSubsetMassInRing
      (bAndIntro rfl rfl noShadowSeq_ringCtx bCosetUniformQuadMonoInRing
        (bAndIntro rfl rfl noShadowSeq_ringCtx bCosetUniformQuadStrictInRing
          (bAndIntro rfl rfl noShadowSeq_ringCtx bMajorityBallOverlapRefuteInRing
            (bAndIntro rfl rfl noShadowSeq_ringCtx bMajorityBallRadiusSumInRing
              (bAndIntro rfl rfl noShadowSeq_ringCtx bMajorityCenterAvgDistInRing
                (bAndIntro rfl rfl noShadowSeq_ringCtx bCorrectedFourierSumSquaresDomInRing
                  (bAndIntro rfl rfl noShadowSeq_ringCtx bCorrectedFourierRectSplitInRing
                    (bAndIntro rfl rfl noShadowSeq_ringCtx bTemplateBankCardPosInRing
                      (bAndIntro rfl rfl noShadowSeq_ringCtx bTemplateSlopeScaleInRing
                        (bAndIntro rfl rfl noShadowSeq_ringCtx bTemplatePolyErrorTransferInRing
                          (bAndIntro rfl rfl noShadowSeq_ringCtx bTemplatePolyErrorStrictInRing
                            bTemplateUnitClipBoundInRing))))))))))))

private theorem nnfLen_and (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl

private theorem seqWidth_cons_ringCtx (f : NNFForm) :
    seqWidth (f :: ringCtx) = 1 + nnfLen f + seqWidth ringCtx := by
  have hfold : ∀ (a : Nat) (l : List Nat), l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
    intro a l
    induction l generalizing a with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (a + x), ih x]
      omega
  have hrpos : 1 ≤ ringCtx.length := by decide
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.length_map,
    List.foldl_cons, Nat.zero_add]
  rw [hfold (nnfLen f)]
  omega

private theorem bAndIntro_bound_lt {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side)
    (pa : RWB (a :: side)) (pb : RWB (b :: side))
    {ba bb : Nat} (hpa : pa.bound < ba) (hpb : pb.bound < bb) :
    (bAndIntro ha hb hside pa pb).bound <
      8 + seqWidth side + nnfLen (.and a b) + seqWidth (.and a b :: side) + ba + bb := by
  simp only [bAndIntro]; omega

private theorem bAndRing_lt {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : RWB (a :: ringCtx)) (pb : RWB (b :: ringCtx))
    {ba bb : Nat} (hpa : pa.bound < ba) (hpb : pb.bound < bb)
    (hl : nnfLen (.and a b) < 5000) :
    (bAndIntro ha hb noShadowSeq_ringCtx pa pb).bound < 16100 + ba + bb := by
  have h0 := bAndIntro_bound_lt ha hb noShadowSeq_ringCtx pa pb hpa hpb
  have hsw : seqWidth ringCtx < 3000 := by decide
  rw [seqWidth_cons_ringCtx] at h0
  omega

/-- Explicit concrete `rwLen` bound inside `ringCtx`: `< 15,000,000`. -/
theorem bR2C4C7C8CorrectedSuccessorInRing_bound_lt :
    bR2C4C7C8CorrectedSuccessorInRing.bound < 15000000 := by
  have l1  : nnfLen cosetEqualMassBoundForm < 250 := by decide
  have l2  : nnfLen cosetPartialSubsetMassForm < 250 := by decide
  have l3  : nnfLen cosetUniformQuadMonoForm < 250 := by decide
  have l4  : nnfLen cosetUniformQuadStrictForm < 300 := by decide
  have l5  : nnfLen majorityBallOverlapRefuteForm < 250 := by decide
  have l6  : nnfLen majorityBallRadiusSumForm < 250 := by decide
  have l7  : nnfLen majorityCenterAvgDistForm < 250 := by decide
  have l8  : nnfLen correctedFourierSumSquaresDomForm < 250 := by decide
  have l9  : nnfLen correctedFourierRectSplitForm < 300 := by decide
  have l10 : nnfLen templateBankCardPosForm < 250 := by decide
  have l11 : nnfLen templateSlopeScaleForm < 250 := by decide
  have l12 : nnfLen templatePolyErrorTransferForm < 400 := by decide
  have l13 : nnfLen templatePolyErrorStrictForm < 300 := by decide
  have l14 : nnfLen templateUnitClipBoundForm < 300 := by decide
  have t13 := bAndRing_lt rfl rfl bTemplatePolyErrorStrictInRing bTemplateUnitClipBoundInRing
    bTemplatePolyErrorStrictInRing_bound_lt bTemplateUnitClipBoundInRing_bound_lt
    (by simp only [nnfLen_and]; omega)
  have t12 := bAndRing_lt rfl rfl bTemplatePolyErrorTransferInRing _
    bTemplatePolyErrorTransferInRing_bound_lt t13 (by simp only [nnfLen_and]; omega)
  have t11 := bAndRing_lt rfl rfl bTemplateSlopeScaleInRing _
    bTemplateSlopeScaleInRing_bound_lt t12 (by simp only [nnfLen_and]; omega)
  have t10 := bAndRing_lt rfl rfl bTemplateBankCardPosInRing _
    bTemplateBankCardPosInRing_bound_lt t11 (by simp only [nnfLen_and]; omega)
  have t9  := bAndRing_lt rfl rfl bCorrectedFourierRectSplitInRing _
    bCorrectedFourierRectSplitInRing_bound_lt t10 (by simp only [nnfLen_and]; omega)
  have t8  := bAndRing_lt rfl rfl bCorrectedFourierSumSquaresDomInRing _
    bCorrectedFourierSumSquaresDomInRing_bound_lt t9 (by simp only [nnfLen_and]; omega)
  have t7  := bAndRing_lt rfl rfl bMajorityCenterAvgDistInRing _
    bMajorityCenterAvgDistInRing_bound_lt t8 (by simp only [nnfLen_and]; omega)
  have t6  := bAndRing_lt rfl rfl bMajorityBallRadiusSumInRing _
    bMajorityBallRadiusSumInRing_bound_lt t7 (by simp only [nnfLen_and]; omega)
  have t5  := bAndRing_lt rfl rfl bMajorityBallOverlapRefuteInRing _
    bMajorityBallOverlapRefuteInRing_bound_lt t6 (by simp only [nnfLen_and]; omega)
  have t4  := bAndRing_lt rfl rfl bCosetUniformQuadStrictInRing _
    bCosetUniformQuadStrictInRing_bound_lt t5 (by simp only [nnfLen_and]; omega)
  have t3  := bAndRing_lt rfl rfl bCosetUniformQuadMonoInRing _
    bCosetUniformQuadMonoInRing_bound_lt t4 (by simp only [nnfLen_and]; omega)
  have t2  := bAndRing_lt rfl rfl bCosetPartialSubsetMassInRing _
    bCosetPartialSubsetMassInRing_bound_lt t3 (by simp only [nnfLen_and]; omega)
  have t1  := bAndRing_lt rfl rfl bCosetEqualMassBoundInRing _
    bCosetEqualMassBoundInRing_bound_lt t2 (by simp only [nnfLen_and]; omega)
  exact Nat.lt_trans t1 (by decide)

/-- **Master Literal `checkDomain`-Certified `TargetCalculus.RWProof` Term** discharging
    `ringCtx` ONCE and proving ALL 14 R2 C4/C7/C8 pure-arithmetic laws! -/
def certR2C4C7C8CorrectedSuccessorFull : CertRW [r2C4C7C8CorrectedSuccessorFullForm] :=
  certDischargeRingCtx r2C4C7C8CorrectedSuccessorFull_noShadowing
    bR2C4C7C8CorrectedSuccessorInRing.cert

/-- Exact `checkDomain` witness for `certR2C4C7C8CorrectedSuccessorFull`. -/
theorem certR2C4C7C8CorrectedSuccessorFull_checkDomain :
    checkDomain certR2C4C7C8CorrectedSuccessorFull.1 :=
  certR2C4C7C8CorrectedSuccessorFull.2

/-- **Proved Explicit Concrete `rwLen` Upper Bound:** `< 2 ^ 25` (`33,554,432 < tower 5`)! -/
theorem certR2C4C7C8CorrectedSuccessorFull_rwLen_lt_2pow25 :
    rwLen certR2C4C7C8CorrectedSuccessorFull.1 < 2 ^ 25 := by
  have hDis := certDischargeRingCtx_rwLen_le r2C4C7C8CorrectedSuccessorFull_noShadowing
    bR2C4C7C8CorrectedSuccessorInRing.cert
  have hIn := Nat.lt_of_le_of_lt bR2C4C7C8CorrectedSuccessorInRing.hle
    bR2C4C7C8CorrectedSuccessorInRing_bound_lt
  have hLen : nnfLen r2C4C7C8CorrectedSuccessorFullForm < 5000 := by decide
  change rwLen (certDischargeRingCtx r2C4C7C8CorrectedSuccessorFull_noShadowing
    bR2C4C7C8CorrectedSuccessorInRing.cert).1 < 2 ^ 25
  omega

/-- Explicit corollary: `rwLen < 2 ^ 40` (astronomically `< tower 5`). -/
theorem certR2C4C7C8CorrectedSuccessorFull_rwLen_lt_2pow40 :
    rwLen certR2C4C7C8CorrectedSuccessorFull.1 < 2 ^ 40 :=
  Nat.lt_trans certR2C4C7C8CorrectedSuccessorFull_rwLen_lt_2pow25 (by decide)

/-- Standard-model soundness of `certR2C4C7C8CorrectedSuccessorFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certR2C4C7C8CorrectedSuccessorFull_sound (env : Env) :
    holdsNNF env r2C4C7C8CorrectedSuccessorFullForm := by
  have h := rwProof_sound_sequent certR2C4C7C8CorrectedSuccessorFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Extract ALL 14 standard `Nat` theorems directly from the single kernel-verified
    `TargetCalculus.RWProof` term `certR2C4C7C8CorrectedSuccessorFull`! -/
theorem certR2C4C7C8CorrectedSuccessorFull_extract_nat (env : Env) :
    (∀ m c M : Nat, 1 ≤ m → m * c = M → c ≤ M) ∧
    (∀ m k c M : Nat, k ≤ m → m * c = M → k * c ≤ M) ∧
    (∀ m S A B : Nat, S = m * A → A ≤ B → S ≤ m * B) ∧
    (∀ m S A B : Nat, 1 ≤ m → S = m * A → A < B → S < m * B) ∧
    (∀ D a b : Nat, D < 2 * a → D < 2 * b → a + b ≤ D → False) ∧
    (∀ dx dy n : Nat, dx < n → dy < n → dx + dy < 2 * n) ∧
    (∀ M S N n : Nat, S ≤ M * (N + n) → S ≤ M * N + M * n) ∧
    (∀ R I E : Nat, E = R * R + I * I → R * R ≤ E ∧ I * I ≤ E) ∧
    (∀ R1 R2 I1 I2 : Nat,
       (R1 + R2) * (R1 + R2) + (I1 + I2) * (I1 + I2) =
       (R1 * R1 + I1 * I1) + ((R2 * R2 + I2 * I2) + 2 * (R1 * R2 + I1 * I2))) ∧
    (∀ N1 N2 : Nat, 1 ≤ N1 → 1 ≤ N2 → 1 ≤ N1 * N2) ∧
    (∀ s d e : Nat, (1 + s) * d ≤ e → s * d ≤ e) ∧
    (∀ errH errG s d eta eps : Nat,
       errH ≤ s * d → (1 + s) * d ≤ eta → errG ≤ eta → 3 * eta ≤ eps → errH + errG ≤ eps) ∧
    (∀ eSum eta eps : Nat, 1 ≤ eta → eSum ≤ 2 * eta → 3 * eta ≤ eps → eSum < eps) ∧
    (∀ c v u M : Nat, c ≤ v → v ≤ M → u ≤ M → c + u ≤ 2 * M) := by
  have h := certR2C4C7C8CorrectedSuccessorFull_sound env
  simp only [r2C4C7C8CorrectedSuccessorFullForm,
    cosetEqualMassBoundForm, cosetPartialSubsetMassForm,
    cosetUniformQuadMonoForm, cosetUniformQuadStrictForm,
    majorityBallOverlapRefuteForm, majorityBallRadiusSumForm,
    majorityCenterAvgDistForm, correctedFourierSumSquaresDomForm,
    correctedFourierRectSplitForm, templateBankCardPosForm,
    templateSlopeScaleForm, templatePolyErrorTransferForm,
    templatePolyErrorStrictForm, templateUnitClipBoundForm,
    leFormW, notLeFormW, ltFormW, notLtFormW,
    holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum, ↓reduceIte, Nat.zero_add,
    show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide,
    show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 5 by decide,
    show (0 : Nat) ≠ 10 by decide, show (0 : Nat) ≠ 11 by decide, show (0 : Nat) ≠ 12 by decide,
    show (0 : Nat) ≠ 13 by decide, show (0 : Nat) ≠ 14 by decide,
    show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 3 by decide,
    show (1 : Nat) ≠ 4 by decide, show (1 : Nat) ≠ 5 by decide,
    show (1 : Nat) ≠ 10 by decide, show (1 : Nat) ≠ 11 by decide, show (1 : Nat) ≠ 12 by decide,
    show (1 : Nat) ≠ 14 by decide,
    show (2 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 5 by decide,
    show (2 : Nat) ≠ 10 by decide, show (2 : Nat) ≠ 11 by decide, show (2 : Nat) ≠ 12 by decide,
    show (2 : Nat) ≠ 13 by decide,
    show (3 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 5 by decide,
    show (3 : Nat) ≠ 10 by decide, show (3 : Nat) ≠ 11 by decide, show (3 : Nat) ≠ 12 by decide,
    show (3 : Nat) ≠ 13 by decide,
    show (4 : Nat) ≠ 5 by decide,
    show (4 : Nat) ≠ 11 by decide, show (4 : Nat) ≠ 12 by decide, show (4 : Nat) ≠ 13 by decide,
    show (5 : Nat) ≠ 13 by decide, show (5 : Nat) ≠ 14 by decide] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Equal coset mass bound
    intro m c M hm hmc
    rcases h1 m c M with hno | hne | ⟨w, hw⟩
    · exact False.elim (hno (m - 1) (by omega))
    · exact False.elim (hne hmc)
    · omega
  · -- 2. Partial coset subset mass bound
    intro m k c M hkm hmc
    rcases h2 m k c M with hno | hne | ⟨w, hw⟩
    · exact False.elim (hno (m - k) (by omega))
    · exact False.elim (hne hmc)
    · omega
  · -- 3. Uniform m-coset quadrature monotonicity
    intro m S A B hS hAB
    rcases h3 m S A B with hne | hno | ⟨w, hw⟩
    · exact False.elim (hne hS)
    · exact False.elim (hno (B - A) (by omega))
    · omega
  · -- 4. Strict uniform m-coset quadrature bound
    intro m S A B hm hS hAB
    rcases h4 m S A B with hno1 | hne | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (m - 1) (by omega))
    · exact False.elim (hne hS)
    · exact False.elim (hno2 (B - A - 1) (by omega))
    · omega
  · -- 5. Majority-ball overlap contradiction
    intro D a b ha hb hab
    rcases h5 D a b with hno1 | hno2 | hno3
    · exact hno1 (2 * a - D - 1) (by omega)
    · exact hno2 (2 * b - D - 1) (by omega)
    · exact hno3 (D - (a + b)) (by omega)
  · -- 6. Majority-ball diameter triangle bound
    intro dx dy n hdx hdy
    rcases h6 dx dy n with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (n - dx - 1) (by omega))
    · exact False.elim (hno2 (n - dy - 1) (by omega))
    · omega
  · -- 7. Majority-ball centre average bound
    intro M S N n hle
    rcases h7 M S N n with hno | ⟨w, hw⟩
    · exact False.elim (hno (M * (N + n) - S) (by omega))
    · omega
  · -- 8. Corrected Fourier sum-of-two-squares component domination
    intro R I E hE
    rcases h8 R I E with hne | ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    · exact False.elim (hne hE)
    · exact ⟨by omega, by omega⟩
  · -- 9. Corrected Fourier sum-of-two-squares expansion
    exact h9
  · -- 10. Finite template-bank product cardinality positivity
    intro N1 N2 h1N h2N
    rcases h10 N1 N2 with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (N1 - 1) (by omega))
    · exact False.elim (hno2 (N2 - 1) (by omega))
    · omega
  · -- 11. Template-bank slope scaling
    intro s d e hle
    rcases h11 s d e with hno | ⟨w, hw⟩
    · exact False.elim (hno (e - (1 + s) * d) (by omega))
    · omega
  · -- 12. Full polynomial template-bank error transfer
    intro errH errG s d eta eps hH hS hG hE
    rcases h12 errH errG s d eta eps with hno1 | hno2 | hno3 | hno4 | ⟨w, hw⟩
    · exact False.elim (hno1 (s * d - errH) (by omega))
    · exact False.elim (hno2 (eta - (1 + s) * d) (by omega))
    · exact False.elim (hno3 (eta - errG) (by omega))
    · exact False.elim (hno4 (eps - 3 * eta) (by omega))
    · omega
  · -- 13. Strict template-bank margin
    intro eSum eta eps hEta h2 h3
    rcases h13 eSum eta eps with hno1 | hno2 | hno3 | ⟨w, hw⟩
    · exact False.elim (hno1 (eta - 1) (by omega))
    · exact False.elim (hno2 (2 * eta - eSum) (by omega))
    · exact False.elim (hno3 (eps - 3 * eta) (by omega))
    · omega
  · -- 14. Clipped [0,1] bounded-sum transfer
    intro c v u M hcv hvM huM
    rcases h14 c v u M with hno1 | hno2 | hno3 | ⟨w, hw⟩
    · exact False.elim (hno1 (v - c) (by omega))
    · exact False.elim (hno2 (M - v) (by omega))
    · exact False.elim (hno3 (M - u) (by omega))
    · omega

end ProtocolC.CompiledR2C4C7C8CorrectedSuccessorRW
