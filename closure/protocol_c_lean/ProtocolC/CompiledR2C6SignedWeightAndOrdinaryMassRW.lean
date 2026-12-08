/-
  Protocol C — R2 C6 Signed Weight, Fourier Integral, Digit Tape Error & Reverse Ordinary Mass Core:
  Literal, `checkDomain`-Certified `TargetCalculus.RWProof` Constructions with
  Proved Explicit Concrete `rwLen` Upper Bounds (Zero Proxy Gap, Pure `Init` + `ProtocolC.*`):

  Compiles the subtraction-free Peano Arithmetic heart of commit `897a9991`
  ("Identify the original C6 signed test with its Fourier integral and bound every digit error")
  into ONE single closed, zero-shadowing `CertRW` / `RWProof` term
  (`certR2C6SignedWeightAndOrdinaryMassFull`) sharing `D4AndE11BudgetInequalitiesRW.ringCtx`
  (discharged ONCE at the top), bridging directly into `R2C6SpectralWildTestReaderRW` (`< tower 5`
  and `< tower 1000`):

    1. `c6VariationCubeStepForm` (`Tree3D4C6TrialVariation.variation`, `2^d * 4^d = 8^d`):
         `∀ p2 p4 p8, p8 = p2 * p4 → (2 * p2) * (4 * p4) = 8 * p8`
    2. `c6VariationProdStepForm` (`Tree3D4C6TrialVariation.words`, `∑ |weight| ≤ 8^(m*d)`):
         `∀ A B P Q, A ≤ P → B ≤ Q → A * B ≤ P * Q`
    3. `c6SignedWordMulEquivForm` (`Tree3D4C6TrialInteger.sum_values` / `TrialWordIdentity`):
         `∀ wp wn aP aN bP bN, aP + bN = bP + aN →`
         `(wp * aP + wn * aN) + (wp * bN + wn * bP) = (wp * bP + wn * bN) + (wp * aN + wn * aP)`
    4. `c6WordKernelScaling4mdForm` (`Tree3D4C6TrialWordIdentity.integral`, `4^(m*d)` & `2^p` scaling):
         `∀ P2 P4 I S, S = P4 * I → P2 * S = (P2 * P4) * I ∧ (2 * P2) * S = (2 * (P2 * P4)) * I`
    5. `c6DigitTapeContactErrorStepForm` (`Tree3D4C6TrialDigitTape.error`, contact within `2`):
         `∀ prevErr w e prevW P8, prevErr ≤ 2 * prevW → e ≤ 2 → prevW + w ≤ P8 → prevErr + w * e ≤ 2 * P8`
    6. `c6StrictSumSignedErrorTransferForm` (`Tree3D4C6TrialInteger.strict` + `TrialDigitTape.error`,
       preserving BOTH `2` factors `2^(k+1) = 2 * 2^k` and `2 * 8^(m*d)`):
         `∀ Fk sPos sNeg trueVal P8 U,`
         `(2 * Fk) * sPos < U + (2 * Fk) * sNeg → trueVal + sNeg ≤ sPos + 2 * P8 →`
         `(2 * Fk) * (2 * P8) ≤ U → (2 * Fk) * trueVal < 2 * U`
    7. `c6PrecisionBudget4FactorForm` (`Tree3D4C6TrialRaw.precision` & `8^(m*d) = 4^(m*d) * 2^(m*d)`):
         `∀ Fk P4 P2md P2p P8, P8 = P4 * P2md → 4 * (Fk * P2md) ≤ P2p → (2 * Fk) * (2 * P8) ≤ P4 * P2p`
    8. `c6OrdinaryMassTransferForm` (`Tree3D4C6TrialOrdinary.mass`, `μ(guard j) / 2 ≤ ∫ kernel`):
         `∀ Fk massScaled trueVal U, massScaled ≤ 2 * trueVal → (2 * Fk) * trueVal < 2 * U →`
         `Fk * massScaled < 2 * U`
    9. `c6OrdinaryGuardZeroCollapseForm` (`Tree3D4C6TrialOrdinary.empty`, finitary zero collapse):
         `∀ Fk M U, 1 ≤ M → 2 * U ≤ Fk → ¬(Fk * M < 2 * U)`
   10. `c6EndToEndStrictScanToOrdinaryMassForm` (full composite `897a9991` C6 pipeline):
         `∀ Fk P4 P2md P2p sPos sNeg trueVal massScaled,`
         `4 * (Fk * P2md) ≤ P2p → (2 * Fk) * sPos < P4 * P2p + (2 * Fk) * sNeg →`
         `trueVal + sNeg ≤ sPos + 2 * (P4 * P2md) → massScaled ≤ 2 * trueVal →`
         `Fk * massScaled < 2 * (P4 * P2p)`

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
import ProtocolC.ReceiptComposition
import ProtocolC.R2C6SpectralWildTestReaderRW

namespace ProtocolC.CompiledR2C6SignedWeightAndOrdinaryMassRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.PAOrderAndInequalityLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.CompiledR2Phase27ErgodicAndBandsRW
open ProtocolC.ReceiptComposition
open ProtocolC.R2C6SpectralWildTestReaderRW

/-! ## Part 1: Pinned Receipt & Module SHA-256 Registry (`897a9991`) -/

/-- Pinned SHA-256 of `tree3-d4-c6-original-signed-weight.json` (`897a9991`, 7 Mathlib modules,
    all standard Lean axioms `[propext, Classical.choice, Quot.sound]`). -/
def sha256_c6OriginalSignedWeightReceipt : String :=
  "03b1389da4d308f68857e34a329ade73a352bd6f10332d20dfe6a639b9b32642"

/-- Pinned SHA-256 of `Tree3D4C6TrialInteger.lean` (`897a9991`, `.slots`, `.weights`, `.sum_values`, `.strict`). -/
def sha256_c6TrialIntegerLean : String :=
  "d5254813a1504c17305a1015436e3ab0932c793285066c7ae931ec5253e89bdf"

/-- Pinned SHA-256 of `Tree3D4C6TrialWordIdentity.lean` (`897a9991`, `.words`, `.integral`). -/
def sha256_c6TrialWordIdentityLean : String :=
  "942db3b3106c7d7013e8e8c5bec97a98d1d408665a2134f86a1dacb25347d1d1"

/-- Pinned SHA-256 of `Tree3D4C6TrialVariation.lean` (`897a9991`, `.variation`, `.words`: `∑ |W| ≤ 8^(m*d)`). -/
def sha256_c6TrialVariationLean : String :=
  "14e105e5a6278ab96e778345b958cc21a12a41ffdd716eae1a014a383e7ac83b"

/-- Pinned SHA-256 of `Tree3D4C6TrialDigitTape.lean` (`897a9991`, `.reads`, `.error`: `≤ 2 * 8^(m*d)`). -/
def sha256_c6TrialDigitTapeLean : String :=
  "79d740195791c803e4f8970017646c239a9a63d781e4d3f10719ec596156bd37"

/-- Pinned SHA-256 of `Tree3D4C6TrialOrdinary.lean` (`897a9991`, `.mass`: `μ(guard j)/2 ≤ ∫ kernel`, `.empty`). -/
def sha256_c6TrialOrdinaryLean : String :=
  "5e78c1b7739aea291773e838b1c33289779c208103bcbe58ecfb69194be23c11"

/-- Exact normalization parameters verified axiom-free for `897a9991`:
    `2 * 4 = 8` (`2^d * 4^d = 8^d`), `2 * 2 = 4` (both `2` factors of `strictSum` + contact error `≤ 2`),
    and `2^(k+1) * (2 * 8^(m*d)) = 4^(m*d) * 2^(m*d + k + 2)`. -/
theorem c6_signed_weight_normalization_identities :
    2 * 4 = 8 ∧ 2 * 2 = 4 ∧
    (∀ k m d : Nat, 2 ^ (k + 1) * (2 * 8 ^ (m * d)) = 4 ^ (m * d) * 2 ^ (m * d + k + 2)) := by
  refine ⟨rfl, rfl, fun k m d => ?_⟩
  have h8 : 8 ^ (m * d) = 4 ^ (m * d) * 2 ^ (m * d) := by
    rw [← Nat.mul_pow]
  rw [h8]
  have hpow : 2 ^ (m * d + k + 2) = 2 ^ (k + 1) * (2 * 2 ^ (m * d)) := by
    have h1 : m * d + k + 2 = (k + 1) + (1 + m * d) := by omega
    rw [h1, Nat.pow_add 2 (k + 1) (1 + m * d), Nat.pow_add 2 1 (m * d), Nat.pow_one]
  rw [hpow]
  calc
    2 ^ (k + 1) * (2 * (4 ^ (m * d) * 2 ^ (m * d)))
        = 2 ^ (k + 1) * (4 ^ (m * d) * (2 * 2 ^ (m * d))) := by
            rw [Nat.mul_left_comm 2 (4 ^ (m * d)) (2 ^ (m * d))]
    _ = 4 ^ (m * d) * (2 ^ (k + 1) * (2 * 2 ^ (m * d))) := by
            rw [Nat.mul_left_comm (2 ^ (k + 1)) (4 ^ (m * d)) (2 * 2 ^ (m * d))]

/-! ## Part 2: Lightweight Local `RWB` Helpers -/

private theorem not_mem_termVars_gt {v : Nat} {t : Term} (h : maxVarTerm t < v) :
    v ∉ termVars t :=
  fun hm => by have := termVars_le_maxVarTerm hm; omega

private theorem not_mem_fv_leW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (leFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_gt hb h2

private theorem not_mem_fv_notLeW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLeFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_gt hb h2

private theorem not_mem_fv_ltW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (ltFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_gt hb h2

private theorem not_mem_fv_notLtW {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLtFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_termVars_gt ha ha'
    · exact hw hvw
  · exact not_mem_termVars_gt hb h2

private theorem not_mem_fv_neq {v : Nat} {a b : Term}
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (.neq a b) := by
  simp only [freeVarsNNF, List.mem_append]
  rintro (h1 | h2)
  · exact not_mem_termVars_gt ha h1
  · exact not_mem_termVars_gt hb h2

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

private def bAddLeftComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    RWB (.eq (.add a (.add b c)) (.add b (.add a c)) :: side) :=
  bTrans hside (bSymm hside (bAddAssoc hside hr a b c ha hb))
    (bTrans hside (bAddCongL hside c (bAddComm hside hr a b ha))
      (bAddAssoc hside hr b a c hb ha))

private def bAddFourMid {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20) :
    RWB (.eq (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) :: side) :=
  bTrans hside (bAddAssoc hside hr a b (.add c d) ha hb)
    (bTrans hside (bAddCongR hside a (bAddLeftComm hside hr b c d hb hc))
      (bSymm hside (bAddAssoc hside hr a c (.add b d) ha hc)))

private def bMulFourMid {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20) :
    RWB (.eq (.mul (.mul a b) (.mul c d)) (.mul (.mul a c) (.mul b d)) :: side) :=
  bTrans hside (bMulAssoc hside hr a b (.mul c d) ha hb)
    (bTrans hside (bMulCongR hside a (bMulLeftComm hside hr b c d hb hc))
      (bSymm hside (bMulAssoc hside hr a c (.mul b d) ha hc)))

/-- Constant `2` in `binTerm` form: `binTerm 2 = 2 * 1 = S(S(0)) * S(0)`.
    We use `t2 := .succ (.succ .zero)` directly so `2 * x = x + x` is 2 ring steps! -/
private abbrev t2 : Term := .succ (.succ .zero)
private abbrev t4 : Term := .mul t2 t2
private abbrev t8 : Term := .mul t2 t4

private def bTwoMulEqAdd {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (x : Term) (hx : maxVarTerm x < 20) :
    RWB (.eq (.mul t2 x) (.add x x) :: side) :=
  -- `S(S(0)) * x = x * S(S(0)) = x * S(0) + x = x + x`
  bTrans hside (bMulComm hside hr t2 x (by decide))
    (bTrans hside (bMulSuccR hside x (.succ .zero))
      (bAddCongL hside x (bMulOneR hside hr x hx)))

/-! ## Part 3: Pillar 1 — `Tree3D4C6TrialVariation` (`2^d * 4^d = 8^d` & `∑ |W| ≤ 8^(m*d)`) -/

/-! ### Theorem 1: Variation Cube Step (`(2 * p2) * (4 * p4) = 8 * (p2 * p4)`) -/

/-- `∀ p2 p4 p8, p8 = p2 * p4 → (2 * p2) * (4 * p4) = 8 * p8`. -/
def c6VariationCubeStepForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (.neq (.var 2) (.mul (.var 0) (.var 1)))
         (.eq (.mul (.mul t2 (.var 0)) (.mul t4 (.var 1)))
              (.mul t8 (.var 2))))))

def bC6VariationCubeStepInRing : RWB (c6VariationCubeStepForm :: ringCtx) :=
  let p2 : Term := .var 0
  let p4 : Term := .var 1
  let p8 : Term := .var 2
  let hyp : NNFForm := .neq p8 (.mul p2 p4)
  let side : List NNFForm := hyp :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  let pEq := bTrans hside
    (bMulFourMid hside hr t2 p2 t4 p4 (by decide) (by decide) (by decide))
    (bMulCongR hside t8 (bSymm hside (bLitHyp0 noShadowSeq_ringCtx)))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pEq)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bC6VariationCubeStepInRing_bound_lt :
    bC6VariationCubeStepInRing.bound < 2 ^ 18 := by decide

/-! ### Theorem 2: Nonnegative Product Monotonicity Step (`Tree3D4C6TrialVariation.words`) -/

/-- `∀ A B P Q, A ≤ P → B ≤ Q → A * B ≤ P * Q`. -/
def c6VariationProdStepForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (notLeFormW 10 (.var 0) (.var 2))
      (.or (notLeFormW 11 (.var 1) (.var 3))
           (leFormW 12 (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))))))))

def bC6VariationProdStepInRing : RWB (c6VariationProdStepForm :: ringCtx) :=
  let A : Term := .var 0
  let B : Term := .var 1
  let P : Term := .var 2
  let Q : Term := .var 3
  let u : Term := .var 10
  let w : Term := .var 11
  let h0 : NNFForm := .neq (.add A u) P
  let h1 : NNFForm := .neq (.add B w) Q
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let pA : RWB (.eq (.add A u) P :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pB : RWB (.eq (.add B w) Q :: side) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  -- `A*B + (A*w + u*Q) = (A*B + A*w) + u*Q = A*(B+w) + u*Q = A*Q + u*Q = (A+u)*Q = P*Q`
  let wOut : Term := .add (.mul A w) (.mul u Q)
  let p1 := bSymm hside (bAddAssoc hside hr (.mul A B) (.mul A w) (.mul u Q) (by decide) (by decide))
  let p2 := bAddCongL hside (.mul u Q)
    (bTrans hside (bSymm hside (bMulLDist hside hr A B w (by decide) (by decide)))
      (bMulCongR hside A pB))
  let p3 := bTrans hside (bSymm hside (bMulRDist hside hr A u Q (by decide) (by decide) (by decide)))
    (bMulCongL hside Q pA)
  let pEq := bTrans hside p1 (bTrans hside p2 p3)
  let pSub : RWB (substNNF 12 wOut (.eq (.add (.mul A B) (.var 12)) (.mul P Q)) :: side) :=
    bCast (by simp [substNNF, substTerm, A, B, P, Q, wOut]) pEq
  let gGoal := leFormW 12 (.mul A B) (.mul P Q)
  let pEx := bExNum 12 (.eq (.add (.mul A B) (.var 12)) (.mul P Q)) wOut rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 B Q :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let g11 := NNFForm.or (notLeFormW 11 B Q) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 A P :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hb
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pBody)))

theorem bC6VariationProdStepInRing_bound_lt :
    bC6VariationProdStepInRing.bound < 2 ^ 18 := by decide

/-! ## Part 4: Pillar 2 — `Tree3D4C6TrialWordIdentity` (Signed `smul` & `4^(m*d)` Kernel Scaling) -/

/-! ### Theorem 3: Signed-Pair Weight Multiplication Equivalence (`Tree3D4C6TrialInteger.sum_values`) -/

/-- `∀ wp wn aP aN bP bN, aP + bN = bP + aN →`
    `(wp * aP + wn * aN) + (wp * bN + wn * bP) = (wp * bP + wn * bN) + (wp * aN + wn * aP)`. -/
def c6SignedWordMulEquivForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
    (.or (.neq (.add (.var 2) (.var 5)) (.add (.var 4) (.var 3)))
         (.eq (.add (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
                    (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))
              (.add (.add (.mul (.var 0) (.var 4)) (.mul (.var 1) (.var 5)))
                    (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))))))))

def bC6SignedWordMulEquivInRing : RWB (c6SignedWordMulEquivForm :: ringCtx) :=
  let wp : Term := .var 0
  let wn : Term := .var 1
  let aP : Term := .var 2
  let aN : Term := .var 3
  let bP : Term := .var 4
  let bN : Term := .var 5
  let hyp : NNFForm := .neq (.add aP bN) (.add bP aN)
  let side : List NNFForm := hyp :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  let pHyp : RWB (.eq (.add aP bN) (.add bP aN) :: side) := bLitHyp0 noShadowSeq_ringCtx
  -- LHS = (wp*aP + wp*bN) + (wn*aN + wn*bP) = wp*(aP+bN) + wn*(aN+bP)
  --     = wp*(bP+aN) + wn*(bN+aP) = (wp*bP + wp*aN) + (wn*bN + wn*aP) = RHS
  let pL1 := bAddFourMid hside hr (.mul wp aP) (.mul wn aN) (.mul wp bN) (.mul wn bP) (by decide) (by decide) (by decide)
  let pL2 := bAddCong hside
    (bSymm hside (bMulLDist hside hr wp aP bN (by decide) (by decide)))
    (bSymm hside (bMulLDist hside hr wn aN bP (by decide) (by decide)))
  let pSwapWn := bTrans hside (bAddComm hside hr aN bP (by decide))
    (bTrans hside (bSymm hside pHyp) (bAddComm hside hr aP bN (by decide)))
  let pMid := bAddCong hside (bMulCongR hside wp pHyp) (bMulCongR hside wn pSwapWn)
  let pR1 := bAddCong hside
    (bMulLDist hside hr wp bP aN (by decide) (by decide))
    (bMulLDist hside hr wn bN aP (by decide) (by decide))
  let pR2 := bAddFourMid hside hr (.mul wp bP) (.mul wp aN) (.mul wn bN) (.mul wn aP) (by decide) (by decide) (by decide)
  let pEq := bTrans hside pL1 (bTrans hside pL2 (bTrans hside pMid (bTrans hside pR1 pR2)))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pEq)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl (bAllRing 5 rfl pBody)))))

theorem bC6SignedWordMulEquivInRing_bound_lt :
    bC6SignedWordMulEquivInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 4: `4^(m*d)` & `2^p` Word-Kernel Scaling Coherence (`Tree3D4C6TrialWordIdentity.integral`) -/

/-- `∀ P2 P4 I S, S = P4 * I → P2 * S = (P2 * P4) * I ∧ (2 * P2) * S = (2 * (P2 * P4)) * I`. -/
def c6WordKernelScaling4mdForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (.neq (.var 3) (.mul (.var 1) (.var 2)))
         (.and (.eq (.mul (.var 0) (.var 3)) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
               (.eq (.mul (.mul t2 (.var 0)) (.var 3))
                    (.mul (.mul t2 (.mul (.var 0) (.var 1))) (.var 2))))))))

def bC6WordKernelScaling4mdInRing : RWB (c6WordKernelScaling4mdForm :: ringCtx) :=
  let P2 : Term := .var 0
  let P4 : Term := .var 1
  let I  : Term := .var 2
  let S  : Term := .var 3
  let hyp : NNFForm := .neq S (.mul P4 I)
  let side : List NNFForm := hyp :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  let pHyp : RWB (.eq S (.mul P4 I) :: side) := bLitHyp0 noShadowSeq_ringCtx
  let pLeft := bTrans hside (bMulCongR hside P2 pHyp)
    (bSymm hside (bMulAssoc hside hr P2 P4 I (by decide) (by decide)))
  let pRight := bTrans hside (bMulAssoc hside hr t2 P2 S (by decide) (by decide))
    (bTrans hside (bMulCongR hside t2 pLeft)
      (bSymm hside (bMulAssoc hside hr t2 (.mul P2 P4) I (by decide) (by decide))))
  let pAnd := bAndIntro rfl rfl hside pLeft pRight
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pAnd)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pBody)))

theorem bC6WordKernelScaling4mdInRing_bound_lt :
    bC6WordKernelScaling4mdInRing.bound < 2 ^ 18 := by decide

/-! ## Part 5: Pillar 3 — `Tree3D4C6TrialDigitTape` (`≤ 2 * 8^(m*d)` & Strict Error Transfer) -/

/-! ### Theorem 5: Per-Word Contact-Within-`2` Error Accumulation (`Tree3D4C6TrialDigitTape.error`) -/

/-- `∀ prevErr w e prevW P8, prevErr ≤ 2 * prevW → e ≤ 2 → prevW + w ≤ P8 → prevErr + w * e ≤ 2 * P8`. -/
def c6DigitTapeContactErrorStepForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (.or (notLeFormW 10 (.var 0) (.mul t2 (.var 3)))
      (.or (notLeFormW 11 (.var 2) t2)
        (.or (notLeFormW 12 (.add (.var 3) (.var 1)) (.var 4))
             (leFormW 13 (.add (.var 0) (.mul (.var 1) (.var 2))) (.mul t2 (.var 4))))))))))

def bC6DigitTapeContactErrorStepInRing : RWB (c6DigitTapeContactErrorStepForm :: ringCtx) :=
  let prevErr : Term := .var 0
  let w : Term := .var 1
  let e : Term := .var 2
  let prevW : Term := .var 3
  let P8 : Term := .var 4
  let u0 : Term := .var 10
  let u1 : Term := .var 11
  let u2 : Term := .var 12
  let h0 : NNFForm := .neq (.add prevErr u0) (.mul t2 prevW)
  let h1 : NNFForm := .neq (.add e u1) t2
  let h2 : NNFForm := .neq (.add (.add prevW w) u2) P8
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let p0 : RWB (.eq (.add prevErr u0) (.mul t2 prevW) :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add e u1) t2 :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add (.add prevW w) u2) P8 :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  -- `w*e + w*u1 = w*(e + u1) = w*2 = 2*w`
  let pWe : RWB (.eq (.add (.mul w e) (.mul w u1)) (.mul t2 w) :: side) :=
    bTrans hside (bSymm hside (bMulLDist hside hr w e u1 (by decide) (by decide)))
      (bTrans hside (bMulCongR hside w p1) (bMulComm hside hr w t2 (by decide)))
  -- `(prevErr + w*e) + (u0 + w*u1) = (prevErr + u0) + (w*e + w*u1) = 2*prevW + 2*w = 2*(prevW + w)`
  let sMid : Term := .add u0 (.mul w u1)
  let pMid : RWB (.eq (.add (.add prevErr (.mul w e)) sMid) (.mul t2 (.add prevW w)) :: side) :=
    bTrans hside (bAddFourMid hside hr prevErr (.mul w e) u0 (.mul w u1) (by decide) (by decide) (by decide))
      (bTrans hside (bAddCong hside p0 pWe)
        (bSymm hside (bMulLDist hside hr t2 prevW w (by decide) (by decide))))
  -- `(prevErr + w*e) + (sMid + 2*u2) = ((prevErr + w*e) + sMid) + 2*u2 = 2*(prevW + w) + 2*u2 = 2*((prevW + w) + u2) = 2*P8`
  let wOut : Term := .add sMid (.mul t2 u2)
  let pEq : RWB (.eq (.add (.add prevErr (.mul w e)) wOut) (.mul t2 P8) :: side) :=
    bTrans hside
      (bSymm hside (bAddAssoc hside hr (.add prevErr (.mul w e)) sMid (.mul t2 u2) (by decide) (by decide)))
      (bTrans hside (bAddCongL hside (.mul t2 u2) pMid)
        (bTrans hside (bSymm hside (bMulLDist hside hr t2 (.add prevW w) u2 (by decide) (by decide)))
          (bMulCongR hside t2 p2)))
  let pSub : RWB (substNNF 13 wOut (.eq (.add (.add prevErr (.mul w e)) (.var 13)) (.mul t2 P8)) :: side) :=
    bCast (by simp [substNNF, substTerm, prevErr, w, e, P8, t2, wOut]) pEq
  let gGoal := leFormW 13 (.add prevErr (.mul w e)) (.mul t2 P8)
  let pEx := bExNum 13 (.eq (.add (.add prevErr (.mul w e)) (.var 13)) (.mul t2 P8)) wOut rfl rfl hside pSub
  -- Close `v12`, `v11`, `v10`
  let s12 := gGoal :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 (.add prevW w) P8 :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun q hq => by
        simp only [s12, List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pEx))
  let g12 := NNFForm.or (notLeFormW 12 (.add prevW w) P8) gGoal
  let pOr12 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  let s11 := g12 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 e t2 :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · simp only [g12, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hb
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr12))
  let g11 := NNFForm.or (notLeFormW 11 e t2) g12
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 prevErr (.mul t2 prevW) :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, g12, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hb
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hc
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl pBody))))

theorem bC6DigitTapeContactErrorStepInRing_bound_lt :
    bC6DigitTapeContactErrorStepInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 6: Strict-Sum Signed Error Transfer Preserving Both `2` Factors -/

/-- Helper inside `ringCtx`: given
    - `(2*Fk)*sPos + S(w0) = U + (2*Fk)*sNeg` (`strictSum` passes!)
    - `(trueVal + sNeg) + w1 = sPos + 2*P8` (`|scanned - trueVal| ≤ 2*8^(m*d)`!)
    - `(2*Fk)*(2*P8) + w2 = U` (precision budget!)
    derives `(2*Fk)*trueVal + S(((2*Fk)*w1 + w0) + w2) = 2*U`! -/
private def bStrictSumTransferEq {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {Fk sPos sNeg trueVal P8 U w0 w1 w2 : Term}
    (hFk : maxVarTerm Fk < 20) (hsPos : maxVarTerm sPos < 20) (hsNeg : maxVarTerm sNeg < 20)
    (htrueVal : maxVarTerm trueVal < 20) (hP8 : maxVarTerm P8 < 20) (hU : maxVarTerm U < 20)
    (hw0 : maxVarTerm w0 < 20) (hw1 : maxVarTerm w1 < 20) (hw2 : maxVarTerm w2 < 20)
    (pStrict : RWB (.eq (.add (.mul (.mul t2 Fk) sPos) (.succ w0))
                        (.add U (.mul (.mul t2 Fk) sNeg)) :: side))
    (pErr : RWB (.eq (.add (.add trueVal sNeg) w1) (.add sPos (.mul t2 P8)) :: side))
    (pBud : RWB (.eq (.add (.mul (.mul t2 Fk) (.mul t2 P8)) w2) U :: side)) :
    RWB (.eq (.add (.mul (.mul t2 Fk) trueVal) (.succ (.add (.add (.mul (.mul t2 Fk) w1) w0) w2)))
             (.mul t2 U) :: side) :=
  let F2 : Term := .mul t2 Fk
  have hF2 : maxVarTerm F2 < 20 := by simp [maxVarTerm, F2]; omega
  let F2sN : Term := .mul F2 sNeg
  let F2sP : Term := .mul F2 sPos
  let F2tv : Term := .mul F2 trueVal
  let F2w1 : Term := .mul F2 w1
  let F2P8 : Term := .mul F2 (.mul t2 P8)
  have hF2sN : maxVarTerm F2sN < 20 := by simp [maxVarTerm, F2sN, F2]; omega
  have hF2tv : maxVarTerm F2tv < 20 := by simp [maxVarTerm, F2tv, F2]; omega
  have hF2w1 : maxVarTerm F2w1 < 20 := by simp [maxVarTerm, F2w1, F2]; omega
  have hF2P8 : maxVarTerm F2P8 < 20 := by simp [maxVarTerm, F2P8, F2]; omega
  have hF2sP : maxVarTerm F2sP < 20 := by simp [maxVarTerm, F2sP, F2]; omega
  let wMid : Term := .add (.add F2w1 w0) w2
  have hwMid : maxVarTerm wMid < 20 := by simp [maxVarTerm, wMid, F2w1, F2]; omega
  -- Step 1: Multiply `pErr` by `F2 = 2*Fk`:
  -- `(F2*trueVal + F2*sNeg) + F2*w1 = F2*sPos + F2*(2*P8)`
  let pErrMul : RWB (.eq (.add (.add F2tv F2sN) F2w1) (.add F2sP F2P8) :: side) :=
    bTrans hside
      (bAddCongL hside F2w1 (bSymm hside (bMulLDist hside hr F2 trueVal sNeg hF2 htrueVal)))
      (bTrans hside (bSymm hside (bMulLDist hside hr F2 (.add trueVal sNeg) w1 hF2
          (by simp [maxVarTerm]; omega)))
        (bTrans hside (bMulCongR hside F2 pErr)
          (bMulLDist hside hr F2 sPos (.mul t2 P8) hF2 hsPos)))
  -- Step 2: Add `S(w0)` and `w2`, then cancel `F2*sNeg`!
  -- `F2*sNeg + (F2*trueVal + S((F2*w1 + w0) + w2))`
  -- `= ((F2*trueVal + F2*sNeg) + F2*w1) + (S(w0) + w2)`
  -- `= (F2*sPos + F2*(2*P8)) + (S(w0) + w2)`
  -- `= (F2*sPos + S(w0)) + (F2*(2*P8) + w2)`
  -- `= (U + F2*sNeg) + U = F2*sNeg + (U + U) = F2*sNeg + 2*U`!
  let pL1 : RWB (.eq (.add F2sN (.add F2tv (.succ wMid)))
                     (.add (.add F2tv F2sN) (.succ wMid)) :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr F2sN F2tv (.succ wMid) hF2sN hF2tv))
      (bAddCongL hside (.succ wMid) (bAddComm hside hr F2sN F2tv hF2sN))
  let pSOut : RWB (.eq (.succ wMid) (.add F2w1 (.add (.succ w0) w2)) :: side) :=
    bTrans hside (bSymm hside (bAddSuccL hside hr (.add F2w1 w0) w2 (by simp [maxVarTerm, F2w1, F2]; omega)))
      (bTrans hside (bAddCongL hside w2 (bSymm hside (bAddSuccR hside F2w1 w0)))
        (bAddAssoc hside hr F2w1 (.succ w0) w2 hF2w1 (by simp [maxVarTerm]; omega)))
  let pL2 : RWB (.eq (.add (.add F2tv F2sN) (.succ wMid))
                     (.add (.add (.add F2tv F2sN) F2w1) (.add (.succ w0) w2)) :: side) :=
    bTrans hside (bAddCongR hside (.add F2tv F2sN) pSOut)
      (bSymm hside (bAddAssoc hside hr (.add F2tv F2sN) F2w1 (.add (.succ w0) w2)
        (by simp [maxVarTerm, F2tv, F2sN, F2]; omega) hF2w1))
  let pL3 := bAddCongL hside (.add (.succ w0) w2) pErrMul
  let pL4 := bAddFourMid hside hr F2sP F2P8 (.succ w0) w2 hF2sP hF2P8 (by simp [maxVarTerm]; omega)
  let pL5 := bAddCong hside pStrict pBud
  let pL6 : RWB (.eq (.add (.add U F2sN) U) (.add F2sN (.mul t2 U)) :: side) :=
    bTrans hside (bAddCongL hside U (bAddComm hside hr U F2sN hU))
      (bTrans hside (bAddAssoc hside hr F2sN U U hF2sN hU)
        (bAddCongR hside F2sN (bSymm hside (bTwoMulEqAdd hside hr U hU))))
  let pAll := bTrans hside pL1 (bTrans hside pL2 (bTrans hside pL3
    (bTrans hside pL4 (bTrans hside pL5 pL6))))
  bAddCancelL hside hr
    (by simp [maxVarTerm]; omega)
    (by simp [maxVarTerm]; omega) pAll

/-- `∀ Fk sPos sNeg trueVal P8 U,`
    `(2*Fk)*sPos < U + (2*Fk)*sNeg → trueVal + sNeg ≤ sPos + 2*P8 → (2*Fk)*(2*P8) ≤ U → (2*Fk)*trueVal < 2*U`. -/
def c6StrictSumSignedErrorTransferForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
    (.or (notLtFormW 10 (.mul (.mul t2 (.var 0)) (.var 1)) (.add (.var 5) (.mul (.mul t2 (.var 0)) (.var 2))))
      (.or (notLeFormW 11 (.add (.var 3) (.var 2)) (.add (.var 1) (.mul t2 (.var 4))))
        (.or (notLeFormW 12 (.mul (.mul t2 (.var 0)) (.mul t2 (.var 4))) (.var 5))
             (ltFormW 13 (.mul (.mul t2 (.var 0)) (.var 3)) (.mul t2 (.var 5)))))))))))

def bC6StrictSumSignedErrorTransferInRing : RWB (c6StrictSumSignedErrorTransferForm :: ringCtx) :=
  let Fk : Term := .var 0
  let sPos : Term := .var 1
  let sNeg : Term := .var 2
  let trueVal : Term := .var 3
  let P8 : Term := .var 4
  let U : Term := .var 5
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let w2 : Term := .var 12
  let F2 : Term := .mul t2 Fk
  let h0 : NNFForm := .neq (.add (.mul F2 sPos) (.succ w0)) (.add U (.mul F2 sNeg))
  let h1 : NNFForm := .neq (.add (.add trueVal sNeg) w1) (.add sPos (.mul t2 P8))
  let h2 : NNFForm := .neq (.add (.mul F2 (.mul t2 P8)) w2) U
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let p0 : RWB (.eq (.add (.mul F2 sPos) (.succ w0)) (.add U (.mul F2 sNeg)) :: side) :=
    bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add (.add trueVal sNeg) w1) (.add sPos (.mul t2 P8)) :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add (.mul F2 (.mul t2 P8)) w2) U :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let wOut : Term := .add (.add (.mul F2 w1) w0) w2
  let pEq := bStrictSumTransferEq hside hr (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) p0 p1 p2
  let pSub : RWB (substNNF 13 wOut (.eq (.add (.mul F2 trueVal) (.succ (.var 13))) (.mul t2 U)) :: side) :=
    bCast (by simp [substNNF, substTerm, F2, Fk, trueVal, U, t2, wOut]) pEq
  let gGoal := ltFormW 13 (.mul F2 trueVal) (.mul t2 U)
  let pEx := bExNum 13 (.eq (.add (.mul F2 trueVal) (.succ (.var 13))) (.mul t2 U)) wOut rfl rfl hside pSub
  let s12 := gGoal :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 (.mul F2 (.mul t2 P8)) U :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun q hq => by
        simp only [s12, List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pEx))
  let g12 := NNFForm.or (notLeFormW 12 (.mul F2 (.mul t2 P8)) U) gGoal
  let pOr12 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  let s11 := g12 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 (.add trueVal sNeg) (.add sPos (.mul t2 P8)) :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · simp only [g12, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hb
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr12))
  let g11 := NNFForm.or (notLeFormW 11 (.add trueVal sNeg) (.add sPos (.mul t2 P8))) g12
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLtFormW 10 (.mul F2 sPos) (.add U (.mul F2 sNeg)) :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, g12, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hb
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hc
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl (bAllRing 5 rfl pBody)))))

theorem bC6StrictSumSignedErrorTransferInRing_bound_lt :
    bC6StrictSumSignedErrorTransferInRing.bound < 2 ^ 20 := by decide

/-! ### Theorem 7: Precision Budget `4`-Factor Bridge (`(2*Fk)*(2*8^(m*d)) ≤ 4^(m*d)*2^p`) -/

/-- Helper inside `ringCtx`: from `4*(Fk*P2md) + w = P2p`, derive
    `(2*Fk)*(2*(P4*P2md)) + P4*w = P4*P2p`. -/
private def bPrecisionBudgetEq {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {Fk P4 P2md P2p w : Term}
    (hFk : maxVarTerm Fk < 20) (hP4 : maxVarTerm P4 < 20)
    (hP2md : maxVarTerm P2md < 20)
    (pPrec : RWB (.eq (.add (.mul t4 (.mul Fk P2md)) w) P2p :: side)) :
    RWB (.eq (.add (.mul (.mul t2 Fk) (.mul t2 (.mul P4 P2md))) (.mul P4 w))
             (.mul P4 P2p) :: side) :=
  -- `(2*Fk)*(2*(P4*P2md)) = (2*2)*(Fk*(P4*P2md)) = 4*(P4*(Fk*P2md)) = P4*(4*(Fk*P2md))`
  let p1 := bMulFourMid hside hr t2 Fk t2 (.mul P4 P2md) (by decide) hFk (by decide)
  let p2 := bMulCongR hside t4 (bMulLeftComm hside hr Fk P4 P2md hFk hP4)
  let p3 := bMulLeftComm hside hr t4 P4 (.mul Fk P2md) (by decide) hP4
  let pL := bTrans hside p1 (bTrans hside p2 p3)
  bTrans hside (bAddCongL hside (.mul P4 w) pL)
    (bTrans hside (bSymm hside (bMulLDist hside hr P4 (.mul t4 (.mul Fk P2md)) w hP4
        (by simp [maxVarTerm]; omega)))
      (bMulCongR hside P4 pPrec))

/-- `∀ Fk P4 P2md P2p P8, P8 = P4 * P2md → 4 * (Fk * P2md) ≤ P2p → (2 * Fk) * (2 * P8) ≤ P4 * P2p`. -/
def c6PrecisionBudget4FactorForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (.or (.neq (.var 4) (.mul (.var 1) (.var 2)))
      (.or (notLeFormW 10 (.mul t4 (.mul (.var 0) (.var 2))) (.var 3))
           (leFormW 11 (.mul (.mul t2 (.var 0)) (.mul t2 (.var 4))) (.mul (.var 1) (.var 3)))))))))

def bC6PrecisionBudget4FactorInRing : RWB (c6PrecisionBudget4FactorForm :: ringCtx) :=
  let Fk : Term := .var 0
  let P4 : Term := .var 1
  let P2md : Term := .var 2
  let P2p : Term := .var 3
  let P8 : Term := .var 4
  let w : Term := .var 10
  let h0 : NNFForm := .neq P8 (.mul P4 P2md)
  let h1 : NNFForm := .neq (.add (.mul t4 (.mul Fk P2md)) w) P2p
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let p8 : RWB (.eq P8 (.mul P4 P2md) :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pPrec : RWB (.eq (.add (.mul t4 (.mul Fk P2md)) w) P2p :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pEq := bTrans hside
    (bAddCongL hside (.mul P4 w) (bMulCongR hside (.mul t2 Fk) (bMulCongR hside t2 p8)))
    (bPrecisionBudgetEq hside hr (by decide) (by decide) (by decide) pPrec)
  let wOut : Term := .mul P4 w
  let pSub : RWB (substNNF 11 wOut (.eq (.add (.mul (.mul t2 Fk) (.mul t2 P8)) (.var 11)) (.mul P4 P2p)) :: side) :=
    bCast (by simp [substNNF, substTerm, Fk, P4, P2p, P8, t2, wOut]) pEq
  let gGoal := leFormW 11 (.mul (.mul t2 Fk) (.mul t2 P8)) (.mul P4 P2p)
  let pEx := bExNum 11 (.eq (.add (.mul (.mul t2 Fk) (.mul t2 P8)) (.var 11)) (.mul P4 P2p)) wOut rfl rfl hside pSub
  let s10 := gGoal :: h0 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll10 : RWB (notLeFormW 10 (.mul t4 (.mul Fk P2md)) P2p :: s10) :=
    bAllNum 10 h1 10 (freeForTermNNF_self 10 h1)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h1, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll10
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl pBody))))

theorem bC6PrecisionBudget4FactorInRing_bound_lt :
    bC6PrecisionBudget4FactorInRing.bound < 2 ^ 19 := by decide

/-! ## Part 6: Pillar 4 — `Tree3D4C6TrialOrdinary` (`mass`, `empty`, & End-to-End C6 Pipeline) -/

/-! ### Theorem 8: Reverse Ordinary-Band Mass Transfer (`Tree3D4C6TrialOrdinary.mass`) -/

/-- Helper inside `ringCtx`: from `massScaled + u = 2*trueVal` and `(2*Fk)*trueVal + S(w) = 2*U`,
    derive `Fk * massScaled + S(Fk * u + w) = 2 * U`. -/
private def bOrdinaryMassTransferEq {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {Fk massScaled trueVal U u w : Term}
    (hFk : maxVarTerm Fk < 20) (hmass : maxVarTerm massScaled < 20)
    (hu : maxVarTerm u < 20)
    (pMass : RWB (.eq (.add massScaled u) (.mul t2 trueVal) :: side))
    (pInt : RWB (.eq (.add (.mul (.mul t2 Fk) trueVal) (.succ w)) (.mul t2 U) :: side)) :
    RWB (.eq (.add (.mul Fk massScaled) (.succ (.add (.mul Fk u) w))) (.mul t2 U) :: side) :=
  -- `Fk*massScaled + S(Fk*u + w) = Fk*massScaled + (Fk*u + S(w)) = (Fk*massScaled + Fk*u) + S(w)`
  -- `= Fk*(massScaled + u) + S(w) = Fk*(2*trueVal) + S(w) = (2*Fk)*trueVal + S(w) = 2*U`
  let p1 := bAddCongR hside (.mul Fk massScaled) (bSymm hside (bAddSuccR hside (.mul Fk u) w))
  let p2 := bSymm hside (bAddAssoc hside hr (.mul Fk massScaled) (.mul Fk u) (.succ w)
    (by simp [maxVarTerm]; omega) (by simp [maxVarTerm]; omega))
  let p3 := bAddCongL hside (.succ w)
    (bTrans hside (bSymm hside (bMulLDist hside hr Fk massScaled u hFk hmass))
      (bTrans hside (bMulCongR hside Fk pMass)
        (bTrans hside (bMulLeftComm hside hr Fk t2 trueVal hFk (by decide))
          (bSymm hside (bMulAssoc hside hr t2 Fk trueVal (by decide) hFk)))))
  bTrans hside p1 (bTrans hside p2 (bTrans hside p3 pInt))

/-- `∀ Fk massScaled trueVal U, massScaled ≤ 2 * trueVal → (2 * Fk) * trueVal < 2 * U → Fk * massScaled < 2 * U`. -/
def c6OrdinaryMassTransferForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (notLeFormW 10 (.var 1) (.mul t2 (.var 2)))
      (.or (notLtFormW 11 (.mul (.mul t2 (.var 0)) (.var 2)) (.mul t2 (.var 3)))
           (ltFormW 12 (.mul (.var 0) (.var 1)) (.mul t2 (.var 3))))))))

def bC6OrdinaryMassTransferInRing : RWB (c6OrdinaryMassTransferForm :: ringCtx) :=
  let Fk : Term := .var 0
  let massScaled : Term := .var 1
  let trueVal : Term := .var 2
  let U : Term := .var 3
  let u : Term := .var 10
  let w : Term := .var 11
  let h0 : NNFForm := .neq (.add massScaled u) (.mul t2 trueVal)
  let h1 : NNFForm := .neq (.add (.mul (.mul t2 Fk) trueVal) (.succ w)) (.mul t2 U)
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let p0 : RWB (.eq (.add massScaled u) (.mul t2 trueVal) :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add (.mul (.mul t2 Fk) trueVal) (.succ w)) (.mul t2 U) :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let wOut : Term := .add (.mul Fk u) w
  let pEq := bOrdinaryMassTransferEq hside hr (by decide) (by decide) (by decide) p0 p1
  let pSub : RWB (substNNF 12 wOut (.eq (.add (.mul Fk massScaled) (.succ (.var 12))) (.mul t2 U)) :: side) :=
    bCast (by simp [substNNF, substTerm, Fk, massScaled, U, t2, wOut]) pEq
  let gGoal := ltFormW 12 (.mul Fk massScaled) (.mul t2 U)
  let pEx := bExNum 12 (.eq (.add (.mul Fk massScaled) (.succ (.var 12))) (.mul t2 U)) wOut rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLtFormW 11 (.mul (.mul t2 Fk) trueVal) (.mul t2 U) :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let g11 := NNFForm.or (notLtFormW 11 (.mul (.mul t2 Fk) trueVal) (.mul t2 U)) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 massScaled (.mul t2 trueVal) :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLtW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hb
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pBody)))

theorem bC6OrdinaryMassTransferInRing_bound_lt :
    bC6OrdinaryMassTransferInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 9: Finitary Ordinary-Guard Zero Collapse (`Tree3D4C6TrialOrdinary.empty`) -/

/-- `∀ Fk M U, 1 ≤ M → 2 * U ≤ Fk → ¬(Fk * M < 2 * U)`. -/
def c6OrdinaryGuardZeroCollapseForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.succ .zero) (.var 1))
      (.or (notLeFormW 11 (.mul t2 (.var 2)) (.var 0))
           (notLtFormW 12 (.mul (.var 0) (.var 1)) (.mul t2 (.var 2)))))))

def bC6OrdinaryGuardZeroCollapseInRing : RWB (c6OrdinaryGuardZeroCollapseForm :: ringCtx) :=
  let Fk : Term := .var 0
  let M : Term := .var 1
  let U : Term := .var 2
  let k : Term := .var 10
  let u : Term := .var 11
  let w : Term := .var 12
  let h0 : NNFForm := .neq (.add (.succ .zero) k) M
  let h1 : NNFForm := .neq (.add (.mul t2 U) u) Fk
  let h2 : NNFForm := .neq (.add (.mul Fk M) (.succ w)) (.mul t2 U)
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let p0 : RWB (.eq (.add (.succ .zero) k) M :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add (.mul t2 U) u) Fk :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add (.mul Fk M) (.succ w)) (.mul t2 U) :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  -- `2*U + S((u + Fk*k) + w) = (2*U + u) + (Fk*k + S(w)) = (Fk + Fk*k) + S(w) = Fk*(1+k) + S(w) = Fk*M + S(w) = 2*U + 0`
  let rem : Term := .add (.add u (.mul Fk k)) w
  let q1 := bAddCongR hside (.mul t2 U)
    (bTrans hside (bSymm hside (bAddSuccR hside (.add u (.mul Fk k)) w))
      (bAddAssoc hside hr u (.mul Fk k) (.succ w) (by decide) (by decide)))
  let q2 := bSymm hside (bAddAssoc hside hr (.mul t2 U) u (.add (.mul Fk k) (.succ w)) (by decide) (by decide))
  let q3 := bAddCongL hside (.add (.mul Fk k) (.succ w)) p1
  let q4 := bSymm hside (bAddAssoc hside hr Fk (.mul Fk k) (.succ w) (by decide) (by decide))
  let q5 := bAddCongL hside (.succ w)
    (bTrans hside (bAddCongL hside (.mul Fk k) (bSymm hside (bMulOneR hside hr Fk (by decide))))
      (bTrans hside (bSymm hside (bMulLDist hside hr Fk (.succ .zero) k (by decide) (by decide)))
        (bMulCongR hside Fk p0)))
  let q6 := bTrans hside p2 (bSymm hside (bAddZeroR hside (.mul t2 U)))
  let pEq := bTrans hside q1 (bTrans hside q2 (bTrans hside q3 (bTrans hside q4 (bTrans hside q5 q6))))
  let pContr : RWB (h2 :: h1 :: h0 :: ringCtx) :=
    bSuccEqZeroElim hside (bAddCancelL hside hr (by decide) (by decide) pEq)
  -- Close `v12`, `v11`, `v10`
  let s12 := h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll12 : RWB (notLtFormW 12 (.mul Fk M) (.mul t2 U) :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun q hq => by
        simp only [s12, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12 (bCast (by rw [substNNF_self]) pContr)
  let s11 := notLtFormW 12 (.mul Fk M) (.mul t2 U) :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 (.mul t2 U) Fk :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_fv_notLtW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll12))
  let g11 := NNFForm.or (notLeFormW 11 (.mul t2 U) Fk) (notLtFormW 12 (.mul Fk M) (.mul t2 U))
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) M :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_notLtW (by decide) (by decide) (by decide) hb
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bC6OrdinaryGuardZeroCollapseInRing_bound_lt :
    bC6OrdinaryGuardZeroCollapseInRing.bound < 2 ^ 19 := by decide

/-! ### Theorem 10: Complete End-to-End C6 Strict-Scan-to-Ordinary-Mass Pipeline (`897a9991`) -/

/-- `∀ Fk P4 P2md P2p sPos sNeg trueVal massScaled,`
    `4*(Fk*P2md) ≤ P2p → (2*Fk)*sPos < P4*P2p + (2*Fk)*sNeg →`
    `trueVal + sNeg ≤ sPos + 2*(P4*P2md) → massScaled ≤ 2*trueVal → Fk*massScaled < 2*(P4*P2p)`. -/
def c6EndToEndStrictScanToOrdinaryMassForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7
    (.or (notLeFormW 10 (.mul t4 (.mul (.var 0) (.var 2))) (.var 3))
      (.or (notLtFormW 11 (.mul (.mul t2 (.var 0)) (.var 4))
                          (.add (.mul (.var 1) (.var 3)) (.mul (.mul t2 (.var 0)) (.var 5))))
        (.or (notLeFormW 12 (.add (.var 6) (.var 5)) (.add (.var 4) (.mul t2 (.mul (.var 1) (.var 2)))))
          (.or (notLeFormW 13 (.var 7) (.mul t2 (.var 6)))
               (ltFormW 14 (.mul (.var 0) (.var 7)) (.mul t2 (.mul (.var 1) (.var 3)))))))))))))))

def bC6EndToEndStrictScanToOrdinaryMassInRing :
    RWB (c6EndToEndStrictScanToOrdinaryMassForm :: ringCtx) :=
  let Fk : Term := .var 0
  let P4 : Term := .var 1
  let P2md : Term := .var 2
  let P2p : Term := .var 3
  let sPos : Term := .var 4
  let sNeg : Term := .var 5
  let trueVal : Term := .var 6
  let massScaled : Term := .var 7
  let u0 : Term := .var 10
  let u1 : Term := .var 11
  let u2 : Term := .var 12
  let u3 : Term := .var 13
  let F2 : Term := .mul t2 Fk
  let U : Term := .mul P4 P2p
  let P8 : Term := .mul P4 P2md
  let h0 : NNFForm := .neq (.add (.mul t4 (.mul Fk P2md)) u0) P2p
  let h1 : NNFForm := .neq (.add (.mul F2 sPos) (.succ u1)) (.add U (.mul F2 sNeg))
  let h2 : NNFForm := .neq (.add (.add trueVal sNeg) u2) (.add sPos (.mul t2 P8))
  let h3 : NNFForm := .neq (.add massScaled u3) (.mul t2 trueVal)
  let side : List NNFForm := h3 :: h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let p0 : RWB (.eq (.add (.mul t4 (.mul Fk P2md)) u0) P2p :: side) :=
    bLitHyp3 rfl rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add (.mul F2 sPos) (.succ u1)) (.add U (.mul F2 sNeg)) :: side) :=
    bLitHyp2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add (.add trueVal sNeg) u2) (.add sPos (.mul t2 P8)) :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let p3 : RWB (.eq (.add massScaled u3) (.mul t2 trueVal) :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  -- Chain `bPrecisionBudgetEq` -> `bStrictSumTransferEq` -> `bOrdinaryMassTransferEq`!
  let pBud := bPrecisionBudgetEq hside hr (by decide) (by decide) (by decide) p0
  let pInt := bStrictSumTransferEq hside hr (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) p1 p2 pBud
  let wInt : Term := .add (.add (.mul F2 u2) u1) (.mul P4 u0)
  let wOut : Term := .add (.mul Fk u3) wInt
  let pEq := bOrdinaryMassTransferEq hside hr (by decide) (by decide) (by decide) p3 pInt
  let pSub : RWB (substNNF 14 wOut (.eq (.add (.mul Fk massScaled) (.succ (.var 14))) (.mul t2 U)) :: side) :=
    bCast (by simp [substNNF, substTerm, Fk, massScaled, U, P4, P2p, F2, t2, wOut, wInt]) pEq
  let gGoal := ltFormW 14 (.mul Fk massScaled) (.mul t2 U)
  let pEx := bExNum 14 (.eq (.add (.mul Fk massScaled) (.succ (.var 14))) (.mul t2 U)) wOut rfl rfl hside pSub
  -- Close `v13`, `v12`, `v11`, `v10`
  let s13 := gGoal :: h2 :: h1 :: h0 :: ringCtx
  have hs13 : noShadowSeq s13 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  let pAll13 : RWB (notLeFormW 13 massScaled (.mul t2 trueVal) :: s13) :=
    bAllNum 13 h3 13 (freeForTermNNF_self 13 h3)
      (fun q hq => by
        simp only [s13, List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 13)
      (by simp [h3, freeVarsNNF]) rfl hs13
      (bCast (by rw [substNNF_self])
        (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pEx))
  let g13 := NNFForm.or (notLeFormW 13 massScaled (.mul t2 trueVal)) gGoal
  let pOr13 := bPackOr2 rfl rfl
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll13
  let s12 := g13 :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 (.add trueVal sNeg) (.add sPos (.mul t2 P8)) :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun q hq => by
        simp only [s12, List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | hrc
        · simp only [g13, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hb
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pOr13))
  let g12 := NNFForm.or (notLeFormW 12 (.add trueVal sNeg) (.add sPos (.mul t2 P8))) g13
  let pOr12 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  let s11 := g12 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLtFormW 11 (.mul F2 sPos) (.add U (.mul F2 sNeg)) :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · simp only [g12, g13, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hb
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hc
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr12))
  let g11 := NNFForm.or (notLtFormW 11 (.mul F2 sPos) (.add U (.mul F2 sNeg))) g12
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.mul t4 (.mul Fk P2md)) P2p :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, g12, g13, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc | hd)
          · exact not_mem_fv_notLtW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hb
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hc
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hd
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl
    (bAllRing 4 rfl (bAllRing 5 rfl (bAllRing 6 rfl (bAllRing 7 rfl pBody)))))))

theorem bC6EndToEndStrictScanToOrdinaryMassInRing_bound_lt :
    bC6EndToEndStrictScanToOrdinaryMassInRing.bound < 2 ^ 21 := by decide

/-! ## Part 7: Master Conjoined `CertRW` / `RWProof`, `< 2^24 < tower 5`, & `Nat` Extraction -/

/-- Single closed NNF sentence conjoining ALL 10 R2 C6 Signed-Weight, Fourier-Integral,
    Digit-Tape-Error, and Reverse-Ordinary-Mass theorems (`897a9991`). -/
def r2C6SignedWeightAndOrdinaryMassFullForm : NNFForm :=
  .and c6VariationCubeStepForm
    (.and c6VariationProdStepForm
      (.and c6SignedWordMulEquivForm
        (.and c6WordKernelScaling4mdForm
          (.and c6DigitTapeContactErrorStepForm
            (.and c6StrictSumSignedErrorTransferForm
              (.and c6PrecisionBudget4FactorForm
                (.and c6OrdinaryMassTransferForm
                  (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm))))))))

/-- Exact `100%` binder-shadowing certificate: `noShadowingNNF [] [] = true` by `rfl`. -/
theorem r2C6SignedWeightAndOrdinaryMassFull_noShadowing :
    noShadowingNNF [] [] r2C6SignedWeightAndOrdinaryMassFullForm = true := rfl

/-- All 10 theorems conjoined inside the shared `ringCtx` (zero semiring-law duplication). -/
def bR2C6SignedWeightAndOrdinaryMassInRing :
    RWB (r2C6SignedWeightAndOrdinaryMassFullForm :: ringCtx) :=
  bAndIntro rfl rfl noShadowSeq_ringCtx bC6VariationCubeStepInRing
    (bAndIntro rfl rfl noShadowSeq_ringCtx bC6VariationProdStepInRing
      (bAndIntro rfl rfl noShadowSeq_ringCtx bC6SignedWordMulEquivInRing
        (bAndIntro rfl rfl noShadowSeq_ringCtx bC6WordKernelScaling4mdInRing
          (bAndIntro rfl rfl noShadowSeq_ringCtx bC6DigitTapeContactErrorStepInRing
            (bAndIntro rfl rfl noShadowSeq_ringCtx bC6StrictSumSignedErrorTransferInRing
              (bAndIntro rfl rfl noShadowSeq_ringCtx bC6PrecisionBudget4FactorInRing
                (bAndIntro rfl rfl noShadowSeq_ringCtx bC6OrdinaryMassTransferInRing
                  (bAndIntro rfl rfl noShadowSeq_ringCtx bC6OrdinaryGuardZeroCollapseInRing
                    bC6EndToEndStrictScanToOrdinaryMassInRing))))))))

/-- Explicit concrete `rwLen` bound inside `ringCtx`: `< 7,000,000`. -/
theorem bR2C6SignedWeightAndOrdinaryMassInRing_bound_lt :
    bR2C6SignedWeightAndOrdinaryMassInRing.bound < 7000000 := by
  have h1 := bC6VariationCubeStepInRing_bound_lt
  have h2 := bC6VariationProdStepInRing_bound_lt
  have h3 := bC6SignedWordMulEquivInRing_bound_lt
  have h4 := bC6WordKernelScaling4mdInRing_bound_lt
  have h5 := bC6DigitTapeContactErrorStepInRing_bound_lt
  have h6 := bC6StrictSumSignedErrorTransferInRing_bound_lt
  have h7 := bC6PrecisionBudget4FactorInRing_bound_lt
  have h8 := bC6OrdinaryMassTransferInRing_bound_lt
  have h9 := bC6OrdinaryGuardZeroCollapseInRing_bound_lt
  have h10 := bC6EndToEndStrictScanToOrdinaryMassInRing_bound_lt
  dsimp only [bR2C6SignedWeightAndOrdinaryMassInRing, bAndIntro]
  have hsw : seqWidth ringCtx < 3000 := by decide
  have hl : nnfLen r2C6SignedWeightAndOrdinaryMassFullForm < 3000 := by decide
  have hs1 : seqWidth (r2C6SignedWeightAndOrdinaryMassFullForm :: ringCtx) < 6000 := by decide
  dsimp only [r2C6SignedWeightAndOrdinaryMassFullForm] at hl hs1
  have hs2 : seqWidth (
      .and c6VariationProdStepForm
        (.and c6SignedWordMulEquivForm
          (.and c6WordKernelScaling4mdForm
            (.and c6DigitTapeContactErrorStepForm
              (.and c6StrictSumSignedErrorTransferForm
                (.and c6PrecisionBudget4FactorForm
                  (.and c6OrdinaryMassTransferForm
                    (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm))))))) :: ringCtx) < 6000 := by decide
  have hs3 : seqWidth (
      .and c6SignedWordMulEquivForm
        (.and c6WordKernelScaling4mdForm
          (.and c6DigitTapeContactErrorStepForm
            (.and c6StrictSumSignedErrorTransferForm
              (.and c6PrecisionBudget4FactorForm
                (.and c6OrdinaryMassTransferForm
                  (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm)))))) :: ringCtx) < 6000 := by decide
  have hs4 : seqWidth (
      .and c6WordKernelScaling4mdForm
        (.and c6DigitTapeContactErrorStepForm
          (.and c6StrictSumSignedErrorTransferForm
            (.and c6PrecisionBudget4FactorForm
              (.and c6OrdinaryMassTransferForm
                (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm))))) :: ringCtx) < 6000 := by decide
  have hs5 : seqWidth (
      .and c6DigitTapeContactErrorStepForm
        (.and c6StrictSumSignedErrorTransferForm
          (.and c6PrecisionBudget4FactorForm
            (.and c6OrdinaryMassTransferForm
              (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm)))) :: ringCtx) < 6000 := by decide
  have hs6 : seqWidth (
      .and c6StrictSumSignedErrorTransferForm
        (.and c6PrecisionBudget4FactorForm
          (.and c6OrdinaryMassTransferForm
            (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm))) :: ringCtx) < 6000 := by decide
  have hs7 : seqWidth (
      .and c6PrecisionBudget4FactorForm
        (.and c6OrdinaryMassTransferForm
          (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm)) :: ringCtx) < 6000 := by decide
  have hs8 : seqWidth (
      .and c6OrdinaryMassTransferForm
        (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm) :: ringCtx) < 6000 := by decide
  have hs9 : seqWidth (
      .and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm :: ringCtx) < 6000 := by decide
  have hn2 : nnfLen (
      .and c6VariationProdStepForm
        (.and c6SignedWordMulEquivForm
          (.and c6WordKernelScaling4mdForm
            (.and c6DigitTapeContactErrorStepForm
              (.and c6StrictSumSignedErrorTransferForm
                (.and c6PrecisionBudget4FactorForm
                  (.and c6OrdinaryMassTransferForm
                    (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm)))))))) < 3000 := by decide
  have hn3 : nnfLen (
      .and c6SignedWordMulEquivForm
        (.and c6WordKernelScaling4mdForm
          (.and c6DigitTapeContactErrorStepForm
            (.and c6StrictSumSignedErrorTransferForm
              (.and c6PrecisionBudget4FactorForm
                (.and c6OrdinaryMassTransferForm
                  (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm))))))) < 3000 := by decide
  have hn4 : nnfLen (
      .and c6WordKernelScaling4mdForm
        (.and c6DigitTapeContactErrorStepForm
          (.and c6StrictSumSignedErrorTransferForm
            (.and c6PrecisionBudget4FactorForm
              (.and c6OrdinaryMassTransferForm
                (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm)))))) < 3000 := by decide
  have hn5 : nnfLen (
      .and c6DigitTapeContactErrorStepForm
        (.and c6StrictSumSignedErrorTransferForm
          (.and c6PrecisionBudget4FactorForm
            (.and c6OrdinaryMassTransferForm
              (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm))))) < 3000 := by decide
  have hn6 : nnfLen (
      .and c6StrictSumSignedErrorTransferForm
        (.and c6PrecisionBudget4FactorForm
          (.and c6OrdinaryMassTransferForm
            (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm)))) < 3000 := by decide
  have hn7 : nnfLen (
      .and c6PrecisionBudget4FactorForm
        (.and c6OrdinaryMassTransferForm
          (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm))) < 3000 := by decide
  have hn8 : nnfLen (
      .and c6OrdinaryMassTransferForm
        (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm)) < 3000 := by decide
  have hn9 : nnfLen (.and c6OrdinaryGuardZeroCollapseForm c6EndToEndStrictScanToOrdinaryMassForm) < 3000 := by decide
  omega

/-- **Master Literal `checkDomain`-Certified `TargetCalculus.RWProof` Term** discharging
    `ringCtx` ONCE and proving ALL 10 R2 C6 Signed-Weight, Fourier-Integral, Digit-Tape, &
    Reverse-Ordinary-Mass theorems (`897a9991`)! -/
def certR2C6SignedWeightAndOrdinaryMassFull : CertRW [r2C6SignedWeightAndOrdinaryMassFullForm] :=
  certDischargeRingCtx r2C6SignedWeightAndOrdinaryMassFull_noShadowing
    bR2C6SignedWeightAndOrdinaryMassInRing.cert

/-- Exact `checkDomain` witness for `certR2C6SignedWeightAndOrdinaryMassFull`. -/
theorem certR2C6SignedWeightAndOrdinaryMassFull_checkDomain :
    checkDomain certR2C6SignedWeightAndOrdinaryMassFull.1 :=
  certR2C6SignedWeightAndOrdinaryMassFull.2

/-- **Proved Explicit Concrete `rwLen` Upper Bound:** `< 2 ^ 24` (`16,777,216`, strictly `< 2 ^ 25`)! -/
theorem certR2C6SignedWeightAndOrdinaryMassFull_rwLen_lt_2pow24 :
    rwLen certR2C6SignedWeightAndOrdinaryMassFull.1 < 2 ^ 24 := by
  have hDis := certDischargeRingCtx_rwLen_le r2C6SignedWeightAndOrdinaryMassFull_noShadowing
    bR2C6SignedWeightAndOrdinaryMassInRing.cert
  have hIn := Nat.lt_of_le_of_lt bR2C6SignedWeightAndOrdinaryMassInRing.hle
    bR2C6SignedWeightAndOrdinaryMassInRing_bound_lt
  have hLen : nnfLen r2C6SignedWeightAndOrdinaryMassFullForm < 3000 := by decide
  change rwLen (certDischargeRingCtx r2C6SignedWeightAndOrdinaryMassFull_noShadowing
    bR2C6SignedWeightAndOrdinaryMassInRing.cert).1 < 2 ^ 24
  omega

/-- Explicit `< tower 5` corollary via `R2C6SpectralWildTestReaderRW.lt_tower_5_of_lt_pow2`. -/
theorem certR2C6SignedWeightAndOrdinaryMassFull_rwLen_lt_tower_5 :
    rwLen certR2C6SignedWeightAndOrdinaryMassFull.1 < tower 5 :=
  lt_tower_5_of_lt_pow2 certR2C6SignedWeightAndOrdinaryMassFull_rwLen_lt_2pow24 (by decide)

/-- Explicit `< tower 1000` corollary. -/
theorem certR2C6SignedWeightAndOrdinaryMassFull_rwLen_lt_tower_1000 :
    rwLen certR2C6SignedWeightAndOrdinaryMassFull.1 < tower 1000 :=
  Nat.lt_trans certR2C6SignedWeightAndOrdinaryMassFull_rwLen_lt_tower_5
    (tower_strictMono (by decide : 5 < 1000))

/-- Standard-model soundness of `certR2C6SignedWeightAndOrdinaryMassFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certR2C6SignedWeightAndOrdinaryMassFull_sound (env : Env) :
    holdsNNF env r2C6SignedWeightAndOrdinaryMassFullForm := by
  have h := rwProof_sound_sequent certR2C6SignedWeightAndOrdinaryMassFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Extract ALL 10 standard `Nat` R2 C6 Signed-Weight, Fourier-Integral, Digit-Tape-Error, and
    Reverse-Ordinary-Mass theorems directly from the single kernel-verified `TargetCalculus.RWProof`
    term `certR2C6SignedWeightAndOrdinaryMassFull`! -/
theorem certR2C6SignedWeightAndOrdinaryMassFull_extract_nat (env : Env) :
    (∀ p2 p4 p8 : Nat, p8 = p2 * p4 → (2 * p2) * (4 * p4) = 8 * p8) ∧
    (∀ A B P Q : Nat, A ≤ P → B ≤ Q → A * B ≤ P * Q) ∧
    (∀ wp wn aP aN bP bN : Nat, aP + bN = bP + aN →
      (wp * aP + wn * aN) + (wp * bN + wn * bP) = (wp * bP + wn * bN) + (wp * aN + wn * aP)) ∧
    (∀ P2 P4 I S : Nat, S = P4 * I → P2 * S = (P2 * P4) * I ∧ (2 * P2) * S = (2 * (P2 * P4)) * I) ∧
    (∀ prevErr w e prevW P8 : Nat, prevErr ≤ 2 * prevW → e ≤ 2 → prevW + w ≤ P8 →
      prevErr + w * e ≤ 2 * P8) ∧
    (∀ Fk sPos sNeg trueVal P8 U : Nat,
      (2 * Fk) * sPos < U + (2 * Fk) * sNeg →
      trueVal + sNeg ≤ sPos + 2 * P8 →
      (2 * Fk) * (2 * P8) ≤ U →
      (2 * Fk) * trueVal < 2 * U) ∧
    (∀ Fk P4 P2md P2p P8 : Nat, P8 = P4 * P2md → 4 * (Fk * P2md) ≤ P2p →
      (2 * Fk) * (2 * P8) ≤ P4 * P2p) ∧
    (∀ Fk massScaled trueVal U : Nat, massScaled ≤ 2 * trueVal → (2 * Fk) * trueVal < 2 * U →
      Fk * massScaled < 2 * U) ∧
    (∀ Fk M U : Nat, 1 ≤ M → 2 * U ≤ Fk → ¬(Fk * M < 2 * U)) ∧
    (∀ Fk P4 P2md P2p sPos sNeg trueVal massScaled : Nat,
      4 * (Fk * P2md) ≤ P2p →
      (2 * Fk) * sPos < P4 * P2p + (2 * Fk) * sNeg →
      trueVal + sNeg ≤ sPos + 2 * (P4 * P2md) →
      massScaled ≤ 2 * trueVal →
      Fk * massScaled < 2 * (P4 * P2p)) := by
  have h := certR2C6SignedWeightAndOrdinaryMassFull_sound env
  simp only [r2C6SignedWeightAndOrdinaryMassFullForm,
    c6VariationCubeStepForm, c6VariationProdStepForm, c6SignedWordMulEquivForm,
    c6WordKernelScaling4mdForm, c6DigitTapeContactErrorStepForm,
    c6StrictSumSignedErrorTransferForm, c6PrecisionBudget4FactorForm,
    c6OrdinaryMassTransferForm, c6OrdinaryGuardZeroCollapseForm,
    c6EndToEndStrictScanToOrdinaryMassForm,
    holdsNNF, evalTerm, envUpdateNum, updateNum, ↓reduceIte,
    show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl,
    show (2 : Nat) * 2 = 4 from rfl, show (2 : Nat) * 4 = 8 from rfl,
    show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide,
    show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 6 by decide,
    show (0 : Nat) ≠ 7 by decide,
    show (0 : Nat) ≠ 10 by decide, show (0 : Nat) ≠ 11 by decide, show (0 : Nat) ≠ 12 by decide,
    show (0 : Nat) ≠ 13 by decide, show (0 : Nat) ≠ 14 by decide,
    show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 4 by decide,
    show (1 : Nat) ≠ 5 by decide, show (1 : Nat) ≠ 6 by decide, show (1 : Nat) ≠ 7 by decide,
    show (1 : Nat) ≠ 10 by decide, show (1 : Nat) ≠ 11 by decide, show (1 : Nat) ≠ 12 by decide,
    show (1 : Nat) ≠ 13 by decide, show (1 : Nat) ≠ 14 by decide,
    show (2 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 5 by decide,
    show (2 : Nat) ≠ 6 by decide, show (2 : Nat) ≠ 7 by decide,
    show (2 : Nat) ≠ 10 by decide, show (2 : Nat) ≠ 11 by decide, show (2 : Nat) ≠ 12 by decide,
    show (2 : Nat) ≠ 13 by decide,
    show (3 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 5 by decide, show (3 : Nat) ≠ 6 by decide,
    show (3 : Nat) ≠ 7 by decide,
    show (3 : Nat) ≠ 10 by decide, show (3 : Nat) ≠ 11 by decide, show (3 : Nat) ≠ 12 by decide,
    show (3 : Nat) ≠ 13 by decide, show (3 : Nat) ≠ 14 by decide,
    show (4 : Nat) ≠ 5 by decide, show (4 : Nat) ≠ 6 by decide, show (4 : Nat) ≠ 7 by decide,
    show (4 : Nat) ≠ 11 by decide, show (4 : Nat) ≠ 12 by decide, show (4 : Nat) ≠ 13 by decide,
    show (5 : Nat) ≠ 6 by decide, show (5 : Nat) ≠ 7 by decide,
    show (5 : Nat) ≠ 10 by decide, show (5 : Nat) ≠ 11 by decide, show (5 : Nat) ≠ 12 by decide,
    show (5 : Nat) ≠ 13 by decide,
    show (6 : Nat) ≠ 7 by decide,
    show (6 : Nat) ≠ 12 by decide, show (6 : Nat) ≠ 13 by decide,
    show (7 : Nat) ≠ 13 by decide, show (7 : Nat) ≠ 14 by decide] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Variation cube step
    intro p2 p4 p8 heq
    rcases h1 p2 p4 p8 with hne | hok
    · exact False.elim (hne heq)
    · exact hok
  · -- 2. Variation product monotonicity
    intro A B P Q hAP hBQ
    rcases h2 A B P Q with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (P - A) (by omega))
    · exact False.elim (hno2 (Q - B) (by omega))
    · omega
  · -- 3. Signed-pair multiplication equivalence
    intro wp wn aP aN bP bN heq
    rcases h3 wp wn aP aN bP bN with hne | hok
    · exact False.elim (hne heq)
    · exact hok
  · -- 4. Word-kernel 4^(m*d) & 2^p scaling
    intro P2 P4 I S heq
    rcases h4 P2 P4 I S with hne | hok
    · exact False.elim (hne heq)
    · exact hok
  · -- 5. Digit-tape contact-within-2 error accumulation
    intro prevErr w e prevW P8 h1e h2e h3e
    rcases h5 prevErr w e prevW P8 with hno1 | hno2 | hno3 | ⟨u, hu⟩
    · exact False.elim (hno1 (2 * prevW - prevErr) (by omega))
    · exact False.elim (hno2 (2 - e) (by omega))
    · exact False.elim (hno3 (P8 - (prevW + w)) (by omega))
    · omega
  · -- 6. Strict-sum signed error transfer preserving both 2 factors
    intro Fk sPos sNeg trueVal P8 U hs he hb
    rcases h6 Fk sPos sNeg trueVal P8 U with hno1 | hno2 | hno3 | ⟨u, hu⟩
    · exact False.elim (hno1 ((U + (2 * Fk) * sNeg) - (2 * Fk) * sPos - 1) (by omega))
    · exact False.elim (hno2 ((sPos + 2 * P8) - (trueVal + sNeg)) (by omega))
    · exact False.elim (hno3 (U - (2 * Fk) * (2 * P8)) (by omega))
    · omega
  · -- 7. Precision budget 4-factor bridge
    intro Fk P4 P2md P2p P8 hP8 hprec
    rcases h7 Fk P4 P2md P2p P8 with hne | hno | ⟨u, hu⟩
    · exact False.elim (hne hP8)
    · exact False.elim (hno (P2p - 4 * (Fk * P2md)) (by omega))
    · omega
  · -- 8. Reverse ordinary-band mass transfer
    intro Fk massScaled trueVal U hm hi
    rcases h8 Fk massScaled trueVal U with hno1 | hno2 | ⟨u, hu⟩
    · exact False.elim (hno1 (2 * trueVal - massScaled) (by omega))
    · exact False.elim (hno2 (2 * U - (2 * Fk) * trueVal - 1) (by omega))
    · omega
  · -- 9. Ordinary guard zero collapse
    intro Fk M U hM hFk hlt
    rcases h9 Fk M U with hno1 | hno2 | hno3
    · exact hno1 (M - 1) (by omega)
    · exact hno2 (Fk - 2 * U) (by omega)
    · exact hno3 (2 * U - Fk * M - 1) (by omega)
  · -- 10. End-to-end C6 strict-scan to ordinary-mass pipeline
    intro Fk P4 P2md P2p sPos sNeg trueVal massScaled hprec hstr herr hmass
    rcases h10 Fk P4 P2md P2p sPos sNeg trueVal massScaled with hno1 | hno2 | hno3 | hno4 | ⟨u, hu⟩
    · exact False.elim (hno1 (P2p - 4 * (Fk * P2md)) (by omega))
    · exact False.elim (hno2 ((P4 * P2p + (2 * Fk) * sNeg) - (2 * Fk) * sPos - 1) (by omega))
    · exact False.elim (hno3 ((sPos + 2 * (P4 * P2md)) - (trueVal + sNeg)) (by omega))
    · exact False.elim (hno4 (2 * trueVal - massScaled) (by omega))
    · omega

end ProtocolC.CompiledR2C6SignedWeightAndOrdinaryMassRW
