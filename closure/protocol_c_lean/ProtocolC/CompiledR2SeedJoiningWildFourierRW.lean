/-
  Protocol C — R2 Seed Joining, Wild Fourier Gap, Signed Pixel & Numeric Store Arithmetic Core:
  Literal, `checkDomain`-Certified `TargetCalculus.RWProof` Constructions with
  Proved Explicit Concrete `rwLen` Upper Bounds (Zero Proxy Gap, Pure `Init` + `ProtocolC.*`):

  Compiles the subtraction-free Peano Arithmetic core backing the Bottleneck B breakthroughs
  in commits `4c3cd63f` (true seed joining is wild with retained squared Fourier gap) and
  `18cd31ca` (signed pixel difference, bounded digit comparator, signed crop gap, actual
  pixel join, and kernel-closed numeric store ports) into ONE single closed, zero-shadowing
  `CertRW` / `RWProof` term (`certR2SeedJoiningWildFourierFull`) sharing
  `D4AndE11BudgetInequalitiesRW.ringCtx` (discharged ONCE at the top):

    1. `retainedSquaredFourierGapForm` (`4c3cd63f` `Tree3D4R2SelectedSeedJoining.gap`):
         `∀ a b D, 27 * D ≤ a → 729 * (D * D) ≤ a * a + b * b`
    2. `squareMonoNormSqForm` (`4c3cd63f` `Tree3D4R2PositivePairLaw.coeff` / `RelativePairLaw.positive`):
         `∀ r a b, r ≤ a → r * r ≤ a * a + b * b`
    3. `brahmaguptaNormSqForm` (`4c3cd63f` `Tree3D4R2PairCharacter.ratio` / `RelativePairLaw.real_part`):
         `∀ a b c d k, a * d + k = b * c → (a*a + b*b)*(c*c + d*d) = (a*c + b*d)*(a*c + b*d) + k*k`
    4. `wildCosetArchimedeanForm` (`4c3cd63f` `Tree3D4R2FullWildCosets.wild_class`):
         `∀ M m, 1 ≤ m → ¬((M + 1) * m ≤ M)`
    5. `digitEqLtExclusiveForm` (`18cd31ca` `Tree3D4BoundedDigitTablePort.outcome` / `ActualPixelLiteral.result`):
         `∀ a b, a = b → ¬(a < b) ∧ ¬(b < a)`
    6. `digitLtAsymForm` (`18cd31ca` `Tree3D4BoundedDigitTablePort` strict-order asymmetry):
         `∀ a b, a < b → ¬(b < a)`
    7. `boundedDigitTable25Form` (`18cd31ca` `Tree3D4BoundedDigitTablePort` `5 × 5 = 25`-cell packing):
         `∀ a b, a < 5 → b < 5 → 5 * a + b < 25`
    8. `signedCropGapShiftScaleForm` (`18cd31ca` `Tree3D4SignedGapPort.stepAt` / `SignedGapRealized`):
         `∀ a b c s, b + 1 = a → (b + c) + 1 = a + c ∧ s * b + s = s * a`
    9. `actualPixelFlagCoherenceForm` (`18cd31ca` `Tree3D4ActualPixelLiteral.result` / `SignedPixelDifference`):
         `∀ a b f, (a = b ∨ f = 1) → (a ≠ b ∨ f = 0) → (f = 0 → a = b) ∧ (f = 1 → a ≠ b)`
   10. `numericStoreCutBudgetAndWidthForm` (`18cd31ca` `Tree3GramNumericStorePorts` / `SeedOriginalStorePaid`):
         `(∀ a b f cA cB cF cap, a ≤ cA → b ≤ cB → f ≤ cF → (cA + cB) + cF ≤ cap → (a + b) + f ≤ cap)`
         `∧ ((1380966 + 800) + 2 = 1381768)`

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

namespace ProtocolC.CompiledR2SeedJoiningWildFourierRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.PAOrderAndInequalityLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.CompiledR2Phase27ErgodicAndBandsRW

/-! ## Part 1: Pinned Receipt SHA-256 Registry (`4c3cd63f` & `18cd31ca`) -/

/-- Pinned SHA-256 of `tree3-d4-selected-seed-joining.json` (`4c3cd63f`, 6 Mathlib modules, standard axioms). -/
def sha256_selectedSeedJoining : String :=
  "24d2e118eaff527aa5519d189837f972c1790cca500c0552e418a1607c0d6ba5"

/-- Pinned SHA-256 of `tree3-d4-actual-pixel-join-replay.json` (`18cd31ca`, kernel-certified `< 2^135`). -/
def sha256_actualPixelJoinReplay : String :=
  "a94fe4d5a46c2abc8aeffbd692bc329373c381036d82b0174db1e015438d8c07"

/-- Pinned SHA-256 of `tree3-d4-bounded-digit-comparator-replay.json` (`18cd31ca`, kernel-certified `< 2^107`). -/
def sha256_boundedDigitComparatorReplay : String :=
  "ccdda7e9ca487dd7708b411c89202bab442ffc662723e18101b678bcc89aa69e"

/-- Pinned SHA-256 of `tree3-d4-signed-crop-gap-replay.json` (`18cd31ca`, kernel-certified `< 2^101`). -/
def sha256_signedCropGapReplay : String :=
  "0337543c5365b6f5376e987810482c3940e8212f241b0f204a713b8e16f0d4b1"

/-- Pinned SHA-256 of `SeedCompleteSignedFramesNative.json` (`18cd31ca`, provisional candidate;
    `complete_large_lean_replay = false`, `deployed_symbol_bound_is_kernel_checked = false`). -/
def sha256_seedCompleteSignedFramesNative : String :=
  "3180480536b5149f096cbd68ebae1b80181c8971a074d976392e05e8993c6e5e"

/-- Pinned SHA-256 of `SeedOriginalStorePaid.json` (`18cd31ca`, kernel-certified `checkDomain = true`,
    `actual_rwLen_upper = 94512224860083973395669970361176192 < 2^117`). -/
def sha256_seedOriginalStorePaid : String :=
  "02fd95a818b80166479e21fa5235170791196a5a86c10930b1928a513a838df4"

/-- Exact arithmetic check of `SeedOriginalStorePaid.json` cut-budget composition:
    `adapter_symbols + pairing_symbols + cut_fee = actual_rwLen_upper < 2^117`. -/
theorem seedOriginalStorePaid_budget_check :
    94512096411491372544337477092507648 + 128448592600851211214045315072 + 121279223353472 =
      94512224860083973395669970361176192 ∧
    94512224860083973395669970361176192 < 2 ^ 117 := by decide

/-- Exact arithmetic check of `Tree3GramNumericStorePorts.lean` cap & width decomposition:
    `receiver_width + pairing_width + 2 = tail_width` and `cap < 2^127`. -/
theorem numericStorePorts_width_and_cap_check :
    1380966 + 800 + 2 = 1381768 ∧
    146190861454139118509270321036860327072 < 2 ^ 127 := by decide

/-! ## Part 2: Lightweight Local `RWB` Semiring & Binary Multiplication Helpers -/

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

/-- Two-sided multiplication congruence in `RWB`. -/
private def bMulCong {side : List NNFForm} (hside : noShadowSeq side) {a b c d : Term}
    (p1 : RWB (.eq a b :: side)) (p2 : RWB (.eq c d :: side)) :
    RWB (.eq (.mul a c) (.mul b d) :: side) :=
  bTrans hside (bMulCongL hside c p1) (bMulCongR hside b p2)

/-- Derived additive left-commutativity: `a + (b + c) = b + (a + c)`. -/
private def bAddLeftComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    RWB (.eq (.add a (.add b c)) (.add b (.add a c)) :: side) :=
  bTrans hside (bSymm hside (bAddAssoc hside hr a b c ha hb))
    (bTrans hside (bAddCongL hside c (bAddComm hside hr a b ha))
      (bAddAssoc hside hr b a c hb ha))

/-- Derived additive middle-swap: `(a + b) + (c + d) = (a + c) + (b + d)`. -/
private def bAddFourMid {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20) :
    RWB (.eq (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) :: side) :=
  bTrans hside (bAddAssoc hside hr a b (.add c d) ha hb)
    (bTrans hside (bAddCongR hside a (bAddLeftComm hside hr b c d hb hc))
      (bSymm hside (bAddAssoc hside hr a c (.add b d) ha hc)))

/-- Derived multiplicative middle-swap: `(a * b) * (c * d) = (a * c) * (b * d)`. -/
private def bMulFourMid {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20) :
    RWB (.eq (.mul (.mul a b) (.mul c d)) (.mul (.mul a c) (.mul b d)) :: side) :=
  bTrans hside (bMulAssoc hside hr a b (.mul c d) ha hb)
    (bTrans hside (bMulCongR hside a (bMulLeftComm hside hr b c d hb hc))
      (bSymm hside (bMulAssoc hside hr a c (.mul b d) ha hc)))

private def bMulZeroL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (t : Term) :
    RWB (.eq (.mul .zero t) .zero :: side) :=
  bCast (by simp [substTerm])
    (bInst1Eq hside (.mul .zero (.var 20)) .zero t
      (hr _ (by simp [ringCtx, ringLaws, mulZeroL20Form])))

private def bMulZeroR {side : List NNFForm} (hside : noShadowSeq side) (t : Term) :
    RWB (.eq (.mul t .zero) .zero :: side) :=
  bLift rfl hside ⟨certMulZero t, 155 + 12 * termLen t, certMulZero_rwLen_le t⟩

private def bBinMulStep {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Nat) (hb0 : b ≠ 0)
    (pRec : RWB (.eq (.mul (binTerm ((a + 2) / 2)) (binTerm b))
                     (binTerm (((a + 2) / 2) * b)) :: side)) :
    RWB (.eq (.mul (binTerm (a + 2)) (binTerm b)) (binTerm ((a + 2) * b)) :: side) :=
  let q := (a + 2) / 2
  let t2 : Term := .succ (.succ .zero)
  have h2 : maxVarTerm t2 < 20 := by decide
  have hq : maxVarTerm (binTerm q) < 20 := by rw [maxVarTerm_binTerm]; omega
  let pDouble : RWB (.eq (.mul (.mul t2 (binTerm q)) (binTerm b))
                         (.mul t2 (binTerm (q * b))) :: side) :=
    bTrans hside (bMulAssoc hside hr t2 (binTerm q) (binTerm b) h2 hq)
      (bMulCongR hside t2 pRec)
  have hqb_pos : 0 < q * b := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hb0)
  have h2qb : binTerm (2 * (q * b)) = .mul t2 (binTerm (q * b)) := by
    have hge : 2 ≤ 2 * (q * b) := by omega
    have hk : 2 * (q * b) = (2 * (q * b) - 2) + 2 := by omega
    rw [hk, binTerm_step]
    have hev : ((2 * (q * b) - 2) + 2) % 2 = 0 := by omega
    have hdiv : ((2 * (q * b) - 2) + 2) / 2 = q * b := by omega
    simp [hev, hdiv, t2]
  if ha : (a + 2) % 2 = 0 then
    have hmul : (a + 2) * b = 2 * (q * b) := by
      rw [← Nat.mul_assoc]; exact congrArg (· * b) (by omega)
    bCast (by
      congr 1
      have hA : binTerm (a + 2) = .mul t2 (binTerm q) := by
        rw [binTerm_step a, beq_iff_eq.mpr ha]; rfl
      rw [hA, hmul, h2qb]) pDouble
  else
    have han : ((a + 2) % 2 == 0) = false := beq_false_of_ne ha
    have hmul : (a + 2) * b = 2 * (q * b) + b := by
      rw [← Nat.mul_assoc, show 2 * q * b + b = (2 * q + 1) * b by rw [Nat.add_mul, Nat.one_mul]]
      exact congrArg (· * b) (by omega)
    have h2q : maxVarTerm (.mul t2 (binTerm q)) < 20 := by
      simp [maxVarTerm, t2, maxVarTerm_binTerm]
    let pMulS : RWB (.eq (.mul (.succ (.mul t2 (binTerm q))) (binTerm b))
                         (.add (.mul (.mul t2 (binTerm q)) (binTerm b)) (binTerm b)) :: side) :=
      bTrans hside
        (bMulCongL hside (binTerm b)
          (bSymm hside (bTrans hside (bAddSuccR hside (.mul t2 (binTerm q)) .zero)
            (bSuccCong hside (bAddZeroR hside (.mul t2 (binTerm q)))))))
        (bTrans hside (bMulRDist hside hr (.mul t2 (binTerm q)) (.succ .zero) (binTerm b)
            h2q (by decide) (by rw [maxVarTerm_binTerm]; omega))
          (bAddCongR hside (.mul (.mul t2 (binTerm q)) (binTerm b))
            (bMulOneL hside hr (binTerm b))))
    let pStep1 := bTrans hside pMulS (bAddCongL hside (binTerm b) pDouble)
    let pStep2 := bTrans hside pStep1
      (bCast (by rw [h2qb]) (bBinAdd hside hr (2 * (q * b)) b))
    bCast (by
      congr 1
      have hA : binTerm (a + 2) = .succ (.mul t2 (binTerm q)) := by
        rw [binTerm_step a, han]; rfl
      rw [hA, hmul]) pStep2

private def bBinMulAux {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (fuel a b : Nat) → a < fuel → RWB (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side)
  | 0, _, _, hfuel => False.elim (by omega)
  | _ + 1, 0, b, _ => bCast (by rw [Nat.zero_mul]; rfl) (bMulZeroL hside hr (binTerm b))
  | _ + 1, 1, b, _ => bCast (by rw [Nat.one_mul]; rfl) (bMulOneL hside hr (binTerm b))
  | fuel + 1, a + 2, b, hfuel =>
    if hb0 : b = 0 then
      bCast (by subst hb0; rw [Nat.mul_zero]; rfl) (bMulZeroR hside (binTerm (a + 2)))
    else
      bBinMulStep hside hr a b hb0 (bBinMulAux hside hr fuel ((a + 2) / 2) b (by omega))

/-- Budget-tracked `O((log n)^2)` binary multiplication `binTerm a * binTerm b = binTerm (a * b)`. -/
def bBinMul {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (a b : Nat) :
    RWB (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side) :=
  bBinMulAux hside hr (a + 1) a b (Nat.lt_succ_self a)

/-! ## Part 3: Pillar A — True Seed Joining & Retained Squared Fourier Gap (`4c3cd63f`) -/

/-! ### Theorem 1: Retained Squared Fourier Gap (`Tree3D4R2SelectedSeedJoining.gap`) -/

/-- `∀ a b D, 27 * D ≤ a → 729 * (D * D) ≤ a * a + b * b`. -/
def retainedSquaredFourierGapForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.mul (binTerm 27) (.var 2)) (.var 0))
         (leFormW 11 (.mul (binTerm 729) (.mul (.var 2) (.var 2)))
                     (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))))))

def bRetainedSquaredFourierGapInRing : RWB (retainedSquaredFourierGapForm :: ringCtx) :=
  let a : Term := .var 0
  let b : Term := .var 1
  let D : Term := .var 2
  let w : Term := .var 10
  let t27 := binTerm 27
  let t729 := binTerm 729
  let d27 : Term := .mul t27 D
  let hyp : NNFForm := .neq (.add d27 w) a
  let side : List NNFForm := hyp :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  have ht27 : maxVarTerm t27 < 20 := by rw [maxVarTerm_binTerm]; omega
  have hd27 : maxVarTerm d27 < 20 := by simp [maxVarTerm, d27, t27, D, maxVarTerm_binTerm]
  have hd27sq : maxVarTerm (.mul d27 d27) < 20 := by simp [maxVarTerm, d27, t27, D, maxVarTerm_binTerm]
  have ht729D2 : maxVarTerm (.mul t729 (.mul D D)) < 20 := by
    simp [maxVarTerm, t729, D, maxVarTerm_binTerm]
  let slackA : Term := .add (.mul d27 w) (.mul w a)
  have hslackA : maxVarTerm slackA < 20 := by
    simp [maxVarTerm, slackA, d27, t27, D, w, a, maxVarTerm_binTerm]
  -- 1. `729*(D*D) = (27*27)*(D*D) = (27*D)*(27*D)`
  let p729 : RWB (.eq (.mul t729 (.mul D D)) (.mul d27 d27) :: side) :=
    bTrans hside
      (bMulCongL hside (.mul D D) (bSymm hside (bBinMul hside hr 27 27)))
      (bSymm hside (bMulFourMid hside hr t27 D t27 D ht27 (by decide) ht27))
  -- 2. `(27*D)*(27*D) + slackA = (27*D)*(27*D + w) + w*a = (27*D)*a + w*a = (27*D + w)*a = a*a`
  let pHyp : RWB (.eq (.add d27 w) a :: side) := bLitHyp0 noShadowSeq_ringCtx
  let pSq1 : RWB (.eq (.add (.mul d27 d27) slackA) (.add (.add (.mul d27 d27) (.mul d27 w)) (.mul w a)) :: side) :=
    bSymm hside (bAddAssoc hside hr (.mul d27 d27) (.mul d27 w) (.mul w a) hd27sq
      (by simp [maxVarTerm, d27, t27, D, w, maxVarTerm_binTerm]))
  let pSq2 : RWB (.eq (.add (.add (.mul d27 d27) (.mul d27 w)) (.mul w a))
                      (.add (.mul d27 a) (.mul w a)) :: side) :=
    bAddCongL hside (.mul w a)
      (bTrans hside (bSymm hside (bMulLDist hside hr d27 d27 w hd27 hd27))
        (bMulCongR hside d27 pHyp))
  let pSq3 : RWB (.eq (.add (.mul d27 a) (.mul w a)) (.mul a a) :: side) :=
    bTrans hside (bSymm hside (bMulRDist hside hr d27 w a hd27 (by decide) (by decide)))
      (bMulCongL hside a pHyp)
  let pSqA : RWB (.eq (.add (.mul t729 (.mul D D)) slackA) (.mul a a) :: side) :=
    bTrans hside (bAddCongL hside slackA p729)
      (bTrans hside pSq1 (bTrans hside pSq2 pSq3))
  -- 3. `729*(D*D) + (slackA + b*b) = (729*(D*D) + slackA) + b*b = a*a + b*b`
  let wOut : Term := .add slackA (.mul b b)
  let pEq : RWB (.eq (.add (.mul t729 (.mul D D)) wOut) (.add (.mul a a) (.mul b b)) :: side) :=
    bTrans hside
      (bSymm hside (bAddAssoc hside hr (.mul t729 (.mul D D)) slackA (.mul b b) ht729D2 hslackA))
      (bAddCongL hside (.mul b b) pSqA)
  let pSub : RWB (substNNF 11 wOut (.eq (.add (.mul t729 (.mul D D)) (.var 11))
                                        (.add (.mul a a) (.mul b b))) :: side) :=
    bCast (by simp [substNNF, substTerm, t729, D, a, b, wOut,
      substTerm_of_not_mem (show 11 ∉ termVars (binTerm 729) by rw [termVars_binTerm]; simp)]) pEq
  let gGoal := leFormW 11 (.mul t729 (.mul D D)) (.add (.mul a a) (.mul b b))
  let pEx := bExNum 11 (.eq (.add (.mul t729 (.mul D D)) (.var 11))
                            (.add (.mul a a) (.mul b b))) wOut rfl rfl hside pSub
  let s10 := gGoal :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 d27 a :: s10) :=
    bAllNum 10 hyp 10 (freeForTermNNF_self 10 hyp)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_fv_leW (by decide)
            (by simp [maxVarTerm, t729, D, maxVarTerm_binTerm]) (by decide)
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [hyp, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pEx))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

set_option maxRecDepth 2000 in
theorem bRetainedSquaredFourierGapInRing_bound_lt :
    bRetainedSquaredFourierGapInRing.bound < 2 ^ 22 := by decide

/-! ### Theorem 2: Monotone Square & Norm-Square Lower Bound (`PositivePairLaw.coeff`) -/

/-- `∀ r a b, r ≤ a → r * r ≤ a * a + b * b`. -/
def squareMonoNormSqForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.var 0) (.var 1))
         (leFormW 11 (.mul (.var 0) (.var 0))
                     (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2)))))))

def bSquareMonoNormSqInRing : RWB (squareMonoNormSqForm :: ringCtx) :=
  let r : Term := .var 0
  let a : Term := .var 1
  let b : Term := .var 2
  let w : Term := .var 10
  let hyp : NNFForm := .neq (.add r w) a
  let side : List NNFForm := hyp :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  let pHyp : RWB (.eq (.add r w) a :: side) := bLitHyp0 noShadowSeq_ringCtx
  let slackA : Term := .add (.mul r w) (.mul w a)
  let pSq1 := bSymm hside (bAddAssoc hside hr (.mul r r) (.mul r w) (.mul w a) (by decide) (by decide))
  let pSq2 := bAddCongL hside (.mul w a)
    (bTrans hside (bSymm hside (bMulLDist hside hr r r w (by decide) (by decide)))
      (bMulCongR hside r pHyp))
  let pSq3 := bTrans hside (bSymm hside (bMulRDist hside hr r w a (by decide) (by decide) (by decide)))
    (bMulCongL hside a pHyp)
  let pSqA := bTrans hside pSq1 (bTrans hside pSq2 pSq3)
  let wOut : Term := .add slackA (.mul b b)
  let pEq : RWB (.eq (.add (.mul r r) wOut) (.add (.mul a a) (.mul b b)) :: side) :=
    bTrans hside (bSymm hside (bAddAssoc hside hr (.mul r r) slackA (.mul b b) (by decide) (by decide)))
      (bAddCongL hside (.mul b b) pSqA)
  let pSub : RWB (substNNF 11 wOut (.eq (.add (.mul r r) (.var 11)) (.add (.mul a a) (.mul b b))) :: side) :=
    bCast (by simp [substNNF, substTerm, r, a, b, wOut]) pEq
  let gGoal := leFormW 11 (.mul r r) (.add (.mul a a) (.mul b b))
  let pEx := bExNum 11 (.eq (.add (.mul r r) (.var 11)) (.add (.mul a a) (.mul b b))) wOut rfl rfl hside pSub
  let s10 := gGoal :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 r a :: s10) :=
    bAllNum 10 hyp 10 (freeForTermNNF_self 10 hyp)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [hyp, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pEx))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bSquareMonoNormSqInRing_bound_lt :
    bSquareMonoNormSqInRing.bound < 2 ^ 18 := by decide

/-! ### Theorem 3: Subtraction-Free Brahmagupta–Fibonacci Norm-Square Identity (`PairCharacter.ratio`) -/

/-- `∀ a b c d k, a * d + k = b * c → (a*a + b*b)*(c*c + d*d) = (a*c + b*d)*(a*c + b*d) + k*k`. -/
def brahmaguptaNormSqForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (.or (.neq (.add (.mul (.var 0) (.var 3)) (.var 4)) (.mul (.var 1) (.var 2)))
         (.eq (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
                    (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))
              (.add (.mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
                          (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))))
                    (.mul (.var 4) (.var 4)))))))))

def bBrahmaguptaNormSqInRing : RWB (brahmaguptaNormSqForm :: ringCtx) :=
  let a : Term := .var 0
  let b : Term := .var 1
  let c : Term := .var 2
  let d : Term := .var 3
  let k : Term := .var 4
  let ac : Term := .mul a c
  let bd : Term := .mul b d
  let ad : Term := .mul a d
  let bc : Term := .mul b c
  let aa : Term := .mul a a
  let bb : Term := .mul b b
  let cc : Term := .mul c c
  let dd : Term := .mul d d
  let hyp : NNFForm := .neq (.add ad k) bc
  let side : List NNFForm := hyp :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  let pHyp : RWB (.eq (.add ad k) bc :: side) := bLitHyp0 noShadowSeq_ringCtx
  -- Step 1: `(a*a + b*b)*(c*c + d*d) = (ac*ac + bd*bd) + (bc*bc + ad*ad)`
  let q1 := bMulRDist hside hr aa bb (.add cc dd) (by decide) (by decide) (by decide)
  let q2 := bAddCong hside (bMulLDist hside hr aa cc dd (by decide) (by decide))
    (bMulLDist hside hr bb cc dd (by decide) (by decide))
  let q3 := bAddCong hside
    (bAddCong hside (bMulFourMid hside hr a a c c (by decide) (by decide) (by decide))
                    (bMulFourMid hside hr a a d d (by decide) (by decide) (by decide)))
    (bAddCong hside (bMulFourMid hside hr b b c c (by decide) (by decide) (by decide))
                    (bMulFourMid hside hr b b d d (by decide) (by decide) (by decide)))
  let q4 := bAddCongR hside (.add (.mul ac ac) (.mul ad ad))
    (bAddComm hside hr (.mul bc bc) (.mul bd bd) (by decide))
  let q5 := bAddFourMid hside hr (.mul ac ac) (.mul ad ad) (.mul bd bd) (.mul bc bc)
    (by decide) (by decide) (by decide)
  let q6 := bAddCongR hside (.add (.mul ac ac) (.mul bd bd))
    (bAddComm hside hr (.mul ad ad) (.mul bc bc) (by decide))
  let pExpandL := bTrans hside q1 (bTrans hside q2 (bTrans hside q3 (bTrans hside q4 (bTrans hside q5 q6))))
  -- Step 2: `bc*bc + ad*ad = (ad*bc + ad*bc) + k*k`
  let m1 : RWB (.eq (.mul bc bc) (.mul (.add ad k) (.add ad k)) :: side) :=
    bMulCong hside (bSymm hside pHyp) (bSymm hside pHyp)
  let m2 := bTrans hside
    (bMulRDist hside hr ad k (.add ad k) (by decide) (by decide) (by decide))
    (bAddCong hside (bMulLDist hside hr ad ad k (by decide) (by decide))
      (bTrans hside (bMulLDist hside hr k ad k (by decide) (by decide))
        (bAddCongL hside (.mul k k) (bMulComm hside hr k ad (by decide)))))
  let m3 := bAddCongL hside (.mul ad ad) (bTrans hside m1 m2)
  let sA : Term := .add (.mul ad ad) (.mul ad k)
  let sB : Term := .add (.mul ad k) (.mul k k)
  let m4 := bAddAssoc hside hr sA sB (.mul ad ad) (by decide) (by decide)
  let m5 := bAddCongR hside sA (bAddComm hside hr sB (.mul ad ad) (by decide))
  let m6 := bAddCongR hside sA (bSymm hside (bAddAssoc hside hr (.mul ad ad) (.mul ad k) (.mul k k) (by decide) (by decide)))
  let m7 := bSymm hside (bAddAssoc hside hr sA sA (.mul k k) (by decide) (by decide))
  let pSA : RWB (.eq sA (.mul ad bc) :: side) :=
    bTrans hside (bSymm hside (bMulLDist hside hr ad ad k (by decide) (by decide)))
      (bMulCongR hside ad pHyp)
  let m8 := bAddCongL hside (.mul k k) (bAddCong hside pSA pSA)
  let pMid : RWB (.eq (.add (.mul bc bc) (.mul ad ad))
                      (.add (.add (.mul ad bc) (.mul ad bc)) (.mul k k)) :: side) :=
    bTrans hside m3 (bTrans hside m4 (bTrans hside m5 (bTrans hside m6 (bTrans hside m7 m8))))
  -- Step 3: `ac * bd = ad * bc`, hence `(ac + bd)*(ac + bd) + k*k = (ac*ac + bd*bd) + ((ad*bc + ad*bc) + k*k)`
  let pCross : RWB (.eq (.mul ac bd) (.mul ad bc) :: side) :=
    bTrans hside (bMulFourMid hside hr a c b d (by decide) (by decide) (by decide))
      (bTrans hside (bMulCongR hside (.mul a b) (bMulComm hside hr c d (by decide)))
        (bSymm hside (bMulFourMid hside hr a d b c (by decide) (by decide) (by decide))))
  let r1 := bTrans hside
    (bMulRDist hside hr ac bd (.add ac bd) (by decide) (by decide) (by decide))
    (bAddCong hside (bMulLDist hside hr ac ac bd (by decide) (by decide))
      (bTrans hside (bMulLDist hside hr bd ac bd (by decide) (by decide))
        (bAddCongL hside (.mul bd bd) (bMulComm hside hr bd ac (by decide)))))
  let r2 := bAddCongR hside (.add (.mul ac ac) (.mul ac bd))
    (bAddComm hside hr (.mul ac bd) (.mul bd bd) (by decide))
  let r3 := bAddFourMid hside hr (.mul ac ac) (.mul ac bd) (.mul bd bd) (.mul ac bd)
    (by decide) (by decide) (by decide)
  let r4 := bAddCongR hside (.add (.mul ac ac) (.mul bd bd)) (bAddCong hside pCross pCross)
  let pExpandR := bTrans hside
    (bAddCongL hside (.mul k k) (bTrans hside r1 (bTrans hside r2 (bTrans hside r3 r4))))
    (bAddAssoc hside hr (.add (.mul ac ac) (.mul bd bd)) (.add (.mul ad bc) (.mul ad bc)) (.mul k k)
      (by decide) (by decide))
  let pEq := bTrans hside pExpandL
    (bTrans hside (bAddCongR hside (.add (.mul ac ac) (.mul bd bd)) pMid) (bSymm hside pExpandR))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pEq)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl pBody))))

theorem bBrahmaguptaNormSqInRing_bound_lt :
    bBrahmaguptaNormSqInRing.bound < 2 ^ 21 := by decide

/-! ### Theorem 4: Wild Coset Archimedean Zero-Mass Exclusion (`Tree3D4R2FullWildCosets.wild_class`) -/

/-- `∀ M m, 1 ≤ m → ¬((M + 1) * m ≤ M)` (disjoint rotated copies of positive mass exceed total mass `M`). -/
def wildCosetArchimedeanForm : NNFForm :=
  .all 0 (.all 1
    (.or (notLeFormW 10 (.succ .zero) (.var 1))
         (notLeFormW 11 (.mul (.succ (.var 0)) (.var 1)) (.var 0))))

def bWildCosetArchimedeanInRing : RWB (wildCosetArchimedeanForm :: ringCtx) :=
  let M : Term := .var 0
  let m : Term := .var 1
  let k : Term := .var 10
  let w : Term := .var 11
  let h0 : NNFForm := .neq (.add (.succ .zero) k) m
  let h1 : NNFForm := .neq (.add (.mul (.succ M) m) w) M
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let pPos : RWB (.eq (.add (.succ .zero) k) m :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pLe  : RWB (.eq (.add (.mul (.succ M) m) w) M :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  -- `M + S((M+1)*k + w) = S(M + ((M+1)*k + w)) = (S(M) + (M+1)*k) + w = (M+1)*(1+k) + w = (M+1)*m + w = M + 0`
  let rem : Term := .add (.mul (.succ M) k) w
  let p1 := bAddSuccR hside M rem
  let p2 := bSymm hside (bAddSuccL hside hr M rem (by decide))
  let p3 := bSymm hside (bAddAssoc hside hr (.succ M) (.mul (.succ M) k) w (by decide) (by decide))
  let p4 := bAddCongL hside w
    (bTrans hside
      (bAddCongL hside (.mul (.succ M) k) (bSymm hside (bMulOneR hside hr (.succ M) (by decide))))
      (bTrans hside (bSymm hside (bMulLDist hside hr (.succ M) (.succ .zero) k (by decide) (by decide)))
        (bMulCongR hside (.succ M) pPos)))
  let p5 := bTrans hside pLe (bSymm hside (bAddZeroR hside M))
  let pEq := bTrans hside p1 (bTrans hside p2 (bTrans hside p3 (bTrans hside p4 p5)))
  let pSucc0 : RWB (.eq (.succ rem) .zero :: side) := bAddCancelL hside hr (by decide) (by decide) pEq
  let pContr : RWB (h1 :: h0 :: ringCtx) := bSuccEqZeroElim hside pSucc0
  -- Close `v11` on `h1`
  let pAll11 : RWB (notLeFormW 11 (.mul (.succ M) m) M :: h0 :: ringCtx) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) pContr)
  -- Close `v10` on `h0`
  let s10 := notLeFormW 11 (.mul (.succ M) m) M :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.succ .zero) m :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_fv_notLeW (by decide) (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pAll11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl pBody)

theorem bWildCosetArchimedeanInRing_bound_lt :
    bWildCosetArchimedeanInRing.bound < 2 ^ 18 := by decide

/-! ## Part 4: Pillar B — Signed Pixel Difference, Bounded Digit Comparator & Crop Gap (`18cd31ca`) -/

/-! ### Theorem 5: Digit Equality vs Strict Order Branch Exclusivity (`BoundedDigitTablePort.outcome`) -/

/-- `∀ a b, a = b → ¬(a < b) ∧ ¬(b < a)`. -/
def digitEqLtExclusiveForm : NNFForm :=
  .all 0 (.all 1
    (.or (.neq (.var 0) (.var 1))
         (.and (notLtFormW 10 (.var 0) (.var 1))
               (notLtFormW 11 (.var 1) (.var 0)))))

def bDigitEqLtExclusiveInRing : RWB (digitEqLtExclusiveForm :: ringCtx) :=
  let a : Term := .var 0
  let b : Term := .var 1
  let hEq : NNFForm := .neq a b
  -- Branch 1: `a = b ∧ a + S(v10) = b → False`
  let hLt1 : NNFForm := .neq (.add a (.succ (.var 10))) b
  let s1 := hLt1 :: hEq :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let p1Eq := bTrans hs1
    (bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
    (bTrans hs1 (bSymm hs1 (bLitHyp1 rfl noShadowSeq_ringCtx)) (bSymm hs1 (bAddZeroR hs1 a)))
  let p1C := bSuccEqZeroElim hs1 (bAddCancelL hs1 hr1 (by decide) (by decide) p1Eq)
  let pAll10 : RWB (notLtFormW 10 a b :: hEq :: ringCtx) :=
    bAllNum 10 hLt1 10 (freeForTermNNF_self 10 hLt1)
      (fun q hq => by
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [hLt1, freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) p1C)
  -- Branch 2: `a = b ∧ b + S(v11) = a → False`
  let hLt2 : NNFForm := .neq (.add b (.succ (.var 11))) a
  let s2 := hLt2 :: hEq :: ringCtx
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let p2Eq := bTrans hs2
    (bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
    (bTrans hs2 (bLitHyp1 rfl noShadowSeq_ringCtx) (bSymm hs2 (bAddZeroR hs2 b)))
  let p2C := bSuccEqZeroElim hs2 (bAddCancelL hs2 hr2 (by decide) (by decide) p2Eq)
  let pAll11 : RWB (notLtFormW 11 b a :: hEq :: ringCtx) :=
    bAllNum 11 hLt2 11 (freeForTermNNF_self 11 hLt2)
      (fun q hq => by
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [hLt2, freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) p2C)
  let pAnd := bAndIntro rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll10 pAll11
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pAnd)
  bAllRing 0 rfl (bAllRing 1 rfl pBody)

theorem bDigitEqLtExclusiveInRing_bound_lt :
    bDigitEqLtExclusiveInRing.bound < 2 ^ 18 := by decide

/-! ### Theorem 6: Strict Order Asymmetry (`BoundedDigitTablePort` Comparator Direction) -/

/-- `∀ a b, a < b → ¬(b < a)`. -/
def digitLtAsymForm : NNFForm :=
  .all 0 (.all 1
    (.or (notLtFormW 10 (.var 0) (.var 1))
         (notLtFormW 11 (.var 1) (.var 0))))

def bDigitLtAsymInRing : RWB (digitLtAsymForm :: ringCtx) :=
  let a : Term := .var 0
  let b : Term := .var 1
  let w0 : Term := .var 10
  let w1 : Term := .var 11
  let h0 : NNFForm := .neq (.add a (.succ w0)) b
  let h1 : NNFForm := .neq (.add b (.succ w1)) a
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  -- `a + S(w0 + S(w1)) = a + (S(w0) + S(w1)) = (a + S(w0)) + S(w1) = b + S(w1) = a = a + 0`
  let p1 := bAddCongR hside a (bSymm hside (bAddSuccL hside hr w0 (.succ w1) (by decide)))
  let p2 := bSymm hside (bAddAssoc hside hr a (.succ w0) (.succ w1) (by decide) (by decide))
  let p3 := bAddCongL hside (.succ w1) (bLitHyp1 rfl noShadowSeq_ringCtx)
  let p4 : RWB (.eq (.add b (.succ w1)) a :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p5 := bSymm hside (bAddZeroR hside a)
  let pEq := bTrans hside p1 (bTrans hside p2 (bTrans hside p3 (bTrans hside p4 p5)))
  let pContr : RWB (h1 :: h0 :: ringCtx) :=
    bSuccEqZeroElim hside (bAddCancelL hside hr (by decide) (by decide) pEq)
  let pAll11 : RWB (notLtFormW 11 b a :: h0 :: ringCtx) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) pContr)
  let s10 := notLtFormW 11 b a :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLtFormW 10 a b :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_fv_notLtW (by decide) (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pAll11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl pBody)

theorem bDigitLtAsymInRing_bound_lt :
    bDigitLtAsymInRing.bound < 2 ^ 18 := by decide

/-! ### Theorem 7: `5 × 5 = 25`-Cell Bounded Digit Table Index Packing (`BoundedDigitTablePort`) -/

/-- `∀ a b, a < 5 → b < 5 → 5 * a + b < 25`. -/
def boundedDigitTable25Form : NNFForm :=
  .all 0 (.all 1
    (.or (notLtFormW 10 (.var 0) (binTerm 5))
      (.or (notLtFormW 11 (.var 1) (binTerm 5))
           (ltFormW 12 (.add (.mul (binTerm 5) (.var 0)) (.var 1)) (binTerm 25)))))

def bBoundedDigitTable25InRing : RWB (boundedDigitTable25Form :: ringCtx) :=
  let a : Term := .var 0
  let b : Term := .var 1
  let u : Term := .var 10
  let v : Term := .var 11
  let t5 := binTerm 5
  let t25 := binTerm 25
  let h0 : NNFForm := .neq (.add a (.succ u)) t5
  let h1 : NNFForm := .neq (.add b (.succ v)) t5
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  have ht5 : maxVarTerm t5 < 20 := by rw [maxVarTerm_binTerm]; omega
  have h5a : maxVarTerm (.mul t5 a) < 20 := by simp [maxVarTerm, t5, a, maxVarTerm_binTerm]
  have h5u : maxVarTerm (.mul t5 u) < 20 := by simp [maxVarTerm, t5, u, maxVarTerm_binTerm]
  let pA : RWB (.eq (.add a (.succ u)) t5 :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pB : RWB (.eq (.add b (.succ v)) t5 :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  -- `(5*a + b) + S(5*u + v) = 5*a + (b + (5*u + S(v))) = 5*a + (5*u + (b + S(v))) = 5*a + (5*u + 5)`
  -- `= 5*a + 5*S(u) = 5*(a + S(u)) = 5*5 = 25`!
  let wOut : Term := .add (.mul t5 u) v
  let p1 := bAddAssoc hside hr (.mul t5 a) b (.succ wOut) h5a (by decide)
  let p2 := bAddCongR hside (.mul t5 a)
    (bAddCongR hside b (bSymm hside (bAddSuccR hside (.mul t5 u) v)))
  let p3 := bAddCongR hside (.mul t5 a) (bAddLeftComm hside hr b (.mul t5 u) (.succ v) (by decide) h5u)
  let p4 := bAddCongR hside (.mul t5 a) (bAddCongR hside (.mul t5 u) pB)
  let p5 := bAddCongR hside (.mul t5 a) (bSymm hside (bMulSuccR hside t5 u))
  let p6 := bSymm hside (bMulLDist hside hr t5 a (.succ u) ht5 (by decide))
  let p7 := bTrans hside (bMulCongR hside t5 pA) (bBinMul hside hr 5 5)
  let pEq := bTrans hside p1 (bTrans hside p2 (bTrans hside p3
    (bTrans hside p4 (bTrans hside p5 (bTrans hside p6 p7)))))
  let pSub : RWB (substNNF 12 wOut (.eq (.add (.add (.mul t5 a) b) (.succ (.var 12))) t25) :: side) :=
    bCast (by simp [substNNF, substTerm, t5, t25, a, b, wOut,
      substTerm_of_not_mem (show 12 ∉ termVars (binTerm 5) by rw [termVars_binTerm]; simp),
      substTerm_of_not_mem (show 12 ∉ termVars (binTerm 25) by rw [termVars_binTerm]; simp)]) pEq
  let gGoal := ltFormW 12 (.add (.mul t5 a) b) t25
  let pEx := bExNum 12 (.eq (.add (.add (.mul t5 a) b) (.succ (.var 12))) t25) wOut rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLtFormW 11 b t5 :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide)
            (by simp [maxVarTerm, t5, a, b, maxVarTerm_binTerm])
            (by simp [t25, maxVarTerm_binTerm])
        · exact not_mem_fv_neq (by decide) (by rw [maxVarTerm_binTerm]; omega)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let g11 := NNFForm.or (notLtFormW 11 b t5) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLtFormW 10 a t5 :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLtW (by decide) (by decide) (by rw [maxVarTerm_binTerm]; omega) ha
          · exact not_mem_fv_ltW (by decide)
              (by simp [maxVarTerm, t5, a, b, maxVarTerm_binTerm])
              (by simp [t25, maxVarTerm_binTerm]) hb
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl pBody)

theorem bBoundedDigitTable25InRing_bound_lt :
    bBoundedDigitTable25InRing.bound < 2 ^ 20 := by decide

/-! ### Theorem 8: Signed Crop Gap Shift & Scale Invariance (`Tree3D4SignedGapPort.stepAt`) -/

/-- `∀ a b c s, b + 1 = a → (b + c) + 1 = a + c ∧ s * b + s = s * a`. -/
def signedCropGapShiftScaleForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (.neq (.add (.var 1) (.succ .zero)) (.var 0))
         (.and (.eq (.add (.add (.var 1) (.var 2)) (.succ .zero)) (.add (.var 0) (.var 2)))
               (.eq (.add (.mul (.var 3) (.var 1)) (.var 3)) (.mul (.var 3) (.var 0))))))))

def bSignedCropGapShiftScaleInRing : RWB (signedCropGapShiftScaleForm :: ringCtx) :=
  let a : Term := .var 0
  let b : Term := .var 1
  let c : Term := .var 2
  let s : Term := .var 3
  let hyp : NNFForm := .neq (.add b (.succ .zero)) a
  let side : List NNFForm := hyp :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  let pHyp : RWB (.eq (.add b (.succ .zero)) a :: side) := bLitHyp0 noShadowSeq_ringCtx
  -- Left: `(b + c) + 1 = b + (c + 1) = b + (1 + c) = (b + 1) + c = a + c`
  let pShift : RWB (.eq (.add (.add b c) (.succ .zero)) (.add a c) :: side) :=
    bTrans hside (bAddAssoc hside hr b c (.succ .zero) (by decide) (by decide))
      (bTrans hside (bAddCongR hside b (bAddComm hside hr c (.succ .zero) (by decide)))
        (bTrans hside (bSymm hside (bAddAssoc hside hr b (.succ .zero) c (by decide) (by decide)))
          (bAddCongL hside c pHyp)))
  -- Right: `s * b + s = s * b + s * 1 = s * (b + 1) = s * a`
  let pScale : RWB (.eq (.add (.mul s b) s) (.mul s a) :: side) :=
    bTrans hside (bAddCongR hside (.mul s b) (bSymm hside (bMulOneR hside hr s (by decide))))
      (bTrans hside (bSymm hside (bMulLDist hside hr s b (.succ .zero) (by decide) (by decide)))
        (bMulCongR hside s pHyp))
  let pAnd := bAndIntro rfl rfl hside pShift pScale
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pAnd)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl pBody)))

theorem bSignedCropGapShiftScaleInRing_bound_lt :
    bSignedCropGapShiftScaleInRing.bound < 2 ^ 18 := by decide

/-! ### Theorem 9: Actual Pixel Flag Bi-Implication Coherence (`Tree3D4ActualPixelLiteral.result`) -/

/-- `∀ a b f, (a = b ∨ f = 1) → (a ≠ b ∨ f = 0) → (f = 0 → a = b) ∧ (f = 1 → a ≠ b)`. -/
def actualPixelFlagCoherenceForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (.and (.neq (.var 0) (.var 1)) (.neq (.var 2) (.succ .zero)))
      (.or (.and (.eq (.var 0) (.var 1)) (.neq (.var 2) .zero))
           (.and (.or (.neq (.var 2) .zero) (.eq (.var 0) (.var 1)))
                 (.or (.neq (.var 2) (.succ .zero)) (.neq (.var 0) (.var 1))))))))

def bActualPixelFlagCoherenceInRing : RWB (actualPixelFlagCoherenceForm :: ringCtx) :=
  let a : Term := .var 0
  let b : Term := .var 1
  let f : Term := .var 2
  let hA := NNFForm.and (.neq a b) (.neq f (.succ .zero))
  let hB := NNFForm.and (.eq a b) (.neq f .zero)
  let g1 := NNFForm.or (.neq f .zero) (.eq a b)
  let g2 := NNFForm.or (.neq f (.succ .zero)) (.neq a b)
  -- Helper contradiction `⊢ f ≠ 1, f ≠ 0, ringCtx`
  let s10 := .neq f (.succ .zero) :: .neq f .zero :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pOneEqZero : RWB (.eq (.succ .zero) .zero :: s10) :=
    bTrans hs10
      (bSymm hs10 (bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      (bLitHyp1 rfl noShadowSeq_ringCtx)
  let p10Contr : RWB (.neq f (.succ .zero) :: .neq f .zero :: ringCtx) :=
    bSuccEqZeroElim hs10 pOneEqZero
  -- Left conjunct `g1`: `⊢ g1, hA, hB, ringCtx`
  let sG1 := g1 :: ringCtx
  have hsG1 : noShadowSeq sG1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pG1a : RWB (.neq a b :: sG1) :=
    bSwap2 rfl rfl noShadowSeq_ringCtx
      (bOrIntroRight (.neq f .zero) (.eq a b) rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
        (bLitHyp0 noShadowSeq_ringCtx))
  let pG1b : RWB (.neq f (.succ .zero) :: sG1) :=
    bSwap2 rfl rfl noShadowSeq_ringCtx
      (bOrIntroLeft (.neq f .zero) (.eq a b) rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
        (bSwap2 rfl rfl noShadowSeq_ringCtx p10Contr))
  let pG1 : RWB (g1 :: hA :: hB :: ringCtx) :=
    bWk (fun x hx => by
      simp only [sG1, List.mem_cons] at hx
      rcases hx with rfl | rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      (bAndIntro rfl rfl hsG1 pG1a pG1b)
  -- Right conjunct `g2`: `⊢ g2, hA, hB, ringCtx`
  let sG2 := g2 :: ringCtx
  have hsG2 : noShadowSeq sG2 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pG2a : RWB (.eq a b :: sG2) :=
    bSwap2 rfl rfl noShadowSeq_ringCtx
      (bOrIntroRight (.neq f (.succ .zero)) (.neq a b) rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
        (bWk (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ List.mem_cons_self)
          (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
          (bLitTaut (.eq a b) rfl)))
  let pG2b : RWB (.neq f .zero :: sG2) :=
    bSwap2 rfl rfl noShadowSeq_ringCtx
      (bOrIntroLeft (.neq f (.succ .zero)) (.neq a b) rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
        p10Contr)
  let pG2 : RWB (g2 :: hA :: hB :: ringCtx) :=
    bWk (fun x hx => by
      simp only [sG2, List.mem_cons] at hx
      rcases hx with rfl | rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      (bAndIntro rfl rfl hsG2 pG2a pG2b)
  let pBoth := bAndIntro rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pG1 pG2
  -- Pack `[hA, hB, g1 ∧ g2]` into `hA ∨ (hB ∨ (g1 ∧ g2))`
  let pRot : RWB (hB :: .and g1 g2 :: hA :: ringCtx) :=
    bWk (fun x hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      pBoth
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pRot
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1)
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

theorem bActualPixelFlagCoherenceInRing_bound_lt :
    bActualPixelFlagCoherenceInRing.bound < 2 ^ 17 := by decide

/-! ## Part 5: Pillar C — Numeric Store Cut-Budget Composition & Exact Width Law (`18cd31ca`) -/

/-! ### Theorem 10: Numeric Store Monotonic 3-Part Cut-Budget Composition & Exact Port Width -/

/-- `(∀ a b f cA cB cF cap, a ≤ cA → b ≤ cB → f ≤ cF → (cA + cB) + cF ≤ cap → (a + b) + f ≤ cap)`
    `∧ ((1380966 + 800) + 2 = 1381768)`. -/
def numericStoreCutBudgetForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6
    (.or (notLeFormW 10 (.var 0) (.var 3))
      (.or (notLeFormW 11 (.var 1) (.var 4))
        (.or (notLeFormW 12 (.var 2) (.var 5))
          (.or (notLeFormW 13 (.add (.add (.var 3) (.var 4)) (.var 5)) (.var 6))
               (leFormW 14 (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 6))))))))))))

def numericStorePortWidthForm : NNFForm :=
  .eq (.add (.add (binTerm 1380966) (binTerm 800)) (binTerm 2)) (binTerm 1381768)

def numericStoreCutBudgetAndWidthForm : NNFForm :=
  .and numericStoreCutBudgetForm numericStorePortWidthForm

private def bNumericStoreCutBudgetInRing : RWB (numericStoreCutBudgetForm :: ringCtx) :=
  let a : Term := .var 0
  let b : Term := .var 1
  let f : Term := .var 2
  let cA : Term := .var 3
  let cB : Term := .var 4
  let cF : Term := .var 5
  let cap : Term := .var 6
  let u0 : Term := .var 10
  let u1 : Term := .var 11
  let u2 : Term := .var 12
  let u3 : Term := .var 13
  let h0 : NNFForm := .neq (.add a u0) cA
  let h1 : NNFForm := .neq (.add b u1) cB
  let h2 : NNFForm := .neq (.add f u2) cF
  let h3 : NNFForm := .neq (.add (.add (.add cA cB) cF) u3) cap
  let side : List NNFForm := h3 :: h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let p0 : RWB (.eq (.add a u0) cA :: side) := bLitHyp3 rfl rfl rfl noShadowSeq_ringCtx
  let p1 : RWB (.eq (.add b u1) cB :: side) :=
    bLitHyp2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let p2 : RWB (.eq (.add f u2) cF :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let p3 : RWB (.eq (.add (.add (.add cA cB) cF) u3) cap :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  -- `(a + b) + (u0 + u1) = (a + u0) + (b + u1) = cA + cB`
  let pAB : RWB (.eq (.add (.add a b) (.add u0 u1)) (.add cA cB) :: side) :=
    bTrans hside (bAddFourMid hside hr a b u0 u1 (by decide) (by decide) (by decide))
      (bAddCong hside p0 p1)
  -- `((a + b) + f) + ((u0 + u1) + u2) = ((a + b) + (u0 + u1)) + (f + u2) = (cA + cB) + cF`
  let pABF : RWB (.eq (.add (.add (.add a b) f) (.add (.add u0 u1) u2))
                      (.add (.add cA cB) cF) :: side) :=
    bTrans hside
      (bAddFourMid hside hr (.add a b) f (.add u0 u1) u2 (by decide) (by decide) (by decide))
      (bAddCong hside pAB p2)
  -- `((a + b) + f) + (((u0 + u1) + u2) + u3) = (((a + b) + f) + ((u0 + u1) + u2)) + u3 = ((cA + cB) + cF) + u3 = cap`
  let wOut : Term := .add (.add (.add u0 u1) u2) u3
  let pEq : RWB (.eq (.add (.add (.add a b) f) wOut) cap :: side) :=
    bTrans hside
      (bSymm hside (bAddAssoc hside hr (.add (.add a b) f) (.add (.add u0 u1) u2) u3 (by decide) (by decide)))
      (bTrans hside (bAddCongL hside u3 pABF) p3)
  let pSub : RWB (substNNF 14 wOut (.eq (.add (.add (.add a b) f) (.var 14)) cap) :: side) :=
    bCast (by simp [substNNF, substTerm, a, b, f, cap, wOut]) pEq
  let gGoal := leFormW 14 (.add (.add a b) f) cap
  let pEx := bExNum 14 (.eq (.add (.add (.add a b) f) (.var 14)) cap) wOut rfl rfl hside pSub
  -- Close `v13`
  let s13 := gGoal :: h2 :: h1 :: h0 :: ringCtx
  have hs13 : noShadowSeq s13 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  let pAll13 : RWB (notLeFormW 13 (.add (.add cA cB) cF) cap :: s13) :=
    bAllNum 13 h3 13 (freeForTermNNF_self 13 h3)
      (fun q hq => by
        simp only [s13, List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 13)
      (by simp [h3, freeVarsNNF]) rfl hs13
      (bCast (by rw [substNNF_self])
        (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pEx))
  let g13 := NNFForm.or (notLeFormW 13 (.add (.add cA cB) cF) cap) gGoal
  let pOr13 := bPackOr2 rfl rfl
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll13
  -- Close `v12`
  let s12 := g13 :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 f cF :: s12) :=
    bAllNum 12 h2 12 (freeForTermNNF_self 12 h2)
      (fun q hq => by
        simp only [s12, List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | hrc
        · simp only [g13, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hb
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 12)
      (by simp [h2, freeVarsNNF]) rfl hs12
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pOr13))
  let g12 := NNFForm.or (notLeFormW 12 f cF) g13
  let pOr12 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  -- Close `v11`
  let s11 := g12 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 b cB :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · simp only [g12, g13, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hb
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hc
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr12))
  let g11 := NNFForm.or (notLeFormW 11 b cB) g12
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  -- Close `v10`
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 a cA :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, g12, g13, freeVarsNNF, List.mem_append]
          rintro (ha | hb | hc | hd)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hb
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) hc
          · exact not_mem_fv_leW (by decide) (by decide) (by decide) hd
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl
    (bAllRing 4 rfl (bAllRing 5 rfl (bAllRing 6 rfl pBody))))))

private def bNumericStorePortWidthInRing : RWB (numericStorePortWidthForm :: ringCtx) :=
  bTrans noShadowSeq_ringCtx
    (bAddCongL noShadowSeq_ringCtx (binTerm 2) (bBinAdd noShadowSeq_ringCtx hasRing_self 1380966 800))
    (bBinAdd noShadowSeq_ringCtx hasRing_self 1381766 2)

def bNumericStoreCutBudgetAndWidthInRing : RWB (numericStoreCutBudgetAndWidthForm :: ringCtx) :=
  bAndIntro rfl rfl noShadowSeq_ringCtx bNumericStoreCutBudgetInRing bNumericStorePortWidthInRing

theorem bNumericStoreCutBudgetAndWidthInRing_bound_lt :
    bNumericStoreCutBudgetAndWidthInRing.bound < 2 ^ 22 := by decide

/-! ## Part 6: Master Conjoined `CertRW` / `RWProof`, Concrete `rwLen`, & `Nat` Extraction -/

/-- Single closed NNF sentence conjoining ALL 10 R2 Seed-Joining, Wild-Fourier, Signed-Pixel,
    and Numeric-Store arithmetic theorems (`4c3cd63f` + `18cd31ca`). -/
def r2SeedJoiningWildFourierFullForm : NNFForm :=
  .and retainedSquaredFourierGapForm
    (.and squareMonoNormSqForm
      (.and brahmaguptaNormSqForm
        (.and wildCosetArchimedeanForm
          (.and digitEqLtExclusiveForm
            (.and digitLtAsymForm
              (.and boundedDigitTable25Form
                (.and signedCropGapShiftScaleForm
                  (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm))))))))

/-- Exact `100%` binder-shadowing certificate: `noShadowingNNF [] [] = true` by `rfl`. -/
theorem r2SeedJoiningWildFourierFull_noShadowing :
    noShadowingNNF [] [] r2SeedJoiningWildFourierFullForm = true := rfl

/-- All 10 theorems conjoined inside the shared `ringCtx` (zero semiring-law duplication). -/
def bR2SeedJoiningWildFourierInRing : RWB (r2SeedJoiningWildFourierFullForm :: ringCtx) :=
  bAndIntro rfl rfl noShadowSeq_ringCtx bRetainedSquaredFourierGapInRing
    (bAndIntro rfl rfl noShadowSeq_ringCtx bSquareMonoNormSqInRing
      (bAndIntro rfl rfl noShadowSeq_ringCtx bBrahmaguptaNormSqInRing
        (bAndIntro rfl rfl noShadowSeq_ringCtx bWildCosetArchimedeanInRing
          (bAndIntro rfl rfl noShadowSeq_ringCtx bDigitEqLtExclusiveInRing
            (bAndIntro rfl rfl noShadowSeq_ringCtx bDigitLtAsymInRing
              (bAndIntro rfl rfl noShadowSeq_ringCtx bBoundedDigitTable25InRing
                (bAndIntro rfl rfl noShadowSeq_ringCtx bSignedCropGapShiftScaleInRing
                  (bAndIntro rfl rfl noShadowSeq_ringCtx bActualPixelFlagCoherenceInRing
                    bNumericStoreCutBudgetAndWidthInRing))))))))

/-- Explicit concrete `rwLen` bound inside `ringCtx`: `< 14,000,000`. -/
theorem bR2SeedJoiningWildFourierInRing_bound_lt :
    bR2SeedJoiningWildFourierInRing.bound < 14000000 := by
  have h1 := bRetainedSquaredFourierGapInRing_bound_lt
  have h2 := bSquareMonoNormSqInRing_bound_lt
  have h3 := bBrahmaguptaNormSqInRing_bound_lt
  have h4 := bWildCosetArchimedeanInRing_bound_lt
  have h5 := bDigitEqLtExclusiveInRing_bound_lt
  have h6 := bDigitLtAsymInRing_bound_lt
  have h7 := bBoundedDigitTable25InRing_bound_lt
  have h8 := bSignedCropGapShiftScaleInRing_bound_lt
  have h9 := bActualPixelFlagCoherenceInRing_bound_lt
  have h10 := bNumericStoreCutBudgetAndWidthInRing_bound_lt
  dsimp only [bR2SeedJoiningWildFourierInRing, bAndIntro]
  have hsw : seqWidth ringCtx < 3000 := by decide
  have hl : nnfLen r2SeedJoiningWildFourierFullForm < 3000 := by decide
  have hs1 : seqWidth (r2SeedJoiningWildFourierFullForm :: ringCtx) < 6000 := by decide
  dsimp only [r2SeedJoiningWildFourierFullForm] at hl hs1
  have hs2 : seqWidth (
      .and squareMonoNormSqForm
        (.and brahmaguptaNormSqForm
          (.and wildCosetArchimedeanForm
            (.and digitEqLtExclusiveForm
              (.and digitLtAsymForm
                (.and boundedDigitTable25Form
                  (.and signedCropGapShiftScaleForm
                    (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm))))))) :: ringCtx) < 6000 := by decide
  have hs3 : seqWidth (
      .and brahmaguptaNormSqForm
        (.and wildCosetArchimedeanForm
          (.and digitEqLtExclusiveForm
            (.and digitLtAsymForm
              (.and boundedDigitTable25Form
                (.and signedCropGapShiftScaleForm
                  (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm)))))) :: ringCtx) < 6000 := by decide
  have hs4 : seqWidth (
      .and wildCosetArchimedeanForm
        (.and digitEqLtExclusiveForm
          (.and digitLtAsymForm
            (.and boundedDigitTable25Form
              (.and signedCropGapShiftScaleForm
                (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm))))) :: ringCtx) < 6000 := by decide
  have hs5 : seqWidth (
      .and digitEqLtExclusiveForm
        (.and digitLtAsymForm
          (.and boundedDigitTable25Form
            (.and signedCropGapShiftScaleForm
              (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm)))) :: ringCtx) < 6000 := by decide
  have hs6 : seqWidth (
      .and digitLtAsymForm
        (.and boundedDigitTable25Form
          (.and signedCropGapShiftScaleForm
            (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm))) :: ringCtx) < 6000 := by decide
  have hs7 : seqWidth (
      .and boundedDigitTable25Form
        (.and signedCropGapShiftScaleForm
          (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm)) :: ringCtx) < 6000 := by decide
  have hs8 : seqWidth (
      .and signedCropGapShiftScaleForm
        (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm) :: ringCtx) < 6000 := by decide
  have hs9 : seqWidth (
      .and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm :: ringCtx) < 6000 := by decide
  have hn2 : nnfLen (
      .and squareMonoNormSqForm
        (.and brahmaguptaNormSqForm
          (.and wildCosetArchimedeanForm
            (.and digitEqLtExclusiveForm
              (.and digitLtAsymForm
                (.and boundedDigitTable25Form
                  (.and signedCropGapShiftScaleForm
                    (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm)))))))) < 3000 := by decide
  have hn3 : nnfLen (
      .and brahmaguptaNormSqForm
        (.and wildCosetArchimedeanForm
          (.and digitEqLtExclusiveForm
            (.and digitLtAsymForm
              (.and boundedDigitTable25Form
                (.and signedCropGapShiftScaleForm
                  (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm))))))) < 3000 := by decide
  have hn4 : nnfLen (
      .and wildCosetArchimedeanForm
        (.and digitEqLtExclusiveForm
          (.and digitLtAsymForm
            (.and boundedDigitTable25Form
              (.and signedCropGapShiftScaleForm
                (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm)))))) < 3000 := by decide
  have hn5 : nnfLen (
      .and digitEqLtExclusiveForm
        (.and digitLtAsymForm
          (.and boundedDigitTable25Form
            (.and signedCropGapShiftScaleForm
              (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm))))) < 3000 := by decide
  have hn6 : nnfLen (
      .and digitLtAsymForm
        (.and boundedDigitTable25Form
          (.and signedCropGapShiftScaleForm
            (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm)))) < 3000 := by decide
  have hn7 : nnfLen (
      .and boundedDigitTable25Form
        (.and signedCropGapShiftScaleForm
          (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm))) < 3000 := by decide
  have hn8 : nnfLen (
      .and signedCropGapShiftScaleForm
        (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm)) < 3000 := by decide
  have hn9 : nnfLen (.and actualPixelFlagCoherenceForm numericStoreCutBudgetAndWidthForm) < 3000 := by decide
  omega

/-- **Master Literal `checkDomain`-Certified `TargetCalculus.RWProof` Term** discharging
    `ringCtx` ONCE and proving ALL 10 R2 Seed-Joining, Wild-Fourier, Signed-Pixel, &
    Numeric-Store theorems! -/
def certR2SeedJoiningWildFourierFull : CertRW [r2SeedJoiningWildFourierFullForm] :=
  certDischargeRingCtx r2SeedJoiningWildFourierFull_noShadowing bR2SeedJoiningWildFourierInRing.cert

/-- Exact `checkDomain` witness for `certR2SeedJoiningWildFourierFull`. -/
theorem certR2SeedJoiningWildFourierFull_checkDomain :
    checkDomain certR2SeedJoiningWildFourierFull.1 :=
  certR2SeedJoiningWildFourierFull.2

/-- **Proved Explicit Concrete `rwLen` Upper Bound:** `< 2 ^ 25` (`33,554,432`, strictly `< 2 ^ 26`)! -/
theorem certR2SeedJoiningWildFourierFull_rwLen_lt_2pow25 :
    rwLen certR2SeedJoiningWildFourierFull.1 < 2 ^ 25 := by
  have hDis := certDischargeRingCtx_rwLen_le r2SeedJoiningWildFourierFull_noShadowing
    bR2SeedJoiningWildFourierInRing.cert
  have hIn := Nat.lt_of_le_of_lt bR2SeedJoiningWildFourierInRing.hle
    bR2SeedJoiningWildFourierInRing_bound_lt
  have hLen : nnfLen r2SeedJoiningWildFourierFullForm < 3000 := by decide
  change rwLen (certDischargeRingCtx r2SeedJoiningWildFourierFull_noShadowing
    bR2SeedJoiningWildFourierInRing.cert).1 < 2 ^ 25
  omega

/-- Explicit corollary: `rwLen < 2 ^ 26` and `< 2 ^ 40` (astronomically `< tower 5`). -/
theorem certR2SeedJoiningWildFourierFull_rwLen_lt_2pow40 :
    rwLen certR2SeedJoiningWildFourierFull.1 < 2 ^ 40 :=
  Nat.lt_trans certR2SeedJoiningWildFourierFull_rwLen_lt_2pow25 (by decide)

/-- Standard-model soundness of `certR2SeedJoiningWildFourierFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certR2SeedJoiningWildFourierFull_sound (env : Env) :
    holdsNNF env r2SeedJoiningWildFourierFullForm := by
  have h := rwProof_sound_sequent certR2SeedJoiningWildFourierFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Extract ALL 10 standard `Nat` R2 Seed-Joining, Wild-Fourier, Signed-Pixel, and Numeric-Store
    theorems directly from the single kernel-verified `TargetCalculus.RWProof` term
    `certR2SeedJoiningWildFourierFull`! -/
theorem certR2SeedJoiningWildFourierFull_extract_nat (env : Env) :
    (∀ a b D : Nat, 27 * D ≤ a → 729 * (D * D) ≤ a * a + b * b) ∧
    (∀ r a b : Nat, r ≤ a → r * r ≤ a * a + b * b) ∧
    (∀ a b c d k : Nat, a * d + k = b * c →
      (a * a + b * b) * (c * c + d * d) = (a * c + b * d) * (a * c + b * d) + k * k) ∧
    (∀ M m : Nat, 1 ≤ m → ¬((M + 1) * m ≤ M)) ∧
    (∀ a b : Nat, a = b → ¬(a < b) ∧ ¬(b < a)) ∧
    (∀ a b : Nat, a < b → ¬(b < a)) ∧
    (∀ a b : Nat, a < 5 → b < 5 → 5 * a + b < 25) ∧
    (∀ a b c s : Nat, b + 1 = a → (b + c) + 1 = a + c ∧ s * b + s = s * a) ∧
    (∀ a b f : Nat, (a = b ∨ f = 1) → (a ≠ b ∨ f = 0) → (f = 0 → a = b) ∧ (f = 1 → a ≠ b)) ∧
    ((∀ a b f cA cB cF cap : Nat, a ≤ cA → b ≤ cB → f ≤ cF → (cA + cB) + cF ≤ cap → (a + b) + f ≤ cap) ∧
     ((1380966 + 800) + 2 = 1381768)) := by
  have h := certR2SeedJoiningWildFourierFull_sound env
  simp only [r2SeedJoiningWildFourierFullForm,
    retainedSquaredFourierGapForm, squareMonoNormSqForm, brahmaguptaNormSqForm,
    wildCosetArchimedeanForm, digitEqLtExclusiveForm, digitLtAsymForm,
    boundedDigitTable25Form, signedCropGapShiftScaleForm, actualPixelFlagCoherenceForm,
    numericStoreCutBudgetAndWidthForm, numericStoreCutBudgetForm,
    holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum, ↓reduceIte,
    show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide,
    show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 6 by decide,
    show (0 : Nat) ≠ 10 by decide, show (0 : Nat) ≠ 11 by decide, show (0 : Nat) ≠ 12 by decide,
    show (0 : Nat) ≠ 14 by decide,
    show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 4 by decide,
    show (1 : Nat) ≠ 5 by decide, show (1 : Nat) ≠ 6 by decide,
    show (1 : Nat) ≠ 10 by decide, show (1 : Nat) ≠ 11 by decide, show (1 : Nat) ≠ 12 by decide,
    show (1 : Nat) ≠ 14 by decide,
    show (2 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 5 by decide,
    show (2 : Nat) ≠ 6 by decide,
    show (2 : Nat) ≠ 10 by decide, show (2 : Nat) ≠ 11 by decide, show (2 : Nat) ≠ 12 by decide,
    show (2 : Nat) ≠ 14 by decide,
    show (3 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 5 by decide, show (3 : Nat) ≠ 6 by decide,
    show (3 : Nat) ≠ 10 by decide, show (3 : Nat) ≠ 13 by decide,
    show (4 : Nat) ≠ 5 by decide, show (4 : Nat) ≠ 6 by decide,
    show (4 : Nat) ≠ 11 by decide, show (4 : Nat) ≠ 13 by decide,
    show (5 : Nat) ≠ 6 by decide,
    show (5 : Nat) ≠ 12 by decide, show (5 : Nat) ≠ 13 by decide,
    show (6 : Nat) ≠ 13 by decide, show (6 : Nat) ≠ 14 by decide] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ⟨h10a, h10b⟩⟩
  have h10b' : (1380966 + 800) + 2 = 1381768 := by
    change evalTerm env.1 (.add (.add (binTerm 1380966) (binTerm 800)) (binTerm 2)) =
      evalTerm env.1 (binTerm 1381768) at h10b
    rw [evalTerm, evalTerm, evalTerm_binTerm, evalTerm_binTerm, evalTerm_binTerm, evalTerm_binTerm] at h10b
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, h10b'⟩⟩
  · -- 1. Retained squared Fourier gap
    intro a b D hle
    rcases h1 a b D with hno | ⟨w, hw⟩
    · exact False.elim (hno (a - 27 * D) (by omega))
    · omega
  · -- 2. Square mono & norm-square
    intro r a b hle
    rcases h2 r a b with hno | ⟨w, hw⟩
    · exact False.elim (hno (a - r) (by omega))
    · omega
  · -- 3. Brahmagupta-Fibonacci norm-square identity
    intro a b c d k hk
    rcases h3 a b c d k with hne | heq
    · exact False.elim (hne hk)
    · exact heq
  · -- 4. Wild coset Archimedean zero-mass exclusion
    intro M m hm hle
    rcases h4 M m with hno1 | hno2
    · exact hno1 (m - 1) (by omega)
    · exact hno2 (M - (M + 1) * m) (by omega)
  · -- 5. Digit equality vs strict order exclusivity
    intro a b hab
    rcases h5 a b with hne | ⟨hL, hR⟩
    · exact False.elim (hne hab)
    · exact ⟨fun hlt => hL (b - a - 1) (by omega), fun hlt => hR (a - b - 1) (by omega)⟩
  · -- 6. Strict order asymmetry
    intro a b hab hba
    rcases h6 a b with hno1 | hno2
    · exact hno1 (b - a - 1) (by omega)
    · exact hno2 (a - b - 1) (by omega)
  · -- 7. 5x5 = 25 bounded digit table packing
    intro a b ha hb
    rcases h7 a b with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (5 - a - 1) (by omega))
    · exact False.elim (hno2 (5 - b - 1) (by omega))
    · omega
  · -- 8. Signed crop gap shift & scale invariance
    intro a b c s hgap
    rcases h8 a b c s with hne | hok
    · exact False.elim (hne hgap)
    · exact hok
  · -- 9. Actual pixel flag bi-implication coherence
    intro a b f h1f h2f
    rcases h9 a b f with ⟨hna, hn1⟩ | ⟨ha, hn0⟩ | ⟨hg1, hg2⟩
    · rcases h1f with hab | hf1
      · exact False.elim (hna hab)
      · exact False.elim (hn1 hf1)
    · rcases h2f with hnab | hf0
      · exact False.elim (hnab ha)
      · exact False.elim (hn0 hf0)
    · refine ⟨fun hf0 => ?_, fun hf1 => ?_⟩
      · rcases hg1 with hnf0 | hab
        · exact False.elim (hnf0 hf0)
        · exact hab
      · rcases hg2 with hnf1 | hnab
        · exact False.elim (hnf1 hf1)
        · exact hnab
  · -- 10a. Numeric store monotonic 3-part cut-budget composition
    intro a b f cA cB cF cap ha hb hf hcap
    rcases h10a a b f cA cB cF cap with hno1 | hno2 | hno3 | hno4 | ⟨w, hw⟩
    · exact False.elim (hno1 (cA - a) (by omega))
    · exact False.elim (hno2 (cB - b) (by omega))
    · exact False.elim (hno3 (cF - f) (by omega))
    · exact False.elim (hno4 (cap - ((cA + cB) + cF)) (by omega))
    · omega

end ProtocolC.CompiledR2SeedJoiningWildFourierRW
