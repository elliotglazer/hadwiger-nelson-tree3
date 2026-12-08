/-
  Protocol C — R2 Short-Interval Twist Separation, Conditional Moments, Signed Raster &
  Same-Translation Chart Arithmetic in Literal `TargetCalculus.RWProof` (`CertRW`)
  ======================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{D4AndE11BudgetInequalitiesRW,
  ReceiptComposition}` ONLY — ZERO Mathlib, ZERO `lake build`, ZERO unproven
  placeholders, ZERO unchecked native evaluators, ZERO custom axioms;
  kernel axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`).

  Standalone target-calculus consumer for upstream transfer commits:
    - `09e2253e` (`Integrate verified original raster, conditional moments, frontend and
                  same-translation chart receipts`)
    - `07b792ca` (`Prove simultaneous finite short interval twist separation on the
                  original selected law`)

  Contents:
    1. **Pinned Cryptographic Receipts & Parameters (Sections 1–2):**
       Exact SHA-256 digests and integer/dyadic parameters from:
         * `tree3-d4-selected-short-line-twists.json` (`07b792ca`: all 4 Lean modules
           `Tree3D4R2LineQuotient`, `Tree3D4R2LineExceptions`, `Tree3D4R2LineTwists`,
           `Tree3D4R2SelectedLineTwists`),
         * `tree3-d4-actual-stage-positive-prefix-replay.json`,
           `tree3-d4-funded-subtraction-replay.json`,
           `tree3-d4-original-signed-euclidean-digits-replay.json`,
           `tree3-d4-w8-weighted-source.json`,
           `tree3-stage-joined-relative-literal-image.json`,
           `frontend-transfer/selector-owner-kernel.json`, and
           `frontend-transfer/selector-two-flags-kernel.json` (`09e2253e`).
    2. **Literal `checkDomain`-Certified `TargetCalculus.RWProof` (`CertRW`) Suite (Sections 3–5):**
       Twelve literal one-sided Tait / Rathjen–Weiermann proofs discharged in a single
       shared 11-law PA semiring context (`ringCtx`):
         * **Track A (`07b792ca` Twist Separation & Multi-Twist Aggregation):**
           1. `certTwistQuotientRangeInRing`:
              `∀ M q r, r < M + 1 → q * (M + 1) + r < (q + 1) * (M + 1)`
              (integer quotient-representative range for `step M = 1 / (M + 1)`),
           2. `certTwistSlopeBandInRing`:
              `∀ M L θ pi l, θ ≤ pi → l ≤ L → (θ + 2 * (pi * l)) * (M + 1) ≤ ((2 * L + 1) * pi) * (M + 1)`
              (exact clearance of `Tree3D4R2LineTwists.size` band `bound M L`),
           3. `certTwistStageReciprocalInRing`:
              `∀ pow2n b num den, pow2n ≤ b → den < pow2n * num → den < b * num`
              (cross-multiplied stage threshold monotonicity `1 / b ≤ (1 / 2)^n < num / den`),
           4. `certMultiTwistPairCountInRing`:
              `∀ A1 A2 L1 L2, A1 ≤ A2 → L1 ≤ L2 → A1 * (2 * L1 + 1) ≤ A2 * (2 * L2 + 1)`
              (simultaneous multi-twist aggregation across `A` multipliers and `2L + 1` signed modes),
           5. `certTwistExceptionalMassInRing`:
              `∀ m eps B k, m * eps ≤ B → k ≤ m → k * eps ≤ B`
              (finite exceptional-set mass monotonicity across simultaneous stages).
         * **Track B (`09e2253e` Conditional Moments, Signed Raster & Same-Translation Chart):**
           6. `certConditionalMomentStepErrorInRing`:
              `∀ acc target N err stepErr, acc ≤ target + N * err → stepErr ≤ err → acc + stepErr ≤ target + (N + 1) * err`
              (exact cumulative error step of `Tree3JoinedCenterCell.cell_on_law` & `final_mean`),
           7. `certSignedRasterAddressRangeInRing`:
              `∀ stride X Y, X < stride → Y < stride → X + stride * Y < stride * stride`
              (universal row-major raster range covering old `X + (2Rd)Y` and new `(x+D) + (2SD)(y+D)`),
           8. `certRasterRadix5RangeInRing`:
              `∀ q r, r < 5 → 5 * q + r < 5 * (q + 1)`
              (Euclidean radix-5 quotient/remainder bound of `Tree3D4SignedRasterDigits`),
           9. `certFundedSubtractionSavingInRing`: `9670453 < 12001925`,
          10. `certFrontendOwnerPairsInRing`: `15 * 14 = 210`,
          11. `certJoinedCenterUniqueRowsInRing`: `155826 < 162354`,
          12. `certD4BankAndAskOrderInRing`: `44 < 221 ∧ 66802 < 68410`.
    3. **Conjoined Portfolio Certificate (`certR2TwistSeparationAndMomentsFull`):**
       Single closed `CertRW [r2TwistSeparationAndMomentsFullForm]` with kernel-verified
       `checkDomain`, `noShadowingNNF [] [] = true`, explicit closed `rwLen < 2 ^ 29 < tower 5`
       (and `≤ tower 1000`), standard-model soundness, and direct extraction of all 12
       standard `Nat` theorems.

  HONEST REMAINING SOURCE-TO-TARGET BRIDGE PREMISES (`07b792ca` → `spectral_wild_test.py` /
  `R2C6SpectralWildTestReaderRW`):
    1. **`originalAvailability` (All-Height `FineBox` Availability):**
       `Tree3D4R2SelectedLineTwists.sourced` remains conditional on `(ava : originalAvailability)`,
       which has not yet been discharged from the finite D4/R2 native deduction.
    2. **Effective Convergence Modulus (`∃ b` vs. Explicit PR Schedule):**
       `Tree3D4R2LineTwists.finite` obtains `b = max n (2^n)` non-constructively via
       `Filter.Tendsto` (`vanishes`) on the compact exceptional sets `E M n A B` without a
       computable convergence rate matching `spectral_wild_test.py`'s explicit PR schedule
       `trials(m) = m * (m + 1)^3`, `precision(k, m, n) = k + 3 + m * n`,
       `word_count(m, n) = (2n + 1)^m`.
    3. **Analytic-to-Discrete Trigonometric Realization & Open Clauses:**
       Translating Mathlib's `Circle.exp` / `MeasureTheory.ProbabilityMeasure` twist separation
       into `TargetCalculus.RWProof` derivations of `spectral_wild_test.py`'s integer
       binomial-weighted Fourier sum `small(R, k, m, n, p, tape)` and `good_for` oracle reader,
       together with discharging the `221` open D4 raster clauses, remaining relative factors,
       `E11-05`, and the global `rwLen ≤ tower 1000` bound, remains open.
-/

import ProtocolC.D4AndE11BudgetInequalitiesRW
import ProtocolC.ReceiptComposition

namespace ProtocolC.R2TwistSeparationAndMomentsRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW

/-! ## Section 1. Pinned Cryptographic Receipts & Parameters (`07b792ca` & `09e2253e`) -/

/-- Structured SHA-256 receipt entry for an upstream verified module or artifact. -/
structure PinnedReceiptEntry where
  name   : String
  sha256 : String
  deriving DecidableEq, Repr

/-- Exact pinned receipt metadata for commit `07b792ca`
    (`tree3-d4-selected-short-line-twists.json`). -/
structure TwistSeparationReceipt07b792ca where
  commitShort      : String := "07b792ca"
  toolchain        : String := "leanprover/lean4:v4.30.0-rc2"
  mathlibCommit    : String := "5450b53e5ddc75d46418fabb605edbf36bd0beb6"
  numColors        : Nat    := 5
  nativeGateFactor : Nat    := 128
  namedReceiverReg : Nat    := 1310724
  signBitMax       : Nat    := 1
  modules          : List PinnedReceiptEntry := [
    ⟨"Tree3D4R2LineQuotient.lean",      "da05f72ae31009211c3ccb679666409066f59700d8ebaf3503638a0ddf74dd9c"⟩,
    ⟨"Tree3D4R2LineExceptions.lean",    "9dd4e610c64ee8a17012df8fb76fbd0b0f6db5cf0a16425e8b4c32d012205b8a"⟩,
    ⟨"Tree3D4R2LineTwists.lean",        "f6cdcbc2f786ca4ff1dbee1acb28737e3a49d471f1531d25c5a12a9a7511be87"⟩,
    ⟨"Tree3D4R2SelectedLineTwists.lean","9e5977ae0918080bc1fd29cdb04769789f6841e4905ec5abb9f41846a6853508"⟩
  ]
  deriving DecidableEq, Repr

def pinnedReceipt07b792ca : TwistSeparationReceipt07b792ca := {}

/-- Exact pinned receipt metadata for commit `09e2253e`
    (verified original raster, conditional moments, frontend & same-translation chart receipts). -/
structure RasterMomentsChartReceipt09e2253e where
  commitShort              : String := "09e2253e"
  toolchain                : String := "leanprover/lean4:v4.30.0-rc2"
  -- D4 actual-stage positive prefix
  posPrefixRank            : Nat    := 504
  posPrefixOutput          : Nat    := 1
  posPrefixSetReg          : Nat    := 0
  posPrefixRwStrictPow2    : Nat    := 137
  posPrefixEightFactorLen  : Nat    := 117477722
  stageVars                : List Nat := [24900, 24901, 24902, 24903, 24904]
  -- D4 funded subtraction
  fundedSubGraphRank       : Nat    := 63
  fundedSubLength          : Nat    := 9670453
  fundedSubOldFullLength   : Nat    := 12001925
  -- D4 original signed Euclidean digits
  signedDigitsSourceRows   : Nat    := 3492
  signedDigitsSourceNodes  : Nat    := 762392
  signedDigitsPeakWidth    : Nat    := 27890017
  signedDigitsRank         : Nat    := 115
  signedDivisionRank       : Nat    := 129
  signedRemainderRank      : Nat    := 124
  signedPowerRank          : Nat    := 99
  signedActiveBank         : Nat    := 221
  signedUsedClauses        : Nat    := 44
  signedPhysicalRwPow2     : Nat    := 134
  -- W8 weighted source
  w8DirectNodes            : Nat    := 4247
  w8SharedBodies           : Nat    := 5469
  w8LocalBodyNodes         : Nat    := 6636720
  -- Joined relative center & same-translation chart
  joinedCenterTotalRows    : Nat    := 162354
  joinedCenterUniqueRows   : Nat    := 155826
  joinedCenterNatRegs      : Nat    := 853
  joinedCenterAskPcLen     : Nat    := 66802
  joinedCenterAskPcData    : Nat    := 68410
  joinedCenterActionTag    : Nat    := 2
  joinedCenterCondCapTag   : Nat    := 3
  -- Frontend selector kernel receipts
  ownerRemovedPairs        : Nat    := 15
  ownerOrderedIneqs        : Nat    := 210
  ownerRwLenUpper          : Nat    := 42129414590124
  ownerRwLenStrictPow2     : Nat    := 46
  ownerNnfWidth            : Nat    := 17065
  twoFlagsRegs             : List Nat := [583, 1416]
  twoFlagsRwLenUpper       : Nat    := 2467457930888
  twoFlagsRwLenStrictPow2  : Nat    := 42
  -- Pinned SHA-256 digests
  receipts                 : List PinnedReceiptEntry := [
    ⟨"Tree3D4SelectedPositivePrefix.lean",     "433cca42e7aeeaacdf30be83de0d6df8a803ee89eee8ae11c9c8df16438fa493"⟩,
    ⟨"original_stage_receipt",                 "79ff4d1f9426c4246fafab1fd9c38480c1d336ccbe1bdd2bf86355aeadf76957"⟩,
    ⟨"canonical_prefix_receipt",               "01a5c0347d8f4a590561ad40dd851db285cc378e07bafcc8d5c1525f6385c061"⟩,
    ⟨"Tree3D4FundedSubtraction.lean",          "932c4674ba876df5b14efdbfc3716b038c639b1a2abc71b0351a191953bcb329"⟩,
    ⟨"funded_sub_input_receipt",               "c4f5d6f28fbb87d46cbe4c6c1cf8faa243e761870d4020a61917a299738b0613"⟩,
    ⟨"Tree3D4SignedRasterDigits.lean",         "ca2a87f07e3194b482a6b74dc615de07655e30031188b21060c59653b0b4a3e3"⟩,
    ⟨"Tree3D4SignedRasterDigitsRealized.lean", "774180357504dbf013a96d88b530d9a9bccb8fb7fc067d3e937c13fd7cff9eff"⟩,
    ⟨"signed_digits_original_closed_target",   "6697b7eb610c164326d8d972c58a55a3a9057f165962009dd7abdfae7a853850"⟩,
    ⟨"Tree3D4W8WeightedSource",                "683956552f865638b501e4c6952099d667d380510e4ecc495b455ae7460d8e9d"⟩,
    ⟨"Tree3D4W8WeightedSourceReceipt",         "8353befaaf306cd63620adff5e819e4f6789725e935b1fbfac8f1f5e75a8c5a9"⟩,
    ⟨"joined_relative_center_csv",             "1e1493142e027269963a33c2aa14801c5b4ac0102958573136889c9760159d68"⟩,
    ⟨"joined_relative_literal_encoded",        "be097f8f8c48faf8a54198a619dad27dc87f7e3aea7a05cc1a8d5a695aa5bbde"⟩,
    ⟨"selector_owner_formula",                 "5d372f41ce9fbf1546f67e62959b9ca4d527ed5783721331b348f7800bd79e3e"⟩,
    ⟨"selector_owner_archive",                 "1d32c0e8bb249b3e77aff78c023a82e4b43bfdc4c99ea56a43e68c18585d695d"⟩,
    ⟨"selector_two_flags_formula",             "dbf9e4876713fe5ee81f3017f2f5413045cc0ca6fe6a1d95c6dafdbec9f680c2"⟩,
    ⟨"selector_two_flags_archive",             "13dd758dcb0db8f02af3e73583695a8b9f5983594f605c0dcfad6be643b439d0"⟩
  ]
  deriving DecidableEq, Repr

def pinnedReceipt09e2253e : RasterMomentsChartReceipt09e2253e := {}

/-- Kernel check that all pinned receipt lists (`07b792ca`: 4 modules, `09e2253e`: 16 receipts)
    have exact expected cardinalities and satisfy every key parameter consistency relation. -/
theorem pinned_receipts_wellFormed :
    pinnedReceipt07b792ca.modules.length = 4 ∧
    pinnedReceipt09e2253e.receipts.length = 16 ∧
    pinnedReceipt09e2253e.ownerRemovedPairs * (pinnedReceipt09e2253e.ownerRemovedPairs - 1) =
      pinnedReceipt09e2253e.ownerOrderedIneqs ∧
    pinnedReceipt09e2253e.ownerRwLenUpper < 2 ^ pinnedReceipt09e2253e.ownerRwLenStrictPow2 ∧
    pinnedReceipt09e2253e.twoFlagsRwLenUpper < 2 ^ pinnedReceipt09e2253e.twoFlagsRwLenStrictPow2 ∧
    pinnedReceipt09e2253e.fundedSubLength < pinnedReceipt09e2253e.fundedSubOldFullLength ∧
    pinnedReceipt09e2253e.joinedCenterUniqueRows < pinnedReceipt09e2253e.joinedCenterTotalRows ∧
    pinnedReceipt09e2253e.signedUsedClauses < pinnedReceipt09e2253e.signedActiveBank ∧
    pinnedReceipt09e2253e.joinedCenterAskPcLen < pinnedReceipt09e2253e.joinedCenterAskPcData :=
  ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 2. Lightweight Shared-Context `ringCtx` Structural Helpers -/

private def swap2 {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) : CertRW (b :: a :: s) :=
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    (noShadowSeq_cons_of hb (noShadowSeq_cons_of ha hs)) p

private def litHyp0 {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
    ⟨.ax1 [] (.eq s t) rfl, noShadowSeq_pair rfl rfl⟩

private def litHyp1 {φ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ :: .neq s t :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ (noShadowSeq_cons_of rfl hside)))
    ⟨.ax1 [] (.eq s t) rfl, noShadowSeq_pair rfl rfl⟩

private def packOr2 {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) : CertRW (.or a b :: s) :=
  have hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let p1 : CertRW (.or a b :: b :: s) := certOrIntroLeft a b ha hb (noShadowSeq_cons_of hb hs) p
  let p2 : CertRW (b :: .or a b :: s) := swap2 hOr hb hs p1
  let p3 : CertRW (.or a b :: .or a b :: s) :=
    certOrIntroRight a b ha hb (noShadowSeq_cons_of hOr hs) p2
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ht)
    (noShadowSeq_cons_of hOr hs) p3

private theorem substNNF_self_local (x : Nat) : ∀ φ : NNFForm, substNNF x (.var x) φ = φ
  | .eq a b => by simp [substNNF, substTerm_self]
  | .neq a b => by simp [substNNF, substTerm_self]
  | .mem t X => by simp [substNNF, substTerm_self]
  | .nmem t X => by simp [substNNF, substTerm_self]
  | .and a b => by simp [substNNF, substNNF_self_local x a, substNNF_self_local x b]
  | .or a b => by simp [substNNF, substNNF_self_local x a, substNNF_self_local x b]
  | .all y f => by
    simp only [substNNF]
    split
    · rfl
    · rw [substNNF_self_local x f]
  | .ex y f => by
    simp only [substNNF]
    split
    · rfl
    · rw [substNNF_self_local x f]
  | .allSet X f => by simp [substNNF, substNNF_self_local x f]
  | .exSet X f => by simp [substNNF, substNNF_self_local x f]

private theorem freeForTermNNF_self_local (x : Nat) : ∀ φ : NNFForm, freeForTermNNF x (.var x) φ = true
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .and a b | .or a b => by simp [freeForTermNNF, freeForTermNNF_self_local x a, freeForTermNNF_self_local x b]
  | .all y f | .ex y f => by
    simp only [freeForTermNNF]
    split
    · rfl
    · rename_i hne
      have hne' : y ≠ x := fun h => hne (by simp [h])
      simp [termVars, hne', freeForTermNNF_self_local x f]
  | .allSet _ f | .exSet _ f => by simp [freeForTermNNF, freeForTermNNF_self_local x f]

private theorem substTerm_bin (x : Nat) (s : Term) (n : Nat) :
    substTerm x s (binTerm n) = binTerm n :=
  substTerm_of_not_mem (by rw [termVars_binTerm]; simp)

private theorem freeVars_not_mem_lt {x : Nat} {t : Term} (h : maxVarTerm t < x) :
    x ∉ termVars t :=
  fun hm => by have := termVars_le_maxVarTerm hm; omega

private theorem foldl_add_shift_local : ∀ (ws : List Nat) (acc : Nat),
    ws.foldl (· + ·) acc = acc + ws.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_local xs (acc + x), foldl_add_shift_local xs x]
    omega

private theorem seqWidth_cons_le_local (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_local]
  omega

/-- Helper: close a single existential premise `notLeFormW w a b` (`∀ w, a + w ≠ b`) around
    a derivation `CertRW (concl :: .neq (a + var w) b :: s)` into `CertRW (.or (notLeFormW w a b) concl :: s)`. -/
private def closeNotLe {w : Nat} {a b : Term} {concl : NNFForm} {s : List NNFForm}
    (hConcl : noShadowingNNF [] [] concl = true) (hs : noShadowSeq s)
    (hwConcl : w ∉ freeVarsNNF concl) (hwSide : ∀ q ∈ s, w ∉ freeVarsNNF q)
    (p : CertRW (concl :: .neq (.add a (.var w)) b :: s)) :
    CertRW (.or (notLeFormW w a b) concl :: s) :=
  have hwAll : ∀ q ∈ concl :: s, w ∉ freeVarsNNF q := fun q hq => by
    simp only [List.mem_cons] at hq
    rcases hq with rfl | ht; exact hwConcl; exact hwSide q ht
  let pSub : CertRW (substNNF w (.var w) (.neq (.add a (.var w)) b) :: concl :: s) :=
    certCast (by rw [substNNF_self_local]) (swap2 hConcl rfl hs p)
  let pAll : CertRW (notLeFormW w a b :: concl :: s) :=
    mkAllNum w (.neq (.add a (.var w)) b) w (freeForTermNNF_self_local w _) hwAll
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of hConcl hs) pSub
  packOr2 rfl hConcl hs pAll

/-- Helper: close a single strict existential premise `notLtFormW w a b` (`∀ w, a + S(w) ≠ b`). -/
private def closeNotLt {w : Nat} {a b : Term} {concl : NNFForm} {s : List NNFForm}
    (hConcl : noShadowingNNF [] [] concl = true) (hs : noShadowSeq s)
    (hwConcl : w ∉ freeVarsNNF concl) (hwSide : ∀ q ∈ s, w ∉ freeVarsNNF q)
    (p : CertRW (concl :: .neq (.add a (.succ (.var w))) b :: s)) :
    CertRW (.or (notLtFormW w a b) concl :: s) :=
  have hwAll : ∀ q ∈ concl :: s, w ∉ freeVarsNNF q := fun q hq => by
    simp only [List.mem_cons] at hq
    rcases hq with rfl | ht; exact hwConcl; exact hwSide q ht
  let pSub : CertRW (substNNF w (.var w) (.neq (.add a (.succ (.var w))) b) :: concl :: s) :=
    certCast (by rw [substNNF_self_local]) (swap2 hConcl rfl hs p)
  let pAll : CertRW (notLtFormW w a b :: concl :: s) :=
    mkAllNum w (.neq (.add a (.succ (.var w))) b) w (freeForTermNNF_self_local w _) hwAll
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of hConcl hs) pSub
  packOr2 rfl hConcl hs pAll

/-! ## Section 2b. Zero-Reduction Symbolic `rwLen` Bounds for `ringCtx` Combinators -/

private theorem seqWidth_ringCtx_lt : seqWidth ringCtx < 5000 := by decide

private theorem strLen_Ax1_local : "Ax1".length = 3 := rfl
private theorem strLen_Cut_local : "Cut".length = 3 := rfl
private theorem strLen_All_local : "All".length = 3 := rfl
private theorem strLen_Exists_local : "Exists".length = 6 := rfl

private theorem groupWidth_one_local (a : Nat) : groupWidth [a] = 2 + a := by
  simp [groupWidth]

private theorem groupWidth_two_local (a b : Nat) : groupWidth [a, b] = 3 + a + b := by
  simp [groupWidth]; omega

private theorem rwLen_cut_plain {side : List NNFForm} (f : NNFForm)
    (p1 : RWProof (f :: side)) (p2 : RWProof (dualNNF f :: side)) :
    rwLen (.cut side f p1 p2) =
      3 + seqWidth side + (2 + nnfLen f) + seqWidth side + 3 + rwLen p1 + rwLen p2 := by
  simp [rwLen, strLen_Cut_local, groupWidth_one_local]

private theorem rwLen_wk_local {Γ Δ : List NNFForm} (h : ∀ f ∈ Γ, f ∈ Δ) (p : RWProof Γ) :
    rwLen (.wk h p) = rwLen p := rfl

private theorem rwLen_exNum_local {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true) (p : RWProof (substNNF x t body :: side)) :
    rwLen (.exNum side x body t hfree p) =
      6 + seqWidth side + (3 + nnfLen (.ex x body) + termLen t) + seqWidth (.ex x body :: side) + 2 + rwLen p := by
  simp [rwLen, strLen_Exists_local, groupWidth_two_local]

private theorem litHyp0_rwLen_le {s t : Term} {side : List NNFForm} (hside : noShadowSeq side)
    (hs : termLen s ≤ 300) (ht : termLen t ≤ 300) :
    rwLen (litHyp0 (s := s) (t := t) hside).1 ≤ 2500 := by
  unfold litHyp0; rw [certWk_rwLen]
  simp only [rwLen, seqWidth, groupWidth, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add, dualNNF, nnfLen, strLen_Ax1_local]
  omega

private theorem litHyp1_rwLen_le {φ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side)
    (hs : termLen s ≤ 300) (ht : termLen t ≤ 300) :
    rwLen (litHyp1 (φ := φ) (s := s) (t := t) hφ hside).1 ≤ 2500 := by
  unfold litHyp1; rw [certWk_rwLen]
  simp only [rwLen, seqWidth, groupWidth, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add, dualNNF, nnfLen, strLen_Ax1_local]
  omega

private theorem swap2_rwLen {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) :
    rwLen (swap2 ha hb hs p).1 = rwLen p.1 := rfl

private theorem packOr2_rwLen_le {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s))
    (hW : seqWidth s ≤ 6000) (haL : nnfLen a ≤ 700) (hbL : nnfLen b ≤ 700) :
    rwLen (packOr2 ha hb hs p).1 ≤ rwLen p.1 + 40000 := by
  unfold packOr2; dsimp only
  rw [certWk_rwLen, certOrIntroRight_rwLen, swap2_rwLen, certOrIntroLeft_rwLen]
  have hOrL : nnfLen (.or a b) ≤ 1405 := by simp [nnfLen]; omega
  have h1 := seqWidth_cons_le_local (.or a b) s
  have h2 := seqWidth_cons_le_local (.or a b) (.or a b :: s)
  have h3 := seqWidth_cons_le_local (.or a b) (b :: s)
  have h4 := seqWidth_cons_le_local b s
  omega

private theorem closeNotLe_rwLen_le {w : Nat} {a b : Term} {concl : NNFForm} {s : List NNFForm}
    (hConcl : noShadowingNNF [] [] concl = true) (hs : noShadowSeq s)
    (hwConcl : w ∉ freeVarsNNF concl) (hwSide : ∀ q ∈ s, w ∉ freeVarsNNF q)
    (p : CertRW (concl :: .neq (.add a (.var w)) b :: s))
    (hW : seqWidth s ≤ 6000) (hw : w ≤ 20) (ha : termLen a ≤ 100) (hb : termLen b ≤ 100)
    (hCL : nnfLen concl ≤ 600) :
    rwLen (closeNotLe hConcl hs hwConcl hwSide p).1 ≤ rwLen p.1 + 60000 := by
  unfold closeNotLe; dsimp only
  have hN : nnfLen (.all w (.neq (.add a (.var w)) b)) ≤ 260 := by
    simp [nnfLen, termLen]; omega
  refine Nat.le_trans (packOr2_rwLen_le (a := notLeFormW w a b) (b := concl) rfl hConcl hs _ hW
    (by change nnfLen (.all w (.neq (.add a (.var w)) b)) ≤ 700; omega) (by omega)) ?_
  simp only [mkAllNum, rwLen, certCast_rwLen, swap2_rwLen, strLen_All_local, groupWidth_two_local]
  have h1 := seqWidth_cons_le_local (.all w (.neq (.add a (.var w)) b)) (concl :: s)
  have h2 := seqWidth_cons_le_local concl s
  omega

private theorem closeNotLt_rwLen_le {w : Nat} {a b : Term} {concl : NNFForm} {s : List NNFForm}
    (hConcl : noShadowingNNF [] [] concl = true) (hs : noShadowSeq s)
    (hwConcl : w ∉ freeVarsNNF concl) (hwSide : ∀ q ∈ s, w ∉ freeVarsNNF q)
    (p : CertRW (concl :: .neq (.add a (.succ (.var w))) b :: s))
    (hW : seqWidth s ≤ 6000) (hw : w ≤ 20) (ha : termLen a ≤ 100) (hb : termLen b ≤ 100)
    (hCL : nnfLen concl ≤ 600) :
    rwLen (closeNotLt hConcl hs hwConcl hwSide p).1 ≤ rwLen p.1 + 60000 := by
  unfold closeNotLt; dsimp only
  have hN : nnfLen (.all w (.neq (.add a (.succ (.var w))) b)) ≤ 265 := by
    simp [nnfLen, termLen]; omega
  refine Nat.le_trans (packOr2_rwLen_le (a := notLtFormW w a b) (b := concl) rfl hConcl hs _ hW
    (by change nnfLen (.all w (.neq (.add a (.succ (.var w))) b)) ≤ 700; omega) (by omega)) ?_
  simp only [mkAllNum, rwLen, certCast_rwLen, swap2_rwLen, strLen_All_local, groupWidth_two_local]
  have h1 := seqWidth_cons_le_local (.all w (.neq (.add a (.succ (.var w))) b)) (concl :: s)
  have h2 := seqWidth_cons_le_local concl s
  omega

private theorem certExNumIntro_rwLen_le {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true) (hns : noShadowingNNF [] [] (.ex x body) = true)
    (hside : noShadowSeq side) (p : CertRW (substNNF x t body :: side))
    (hW : seqWidth side ≤ 6000) (hx : x ≤ 20) (ht : termLen t ≤ 450) (hB : nnfLen body ≤ 700) :
    rwLen (certExNumIntro x body t hfree hns hside p).1 ≤ rwLen p.1 + 15000 := by
  simp only [certExNumIntro, rwLen, strLen_Exists_local, groupWidth_two_local]
  have h1 := seqWidth_cons_le_local (.ex x body) side
  simp only [nnfLen] at h1 ⊢
  omega

private theorem rWrapAllVars_rwLen_le : ∀ (vs : List Nat) (body : NNFForm)
    (hnd : vs.Nodup) (hns : noShadowingNNF vs [] body = true)
    (p : CertRW (body :: ringCtx)),
    nnfLen body ≤ 600 → vs.length ≤ 6 → (∀ v ∈ vs, v ≤ 20) →
    rwLen (rWrapAllVars vs body hnd hns p).1 ≤ rwLen p.1 + vs.length * 14000
  | [], _, _, _, _, _, _, _ => by simp only [rWrapAllVars, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | v :: vs, body, hnd, hns, p, hB, hL, hvs => by
    unfold rWrapAllVars; dsimp only
    simp only [mkAllNum, rwLen, certCast_rwLen, strLen_All_local, groupWidth_two_local]
    have hnd' := List.nodup_cons.mp hnd
    have hv : v ≤ 20 := hvs v List.mem_cons_self
    have hnsTail : noShadowingNNF vs [] body = true :=
      noShadowingNNF_mono (fun x hx => List.mem_cons_of_mem v hx) (fun _ h => by cases h) hns
    have hih := rWrapAllVars_rwLen_le vs body hnd'.2 hnsTail p hB (by simp at hL; omega)
      (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    have hwrapL : ∀ (ws : List Nat) (φ : NNFForm), (∀ u ∈ ws, u ≤ 20) →
        nnfLen (wrapAllVars ws φ) ≤ 25 * ws.length + nnfLen φ := by
      intro ws φ hws; induction ws with
      | nil => simp [wrapAllVars]
      | cons u tl ih =>
        have hu : u ≤ 20 := hws u List.mem_cons_self
        have htl := ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
        simp only [wrapAllVars, nnfLen, List.length_cons] at htl ⊢
        omega
    have hwl := hwrapL vs body (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    have hsw := seqWidth_cons_le_local (.all v (wrapAllVars vs body)) ringCtx
    have hrc := seqWidth_ringCtx_lt
    simp only [nnfLen, List.length_cons] at hsw hL ⊢
    omega

private theorem rLift_rwLen {φ : NNFForm} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side) (p : CertRW [φ]) :
    rwLen (rLift hφ hside p).1 = rwLen p.1 := rfl

private theorem rSymm_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {s t : Term}
    (p : CertRW (.eq s t :: side))
    (hW : seqWidth side ≤ 6000) (hs : termLen s ≤ 1000) (ht : termLen t ≤ 1000) :
    rwLen (rSymm hside p).1 ≤ rwLen p.1 + 50000 := by
  unfold rSymm; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certEqSymm s t).1 ≤ _
  have hsym := certEqSymm_rwLen_le s t
  have h1 := seqWidth_cons_le_local (.eq t s) side
  simp only [nnfLen] at h1 ⊢
  omega

private theorem rTrans_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b c : Term}
    (p1 : CertRW (.eq a b :: side)) (p2 : CertRW (.eq b c :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 1000) (hb : termLen b ≤ 1000) (hc : termLen c ≤ 1000) :
    rwLen (rTrans hside p1 p2).1 ≤ rwLen p1.1 + rwLen p2.1 + 70000 := by
  unfold rTrans; dsimp only [certCut, certWk]
  refine Nat.le_trans (Nat.le_of_eq (rwLen_cut_plain _ _ _)) ?_
  refine Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq (rwLen_cut_plain _ _ _)) _) ?_
  change _ + rwLen p2.1 + (_ + rwLen p1.1 + rwLen (certEqTrans a b c).1) ≤ _
  have htr := certEqTrans_rwLen_le a b c
  have h1 := seqWidth_cons_le_local (.eq a c) side
  have h2 := seqWidth_cons_le_local (.neq b c) (.eq a c :: side)
  simp only [dualNNF, nnfLen] at h1 h2 ⊢
  omega

private theorem rSuccCong_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (p : CertRW (.eq a b :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 800) (hb : termLen b ≤ 800) :
    rwLen (rSuccCong hside p).1 ≤ rwLen p.1 + 50000 := by
  unfold rSuccCong; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certSuccCong a b).1 ≤ _
  have hcg := certSuccCong_rwLen_le a b
  have h1 := seqWidth_cons_le_local (.eq (.succ a) (.succ b)) side
  simp only [nnfLen, termLen] at h1 ⊢
  omega

private theorem rAddCongL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (c : Term) (p : CertRW (.eq a b :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500) :
    rwLen (rAddCongL hside c p).1 ≤ rwLen p.1 + 50000 := by
  unfold rAddCongL; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certAddCongLeft a b c).1 ≤ _
  have hcg := certAddCongLeft_rwLen_le a b c
  have h1 := seqWidth_cons_le_local (.eq (.add a c) (.add b c)) side
  simp only [nnfLen, termLen] at h1 ⊢
  omega

private theorem rAddCongR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (a : Term)
    {b c : Term} (p : CertRW (.eq b c :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500) :
    rwLen (rAddCongR hside a p).1 ≤ rwLen p.1 + 50000 := by
  unfold rAddCongR; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certAddCongRight a b c).1 ≤ _
  have hcg := certAddCongRight_rwLen_le a b c
  have h1 := seqWidth_cons_le_local (.eq (.add a b) (.add a c)) side
  simp only [nnfLen, termLen] at h1 ⊢
  omega

private theorem rAddCong_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b c d : Term}
    (p1 : CertRW (.eq a b :: side)) (p2 : CertRW (.eq c d :: side))
    (hW : seqWidth side ≤ 6000)
    (ha : termLen a ≤ 400) (hb : termLen b ≤ 400) (hc : termLen c ≤ 400) (hd : termLen d ≤ 400) :
    rwLen (rAddCong hside p1 p2).1 ≤ rwLen p1.1 + rwLen p2.1 + 170000 := by
  unfold rAddCong
  have htr := rTrans_rwLen_le hside (rAddCongL hside c p1) (rAddCongR hside b p2)
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have hL := rAddCongL_rwLen_le hside c p1 hW (by omega) (by omega) (by omega)
  have hR := rAddCongR_rwLen_le hside b p2 hW (by omega) (by omega) (by omega)
  omega

private theorem rMulCongL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (c : Term) (p : CertRW (.eq a b :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500) :
    rwLen (rMulCongL hside c p).1 ≤ rwLen p.1 + 50000 := by
  unfold rMulCongL; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certMulCongLeft a b c).1 ≤ _
  have hcg := certMulCongLeft_rwLen_le a b c
  have h1 := seqWidth_cons_le_local (.eq (.mul a c) (.mul b c)) side
  simp only [nnfLen, termLen] at h1 ⊢
  omega

private theorem rMulCongR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (a : Term)
    {b c : Term} (p : CertRW (.eq b c :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500) :
    rwLen (rMulCongR hside a p).1 ≤ rwLen p.1 + 50000 := by
  unfold rMulCongR; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certMulCongRight a b c).1 ≤ _
  have hcg := certMulCongRight_rwLen_le a b c
  have h1 := seqWidth_cons_le_local (.eq (.mul a b) (.mul a c)) side
  simp only [nnfLen, termLen] at h1 ⊢
  omega

private theorem rInst1Eq_rwLen_le {side : List NNFForm} (hside : noShadowSeq side)
    (l r s : Term) (hmem : dualNNF (.all 20 (.eq l r)) ∈ side)
    (hW : seqWidth side ≤ 6000) (hl : termLen l ≤ 80) (hr : termLen r ≤ 80) (hsL : termLen s ≤ 500)
    (hls : termLen (substTerm 20 s l) ≤ 1000) (hrs : termLen (substTerm 20 s r) ≤ 1000) :
    rwLen (rInst1Eq hside l r s hmem).1 ≤ 30000 := by
  unfold rInst1Eq; dsimp only [certWk, mkExNum]
  simp only [rwLen_wk_local, rwLen_exNum_local]
  change _ + rwLen (certLitTaut (.eq (substTerm 20 s l) (substTerm 20 s r)) rfl).1 ≤ _
  have hax := certLitTaut_rwLen_le (.eq (substTerm 20 s l) (substTerm 20 s r)) rfl
  have h1 := seqWidth_cons_le_local (.eq (substTerm 20 s l) (substTerm 20 s r)) side
  have h2 := seqWidth_cons_le_local (.ex 20 (.neq l r)) (.eq (substTerm 20 s l) (substTerm 20 s r) :: side)
  simp only [nnfLen] at hax h1 h2 ⊢
  omega

private theorem rInst2Eq_rwLen_le {side : List NNFForm} (hside : noShadowSeq side)
    (l r s t : Term) (hs : maxVarTerm s < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.eq l r))) ∈ side)
    (hW : seqWidth side ≤ 6000) (hl : termLen l ≤ 80) (hr : termLen r ≤ 80)
    (hsL : termLen s ≤ 500) (htL : termLen t ≤ 500)
    (hl1 : termLen (substTerm 20 s l) ≤ 800) (hr1 : termLen (substTerm 20 s r) ≤ 800)
    (hl2 : termLen (substTerm 21 t (substTerm 20 s l)) ≤ 1000)
    (hr2 : termLen (substTerm 21 t (substTerm 20 s r)) ≤ 1000) :
    rwLen (rInst2Eq hside l r s t hs hmem).1 ≤ 55000 := by
  unfold rInst2Eq; dsimp only [certWk, mkExNum]
  simp only [rwLen_wk_local, rwLen_exNum_local, certCast_rwLen]
  change _ + (_ + rwLen (certLitTaut (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r))) rfl).1) ≤ _
  have hax := certLitTaut_rwLen_le
    (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r))) rfl
  have h1 := seqWidth_cons_le_local (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r))) side
  have h2 := seqWidth_cons_le_local (.ex 20 (.ex 21 (.neq l r)))
    (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r)) :: side)
  have h3 := seqWidth_cons_le_local (.ex 21 (substNNF 20 s (.neq l r)))
    (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r)) :: side)
  simp only [substNNF, nnfLen] at hax h1 h2 h3 ⊢
  omega

private theorem rInst3Eq_rwLen_le {side : List NNFForm} (hside : noShadowSeq side)
    (l r s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.all 22 (.eq l r)))) ∈ side)
    (hW : seqWidth side ≤ 6000) (hl : termLen l ≤ 100) (hr : termLen r ≤ 100)
    (hsL : termLen s ≤ 500) (htL : termLen t ≤ 500) (huL : termLen u ≤ 500)
    (hl1 : termLen (substTerm 20 s l) ≤ 600) (hr1 : termLen (substTerm 20 s r) ≤ 600)
    (hl2 : termLen (substTerm 21 t (substTerm 20 s l)) ≤ 800)
    (hr2 : termLen (substTerm 21 t (substTerm 20 s r)) ≤ 800)
    (hl3 : termLen (substTerm 22 u (substTerm 21 t (substTerm 20 s l))) ≤ 1000)
    (hr3 : termLen (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) ≤ 1000) :
    rwLen (rInst3Eq hside l r s t u hs ht hmem).1 ≤ 75000 := by
  unfold rInst3Eq; dsimp only [certWk, mkExNum]
  simp only [rwLen_wk_local, rwLen_exNum_local, certCast_rwLen]
  change _ + (_ + (_ + rwLen (certLitTaut (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
    (substTerm 22 u (substTerm 21 t (substTerm 20 s r)))) rfl).1)) ≤ _
  have hax := certLitTaut_rwLen_le
    (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
         (substTerm 22 u (substTerm 21 t (substTerm 20 s r)))) rfl
  have h1 := seqWidth_cons_le_local
    (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
         (substTerm 22 u (substTerm 21 t (substTerm 20 s r)))) side
  have h2 := seqWidth_cons_le_local (.ex 20 (.ex 21 (.ex 22 (.neq l r))))
    (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
         (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side)
  have h3 := seqWidth_cons_le_local (.ex 21 (.ex 22 (substNNF 20 s (.neq l r))))
    (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
         (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side)
  have h4 := seqWidth_cons_le_local (.ex 22 (substNNF 21 t (substNNF 20 s (.neq l r))))
    (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
         (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side)
  simp only [substNNF, nnfLen] at hax h1 h2 h3 h4 ⊢
  omega

private theorem substTerm_lt20_local (x : Nat) {s t : Term} (hx : 20 ≤ x) (ht : maxVarTerm t < 20) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)

private theorem rAddComm_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Term) (ha : maxVarTerm a < 20) (hW : seqWidth side ≤ 6000)
    (haL : termLen a ≤ 450) (hbL : termLen b ≤ 450) :
    rwLen (rAddComm hside hr a b ha).1 ≤ 55000 := by
  unfold rAddComm; rw [certCast_rwLen]
  exact rInst2Eq_rwLen_le hside _ _ a b ha _ hW (by decide) (by decide) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)

private theorem rAddAssoc_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hW : seqWidth side ≤ 6000) (haL : termLen a ≤ 200) (hbL : termLen b ≤ 320) (hcL : termLen c ≤ 450) :
    rwLen (rAddAssoc hside hr a b c ha hb).1 ≤ 75000 := by
  unfold rAddAssoc; rw [certCast_rwLen]
  exact rInst3Eq_rwLen_le hside _ _ a b c ha hb _ hW (by decide) (by decide) (by omega) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)

private theorem rMulComm_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Term) (ha : maxVarTerm a < 20) (hW : seqWidth side ≤ 6000)
    (haL : termLen a ≤ 450) (hbL : termLen b ≤ 450) :
    rwLen (rMulComm hside hr a b ha).1 ≤ 55000 := by
  unfold rMulComm; rw [certCast_rwLen]
  exact rInst2Eq_rwLen_le hside _ _ a b ha _ hW (by decide) (by decide) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)

private theorem rMulAssoc_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hW : seqWidth side ≤ 6000) (haL : termLen a ≤ 300) (hbL : termLen b ≤ 300) (hcL : termLen c ≤ 300) :
    rwLen (rMulAssoc hside hr a b c ha hb).1 ≤ 75000 := by
  unfold rMulAssoc; rw [certCast_rwLen]
  exact rInst3Eq_rwLen_le hside _ _ a b c ha hb _ hW (by decide) (by decide) (by omega) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)

private theorem rMulLDist_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hW : seqWidth side ≤ 6000) (haL : termLen a ≤ 40) (hbL : termLen b ≤ 350) (hcL : termLen c ≤ 350) :
    rwLen (rMulLDist hside hr a b c ha hb).1 ≤ 75000 := by
  unfold rMulLDist; rw [certCast_rwLen]
  exact rInst3Eq_rwLen_le hside _ _ a b c ha hb _ hW (by decide) (by decide) (by omega) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)

private theorem rMulRDist_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20)
    (hW : seqWidth side ≤ 6000) (haL : termLen a ≤ 60) (hbL : termLen b ≤ 60) (hcL : termLen c ≤ 40) :
    rwLen (rMulRDist hside hr a b c ha hb hc).1 ≤ 600000 := by
  unfold rMulRDist; dsimp only
  have h1 := rTrans_rwLen_le hside
    (rMulComm hside hr (.add a b) c (by simp [maxVarTerm]; omega))
    (rTrans hside (rMulLDist hside hr c a b hc ha)
      (rAddCong hside (rMulComm hside hr c a hc) (rMulComm hside hr c b hc)))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2 := rMulComm_rwLen_le hside hr (.add a b) c (by simp [maxVarTerm]; omega) hW
    (by simp [termLen]; omega) (by omega)
  have h3 := rTrans_rwLen_le hside (rMulLDist hside hr c a b hc ha)
    (rAddCong hside (rMulComm hside hr c a hc) (rMulComm hside hr c b hc))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h4 := rMulLDist_rwLen_le hside hr c a b hc ha hW (by omega) (by omega) (by omega)
  have h5 := rAddCong_rwLen_le hside (rMulComm hside hr c a hc) (rMulComm hside hr c b hc) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega)
    (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h6 := rMulComm_rwLen_le hside hr c a hc hW (by omega) (by omega)
  have h7 := rMulComm_rwLen_le hside hr c b hc hW (by omega) (by omega)
  omega

private theorem rMulSuccL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Term) (ha : maxVarTerm a < 20) (hW : seqWidth side ≤ 6000)
    (haL : termLen a ≤ 100) (hbL : termLen b ≤ 100) :
    rwLen (rMulSuccL hside hr a b ha).1 ≤ 55000 := by
  unfold rMulSuccL; rw [certCast_rwLen]
  exact rInst2Eq_rwLen_le hside _ _ a b ha _ hW (by decide) (by decide) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)

private theorem rAddSuccL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Term) (ha : maxVarTerm a < 20) (hW : seqWidth side ≤ 6000)
    (haL : termLen a ≤ 200) (hbL : termLen b ≤ 200) :
    rwLen (rAddSuccL hside hr a b ha).1 ≤ 55000 := by
  unfold rAddSuccL; rw [certCast_rwLen]
  exact rInst2Eq_rwLen_le hside _ _ a b ha _ hW (by decide) (by decide) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)

private theorem rAddZeroR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (t : Term)
    (ht : termLen t ≤ 400) :
    rwLen (rAddZeroR hside t).1 ≤ 8000 := by
  unfold rAddZeroR; rw [rLift_rwLen]
  have h2 := certAddZero_rwLen_le t
  omega

private theorem rAddSuccR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (s t : Term)
    (hs : termLen s ≤ 140) (ht : termLen t ≤ 140) :
    rwLen (rAddSuccR hside s t).1 ≤ 50000 := by
  unfold rAddSuccR; rw [rLift_rwLen]
  have h2 := certAddSuccS_rwLen_le s t
  omega

private theorem rMulZeroR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (t : Term)
    (ht : termLen t ≤ 400) :
    rwLen (rMulZeroR hside t).1 ≤ 6000 := by
  unfold rMulZeroR; rw [rLift_rwLen]
  have h2 := certMulZero_rwLen_le t
  omega

private theorem rMulOneL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (hW : seqWidth side ≤ 6000) (ht : termLen t ≤ 200) :
    rwLen (rMulOneL hside hr t).1 ≤ 35000 := by
  unfold rMulOneL; rw [certCast_rwLen]
  refine Nat.le_trans (rInst1Eq_rwLen_le hside _ _ t _ hW (by decide) (by decide) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm]; omega)) (by omega)

private theorem rMulOneR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : maxVarTerm t < 20) (hW : seqWidth side ≤ 6000) (htL : termLen t ≤ 140) :
    rwLen (rMulOneR hside hr t ht).1 ≤ 170000 := by
  unfold rMulOneR
  have h1 := rTrans_rwLen_le hside (rMulComm hside hr t (.succ .zero) ht) (rMulOneL hside hr t)
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by omega)
  have h2 := rMulComm_rwLen_le hside hr t (.succ .zero) ht hW (by omega) (by decide)
  have h3 := rMulOneL_rwLen_le hside hr t hW (by omega)
  omega

private theorem rMulSuccR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (s t : Term)
    (hs : termLen s ≤ 100) (ht : termLen t ≤ 100) :
    rwLen (rMulSuccR hside s t).1 ≤ 50000 := by
  unfold rMulSuccR; rw [rLift_rwLen]
  have h2 := certMulSuccS_rwLen_le s t
  omega

private theorem rAddLeftComm_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hW : seqWidth side ≤ 6000) (haL : termLen a ≤ 200) (hbL : termLen b ≤ 200) (hcL : termLen c ≤ 200) :
    rwLen (rAddLeftComm hside hr a b c ha hb).1 ≤ 500000 := by
  unfold rAddLeftComm
  have h1 := rTrans_rwLen_le hside
    (rSymm hside (rAddAssoc hside hr a b c ha hb))
    (rTrans hside (rAddCongL hside c (rAddComm hside hr a b ha)) (rAddAssoc hside hr b a c hb ha))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2 := rSymm_rwLen_le hside (rAddAssoc hside hr a b c ha hb) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h3 := rAddAssoc_rwLen_le hside hr a b c ha hb hW (by omega) (by omega) (by omega)
  have h4 := rTrans_rwLen_le hside (rAddCongL hside c (rAddComm hside hr a b ha))
    (rAddAssoc hside hr b a c hb ha) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h5 := rAddCongL_rwLen_le hside c (rAddComm hside hr a b ha) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by omega)
  have h6 := rAddComm_rwLen_le hside hr a b ha hW (by omega) (by omega)
  have h7 := rAddAssoc_rwLen_le hside hr b a c hb ha hW (by omega) (by omega) (by omega)
  omega

private theorem rAddFourMid_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20)
    (hW : seqWidth side ≤ 6000)
    (haL : termLen a ≤ 40) (hbL : termLen b ≤ 200) (hcL : termLen c ≤ 40) (hdL : termLen d ≤ 200) :
    rwLen (rAddFourMid hside hr a b c d ha hb hc).1 ≤ 1000000 := by
  unfold rAddFourMid
  have h1 := rTrans_rwLen_le hside
    (rAddAssoc hside hr a b (.add c d) ha hb)
    (rTrans hside (rAddCongR hside a (rAddLeftComm hside hr b c d hb hc))
      (rSymm hside (rAddAssoc hside hr a c (.add b d) ha hc)))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2 := rAddAssoc_rwLen_le hside hr a b (.add c d) ha hb hW (by omega) (by omega)
    (by simp [termLen]; omega)
  have h3 := rTrans_rwLen_le hside
    (rAddCongR hside a (rAddLeftComm hside hr b c d hb hc))
    (rSymm hside (rAddAssoc hside hr a c (.add b d) ha hc))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h4 := rAddCongR_rwLen_le hside a (rAddLeftComm hside hr b c d hb hc) hW
    (by omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h5 := rAddLeftComm_rwLen_le hside hr b c d hb hc hW hbL (by omega) hdL
  have h6 := rSymm_rwLen_le hside (rAddAssoc hside hr a c (.add b d) ha hc) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h7 := rAddAssoc_rwLen_le hside hr a c (.add b d) ha hc hW (by omega) (by omega)
    (by simp [termLen]; omega)
  omega

/-! ## Section 3. Track A (`07b792ca`): Finite Short-Interval Twist Separation & Multi-Twist Aggregation -/

/-- **A1 (`Tree3D4R2LineQuotient.representative` / `limits`):**
    `∀ M q r, r < M + 1 → q * (M + 1) + r < (q + 1) * (M + 1)`. -/
def twistQuotientRangeForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (notLtFormW 13 (.var 2) (.succ (.var 0)))
         (ltFormW 15 (.add (.mul (.var 1) (.succ (.var 0))) (.var 2))
                     (.mul (.succ (.var 1)) (.succ (.var 0)))))

def certTwistQuotientRangeInRing : CertRW (twistQuotientRangeForm :: ringCtx) :=
  let M := Term.var 0; let q := Term.var 1; let r := Term.var 2
  let stepM := Term.succ M
  let s1 := .neq (.add r (.succ (.var 13))) stepM :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr1 : HasRing s1 := hasRing_cons hasRing_self
  let hR : CertRW (.eq (.add r (.succ (.var 13))) stepM :: s1) := litHyp0 noShadowSeq_ringCtx
  -- `(q * S(M) + r) + S(v13) = q * S(M) + (r + S(v13)) = q * S(M) + S(M) = S(q) * S(M)`
  let hEq : CertRW (.eq (.add (.add (.mul q stepM) r) (.succ (.var 13)))
                        (.mul (.succ q) stepM) :: s1) :=
    rTrans hs1
      (rAddAssoc hs1 hr1 (.mul q stepM) r (.succ (.var 13)) (by decide) (by decide))
      (rTrans hs1
        (rAddCongR hs1 (.mul q stepM) hR)
        (rSymm hs1 (rMulSuccL hs1 hr1 q stepM (by decide))))
  let pConcl : CertRW (ltFormW 15 (.add (.mul q stepM) r) (.mul (.succ q) stepM) :: s1) :=
    certExNumIntro 15
      (.eq (.add (.add (.mul q stepM) r) (.succ (.var 15))) (.mul (.succ q) stepM))
      (.var 13) rfl rfl hs1
      (certCast (by simp [substNNF, substTerm, q, r, stepM, M]) hEq)
  let pBody := closeNotLt rfl noShadowSeq_ringCtx
    (by simp [freeVarsNNF, termVars])
    (fun f hf => ringCtx_freeVars_nil f hf 13) pConcl
  rWrapAllVars [0, 1, 2] _ (by decide) rfl pBody

/-- **A2 (`Tree3D4R2LineTwists.size` band clearance):**
    `∀ M L θ pi l, θ ≤ pi → l ≤ L → (θ + 2 * (pi * l)) * (M + 1) ≤ ((2 * L + 1) * pi) * (M + 1)`.
    Certifies the exact integer inequality underlying `|speed M θ l| ≤ bound M L`. -/
def twistSlopeBandForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (notLeFormW 13 (.var 2) (.var 3))
         (.or (notLeFormW 14 (.var 4) (.var 1))
              (leFormW 15
                (.mul (.add (.var 2) (.mul (binTerm 2) (.mul (.var 3) (.var 4)))) (.succ (.var 0)))
                (.mul (.mul (.succ (.mul (binTerm 2) (.var 1))) (.var 3)) (.succ (.var 0))))))

def certTwistSlopeBandInRing : CertRW (twistSlopeBandForm :: ringCtx) :=
  let M := Term.var 0; let L := Term.var 1; let θ := Term.var 2; let pi := Term.var 3; let l := Term.var 4
  let t2 := binTerm 2
  let stepM := Term.succ M
  let prem1 := notLeFormW 13 θ pi
  let prem2 := notLeFormW 14 l L
  let lhs0 := Term.add θ (.mul t2 (.mul pi l))
  let rhs0 := Term.mul (.succ (.mul t2 L)) pi
  let concl := leFormW 15 (.mul lhs0 stepM) (.mul rhs0 stepM)
  let s1 := .neq (.add θ (.var 13)) pi :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s2 := .neq (.add l (.var 14)) L :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let hθ : CertRW (.eq (.add θ (.var 13)) pi :: s2) := litHyp1 rfl noShadowSeq_ringCtx
  let hl : CertRW (.eq (.add l (.var 14)) L :: s2) := litHyp0 hs1
  let w0 := Term.add (.var 13) (.mul t2 (.mul pi (.var 14)))
  have ht2 : maxVarTerm t2 < 20 := by rw [maxVarTerm_binTerm]; omega
  -- Step 1: `lhs0 + w0 = (θ + v13) + (2*(pi*l) + 2*(pi*v14)) = pi + 2*(pi*L) = S(2*L) * pi`
  let hStep1 : CertRW (.eq (.add lhs0 w0) rhs0 :: s2) :=
    let hRearr := rAddFourMid hs2 hr2 θ (.mul t2 (.mul pi l)) (.var 13) (.mul t2 (.mul pi (.var 14)))
      (by decide) (by simp [maxVarTerm, t2, pi, l, maxVarTerm_binTerm]) (by decide)
    let hTail : CertRW (.eq (.add (.mul t2 (.mul pi l)) (.mul t2 (.mul pi (.var 14))))
                            (.mul (.mul t2 L) pi) :: s2) :=
      let pA := rSymm hs2 (rMulLDist hs2 hr2 t2 (.mul pi l) (.mul pi (.var 14)) ht2
        (by simp [maxVarTerm, pi, l]))
      let pB := rMulCongR hs2 t2 (rSymm hs2 (rMulLDist hs2 hr2 pi l (.var 14) (by decide) (by decide)))
      let pC := rMulCongR hs2 t2 (rMulCongR hs2 pi hl)
      let pD := rSymm hs2 (rMulAssoc hs2 hr2 t2 pi L ht2 (by decide))
      let pE := rMulCongL hs2 L (rMulComm hs2 hr2 t2 pi ht2)
      let pF := rMulAssoc hs2 hr2 pi t2 L (by decide) ht2
      let pG := rMulComm hs2 hr2 pi (.mul t2 L) (by decide)
      rTrans hs2 pA (rTrans hs2 pB (rTrans hs2 pC (rTrans hs2 pD (rTrans hs2 pE (rTrans hs2 pF pG)))))
    let hSum := rTrans hs2 hRearr (rAddCong hs2 hθ hTail)
    let hFlip := rAddComm hs2 hr2 pi (.mul (.mul t2 L) pi) (by decide)
    let hFinal := rSymm hs2 (rMulSuccL hs2 hr2 (.mul t2 L) pi (by simp [maxVarTerm, t2, L, maxVarTerm_binTerm]))
    rTrans hs2 hSum (rTrans hs2 hFlip hFinal)
  -- Step 2: multiply on the right by `stepM`
  let hEq : CertRW (.eq (.add (.mul lhs0 stepM) (.mul w0 stepM)) (.mul rhs0 stepM) :: s2) :=
    rTrans hs2
      (rSymm hs2 (rMulRDist hs2 hr2 lhs0 w0 stepM
        (by simp [maxVarTerm, lhs0, t2, θ, pi, l, maxVarTerm_binTerm])
        (by simp [maxVarTerm, w0, t2, pi, maxVarTerm_binTerm])
        (by decide)))
      (rMulCongL hs2 stepM hStep1)
  let pConcl : CertRW (concl :: s2) :=
    certExNumIntro 15
      (.eq (.add (.mul lhs0 stepM) (.var 15)) (.mul rhs0 stepM)) (.mul w0 stepM) rfl rfl hs2
      (certCast (by
        simp [substNNF, substTerm, lhs0, rhs0, stepM, M, L, θ, pi, l, t2, substTerm_bin]) hEq)
  let pInner : CertRW (.or prem2 concl :: s1) :=
    closeNotLe rfl hs1
      (by simp [concl, freeVarsNNF, termVars, lhs0, rhs0, stepM, M, L, θ, pi, l, t2, termVars_binTerm])
      (fun f hf => by
        simp only [s1, List.mem_cons] at hf
        rcases hf with rfl | ht
        · simp [freeVarsNNF, termVars, θ, pi]
        · exact ringCtx_freeVars_nil f ht 14)
      pConcl
  let pBody : CertRW (.or prem1 (.or prem2 concl) :: ringCtx) :=
    closeNotLe rfl noShadowSeq_ringCtx
      (by simp [prem2, concl, freeVarsNNF, termVars, lhs0, rhs0, stepM, M, L, θ, pi, l, t2, termVars_binTerm])
      (fun f hf => ringCtx_freeVars_nil f hf 13)
      pInner
  rWrapAllVars [0, 1, 2, 3, 4] _ (by decide) rfl pBody

/-- **A3 (`Tree3D4R2LineTwists.finite` simultaneous stage threshold monotonicity):**
    `∀ pow2n b num den, pow2n ≤ b → den < pow2n * num → den < b * num`
    (cross-multiplied exact PA form of `1 / b ≤ (1 / 2)^n < num / den`). -/
def twistStageReciprocalForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 13 (.var 0) (.var 1))
         (.or (notLtFormW 14 (.var 3) (.mul (.var 0) (.var 2)))
              (ltFormW 15 (.var 3) (.mul (.var 1) (.var 2)))))

def certTwistStageReciprocalInRing : CertRW (twistStageReciprocalForm :: ringCtx) :=
  let pow2n := Term.var 0; let b := Term.var 1; let num := Term.var 2; let den := Term.var 3
  let prem1 := notLeFormW 13 pow2n b
  let prem2 := notLtFormW 14 den (.mul pow2n num)
  let concl := ltFormW 15 den (.mul b num)
  let s1 := .neq (.add pow2n (.var 13)) b :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s2 := .neq (.add den (.succ (.var 14))) (.mul pow2n num) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let hLe : CertRW (.eq (.add pow2n (.var 13)) b :: s2) := litHyp1 rfl noShadowSeq_ringCtx
  let hLt : CertRW (.eq (.add den (.succ (.var 14))) (.mul pow2n num) :: s2) := litHyp0 hs1
  let w := Term.add (.var 14) (.mul (.var 13) num)
  -- `den + S(v14 + v13*num) = den + (S(v14) + v13*num) = (den + S(v14)) + v13*num = (pow2n + v13)*num = b*num`
  let hEq : CertRW (.eq (.add den (.succ w)) (.mul b num) :: s2) :=
    let p1 := rAddCongR hs2 den (rSymm hs2 (rAddSuccL hs2 hr2 (.var 14) (.mul (.var 13) num) (by decide)))
    let p2 := rSymm hs2 (rAddAssoc hs2 hr2 den (.succ (.var 14)) (.mul (.var 13) num) (by decide) (by decide))
    let p3 := rAddCongL hs2 (.mul (.var 13) num) hLt
    let p4 := rSymm hs2 (rMulRDist hs2 hr2 pow2n (.var 13) num (by decide) (by decide) (by decide))
    let p5 := rMulCongL hs2 num hLe
    rTrans hs2 p1 (rTrans hs2 p2 (rTrans hs2 p3 (rTrans hs2 p4 p5)))
  let pConcl : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add den (.succ (.var 15))) (.mul b num)) w rfl rfl hs2
      (certCast (by simp [substNNF, substTerm, den, b, num]) hEq)
  let pInner : CertRW (.or prem2 concl :: s1) :=
    closeNotLt rfl hs1
      (by simp [concl, freeVarsNNF, termVars, den, b, num])
      (fun f hf => by
        simp only [s1, List.mem_cons] at hf
        rcases hf with rfl | ht
        · simp [freeVarsNNF, termVars, pow2n, b]
        · exact ringCtx_freeVars_nil f ht 14)
      pConcl
  let pBody : CertRW (.or prem1 (.or prem2 concl) :: ringCtx) :=
    closeNotLe rfl noShadowSeq_ringCtx
      (by simp [prem2, concl, freeVarsNNF, termVars, pow2n, b, num, den])
      (fun f hf => ringCtx_freeVars_nil f hf 13)
      pInner
  rWrapAllVars [0, 1, 2, 3] _ (by decide) rfl pBody

/-- **A4 (Simultaneous Multi-Twist Aggregation Monotonicity):**
    `∀ A1 A2 L1 L2, A1 ≤ A2 → L1 ≤ L2 → A1 * (2 * L1 + 1) ≤ A2 * (2 * L2 + 1)`.
    Certifies monotonicity of the simultaneous twist count `|Fin A × [-L, L]| = A * (2L + 1)`. -/
def multiTwistPairCountForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 13 (.var 0) (.var 1))
         (.or (notLeFormW 14 (.var 2) (.var 3))
              (leFormW 15
                (.mul (.var 0) (.succ (.mul (binTerm 2) (.var 2))))
                (.mul (.var 1) (.succ (.mul (binTerm 2) (.var 3)))))))

def certMultiTwistPairCountInRing : CertRW (multiTwistPairCountForm :: ringCtx) :=
  let A1 := Term.var 0; let A2 := Term.var 1; let L1 := Term.var 2; let L2 := Term.var 3
  let t2 := binTerm 2
  let m1 := Term.succ (.mul t2 L1)
  let m2 := Term.succ (.mul t2 L2)
  let prem1 := notLeFormW 13 A1 A2
  let prem2 := notLeFormW 14 L1 L2
  let concl := leFormW 15 (.mul A1 m1) (.mul A2 m2)
  let s1 := .neq (.add A1 (.var 13)) A2 :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s2 := .neq (.add L1 (.var 14)) L2 :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let hA : CertRW (.eq (.add A1 (.var 13)) A2 :: s2) := litHyp1 rfl noShadowSeq_ringCtx
  let hL : CertRW (.eq (.add L1 (.var 14)) L2 :: s2) := litHyp0 hs1
  have ht2 : maxVarTerm t2 < 20 := by rw [maxVarTerm_binTerm]; omega
  -- `m1 + 2 * v14 = S(2*L1) + 2*v14 = S(2*L1 + 2*v14) = S(2*(L1 + v14)) = S(2*L2) = m2`
  let hM : CertRW (.eq (.add m1 (.mul t2 (.var 14))) m2 :: s2) :=
    rTrans hs2
      (rAddSuccL hs2 hr2 (.mul t2 L1) (.mul t2 (.var 14)) (by simp [maxVarTerm, t2, L1, maxVarTerm_binTerm]))
      (rSuccCong hs2
        (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 t2 L1 (.var 14) ht2 (by decide)))
          (rMulCongR hs2 t2 hL)))
  let w := Term.add (.mul A1 (.mul t2 (.var 14))) (.mul (.var 13) m2)
  -- `A1*m1 + (A1*(2*v14) + v13*m2) = (A1*m1 + A1*(2*v14)) + v13*m2 = A1*m2 + v13*m2 = A2*m2`
  let hEq : CertRW (.eq (.add (.mul A1 m1) w) (.mul A2 m2) :: s2) :=
    let p1 := rSymm hs2 (rAddAssoc hs2 hr2 (.mul A1 m1) (.mul A1 (.mul t2 (.var 14))) (.mul (.var 13) m2)
      (by simp [maxVarTerm, A1, m1, t2, L1, maxVarTerm_binTerm])
      (by simp [maxVarTerm, A1, t2, maxVarTerm_binTerm]))
    let p2 := rAddCongL hs2 (.mul (.var 13) m2)
      (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 A1 m1 (.mul t2 (.var 14)) (by decide)
          (by simp [maxVarTerm, m1, t2, L1, maxVarTerm_binTerm])))
        (rMulCongR hs2 A1 hM))
    let p3 := rSymm hs2 (rMulRDist hs2 hr2 A1 (.var 13) m2 (by decide) (by decide)
      (by simp [maxVarTerm, m2, t2, L2, maxVarTerm_binTerm]))
    let p4 := rMulCongL hs2 m2 hA
    rTrans hs2 p1 (rTrans hs2 p2 (rTrans hs2 p3 p4))
  let pConcl : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add (.mul A1 m1) (.var 15)) (.mul A2 m2)) w rfl rfl hs2
      (certCast (by simp [substNNF, substTerm, A1, A2, m1, m2, L1, L2, t2, substTerm_bin]) hEq)
  let pInner : CertRW (.or prem2 concl :: s1) :=
    closeNotLe rfl hs1
      (by simp [concl, freeVarsNNF, termVars, A1, A2, m1, m2, L1, L2, t2, termVars_binTerm])
      (fun f hf => by
        simp only [s1, List.mem_cons] at hf
        rcases hf with rfl | ht
        · simp [freeVarsNNF, termVars, A1, A2]
        · exact ringCtx_freeVars_nil f ht 14)
      pConcl
  let pBody : CertRW (.or prem1 (.or prem2 concl) :: ringCtx) :=
    closeNotLe rfl noShadowSeq_ringCtx
      (by simp [prem2, concl, freeVarsNNF, termVars, A1, A2, m1, m2, L1, L2, t2, termVars_binTerm])
      (fun f hf => ringCtx_freeVars_nil f hf 13)
      pInner
  rWrapAllVars [0, 1, 2, 3] _ (by decide) rfl pBody

/-- **A5 (Finite Exceptional-Set Mass Monotonicity):**
    `∀ m eps B k, m * eps ≤ B → k ≤ m → k * eps ≤ B`. -/
def twistExceptionalMassForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 13 (.mul (.var 0) (.var 1)) (.var 2))
         (.or (notLeFormW 14 (.var 3) (.var 0))
              (leFormW 15 (.mul (.var 3) (.var 1)) (.var 2))))

def certTwistExceptionalMassInRing : CertRW (twistExceptionalMassForm :: ringCtx) :=
  let m := Term.var 0; let eps := Term.var 1; let B := Term.var 2; let k := Term.var 3
  let prem1 := notLeFormW 13 (.mul m eps) B
  let prem2 := notLeFormW 14 k m
  let concl := leFormW 15 (.mul k eps) B
  let s1 := .neq (.add (.mul m eps) (.var 13)) B :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s2 := .neq (.add k (.var 14)) m :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let hB : CertRW (.eq (.add (.mul m eps) (.var 13)) B :: s2) := litHyp1 rfl noShadowSeq_ringCtx
  let hK : CertRW (.eq (.add k (.var 14)) m :: s2) := litHyp0 hs1
  let w := Term.add (.mul (.var 14) eps) (.var 13)
  let hEq : CertRW (.eq (.add (.mul k eps) w) B :: s2) :=
    let p1 := rSymm hs2 (rAddAssoc hs2 hr2 (.mul k eps) (.mul (.var 14) eps) (.var 13)
      (by decide) (by decide))
    let p2 := rAddCongL hs2 (.var 13)
      (rTrans hs2 (rSymm hs2 (rMulRDist hs2 hr2 k (.var 14) eps (by decide) (by decide) (by decide)))
        (rMulCongL hs2 eps hK))
    rTrans hs2 p1 (rTrans hs2 p2 hB)
  let pConcl : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add (.mul k eps) (.var 15)) B) w rfl rfl hs2
      (certCast (by simp [substNNF, substTerm, k, eps, B]) hEq)
  let pInner : CertRW (.or prem2 concl :: s1) :=
    closeNotLe rfl hs1
      (by simp [concl, freeVarsNNF, termVars, k, eps, B])
      (fun f hf => by
        simp only [s1, List.mem_cons] at hf
        rcases hf with rfl | ht
        · simp [freeVarsNNF, termVars, m, eps, B]
        · exact ringCtx_freeVars_nil f ht 14)
      pConcl
  let pBody : CertRW (.or prem1 (.or prem2 concl) :: ringCtx) :=
    closeNotLe rfl noShadowSeq_ringCtx
      (by simp [prem2, concl, freeVarsNNF, termVars, m, eps, B, k])
      (fun f hf => ringCtx_freeVars_nil f hf 13)
      pInner
  rWrapAllVars [0, 1, 2, 3] _ (by decide) rfl pBody

/-! ## Section 4. Track B (`09e2253e`): Conditional Moments, Signed Raster & Chart Bounds -/

/-- **B1 (`Tree3JoinedCenterCell.cell_on_law` + `Tree3JoinedCenterAccumulator.final_mean`):**
    `∀ acc target N err stepErr, acc ≤ target + N * err → stepErr ≤ err → acc + stepErr ≤ target + (N + 1) * err`.
    Exact inductive accumulation step preserving per-cell `2^(-r129)` mean error across `r153` cells. -/
def conditionalMomentStepErrorForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (notLeFormW 13 (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3))))
         (.or (notLeFormW 14 (.var 4) (.var 3))
              (leFormW 15 (.add (.var 0) (.var 4)) (.add (.var 1) (.mul (.succ (.var 2)) (.var 3))))))

def certConditionalMomentStepErrorInRing : CertRW (conditionalMomentStepErrorForm :: ringCtx) :=
  let acc := Term.var 0; let target := Term.var 1; let N := Term.var 2
  let err := Term.var 3; let stepErr := Term.var 4
  let prem1 := notLeFormW 13 acc (.add target (.mul N err))
  let prem2 := notLeFormW 14 stepErr err
  let concl := leFormW 15 (.add acc stepErr) (.add target (.mul (.succ N) err))
  let s1 := .neq (.add acc (.var 13)) (.add target (.mul N err)) :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s2 := .neq (.add stepErr (.var 14)) err :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let hAcc : CertRW (.eq (.add acc (.var 13)) (.add target (.mul N err)) :: s2) :=
    litHyp1 rfl noShadowSeq_ringCtx
  let hStep : CertRW (.eq (.add stepErr (.var 14)) err :: s2) := litHyp0 hs1
  let w := Term.add (.var 13) (.var 14)
  -- `(acc + stepErr) + (v13 + v14) = (acc + v13) + (stepErr + v14) = (target + N*err) + err = target + S(N)*err`
  let hEq : CertRW (.eq (.add (.add acc stepErr) w) (.add target (.mul (.succ N) err)) :: s2) :=
    let p1 := rAddFourMid hs2 hr2 acc stepErr (.var 13) (.var 14)
      (by decide) (by decide) (by decide)
    let p2 := rAddCong hs2 hAcc hStep
    let p3 := rAddAssoc hs2 hr2 target (.mul N err) err (by decide) (by decide)
    let p4 := rAddCongR hs2 target (rSymm hs2 (rMulSuccL hs2 hr2 N err (by decide)))
    rTrans hs2 p1 (rTrans hs2 p2 (rTrans hs2 p3 p4))
  let pConcl : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add (.add acc stepErr) (.var 15)) (.add target (.mul (.succ N) err))) w
      rfl rfl hs2
      (certCast (by simp [substNNF, substTerm, acc, target, N, err, stepErr]) hEq)
  let pInner : CertRW (.or prem2 concl :: s1) :=
    closeNotLe rfl hs1
      (by simp [concl, freeVarsNNF, termVars, acc, target, N, err, stepErr])
      (fun f hf => by
        simp only [s1, List.mem_cons] at hf
        rcases hf with rfl | ht
        · simp [freeVarsNNF, termVars, acc, target, N, err]
        · exact ringCtx_freeVars_nil f ht 14)
      pConcl
  let pBody : CertRW (.or prem1 (.or prem2 concl) :: ringCtx) :=
    closeNotLe rfl noShadowSeq_ringCtx
      (by simp [prem2, concl, freeVarsNNF, termVars, acc, target, N, err, stepErr])
      (fun f hf => ringCtx_freeVars_nil f hf 13)
      pInner
  rWrapAllVars [0, 1, 2, 3, 4] _ (by decide) rfl pBody

/-- **B2 (`Tree3D4SignedRasterDigitsRealized` row-major raster address range):**
    `∀ stride X Y, X < stride → Y < stride → X + stride * Y < stride * stride`.
    Covers BOTH actual stage crops: old `X + (2Rd)Y < (2Rd)^2` and new `(x+D) + (2SD)(y+D) < (2SD)^2`. -/
def signedRasterAddressRangeForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (notLtFormW 13 (.var 1) (.var 0))
         (.or (notLtFormW 14 (.var 2) (.var 0))
              (ltFormW 15 (.add (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.var 0)))))

def certSignedRasterAddressRangeInRing : CertRW (signedRasterAddressRangeForm :: ringCtx) :=
  let stride := Term.var 0; let X := Term.var 1; let Y := Term.var 2
  let prem1 := notLtFormW 13 X stride
  let prem2 := notLtFormW 14 Y stride
  let concl := ltFormW 15 (.add X (.mul stride Y)) (.mul stride stride)
  let s1 := .neq (.add X (.succ (.var 13))) stride :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s2 := .neq (.add Y (.succ (.var 14))) stride :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let hX : CertRW (.eq (.add X (.succ (.var 13))) stride :: s2) := litHyp1 rfl noShadowSeq_ringCtx
  let hY : CertRW (.eq (.add Y (.succ (.var 14))) stride :: s2) := litHyp0 hs1
  let w := Term.add (.var 13) (.mul stride (.var 14))
  -- `(X + stride*Y) + S(v13 + stride*v14)`
  -- `= (X + stride*Y) + (S(v13) + stride*v14)`
  -- `= (X + S(v13)) + (stride*Y + stride*v14)`
  -- `= stride + stride*(Y + v14) = stride*S(Y + v14) = stride*(Y + S(v14)) = stride*stride`
  let hEq : CertRW (.eq (.add (.add X (.mul stride Y)) (.succ w)) (.mul stride stride) :: s2) :=
    let p1 := rAddCongR hs2 (.add X (.mul stride Y))
      (rSymm hs2 (rAddSuccL hs2 hr2 (.var 13) (.mul stride (.var 14)) (by decide)))
    let p2 := rAddFourMid hs2 hr2 X (.mul stride Y) (.succ (.var 13)) (.mul stride (.var 14))
      (by decide) (by decide) (by decide)
    let p3 := rAddCong hs2 hX (rSymm hs2 (rMulLDist hs2 hr2 stride Y (.var 14) (by decide) (by decide)))
    let p4 := rAddComm hs2 hr2 stride (.mul stride (.add Y (.var 14))) (by decide)
    let p5 := rSymm hs2 (rMulSuccR hs2 stride (.add Y (.var 14)))
    let p6 := rMulCongR hs2 stride
      (rTrans hs2 (rSymm hs2 (rAddSuccR hs2 Y (.var 14))) hY)
    rTrans hs2 p1 (rTrans hs2 p2 (rTrans hs2 p3 (rTrans hs2 p4 (rTrans hs2 p5 p6))))
  let pConcl : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add (.add X (.mul stride Y)) (.succ (.var 15))) (.mul stride stride)) w
      rfl rfl hs2
      (certCast (by simp [substNNF, substTerm, stride, X, Y]) hEq)
  let pInner : CertRW (.or prem2 concl :: s1) :=
    closeNotLt rfl hs1
      (by simp [concl, freeVarsNNF, termVars, stride, X, Y])
      (fun f hf => by
        simp only [s1, List.mem_cons] at hf
        rcases hf with rfl | ht
        · simp [freeVarsNNF, termVars, X, stride]
        · exact ringCtx_freeVars_nil f ht 14)
      pConcl
  let pBody : CertRW (.or prem1 (.or prem2 concl) :: ringCtx) :=
    closeNotLt rfl noShadowSeq_ringCtx
      (by simp [prem2, concl, freeVarsNNF, termVars, stride, X, Y])
      (fun f hf => ringCtx_freeVars_nil f hf 13)
      pInner
  rWrapAllVars [0, 1, 2] _ (by decide) rfl pBody

/-- **B3 (`Tree3D4SignedRasterDigits` Euclidean radix-5 quotient/remainder range):**
    `∀ q r, r < 5 → 5 * q + r < 5 * (q + 1)`. -/
def rasterRadix5RangeForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLtFormW 13 (.var 1) (binTerm 5))
         (ltFormW 15 (.add (.mul (binTerm 5) (.var 0)) (.var 1)) (.mul (binTerm 5) (.succ (.var 0)))))

def certRasterRadix5RangeInRing : CertRW (rasterRadix5RangeForm :: ringCtx) :=
  let q := Term.var 0; let r := Term.var 1; let t5 := binTerm 5
  let s1 := .neq (.add r (.succ (.var 13))) t5 :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr1 : HasRing s1 := hasRing_cons hasRing_self
  let hR : CertRW (.eq (.add r (.succ (.var 13))) t5 :: s1) := litHyp0 noShadowSeq_ringCtx
  let hEq : CertRW (.eq (.add (.add (.mul t5 q) r) (.succ (.var 13))) (.mul t5 (.succ q)) :: s1) :=
    rTrans hs1
      (rAddAssoc hs1 hr1 (.mul t5 q) r (.succ (.var 13))
        (by simp [maxVarTerm, t5, q, maxVarTerm_binTerm]) (by decide))
      (rTrans hs1
        (rAddCongR hs1 (.mul t5 q) hR)
        (rSymm hs1 (rMulSuccR hs1 t5 q)))
  let pConcl : CertRW (ltFormW 15 (.add (.mul t5 q) r) (.mul t5 (.succ q)) :: s1) :=
    certExNumIntro 15 (.eq (.add (.add (.mul t5 q) r) (.succ (.var 15))) (.mul t5 (.succ q)))
      (.var 13) rfl rfl hs1
      (certCast (by simp [substNNF, substTerm, q, r, t5, substTerm_bin]) hEq)
  let pBody := closeNotLt rfl noShadowSeq_ringCtx
    (by simp [freeVarsNNF, termVars, termVars_binTerm])
    (fun f hf => ringCtx_freeVars_nil f hf 13) pConcl
  rWrapAllVars [0, 1] _ (by decide) rfl pBody

/-- Compact LSB-first base-10 Horner term (`decTerm [d0, d1, ...] = d0 + 10 * (d1 + 10 * ...)`). -/
def decTerm : List Nat → Term
  | [] => .zero
  | d :: ds => .add (numeral d) (.mul (numeral 10) (decTerm ds))

/-- Standard natural value of an LSB-first base-10 digit list. -/
def decVal : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * decVal ds

/-- Carry-propagating equal-length LSB-first base-10 digit addition. -/
def decAddCarry : List Nat → List Nat → Nat → List Nat
  | [], [], c => if c == 0 then [] else [c]
  | a :: as, b :: bs, c =>
      let s := a + b + c
      (s % 10) :: decAddCarry as bs (s / 10)
  | _, _, _ => []

theorem termVars_numeral (n : Nat) : termVars (numeral n) = [] := by
  induction n with
  | zero => rfl
  | succ k ih => simp [numeral, termVars, ih]

theorem maxVarTerm_numeral (n : Nat) : maxVarTerm (numeral n) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [numeral, maxVarTerm, ih]

theorem evalTerm_numeral (ρ : Nat → Nat) (n : Nat) : evalTerm ρ (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [numeral, evalTerm, ih]

theorem termVars_decTerm (ds : List Nat) : termVars (decTerm ds) = [] := by
  induction ds with
  | nil => rfl
  | cons d tl ih => simp [decTerm, termVars, termVars_numeral, ih]

theorem maxVarTerm_decTerm (ds : List Nat) : maxVarTerm (decTerm ds) = 0 := by
  induction ds with
  | nil => rfl
  | cons d tl ih => simp [decTerm, maxVarTerm, maxVarTerm_numeral, ih]

theorem evalTerm_decTerm (ρ : Nat → Nat) (ds : List Nat) : evalTerm ρ (decTerm ds) = decVal ds := by
  induction ds with
  | nil => rfl
  | cons d tl ih => simp [decTerm, decVal, evalTerm, evalTerm_numeral, ih]

private theorem termLen_decTerm_le : ∀ ds : List Nat, (∀ d ∈ ds, d ≤ 9) →
    termLen (decTerm ds) ≤ 24 * ds.length + 1
  | [], _ => by simp [decTerm, termLen]
  | d :: tl, h => by
    have hd : d ≤ 9 := h d List.mem_cons_self
    have htl := termLen_decTerm_le tl (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [decTerm, termLen, termLen_numeral, List.length_cons]
    omega

private theorem decAddCarry_digits_le : ∀ (as bs : List Nat) (c : Nat),
    as.length = bs.length → (∀ d ∈ as, d ≤ 9) → (∀ d ∈ bs, d ≤ 9) → c ≤ 1 →
    ∀ d ∈ decAddCarry as bs c, d ≤ 9
  | [], [], 0, _, _, _, _, d, hd => by simp [decAddCarry] at hd
  | [], [], 1, _, _, _, _, d, hd => by simp [decAddCarry] at hd; omega
  | [], [], c + 2, _, _, _, hc, _, _ => by omega
  | a :: as, b :: bs, c, hlen, ha, hb, hc, d, hd => by
    have ha0 : a ≤ 9 := ha a List.mem_cons_self
    have hb0 : b ≤ 9 := hb b List.mem_cons_self
    simp only [decAddCarry, List.mem_cons] at hd
    rcases hd with rfl | ht
    · omega
    · exact decAddCarry_digits_le as bs ((a + b + c) / 10)
        (by simp at hlen; exact hlen)
        (fun x hx => ha x (List.mem_cons_of_mem _ hx))
        (fun x hx => hb x (List.mem_cons_of_mem _ hx)) (by omega) d ht
  | _ :: _, [], _, hlen, _, _, _, _, _ => by simp at hlen
  | [], _ :: _, _, hlen, _, _, _, _, _ => by simp at hlen

private theorem decAddCarry_length_le : ∀ (as bs : List Nat) (c : Nat),
    as.length = bs.length → (decAddCarry as bs c).length ≤ as.length + 1
  | [], [], c, _ => by simp [decAddCarry]; split <;> simp
  | a :: as, b :: bs, c, hlen => by
    have htl := decAddCarry_length_le as bs ((a + b + c) / 10) (by simp at hlen; exact hlen)
    simp only [decAddCarry, List.length_cons] at htl ⊢
    omega
  | _ :: _, [], _, hlen => by simp at hlen
  | [], _ :: _, _, hlen => by simp at hlen

/-- Step 1 of decimal addition: `(decTerm (a::as) + decTerm (b::bs)) + c = ((a+b)+c) + 10*(as+bs)`. -/
private def decStepGroup (a b c : Nat) (as bs : List Nat) :
    CertRW (.eq (.add (.add (decTerm (a :: as)) (decTerm (b :: bs))) (numeral c))
                (.add (.add (.add (numeral a) (numeral b)) (numeral c))
                      (.mul (numeral 10) (.add (decTerm as) (decTerm bs)))) :: ringCtx) :=
  let hs := noShadowSeq_ringCtx; let hr := hasRing_self; let t10 := numeral 10
  have h10 : maxVarTerm t10 < 20 := by rw [maxVarTerm_numeral]; omega
  have hda : maxVarTerm (numeral a) < 20 := by rw [maxVarTerm_numeral]; omega
  have hdb : maxVarTerm (numeral b) < 20 := by rw [maxVarTerm_numeral]; omega
  have hdc : maxVarTerm (numeral c) < 20 := by rw [maxVarTerm_numeral]; omega
  have hAs : maxVarTerm (decTerm as) < 20 := by rw [maxVarTerm_decTerm]; omega
  have h10As : maxVarTerm (.mul t10 (decTerm as)) < 20 := by
    simp [maxVarTerm, t10, maxVarTerm_numeral, maxVarTerm_decTerm]
  let pFour := rAddFourMid hs hr (numeral a) (.mul t10 (decTerm as)) (numeral b) (.mul t10 (decTerm bs))
    hda h10As hdb
  let pFact := rSymm hs (rMulLDist hs hr t10 (decTerm as) (decTerm bs) h10 hAs)
  rTrans hs (rAddCongL hs (numeral c) (rTrans hs pFour (rAddCongR hs (.add (numeral a) (numeral b)) pFact)))
    (rTrans hs (rAddAssoc hs hr (.add (numeral a) (numeral b)) (.mul t10 (.add (decTerm as) (decTerm bs))) (numeral c)
        (by simp [maxVarTerm, maxVarTerm_numeral]) (by simp [maxVarTerm, t10, maxVarTerm_numeral, maxVarTerm_decTerm]))
      (rTrans hs (rAddCongR hs (.add (numeral a) (numeral b))
          (rAddComm hs hr (.mul t10 (.add (decTerm as) (decTerm bs))) (numeral c)
            (by simp [maxVarTerm, t10, maxVarTerm_numeral, maxVarTerm_decTerm])))
        (rSymm hs (rAddAssoc hs hr (.add (numeral a) (numeral b)) (numeral c) (.mul t10 (.add (decTerm as) (decTerm bs)))
          (by simp [maxVarTerm, maxVarTerm_numeral]) hdc))))

/-- Step 2 of decimal addition: `(a + b) + c = ((a+b+c)%10) + 10*((a+b+c)/10)`. -/
private def decStepDigit (a b c : Nat) (ha0 : a ≤ 9) (hb0 : b ≤ 9) (hc : c ≤ 1) :
    CertRW (.eq (.add (.add (numeral a) (numeral b)) (numeral c))
                (.add (numeral ((a + b + c) % 10)) (.mul (numeral 10) (numeral ((a + b + c) / 10)))) :: ringCtx) :=
  let hs := noShadowSeq_ringCtx; let hr := hasRing_self; let t10 := numeral 10
  have h10 : maxVarTerm t10 < 20 := by rw [maxVarTerm_numeral]; omega
  let pSum : CertRW (.eq (.add (.add (numeral a) (numeral b)) (numeral c)) (numeral (a + b + c)) :: ringCtx) :=
    rTrans hs (rAddCongL hs (numeral c) (rLift rfl hs (certNumeralAdd a b)))
      (rLift rfl hs (certNumeralAdd (a + b) c))
  if hq0 : (a + b + c) / 10 = 0 then
    have hds : (a + b + c) % 10 = a + b + c := by omega
    let p0 : CertRW (.eq (.add (numeral ((a + b + c) % 10)) (.mul t10 (numeral 0))) (numeral ((a + b + c) % 10)) :: ringCtx) :=
      rTrans hs (rAddCongR hs (numeral ((a + b + c) % 10)) (rMulZeroR hs t10)) (rAddZeroR hs (numeral ((a + b + c) % 10)))
    let p0' : CertRW (.eq (numeral (a + b + c)) (.add (numeral ((a + b + c) % 10)) (.mul t10 (numeral 0))) :: ringCtx) :=
      certCast (by rw [hds]) (rSymm hs p0)
    certCast (by simp [hq0, t10]) (rTrans hs pSum p0')
  else
    have hq1 : (a + b + c) / 10 = 1 := by omega
    have hds : (a + b + c) % 10 + 10 = a + b + c := by omega
    let p1 : CertRW (.eq (.add (numeral ((a + b + c) % 10)) (.mul t10 (numeral 1))) (numeral ((a + b + c) % 10 + 10)) :: ringCtx) :=
      rTrans hs (rAddCongR hs (numeral ((a + b + c) % 10)) (rMulOneR hs hr t10 h10))
        (rLift rfl hs (certNumeralAdd ((a + b + c) % 10) 10))
    let p1' : CertRW (.eq (numeral (a + b + c)) (.add (numeral ((a + b + c) % 10)) (.mul t10 (numeral 1))) :: ringCtx) :=
      certCast (by rw [hds]) (rSymm hs p1)
    certCast (by simp [hq1, t10]) (rTrans hs pSum p1')

/-- Step 3 of decimal addition: `(d + 10*q) + 10*(as+bs) = d + 10*res` given `(as+bs) + q = res`. -/
private def decStepCombine (d q : Nat) (as bs res : List Nat)
    (pIH : CertRW (.eq (.add (.add (decTerm as) (decTerm bs)) (numeral q)) (decTerm res) :: ringCtx)) :
    CertRW (.eq (.add (.add (numeral d) (.mul (numeral 10) (numeral q)))
                      (.mul (numeral 10) (.add (decTerm as) (decTerm bs))))
                (decTerm (d :: res)) :: ringCtx) :=
  let hs := noShadowSeq_ringCtx; let hr := hasRing_self; let t10 := numeral 10
  have h10 : maxVarTerm t10 < 20 := by rw [maxVarTerm_numeral]; omega
  have hdd : maxVarTerm (numeral d) < 20 := by rw [maxVarTerm_numeral]; omega
  let pA := rAddAssoc hs hr (numeral d) (.mul t10 (numeral q)) (.mul t10 (.add (decTerm as) (decTerm bs)))
    hdd (by simp [maxVarTerm, t10, maxVarTerm_numeral])
  let pB := rTrans hs (rAddComm hs hr (.mul t10 (numeral q)) (.mul t10 (.add (decTerm as) (decTerm bs)))
      (by simp [maxVarTerm, t10, maxVarTerm_numeral]))
    (rTrans hs (rSymm hs (rMulLDist hs hr t10 (.add (decTerm as) (decTerm bs)) (numeral q) h10
        (by simp [maxVarTerm, maxVarTerm_decTerm])))
      (rMulCongR hs t10 pIH))
  rTrans hs pA (rAddCongR hs (numeral d) pB)

/-- Certified base-10 digit-list addition with carry `c ∈ {0, 1}` inside `ringCtx`:
    `(decTerm as + decTerm bs) + numeral c = decTerm (decAddCarry as bs c)`. -/
private def certDecAddCarry : ∀ (as bs : List Nat) (c : Nat),
    as.length = bs.length → (∀ d ∈ as, d ≤ 9) → (∀ d ∈ bs, d ≤ 9) → c ≤ 1 →
    CertRW (.eq (.add (.add (decTerm as) (decTerm bs)) (numeral c))
                (decTerm (decAddCarry as bs c)) :: ringCtx)
  | [], [], 0, _, _, _, _ =>
    let hs := noShadowSeq_ringCtx
    rTrans hs (rAddZeroR hs (.add .zero .zero)) (rAddZeroR hs .zero)
  | [], [], 1, _, _, _, _ =>
    let hs := noShadowSeq_ringCtx; let hr := hasRing_self
    let p1 := rAddCongL hs (numeral 1) (rAddZeroR hs .zero)
    let p2 := rTrans hs (rAddComm hs hr .zero (numeral 1) (by decide)) (rAddZeroR hs (numeral 1))
    let p3 := rSymm hs (rTrans hs (rAddCongR hs (numeral 1) (rMulZeroR hs (numeral 10))) (rAddZeroR hs (numeral 1)))
    rTrans hs p1 (rTrans hs p2 p3)
  | [], [], c + 2, _, _, _, hc => False.elim (by omega)
  | a :: as, b :: bs, c, hlen, ha, hb, hc =>
    let hs := noShadowSeq_ringCtx
    have hlen' : as.length = bs.length := by simp at hlen; exact hlen
    have ha0 : a ≤ 9 := ha a List.mem_cons_self
    have hb0 : b ≤ 9 := hb b List.mem_cons_self
    have has : ∀ x ∈ as, x ≤ 9 := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have hbs : ∀ x ∈ bs, x ≤ 9 := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    let pIH := certDecAddCarry as bs ((a + b + c) / 10) hlen' has hbs (by omega)
    let pG1 := decStepGroup a b c as bs
    let pDigit := decStepDigit a b c ha0 hb0 hc
    let pComb := decStepCombine ((a + b + c) % 10) ((a + b + c) / 10) as bs
      (decAddCarry as bs ((a + b + c) / 10)) pIH
    rTrans hs pG1 (rTrans hs (rAddCongL hs (.mul (numeral 10) (.add (decTerm as) (decTerm bs))) pDigit) pComb)
  | _ :: _, [], _, hlen, _, _, _ => False.elim (by simp at hlen)
  | [], _ :: _, _, hlen, _, _, _ => False.elim (by simp at hlen)

private theorem trans_le_sum {side : List NNFForm} (hside : noShadowSeq side) {a b c : Term}
    {p1 : CertRW (.eq a b :: side)} {p2 : CertRW (.eq b c :: side)} {M1 M2 : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 1000) (hb : termLen b ≤ 1000) (hc : termLen c ≤ 1000)
    (h1 : rwLen p1.1 ≤ M1) (h2 : rwLen p2.1 ≤ M2) :
    rwLen (rTrans hside p1 p2).1 ≤ M1 + M2 + 70000 := by
  have := rTrans_rwLen_le hside p1 p2 hW ha hb hc; omega

private theorem symm_le_add {side : List NNFForm} (hside : noShadowSeq side) {s t : Term}
    {p : CertRW (.eq s t :: side)} {M : Nat}
    (hW : seqWidth side ≤ 6000) (hs : termLen s ≤ 1000) (ht : termLen t ≤ 1000)
    (h1 : rwLen p.1 ≤ M) :
    rwLen (rSymm hside p).1 ≤ M + 50000 := by
  have := rSymm_rwLen_le hside p hW hs ht; omega

private theorem succCong_le_add {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    {p : CertRW (.eq a b :: side)} {M : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 800) (hb : termLen b ≤ 800)
    (h1 : rwLen p.1 ≤ M) :
    rwLen (rSuccCong hside p).1 ≤ M + 50000 := by
  have := rSuccCong_rwLen_le hside p hW ha hb; omega

private theorem addCongL_le_add {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (c : Term) {p : CertRW (.eq a b :: side)} {M : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500)
    (h1 : rwLen p.1 ≤ M) :
    rwLen (rAddCongL hside c p).1 ≤ M + 50000 := by
  have := rAddCongL_rwLen_le hside c p hW ha hb hc; omega

private theorem addCongR_le_add {side : List NNFForm} (hside : noShadowSeq side) (a : Term)
    {b c : Term} {p : CertRW (.eq b c :: side)} {M : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500)
    (h1 : rwLen p.1 ≤ M) :
    rwLen (rAddCongR hside a p).1 ≤ M + 50000 := by
  have := rAddCongR_rwLen_le hside a p hW ha hb hc; omega

private theorem addCong_le_sum {side : List NNFForm} (hside : noShadowSeq side) {a b c d : Term}
    {p1 : CertRW (.eq a b :: side)} {p2 : CertRW (.eq c d :: side)} {M1 M2 : Nat}
    (hW : seqWidth side ≤ 6000)
    (ha : termLen a ≤ 400) (hb : termLen b ≤ 400) (hc : termLen c ≤ 400) (hd : termLen d ≤ 400)
    (h1 : rwLen p1.1 ≤ M1) (h2 : rwLen p2.1 ≤ M2) :
    rwLen (rAddCong hside p1 p2).1 ≤ M1 + M2 + 170000 := by
  have := rAddCong_rwLen_le hside p1 p2 hW ha hb hc hd; omega

private theorem mulCongL_le_add {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (c : Term) {p : CertRW (.eq a b :: side)} {M : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500)
    (h1 : rwLen p.1 ≤ M) :
    rwLen (rMulCongL hside c p).1 ≤ M + 50000 := by
  have := rMulCongL_rwLen_le hside c p hW ha hb hc; omega

private theorem mulCongR_le_add {side : List NNFForm} (hside : noShadowSeq side) (a : Term)
    {b c : Term} {p : CertRW (.eq b c :: side)} {M : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500)
    (h1 : rwLen p.1 ≤ M) :
    rwLen (rMulCongR hside a p).1 ≤ M + 50000 := by
  have := rMulCongR_rwLen_le hside a p hW ha hb hc; omega

private theorem cast_le {Γ Δ : List NNFForm} {h : Γ = Δ} {p : CertRW Γ} {M : Nat}
    (hp : rwLen p.1 ≤ M) : rwLen (certCast h p).1 ≤ M := by
  rw [certCast_rwLen]; exact hp

private theorem decStepGroup_rwLen_le (a b c : Nat) (as bs : List Nat)
    (ha0 : a ≤ 9) (hb0 : b ≤ 9) (hc : c ≤ 1)
    (hAsL : termLen (decTerm as) ≤ 145) (hBsL : termLen (decTerm bs) ≤ 145) :
    rwLen (decStepGroup a b c as bs).1 ≤ 2000000 := by
  unfold decStepGroup; dsimp only
  have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  refine Nat.le_trans (trans_le_sum noShadowSeq_ringCtx hW
    (by simp [decTerm, termLen, termLen_numeral]; omega)
    (by simp [termLen, termLen_numeral]; omega)
    (by simp [termLen, termLen_numeral]; omega)
    (addCongL_le_add _ _ hW
      (by simp [decTerm, termLen, termLen_numeral]; omega)
      (by simp [termLen, termLen_numeral]; omega)
      (by simp [termLen_numeral]; omega)
      (trans_le_sum _ hW
        (by simp [decTerm, termLen, termLen_numeral]; omega)
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen, termLen_numeral]; omega)
        (rAddFourMid_rwLen_le _ _ _ _ _ _ _ _ _ hW
          (by simp [termLen_numeral]; omega) (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen_numeral]; omega) (by simp [termLen, termLen_numeral]; omega))
        (addCongR_le_add _ _ hW
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen, termLen_numeral]; omega)
          (symm_le_add _ hW
            (by simp [termLen, termLen_numeral]; omega) (by simp [termLen, termLen_numeral]; omega)
            (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW (by simp [termLen_numeral]) (by omega) (by omega))))))
    (trans_le_sum _ hW
      (by simp [termLen, termLen_numeral]; omega)
      (by simp [termLen, termLen_numeral]; omega)
      (by simp [termLen, termLen_numeral]; omega)
      (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen_numeral]; omega))
      (trans_le_sum _ hW
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen, termLen_numeral]; omega)
        (addCongR_le_add _ _ hW
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen, termLen_numeral]; omega)
          (rAddComm_rwLen_le _ _ _ _ _ hW
            (by simp [termLen, termLen_numeral]; omega) (by simp [termLen_numeral]; omega)))
        (symm_le_add _ hW
          (by simp [termLen, termLen_numeral]; omega) (by simp [termLen, termLen_numeral]; omega)
          (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW
            (by simp [termLen, termLen_numeral]; omega) (by simp [termLen_numeral]; omega)
            (by simp [termLen, termLen_numeral]; omega)))))) (by decide)

private theorem decStepDigit_rwLen_le (a b c : Nat) (ha0 : a ≤ 9) (hb0 : b ≤ 9) (hc : c ≤ 1) :
    rwLen (decStepDigit a b c ha0 hb0 hc).1 ≤ 1200000 := by
  unfold decStepDigit; dsimp only
  have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hAddAB : rwLen (certNumeralAdd a b).1 ≤ 240000 :=
    Nat.le_trans (certNumeralAdd_rwLen_le a b)
      (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1200 (show a + b + 1 ≤ 20 by omega))
        (show b + 1 ≤ 10 by omega)) (by decide))
  have hAddABC : rwLen (certNumeralAdd (a + b) c).1 ≤ 48000 :=
    Nat.le_trans (certNumeralAdd_rwLen_le (a + b) c)
      (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1200 (show a + b + c + 1 ≤ 20 by omega))
        (show c + 1 ≤ 2 by omega)) (by decide))
  have hAddD10 : rwLen (certNumeralAdd ((a + b + c) % 10) 10).1 ≤ 264000 :=
    Nat.le_trans (certNumeralAdd_rwLen_le ((a + b + c) % 10) 10)
      (Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 1200 (show (a + b + c) % 10 + 10 + 1 ≤ 20 by omega))
        (show 10 + 1 ≤ 11 by decide)) (by decide))
  split
  · refine Nat.le_trans (cast_le (trans_le_sum _ hW
      (by simp [termLen, termLen_numeral]; omega)
      (by simp [termLen_numeral]; omega)
      (by simp [termLen, termLen_numeral]; omega)
      (trans_le_sum _ hW
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen_numeral]; omega)
        (addCongL_le_add _ _ hW
          (by simp [termLen, termLen_numeral]; omega) (by simp [termLen_numeral]; omega)
          (by simp [termLen_numeral]; omega) (by rw [rLift_rwLen]; exact hAddAB))
        (by rw [rLift_rwLen]; exact hAddABC))
      (cast_le (symm_le_add _ hW
        (by simp [termLen, termLen_numeral]; omega) (by simp [termLen_numeral]; omega)
        (trans_le_sum _ hW
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen_numeral]; omega)
          (addCongR_le_add _ _ hW
            (by simp [termLen_numeral]; omega) (by decide) (by decide)
            (rMulZeroR_rwLen_le _ _ (by simp [termLen_numeral])))
          (rAddZeroR_rwLen_le _ _ (by simp [termLen_numeral]; omega))))))) (by decide)
  · refine Nat.le_trans (cast_le (trans_le_sum _ hW
      (by simp [termLen, termLen_numeral]; omega)
      (by simp [termLen_numeral]; omega)
      (by simp [termLen, termLen_numeral]; omega)
      (trans_le_sum _ hW
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen_numeral]; omega)
        (addCongL_le_add _ _ hW
          (by simp [termLen, termLen_numeral]; omega) (by simp [termLen_numeral]; omega)
          (by simp [termLen_numeral]; omega) (by rw [rLift_rwLen]; exact hAddAB))
        (by rw [rLift_rwLen]; exact hAddABC))
      (cast_le (symm_le_add _ hW
        (by simp [termLen, termLen_numeral]; omega) (by simp [termLen_numeral]; omega)
        (trans_le_sum _ hW
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen_numeral]; omega)
          (addCongR_le_add _ _ hW
            (by simp [termLen_numeral]; omega) (by decide) (by decide)
            (rMulOneR_rwLen_le _ _ _ _ hW (by simp [termLen_numeral])))
          (by rw [rLift_rwLen]; exact hAddD10)))))) (by decide)

private theorem decStepCombine_rwLen_le (d q : Nat) (as bs res : List Nat)
    {pIH : CertRW (.eq (.add (.add (decTerm as) (decTerm bs)) (numeral q)) (decTerm res) :: ringCtx)}
    {M : Nat} (hd : d ≤ 9) (hq : q ≤ 1)
    (hAsL : termLen (decTerm as) ≤ 145) (hBsL : termLen (decTerm bs) ≤ 145)
    (hResL : termLen (decTerm res) ≤ 170) (hIH : rwLen pIH.1 ≤ M) :
    rwLen (decStepCombine d q as bs res pIH).1 ≤ M + 700000 := by
  unfold decStepCombine; dsimp only
  have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  refine Nat.le_trans (trans_le_sum noShadowSeq_ringCtx hW
    (by simp [termLen, termLen_numeral]; omega)
    (by simp [termLen, termLen_numeral]; omega)
    (by simp [decTerm, termLen, termLen_numeral]; omega)
    (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW
      (by simp [termLen_numeral]; omega)
      (by simp [termLen, termLen_numeral]; omega)
      (by simp [termLen, termLen_numeral]; omega))
    (addCongR_le_add _ _ hW
      (by simp [termLen_numeral]; omega)
      (by simp [termLen, termLen_numeral]; omega)
      (by simp [termLen, termLen_numeral]; omega)
      (trans_le_sum _ hW
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen, termLen_numeral]; omega)
        (rAddComm_rwLen_le _ _ _ _ _ hW
          (by simp [termLen, termLen_numeral]; omega) (by simp [termLen, termLen_numeral]; omega))
        (trans_le_sum _ hW
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen, termLen_numeral]; omega)
          (symm_le_add _ hW
            (by simp [termLen, termLen_numeral]; omega) (by simp [termLen, termLen_numeral]; omega)
            (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW
              (by simp [termLen_numeral]) (by simp [termLen]; omega) (by simp [termLen_numeral]; omega)))
          (mulCongR_le_add _ _ hW
            (by simp [termLen_numeral]) (by simp [termLen, termLen_numeral]; omega) (by omega)
            hIH))))) ?_
  omega

private theorem certDecAddCarry_rwLen_le : ∀ (as bs : List Nat) (c : Nat)
    (hlen : as.length = bs.length) (ha : ∀ d ∈ as, d ≤ 9) (hb : ∀ d ∈ bs, d ≤ 9) (hc : c ≤ 1),
    as.length ≤ 7 →
    rwLen (certDecAddCarry as bs c hlen ha hb hc).1 ≤ 6000000 * (as.length + 1)
  | [], [], 0, _, _, _, _, _ => by
    unfold certDecAddCarry; dsimp only
    have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
    refine Nat.le_trans (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
      (rAddZeroR_rwLen_le _ _ (by decide)) (rAddZeroR_rwLen_le _ _ (by decide))) (by decide)
  | [], [], 1, _, _, _, _, _ => by
    unfold certDecAddCarry; dsimp only
    have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
    refine Nat.le_trans (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
      (addCongL_le_add _ _ hW (by decide) (by decide) (by decide) (rAddZeroR_rwLen_le _ _ (by decide)))
      (trans_le_sum _ hW (by decide) (by decide) (by decide)
        (trans_le_sum _ hW (by decide) (by decide) (by decide)
          (rAddComm_rwLen_le _ _ _ _ _ hW (by decide) (by decide))
          (rAddZeroR_rwLen_le _ _ (by decide)))
        (symm_le_add _ hW (by decide) (by decide)
          (trans_le_sum _ hW (by decide) (by decide) (by decide)
            (addCongR_le_add _ _ hW (by decide) (by decide) (by decide) (rMulZeroR_rwLen_le _ _ (by decide)))
            (rAddZeroR_rwLen_le _ _ (by decide)))))) (by decide)
  | [], [], c + 2, _, _, _, hc, _ => False.elim (by omega)
  | a :: as, b :: bs, c, hlen, ha, hb, hc, hL => by
    unfold certDecAddCarry; dsimp only
    have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
    have hlen' : as.length = bs.length := by simp at hlen; exact hlen
    have ha0 : a ≤ 9 := ha a List.mem_cons_self
    have hb0 : b ≤ 9 := hb b List.mem_cons_self
    have has : ∀ x ∈ as, x ≤ 9 := fun x hx => ha x (List.mem_cons_of_mem _ hx)
    have hbs : ∀ x ∈ bs, x ≤ 9 := fun x hx => hb x (List.mem_cons_of_mem _ hx)
    have hAsL : termLen (decTerm as) ≤ 145 := by
      have := termLen_decTerm_le as has; simp at hL; omega
    have hBsL : termLen (decTerm bs) ≤ 145 := by
      have := termLen_decTerm_le bs hbs; simp at hL; omega
    have hResL : termLen (decTerm (decAddCarry as bs ((a + b + c) / 10))) ≤ 170 := by
      have h1 := termLen_decTerm_le _ (decAddCarry_digits_le as bs ((a + b + c) / 10) hlen' has hbs (by omega))
      have h2 := decAddCarry_length_le as bs ((a + b + c) / 10) hlen'
      simp at hL; omega
    have hIH := certDecAddCarry_rwLen_le as bs ((a + b + c) / 10) hlen' has hbs (by omega) (by simp at hL; omega)
    refine Nat.le_trans (trans_le_sum noShadowSeq_ringCtx hW
      (by simp [decTerm, termLen, termLen_numeral]; omega)
      (by simp [termLen, termLen_numeral]; omega)
      (by simp [decAddCarry, decTerm, termLen, termLen_numeral]; omega)
      (decStepGroup_rwLen_le a b c as bs ha0 hb0 hc hAsL hBsL)
      (trans_le_sum noShadowSeq_ringCtx hW
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [decAddCarry, decTerm, termLen, termLen_numeral]; omega)
        (addCongL_le_add _ _ hW
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen, termLen_numeral]; omega)
          (by simp [termLen, termLen_numeral]; omega)
          (decStepDigit_rwLen_le a b c ha0 hb0 hc))
        (decStepCombine_rwLen_le ((a + b + c) % 10) ((a + b + c) / 10) as bs _ (by omega) (by omega) hAsL hBsL hResL hIH))) ?_
    simp only [List.length_cons]
    omega
  | _ :: _, [], _, hlen, _, _, _, _ => False.elim (by simp at hlen)
  | [], _ :: _, _, hlen, _, _, _, _ => False.elim (by simp at hlen)

/-- Certified strict decimal inequality `decTerm as < decTerm bs` via witness `(w0 :: ws)` (`w0 < 9`),
    using ONLY `certDecAddCarry` + `rAddSuccL` + `rAddZeroR` inside `ringCtx`. -/
private def certDecLt (as : List Nat) (w0 : Nat) (ws bs : List Nat)
    (hlen : as.length = (w0 :: ws).length)
    (ha : ∀ d ∈ as, d ≤ 9) (hw0 : w0 ≤ 8) (hws : ∀ d ∈ ws, d ≤ 9)
    (hsum : decAddCarry as ((w0 + 1) :: ws) 0 = bs) :
    CertRW (ltFormW 15 (decTerm as) (decTerm bs) :: ringCtx) :=
  let hs := noShadowSeq_ringCtx; let hr := hasRing_self
  have hw' : ∀ d ∈ (w0 + 1) :: ws, d ≤ 9 := fun d hd => by
    simp only [List.mem_cons] at hd
    rcases hd with rfl | ht; omega; exact hws d ht
  let pSucc : CertRW (.eq (.succ (decTerm (w0 :: ws))) (decTerm ((w0 + 1) :: ws)) :: ringCtx) :=
    rSymm hs (rAddSuccL hs hr (numeral w0) (.mul (numeral 10) (decTerm ws))
      (by rw [maxVarTerm_numeral]; omega))
  let pAdd0 : CertRW (.eq (.add (decTerm as) (decTerm ((w0 + 1) :: ws))) (decTerm bs) :: ringCtx) :=
    certCast (by rw [hsum])
      (rTrans hs (rSymm hs (rAddZeroR hs (.add (decTerm as) (decTerm ((w0 + 1) :: ws)))))
        (certDecAddCarry as ((w0 + 1) :: ws) 0 (by simpa using hlen) ha hw' (by decide)))
  let pEq := rTrans hs (rAddCongR hs (decTerm as) pSucc) pAdd0
  certExNumIntro 15 (.eq (.add (decTerm as) (.succ (.var 15))) (decTerm bs)) (decTerm (w0 :: ws))
    rfl rfl hs
    (certCast (by
      simp [substNNF, substTerm,
        substTerm_of_not_mem (show 15 ∉ termVars (decTerm as) by rw [termVars_decTerm]; simp),
        substTerm_of_not_mem (show 15 ∉ termVars (decTerm bs) by rw [termVars_decTerm]; simp)]) pEq)

private theorem certDecLt_rwLen_le (as : List Nat) (w0 : Nat) (ws bs : List Nat)
    (hlen : as.length = (w0 :: ws).length)
    (ha : ∀ d ∈ as, d ≤ 9) (hw0 : w0 ≤ 8) (hws : ∀ d ∈ ws, d ≤ 9)
    (hsum : decAddCarry as ((w0 + 1) :: ws) 0 = bs) (hL : as.length ≤ 7) :
    rwLen (certDecLt as w0 ws bs hlen ha hw0 hws hsum).1 ≤ 6000000 * (as.length + 1) + 400000 := by
  unfold certDecLt; dsimp only
  have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hw' : ∀ d ∈ (w0 + 1) :: ws, d ≤ 9 := fun d hd => by
    simp only [List.mem_cons] at hd; rcases hd with rfl | ht; omega; exact hws d ht
  have hAsL : termLen (decTerm as) ≤ 170 := by
    have := termLen_decTerm_le as ha; omega
  have hWsL : termLen (decTerm ws) ≤ 145 := by
    have := termLen_decTerm_le ws hws; simp at hlen; omega
  have hBsL : termLen (decTerm bs) ≤ 195 := by
    rw [← hsum]
    have h1 := termLen_decTerm_le _ (decAddCarry_digits_le as ((w0 + 1) :: ws) 0 (by simpa using hlen) ha hw' (by decide))
    have h2 := decAddCarry_length_le as ((w0 + 1) :: ws) 0 (by simpa using hlen)
    omega
  refine Nat.le_trans (certExNumIntro_rwLen_le 15 _ _ rfl rfl noShadowSeq_ringCtx _ hW (by decide)
    (by simp [decTerm, termLen, termLen_numeral]; omega) (by simp [nnfLen, termLen]; omega)) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (trans_le_sum noShadowSeq_ringCtx hW
    (by simp [termLen, termLen_numeral]; omega)
    (by simp [termLen, termLen_numeral]; omega)
    (by omega)
    (addCongR_le_add _ _ hW (by omega)
      (by simp [termLen, termLen_numeral]; omega)
      (by simp [termLen, termLen_numeral]; omega)
      (symm_le_add _ hW
        (by simp [termLen, termLen_numeral]; omega)
        (by simp [termLen, termLen_numeral]; omega)
        (rAddSuccL_rwLen_le _ _ _ _ _ hW
          (by simp [termLen_numeral]; omega) (by simp [termLen, termLen_numeral]; omega))))
    (cast_le (trans_le_sum _ hW
      (by simp [decTerm, termLen, termLen_numeral]; omega)
      (by simp [decTerm, termLen, termLen_numeral]; omega)
      (by rw [hsum]; omega)
      (symm_le_add _ hW
        (by simp [decTerm, termLen, termLen_numeral]; omega)
        (by simp [decTerm, termLen, termLen_numeral]; omega)
        (rAddZeroR_rwLen_le _ _ (by simp [decTerm, termLen, termLen_numeral]; omega)))
      (certDecAddCarry_rwLen_le as ((w0 + 1) :: ws) 0 (by simpa using hlen) ha hw' (by decide) hL)))) 15000) ?_
  omega

/-- **B4 (`Tree3D4FundedSubtraction` exact length saving):** `9670453 < 12001925`
    in base-10 Horner form (`9,670,453 + S(2,331,471) = 12,001,925`). -/
def fundedSubtractionSavingForm : NNFForm :=
  ltFormW 15 (decTerm [3, 5, 4, 0, 7, 6, 9]) (decTerm [5, 2, 9, 1, 0, 0, 2, 1])

def certFundedSubtractionSavingInRing : CertRW (fundedSubtractionSavingForm :: ringCtx) :=
  certDecLt [3, 5, 4, 0, 7, 6, 9] 1 [7, 4, 1, 3, 3, 2] [5, 2, 9, 1, 0, 0, 2, 1]
    rfl (by decide) (by decide) (by decide) rfl

/-- **B5 (`selector-owner-kernel.json` exact ordered inequality count):** `15 * 14 = 210`. -/
def frontendOwnerPairsForm : NNFForm :=
  .eq (.mul (numeral 15) (numeral 14)) (numeral 210)

def certFrontendOwnerPairsInRing : CertRW (frontendOwnerPairsForm :: ringCtx) :=
  rLift rfl noShadowSeq_ringCtx (certNumeralMul 15 14)

/-- **B6 (`tree3-stage-joined-relative-literal-image.json` unique PC bound):** `155826 < 162354`
    in base-10 Horner form (`155,826 + S(6,527) = 162,354`). -/
def joinedCenterUniqueRowsForm : NNFForm :=
  ltFormW 15 (decTerm [6, 2, 8, 5, 5, 1]) (decTerm [4, 5, 3, 2, 6, 1])

def certJoinedCenterUniqueRowsInRing : CertRW (joinedCenterUniqueRowsForm :: ringCtx) :=
  certDecLt [6, 2, 8, 5, 5, 1] 7 [2, 5, 6, 0, 0] [4, 5, 3, 2, 6, 1]
    rfl (by decide) (by decide) (by decide) rfl

/-- **B7 (D4 221-clause bank & signed ASK PC ordering):** `44 < 221 ∧ 66802 < 68410`. -/
def d4BankAndAskOrderForm : NNFForm :=
  .and (ltFormW 15 (decTerm [4, 4, 0]) (decTerm [1, 2, 2]))
       (ltFormW 15 (decTerm [2, 0, 8, 6, 6]) (decTerm [0, 1, 4, 8, 6]))

private def certD4Bank44Lt221InRing :
    CertRW (ltFormW 15 (decTerm [4, 4, 0]) (decTerm [1, 2, 2]) :: ringCtx) :=
  certDecLt [4, 4, 0] 6 [7, 1] [1, 2, 2] rfl (by decide) (by decide) (by decide) rfl

private def certD4Ask66802Lt68410InRing :
    CertRW (ltFormW 15 (decTerm [2, 0, 8, 6, 6]) (decTerm [0, 1, 4, 8, 6]) :: ringCtx) :=
  certDecLt [2, 0, 8, 6, 6] 7 [0, 6, 1, 0] [0, 1, 4, 8, 6] rfl (by decide) (by decide) (by decide) rfl

def certD4BankAndAskOrderInRing : CertRW (d4BankAndAskOrderForm :: ringCtx) :=
  certAndIntro rfl rfl noShadowSeq_ringCtx
    certD4Bank44Lt221InRing certD4Ask66802Lt68410InRing

/-! ## Section 5. Conjoined 12-Theorem Portfolio Certificate, `rwLen < 2 ^ 24 < tower 5`, & `Nat` Extraction -/

/-- Unified 12-conjunct `NNFForm` combining all Track A (`07b792ca`) twist-separation laws
    and Track B (`09e2253e`) conditional-moment, signed-raster, frontend & chart bounds. -/
def r2TwistSeparationAndMomentsFullForm : NNFForm :=
  .and twistQuotientRangeForm
    (.and twistSlopeBandForm
      (.and twistStageReciprocalForm
        (.and multiTwistPairCountForm
          (.and twistExceptionalMassForm
            (.and conditionalMomentStepErrorForm
              (.and signedRasterAddressRangeForm
                (.and rasterRadix5RangeForm
                  (.and fundedSubtractionSavingForm
                    (.and frontendOwnerPairsForm
                      (.and joinedCenterUniqueRowsForm
                            d4BankAndAskOrderForm))))))))))

private theorem noShadow_and_of {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true) :
    noShadowingNNF [] [] (.and a b) = true := by
  simp [noShadowingNNF, ha, hb]

private theorem hns_A1 : noShadowingNNF [] [] twistQuotientRangeForm = true := by decide
private theorem hns_A2 : noShadowingNNF [] [] twistSlopeBandForm = true := by decide
private theorem hns_A3 : noShadowingNNF [] [] twistStageReciprocalForm = true := by decide
private theorem hns_A4 : noShadowingNNF [] [] multiTwistPairCountForm = true := by decide
private theorem hns_A5 : noShadowingNNF [] [] twistExceptionalMassForm = true := by decide
private theorem hns_B1 : noShadowingNNF [] [] conditionalMomentStepErrorForm = true := by decide
private theorem hns_B2 : noShadowingNNF [] [] signedRasterAddressRangeForm = true := by decide
private theorem hns_B3 : noShadowingNNF [] [] rasterRadix5RangeForm = true := by decide
private theorem hns_B4 : noShadowingNNF [] [] fundedSubtractionSavingForm = true := rfl
private theorem hns_B5 : noShadowingNNF [] [] frontendOwnerPairsForm = true := rfl
private theorem hns_B6 : noShadowingNNF [] [] joinedCenterUniqueRowsForm = true := rfl
private theorem hns_B7 : noShadowingNNF [] [] d4BankAndAskOrderForm = true := rfl

theorem r2TwistSeparationAndMomentsFull_noShadowing :
    noShadowingNNF [] [] r2TwistSeparationAndMomentsFullForm = true :=
  noShadow_and_of hns_A1 (noShadow_and_of hns_A2 (noShadow_and_of hns_A3
    (noShadow_and_of hns_A4 (noShadow_and_of hns_A5 (noShadow_and_of hns_B1
      (noShadow_and_of hns_B2 (noShadow_and_of hns_B3 (noShadow_and_of hns_B4
        (noShadow_and_of hns_B5 (noShadow_and_of hns_B6 hns_B7))))))))))

/-- Single shared-context derivation of all 12 theorems inside `ringCtx`. -/
def certR2TwistSeparationAndMomentsFullInRing :
    CertRW (r2TwistSeparationAndMomentsFullForm :: ringCtx) :=
  let h10 := noShadow_and_of hns_B6 hns_B7
  let h9  := noShadow_and_of hns_B5 h10
  let h8  := noShadow_and_of hns_B4 h9
  let h7  := noShadow_and_of hns_B3 h8
  let h6  := noShadow_and_of hns_B2 h7
  let h5  := noShadow_and_of hns_B1 h6
  let h4  := noShadow_and_of hns_A5 h5
  let h3  := noShadow_and_of hns_A4 h4
  let h2  := noShadow_and_of hns_A3 h3
  let h1  := noShadow_and_of hns_A2 h2
  certAndIntro hns_A1 h1 noShadowSeq_ringCtx certTwistQuotientRangeInRing
    (certAndIntro hns_A2 h2 noShadowSeq_ringCtx certTwistSlopeBandInRing
      (certAndIntro hns_A3 h3 noShadowSeq_ringCtx certTwistStageReciprocalInRing
        (certAndIntro hns_A4 h4 noShadowSeq_ringCtx certMultiTwistPairCountInRing
          (certAndIntro hns_A5 h5 noShadowSeq_ringCtx certTwistExceptionalMassInRing
            (certAndIntro hns_B1 h6 noShadowSeq_ringCtx certConditionalMomentStepErrorInRing
              (certAndIntro hns_B2 h7 noShadowSeq_ringCtx certSignedRasterAddressRangeInRing
                (certAndIntro hns_B3 h8 noShadowSeq_ringCtx certRasterRadix5RangeInRing
                  (certAndIntro hns_B4 h9 noShadowSeq_ringCtx certFundedSubtractionSavingInRing
                    (certAndIntro hns_B5 h10 noShadowSeq_ringCtx certFrontendOwnerPairsInRing
                      (certAndIntro hns_B6 hns_B7 noShadowSeq_ringCtx certJoinedCenterUniqueRowsInRing
                        certD4BankAndAskOrderInRing))))))))))

/-- **Master Closed `CertRW` Certificate (`certR2TwistSeparationAndMomentsFull`):**
    Discharges all 11 PA semiring laws ONCE at the top, producing a literal closed
    `checkDomain`-passing `TargetCalculus.RWProof [r2TwistSeparationAndMomentsFullForm]`. -/
def certR2TwistSeparationAndMomentsFull : CertRW [r2TwistSeparationAndMomentsFullForm] :=
  certDischargeRingCtx r2TwistSeparationAndMomentsFull_noShadowing
    certR2TwistSeparationAndMomentsFullInRing

theorem certR2TwistSeparationAndMomentsFull_checkDomain :
    checkDomain certR2TwistSeparationAndMomentsFull.1 :=
  certR2TwistSeparationAndMomentsFull.2

private theorem certAndIntro_rwLen_le_local {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hpb : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 8000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 27000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le_local (.and a b) ringCtx
  omega

private theorem combine12_rwLen_local {dis full a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 fLen : Nat}
    (hDis : dis < full + 22 * fLen + 2 ^ 23)
    (hIn : full ≤ a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + (a10 + (a11 + a12 + 27000) + 27000) + 27000) + 27000) + 27000) + 27000) + 27000) + 27000) + 27000) + 27000) + 27000)
    (hF : fLen < 8000) :
    dis < a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + 2 ^ 24 := by
  omega

/-- **Shared-Context `rwLen` Upper Bound for `certR2TwistSeparationAndMomentsFull`:**
    All 12 conjoined Track A (`07b792ca`) & Track B (`09e2253e`) theorems pay the 11-law PA
    semiring discharge overhead ONCE (`< 2 ^ 24`), with zero law duplication across the 12 theorems. -/
theorem certR2TwistSeparationAndMomentsFull_rwLen_bound :
    rwLen certR2TwistSeparationAndMomentsFull.1 <
      rwLen certTwistQuotientRangeInRing.1 + rwLen certTwistSlopeBandInRing.1 +
      rwLen certTwistStageReciprocalInRing.1 + rwLen certMultiTwistPairCountInRing.1 +
      rwLen certTwistExceptionalMassInRing.1 + rwLen certConditionalMomentStepErrorInRing.1 +
      rwLen certSignedRasterAddressRangeInRing.1 + rwLen certRasterRadix5RangeInRing.1 +
      rwLen certFundedSubtractionSavingInRing.1 + rwLen certFrontendOwnerPairsInRing.1 +
      rwLen certJoinedCenterUniqueRowsInRing.1 + rwLen certD4BankAndAskOrderInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen twistQuotientRangeForm < 600 := by decide
  have hf2 : nnfLen twistSlopeBandForm < 800 := by decide
  have hf3 : nnfLen twistStageReciprocalForm < 600 := by decide
  have hf4 : nnfLen multiTwistPairCountForm < 800 := by decide
  have hf5 : nnfLen twistExceptionalMassForm < 600 := by decide
  have hf6 : nnfLen conditionalMomentStepErrorForm < 800 := by decide
  have hf7 : nnfLen signedRasterAddressRangeForm < 600 := by decide
  have hf8 : nnfLen rasterRadix5RangeForm < 600 := by decide
  have hf9 : nnfLen fundedSubtractionSavingForm < 600 := by decide
  have hf10 : nnfLen frontendOwnerPairsForm < 400 := by
    simp only [frontendOwnerPairsForm, nnfLen, termLen, termLen_numeral]; decide
  have hf11 : nnfLen joinedCenterUniqueRowsForm < 400 := by decide
  have hf12 : nnfLen d4BankAndAskOrderForm < 600 := by decide
  have hF0 : nnfLen r2TwistSeparationAndMomentsFullForm < 8000 := by
    simp only [r2TwistSeparationAndMomentsFullForm, nnfLen]; omega
  have hF1 : nnfLen (.and twistSlopeBandForm (.and twistStageReciprocalForm (.and multiTwistPairCountForm (.and twistExceptionalMassForm (.and conditionalMomentStepErrorForm (.and signedRasterAddressRangeForm (.and rasterRadix5RangeForm (.and fundedSubtractionSavingForm (.and frontendOwnerPairsForm (.and joinedCenterUniqueRowsForm d4BankAndAskOrderForm)))))))))) < 8000 := by
    simp only [nnfLen]; omega
  have hF2 : nnfLen (.and twistStageReciprocalForm (.and multiTwistPairCountForm (.and twistExceptionalMassForm (.and conditionalMomentStepErrorForm (.and signedRasterAddressRangeForm (.and rasterRadix5RangeForm (.and fundedSubtractionSavingForm (.and frontendOwnerPairsForm (.and joinedCenterUniqueRowsForm d4BankAndAskOrderForm))))))))) < 8000 := by
    simp only [nnfLen]; omega
  have hF3 : nnfLen (.and multiTwistPairCountForm (.and twistExceptionalMassForm (.and conditionalMomentStepErrorForm (.and signedRasterAddressRangeForm (.and rasterRadix5RangeForm (.and fundedSubtractionSavingForm (.and frontendOwnerPairsForm (.and joinedCenterUniqueRowsForm d4BankAndAskOrderForm)))))))) < 8000 := by
    simp only [nnfLen]; omega
  have hF4 : nnfLen (.and twistExceptionalMassForm (.and conditionalMomentStepErrorForm (.and signedRasterAddressRangeForm (.and rasterRadix5RangeForm (.and fundedSubtractionSavingForm (.and frontendOwnerPairsForm (.and joinedCenterUniqueRowsForm d4BankAndAskOrderForm))))))) < 8000 := by
    simp only [nnfLen]; omega
  have hF5 : nnfLen (.and conditionalMomentStepErrorForm (.and signedRasterAddressRangeForm (.and rasterRadix5RangeForm (.and fundedSubtractionSavingForm (.and frontendOwnerPairsForm (.and joinedCenterUniqueRowsForm d4BankAndAskOrderForm)))))) < 8000 := by
    simp only [nnfLen]; omega
  have hF6 : nnfLen (.and signedRasterAddressRangeForm (.and rasterRadix5RangeForm (.and fundedSubtractionSavingForm (.and frontendOwnerPairsForm (.and joinedCenterUniqueRowsForm d4BankAndAskOrderForm))))) < 8000 := by
    simp only [nnfLen]; omega
  have hF7 : nnfLen (.and rasterRadix5RangeForm (.and fundedSubtractionSavingForm (.and frontendOwnerPairsForm (.and joinedCenterUniqueRowsForm d4BankAndAskOrderForm)))) < 8000 := by
    simp only [nnfLen]; omega
  have hF8 : nnfLen (.and fundedSubtractionSavingForm (.and frontendOwnerPairsForm (.and joinedCenterUniqueRowsForm d4BankAndAskOrderForm))) < 8000 := by
    simp only [nnfLen]; omega
  have hF9 : nnfLen (.and frontendOwnerPairsForm (.and joinedCenterUniqueRowsForm d4BankAndAskOrderForm)) < 8000 := by
    simp only [nnfLen]; omega
  have hF10 : nnfLen (.and joinedCenterUniqueRowsForm d4BankAndAskOrderForm) < 8000 := by
    simp only [nnfLen]; omega
  have hIn : rwLen certR2TwistSeparationAndMomentsFullInRing.1 ≤
      rwLen certTwistQuotientRangeInRing.1 +
      (rwLen certTwistSlopeBandInRing.1 +
      (rwLen certTwistStageReciprocalInRing.1 +
      (rwLen certMultiTwistPairCountInRing.1 +
      (rwLen certTwistExceptionalMassInRing.1 +
      (rwLen certConditionalMomentStepErrorInRing.1 +
      (rwLen certSignedRasterAddressRangeInRing.1 +
      (rwLen certRasterRadix5RangeInRing.1 +
      (rwLen certFundedSubtractionSavingInRing.1 +
      (rwLen certFrontendOwnerPairsInRing.1 +
      (rwLen certJoinedCenterUniqueRowsInRing.1 +
       rwLen certD4BankAndAskOrderInRing.1 + 27000) + 27000) + 27000) + 27000) + 27000) + 27000) + 27000) + 27000) + 27000) + 27000) + 27000 := by
    unfold certR2TwistSeparationAndMomentsFullInRing
    exact certAndIntro_rwLen_le_local _ _ _ _
      (certAndIntro_rwLen_le_local _ _ _ _
        (certAndIntro_rwLen_le_local _ _ _ _
          (certAndIntro_rwLen_le_local _ _ _ _
            (certAndIntro_rwLen_le_local _ _ _ _
              (certAndIntro_rwLen_le_local _ _ _ _
                (certAndIntro_rwLen_le_local _ _ _ _
                  (certAndIntro_rwLen_le_local _ _ _ _
                    (certAndIntro_rwLen_le_local _ _ _ _
                      (certAndIntro_rwLen_le_local _ _ _ _
                        (certAndIntro_rwLen_le_local _ _ _ _ (Nat.le_refl _) hF10 hW)
                        hF9 hW) hF8 hW) hF7 hW) hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine12_rwLen_local
    (certDischargeRingCtx_rwLen_le r2TwistSeparationAndMomentsFull_noShadowing certR2TwistSeparationAndMomentsFullInRing)
    hIn hF0

private theorem seqWidth_cons_ringCtx_le {f : NNFForm} (hf : nnfLen f ≤ 200) :
    seqWidth (f :: ringCtx) ≤ 5500 := by
  have h1 := seqWidth_cons_le_local f ringCtx
  have h2 := seqWidth_ringCtx_lt
  omega

private theorem seqWidth_cons2_ringCtx_le {f g : NNFForm} (hf : nnfLen f ≤ 200) (hg : nnfLen g ≤ 200) :
    seqWidth (f :: g :: ringCtx) ≤ 6000 := by
  have h1 := seqWidth_cons_le_local f (g :: ringCtx)
  have h2 := seqWidth_cons_ringCtx_le hg
  omega

private theorem rwLen_A1_le : rwLen certTwistQuotientRangeInRing.1 ≤ 1000000 := by
  unfold certTwistQuotientRangeInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.var 2) (.succ (.var 13))) (.succ (.var 0)) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLt_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (certExNumIntro_rwLen_le 15 _ _ rfl rfl _ _ hW1 (by decide) (by decide) (by decide)) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
      (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide))
      (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
        (addCongR_le_add _ _ hW1 (by decide) (by decide) (by decide) (litHyp0_rwLen_le _ (by decide) (by decide)))
        (symm_le_add _ hW1 (by decide) (by decide) (rMulSuccL_rwLen_le _ _ _ _ _ hW1 (by decide) (by decide))))) _) _) _) (by decide)

private theorem rwLen_A2_le : rwLen certTwistSlopeBandInRing.1 ≤ 5000000 := by
  unfold certTwistSlopeBandInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.var 2) (.var 13)) (.var 3) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.add (.var 4) (.var 14)) (.var 1) :: .neq (.add (.var 2) (.var 13)) (.var 3) :: ringCtx) ≤ 6000 :=
    seqWidth_cons2_ringCtx_le (by decide) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2, 3, 4] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLe_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLe_rwLen_le rfl _ _ _ _ hW1 (by decide) (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 15 _ _ rfl rfl _ _ hW2 (by decide) (by decide) (by decide)) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
      (symm_le_add _ hW2 (by decide) (by decide) (rMulRDist_rwLen_le _ _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
      (mulCongL_le_add _ _ hW2 (by decide) (by decide) (by decide)
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
            (rAddFourMid_rwLen_le _ _ _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide) (by decide))
            (addCong_le_sum _ hW2 (by decide) (by decide) (by decide) (by decide)
              (litHyp1_rwLen_le _ _ (by decide) (by decide))
              (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                (symm_le_add _ hW2 (by decide) (by decide) (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
                (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                  (mulCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
                    (symm_le_add _ hW2 (by decide) (by decide) (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))))
                  (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                    (mulCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
                      (mulCongR_le_add _ _ hW2 (by decide) (by decide) (by decide) (litHyp0_rwLen_le _ (by decide) (by decide))))
                    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                      (symm_le_add _ hW2 (by decide) (by decide) (rMulAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
                      (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                        (mulCongL_le_add _ _ hW2 (by decide) (by decide) (by decide) (rMulComm_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide)))
                        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                          (rMulAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))
                          (rMulComm_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))))))))))
          (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
            (rAddComm_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))
            (symm_le_add _ hW2 (by decide) (by decide) (rMulSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))))))) _) _) _) _) (by decide)

private theorem rwLen_A3_le : rwLen certTwistStageReciprocalInRing.1 ≤ 2000000 := by
  unfold certTwistStageReciprocalInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.var 0) (.var 13)) (.var 1) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.add (.var 3) (.succ (.var 14))) (.mul (.var 0) (.var 2)) :: .neq (.add (.var 0) (.var 13)) (.var 1) :: ringCtx) ≤ 6000 :=
    seqWidth_cons2_ringCtx_le (by decide) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2, 3] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLe_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLt_rwLen_le rfl _ _ _ _ hW1 (by decide) (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 15 _ _ rfl rfl _ _ hW2 (by decide) (by decide) (by decide)) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
      (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
        (symm_le_add _ hW2 (by decide) (by decide) (rAddSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))))
      (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
        (symm_le_add _ hW2 (by decide) (by decide) (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (addCongL_le_add _ _ hW2 (by decide) (by decide) (by decide) (litHyp0_rwLen_le _ (by decide) (by decide)))
          (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
            (symm_le_add _ hW2 (by decide) (by decide) (rMulRDist_rwLen_le _ _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
            (mulCongL_le_add _ _ hW2 (by decide) (by decide) (by decide) (litHyp1_rwLen_le _ _ (by decide) (by decide))))))) _) _) _) _) (by decide)

private theorem rwLen_A4_le : rwLen certMultiTwistPairCountInRing.1 ≤ 3000000 := by
  unfold certMultiTwistPairCountInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.var 0) (.var 13)) (.var 1) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.add (.var 2) (.var 14)) (.var 3) :: .neq (.add (.var 0) (.var 13)) (.var 1) :: ringCtx) ≤ 6000 :=
    seqWidth_cons2_ringCtx_le (by decide) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2, 3] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLe_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLe_rwLen_le rfl _ _ _ _ hW1 (by decide) (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 15 _ _ rfl rfl _ _ hW2 (by decide) (by decide) (by decide)) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
      (symm_le_add _ hW2 (by decide) (by decide) (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
      (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
        (addCongL_le_add _ _ hW2 (by decide) (by decide) (by decide)
          (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
            (symm_le_add _ hW2 (by decide) (by decide) (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
            (mulCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
              (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                (rAddSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))
                (succCong_le_add _ hW2 (by decide) (by decide)
                  (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                    (symm_le_add _ hW2 (by decide) (by decide) (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
                    (mulCongR_le_add _ _ hW2 (by decide) (by decide) (by decide) (litHyp0_rwLen_le _ (by decide) (by decide)))))))))
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (symm_le_add _ hW2 (by decide) (by decide) (rMulRDist_rwLen_le _ _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
          (mulCongL_le_add _ _ hW2 (by decide) (by decide) (by decide) (litHyp1_rwLen_le _ _ (by decide) (by decide)))))) _) _) _) _) (by decide)

private theorem rwLen_A5_le : rwLen certTwistExceptionalMassInRing.1 ≤ 2000000 := by
  unfold certTwistExceptionalMassInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.mul (.var 0) (.var 1)) (.var 13)) (.var 2) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.add (.var 3) (.var 14)) (.var 0) :: .neq (.add (.mul (.var 0) (.var 1)) (.var 13)) (.var 2) :: ringCtx) ≤ 6000 :=
    seqWidth_cons2_ringCtx_le (by decide) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2, 3] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLe_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLe_rwLen_le rfl _ _ _ _ hW1 (by decide) (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 15 _ _ rfl rfl _ _ hW2 (by decide) (by decide) (by decide)) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
      (symm_le_add _ hW2 (by decide) (by decide) (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
      (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
        (addCongL_le_add _ _ hW2 (by decide) (by decide) (by decide)
          (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
            (symm_le_add _ hW2 (by decide) (by decide) (rMulRDist_rwLen_le _ _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
            (mulCongL_le_add _ _ hW2 (by decide) (by decide) (by decide) (litHyp0_rwLen_le _ (by decide) (by decide)))))
        (litHyp1_rwLen_le _ _ (by decide) (by decide)))) _) _) _) _) (by decide)

private theorem rwLen_B1_le : rwLen certConditionalMomentStepErrorInRing.1 ≤ 3000000 := by
  unfold certConditionalMomentStepErrorInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.var 0) (.var 13)) (.add (.var 1) (.mul (.var 2) (.var 3))) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.add (.var 4) (.var 14)) (.var 3) :: .neq (.add (.var 0) (.var 13)) (.add (.var 1) (.mul (.var 2) (.var 3))) :: ringCtx) ≤ 6000 :=
    seqWidth_cons2_ringCtx_le (by decide) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2, 3, 4] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLe_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLe_rwLen_le rfl _ _ _ _ hW1 (by decide) (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 15 _ _ rfl rfl _ _ hW2 (by decide) (by decide) (by decide)) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
      (rAddFourMid_rwLen_le _ _ _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide) (by decide))
      (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
        (addCong_le_sum _ hW2 (by decide) (by decide) (by decide) (by decide)
          (litHyp1_rwLen_le _ _ (by decide) (by decide)) (litHyp0_rwLen_le _ (by decide) (by decide)))
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))
          (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
            (symm_le_add _ hW2 (by decide) (by decide) (rMulSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))))))) _) _) _) _) (by decide)

private theorem rwLen_B2_le : rwLen certSignedRasterAddressRangeInRing.1 ≤ 3000000 := by
  unfold certSignedRasterAddressRangeInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.var 1) (.succ (.var 13))) (.var 0) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.add (.var 2) (.succ (.var 14))) (.var 0) :: .neq (.add (.var 1) (.succ (.var 13))) (.var 0) :: ringCtx) ≤ 6000 :=
    seqWidth_cons2_ringCtx_le (by decide) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLt_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLt_rwLen_le rfl _ _ _ _ hW1 (by decide) (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 15 _ _ rfl rfl _ _ hW2 (by decide) (by decide) (by decide)) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
      (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
        (symm_le_add _ hW2 (by decide) (by decide) (rAddSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))))
      (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
        (rAddFourMid_rwLen_le _ _ _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide) (by decide))
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (addCong_le_sum _ hW2 (by decide) (by decide) (by decide) (by decide)
            (litHyp1_rwLen_le _ _ (by decide) (by decide))
            (symm_le_add _ hW2 (by decide) (by decide) (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))))
          (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
            (rAddComm_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))
            (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
              (symm_le_add _ hW2 (by decide) (by decide) (rMulSuccR_rwLen_le _ _ _ (by decide) (by decide)))
              (mulCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
                (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                  (symm_le_add _ hW2 (by decide) (by decide) (rAddSuccR_rwLen_le _ _ _ (by decide) (by decide)))
                  (litHyp0_rwLen_le _ (by decide) (by decide))))))))) _) _) _) _) (by decide)

private theorem rwLen_B3_le : rwLen certRasterRadix5RangeInRing.1 ≤ 1000000 := by
  unfold certRasterRadix5RangeInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.var 1) (.succ (.var 13))) (binTerm 5) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLt_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (certExNumIntro_rwLen_le 15 _ _ rfl rfl _ _ hW1 (by decide) (by decide) (by decide)) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
      (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide))
      (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
        (addCongR_le_add _ _ hW1 (by decide) (by decide) (by decide) (litHyp0_rwLen_le _ (by decide) (by decide)))
        (symm_le_add _ hW1 (by decide) (by decide) (rMulSuccR_rwLen_le _ _ _ (by decide) (by decide))))) _) _) _) (by decide)

private theorem rwLen_B4_le : rwLen certFundedSubtractionSavingInRing.1 ≤ 49000000 :=
  Nat.le_trans (certDecLt_rwLen_le _ _ _ _ _ _ _ _ _ (by decide)) (by decide)

private theorem rwLen_B5_le : rwLen certFrontendOwnerPairsInRing.1 ≤ 150000000 := by
  unfold certFrontendOwnerPairsInRing; rw [rLift_rwLen]
  exact Nat.le_trans (certNumeralMul_rwLen_le 15 14) (by decide)

private theorem rwLen_B6_le : rwLen certJoinedCenterUniqueRowsInRing.1 ≤ 43000000 :=
  Nat.le_trans (certDecLt_rwLen_le _ _ _ _ _ _ _ _ _ (by decide)) (by decide)

private theorem rwLen_B7_le : rwLen certD4BankAndAskOrderInRing.1 ≤ 62000000 := by
  have h1 : rwLen certD4Bank44Lt221InRing.1 ≤ 25000000 :=
    Nat.le_trans (certDecLt_rwLen_le _ _ _ _ _ _ _ _ _ (by decide)) (by decide)
  have h2 : rwLen certD4Ask66802Lt68410InRing.1 ≤ 36500000 :=
    Nat.le_trans (certDecLt_rwLen_le _ _ _ _ _ _ _ _ _ (by decide)) (by decide)
  unfold certD4BankAndAskOrderInRing
  refine Nat.le_trans (certAndIntro_rwLen_le_local _ _ _ _ h2 (by decide) seqWidth_ringCtx_lt) ?_
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h1 36500000) 27000) (by decide)

private theorem combine12_lt_pow2_local
    {x a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 b6 b7 : Nat}
    (h0 : x < a1 + a2 + a3 + a4 + a5 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + 2 ^ 24)
    (ha1 : a1 ≤ 1000000) (ha2 : a2 ≤ 5000000) (ha3 : a3 ≤ 2000000) (ha4 : a4 ≤ 3000000) (ha5 : a5 ≤ 2000000)
    (hb1 : b1 ≤ 3000000) (hb2 : b2 ≤ 3000000) (hb3 : b3 ≤ 1000000)
    (hb4 : b4 ≤ 49000000) (hb5 : b5 ≤ 150000000) (hb6 : b6 ≤ 43000000) (hb7 : b7 ≤ 62000000) :
    x < 2 ^ 29 := by
  omega

/-- **Closed Power-of-2 `rwLen` Upper Bound (`< 2 ^ 29`):**
    100% kernel-verified closed upper bound on the entire 12-theorem `TargetCalculus.RWProof`. -/
theorem certR2TwistSeparationAndMomentsFull_rwLen_lt_pow2 :
    rwLen certR2TwistSeparationAndMomentsFull.1 < 2 ^ 29 :=
  combine12_lt_pow2_local certR2TwistSeparationAndMomentsFull_rwLen_bound
    rwLen_A1_le rwLen_A2_le rwLen_A3_le rwLen_A4_le rwLen_A5_le
    rwLen_B1_le rwLen_B2_le rwLen_B3_le rwLen_B4_le rwLen_B5_le rwLen_B6_le rwLen_B7_le

/-- **Closed Tower-5 `rwLen` Bound (`< ProtocolC.ReceiptComposition.tower 5`):**
    Proves `rwLen certR2TwistSeparationAndMomentsFull.1 < tower 5 = 2 ^ 65536`. -/
theorem certR2TwistSeparationAndMomentsFull_rwLen_lt_tower5 :
    rwLen certR2TwistSeparationAndMomentsFull.1 < ProtocolC.ReceiptComposition.tower 5 := by
  have h1 := certR2TwistSeparationAndMomentsFull_rwLen_lt_pow2
  rw [ProtocolC.ReceiptComposition.tower_succ]
  have h4 : 29 < ProtocolC.ReceiptComposition.tower 4 := by
    rw [ProtocolC.ReceiptComposition.tower_four]; decide
  exact Nat.lt_trans h1 (Nat.pow_lt_pow_right (by decide : 1 < 2) h4)

/-- **Protocol C Release-Gate Budget Headroom (`≤ tower 1000`):**
    Proves `rwLen certR2TwistSeparationAndMomentsFull.1 ≤ ProtocolC.ReceiptComposition.tower 1000`. -/
theorem certR2TwistSeparationAndMomentsFull_rwLen_le_tower1000 :
    rwLen certR2TwistSeparationAndMomentsFull.1 ≤ ProtocolC.ReceiptComposition.tower 1000 :=
  Nat.le_trans (Nat.le_of_lt certR2TwistSeparationAndMomentsFull_rwLen_lt_tower5)
    (ProtocolC.ReceiptComposition.tower_mono (by decide : 5 ≤ 1000))

/-- Standard-model soundness of `certR2TwistSeparationAndMomentsFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certR2TwistSeparationAndMomentsFull_sound (env : Env) :
    holdsNNF env r2TwistSeparationAndMomentsFullForm := by
  have h := rwProof_sound_sequent certR2TwistSeparationAndMomentsFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_beq_local (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- **Direct `Nat` Extraction from the Single Literal `RWProof`:**
    Extracts all 12 Track A (`07b792ca`) and Track B (`09e2253e`) arithmetic laws directly
    from `certR2TwistSeparationAndMomentsFull`. -/
theorem certR2TwistSeparationAndMomentsFull_extract_nat (env : Env) :
    -- Track A (07b792ca)
    (∀ M q r : Nat, r < M + 1 → q * (M + 1) + r < (q + 1) * (M + 1)) ∧
    (∀ M L θ pi l : Nat, θ ≤ pi → l ≤ L →
      (θ + 2 * (pi * l)) * (M + 1) ≤ ((2 * L + 1) * pi) * (M + 1)) ∧
    (∀ pow2n b num den : Nat, pow2n ≤ b → den < pow2n * num → den < b * num) ∧
    (∀ A1 A2 L1 L2 : Nat, A1 ≤ A2 → L1 ≤ L2 → A1 * (2 * L1 + 1) ≤ A2 * (2 * L2 + 1)) ∧
    (∀ m eps B k : Nat, m * eps ≤ B → k ≤ m → k * eps ≤ B) ∧
    -- Track B (09e2253e)
    (∀ acc target N err stepErr : Nat,
      acc ≤ target + N * err → stepErr ≤ err → acc + stepErr ≤ target + (N + 1) * err) ∧
    (∀ stride X Y : Nat, X < stride → Y < stride → X + stride * Y < stride * stride) ∧
    (∀ q r : Nat, r < 5 → 5 * q + r < 5 * (q + 1)) ∧
    (9670453 < 12001925) ∧
    (15 * 14 = 210) ∧
    (155826 < 162354) ∧
    (44 < 221 ∧ 66802 < 68410) := by
  have h := certR2TwistSeparationAndMomentsFull_sound env
  rcases h with ⟨ha1, ha2, ha3, ha4, ha5, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M q r hr
    have h' := ha1 M q r
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno | ⟨w, hw⟩
    · exact False.elim (hno (M - r) (by omega))
    · omega
  · intro M L θ pi l hθ hl
    have h' := ha2 M L θ pi l
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (pi - θ) (Nat.add_sub_of_le hθ))
    · exact False.elim (hno2 (L - l) (Nat.add_sub_of_le hl))
    · exact hw ▸ Nat.le_add_right _ w
  · intro pow2n b num den hle hlt
    have h' := ha3 pow2n b num den
    simp only [wrapAllVars, notLeFormW, notLtFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (b - pow2n) (Nat.add_sub_of_le hle))
    · exact False.elim (hno2 (pow2n * num - den - 1) (by omega))
    · omega
  · intro A1 A2 L1 L2 hA hL
    have h' := ha4 A1 A2 L1 L2
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (A2 - A1) (Nat.add_sub_of_le hA))
    · exact False.elim (hno2 (L2 - L1) (Nat.add_sub_of_le hL))
    · exact hw ▸ Nat.le_add_right _ w
  · intro m eps B k hB hk
    have h' := ha5 m eps B k
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (B - m * eps) (Nat.add_sub_of_le hB))
    · exact False.elim (hno2 (m - k) (Nat.add_sub_of_le hk))
    · exact hw ▸ Nat.le_add_right _ w
  · intro acc target N err stepErr hAcc hStep
    have h' := hb1 acc target N err stepErr
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (target + N * err - acc) (Nat.add_sub_of_le hAcc))
    · exact False.elim (hno2 (err - stepErr) (Nat.add_sub_of_le hStep))
    · exact hw ▸ Nat.le_add_right _ w
  · intro stride X Y hX hY
    have h' := hb2 stride X Y
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (stride - X - 1) (by omega))
    · exact False.elim (hno2 (stride - Y - 1) (by omega))
    · omega
  · intro q r hr
    have h' := hb3 q r
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno | ⟨w, hw⟩
    · exact False.elim (hno (4 - r) (by omega))
    · omega
  · simp only [fundedSubtractionSavingForm, ltFormW, holdsNNF, evalTerm, evalTerm_decTerm, decVal,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, ↓reduceIte] at hb4
    rcases hb4 with ⟨w, hw⟩; omega
  · dsimp only [frontendOwnerPairsForm, holdsNNF, evalTerm] at hb5
    revert hb5
    rw [evalTerm_numeral, evalTerm_numeral, evalTerm_numeral]
    exact id
  · simp only [joinedCenterUniqueRowsForm, ltFormW, holdsNNF, evalTerm, evalTerm_decTerm, decVal,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, ↓reduceIte] at hb6
    rcases hb6 with ⟨w, hw⟩; omega
  · rcases hb7 with ⟨h44, h66⟩
    simp only [holdsNNF, evalTerm, evalTerm_decTerm, decVal,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, ↓reduceIte] at h44 h66
    rcases h44 with ⟨w1, hw1⟩
    rcases h66 with ⟨w2, hw2⟩
    exact ⟨by omega, by omega⟩

end ProtocolC.R2TwistSeparationAndMomentsRW
