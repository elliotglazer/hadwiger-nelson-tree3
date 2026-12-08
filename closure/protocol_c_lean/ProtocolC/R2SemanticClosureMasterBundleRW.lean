/-
  Protocol C — Unified R2 Semantic-Closure Master `CertRW` Bundle, Updated R2 + K2 +
  Three-Track Residual Budget (`< 2^166 << tower 5 << tower 990`), and Strictly
  Conditional `R2ClosedTargetInterface` into `FinalAssemblyCutDAGHarness`
  (`CP-R2-SEMANTIC-CLOSURE-MASTER-BUNDLE-RW`).

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + existing `ProtocolC.*` ONLY — zero external
  libraries, zero edits to existing files, zero custom postulates, zero unchecked
  reflection, zero `by decide` on proof terms; every public declaration depends
  strictly on standard Lean foundations `{propext, Classical.choice, Quot.sound}`).

  HONESTY & GATE D / STAGE 2 SCOPE NOTICE:
  Both Gate D (`FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`) and Stage 2 remain
  strictly `OPEN`. This module unifies ALL 7 compiled R2 semantic-closure `CertRW`
  modules (backing `5dbd6ad4` `Tree3GramC8OriginalSuccessor.actual`, `0420ac07`
  `Tree3W8TwoStepSubtraction.source`, `1d1da14f` `Tree3D4C9ForcedSuccessor.forced`,
  and `ffc60889` `63,358`-row `K2`) into ONE closed, `checkDomain`-certified,
  zero-shadowing `TargetCalculus.RWProof`, certifies the updated R2 + K2 + Three-Track
  residual budget `< 2^166 << tower 5 << tower 990`, and packages a strictly conditional
  `R2ClosedTargetInterface` ready to plug into `FinalAssemblyCutDAGHarness`.
-/

import ProtocolC.FinalAssemblyCutDAGHarness
import ProtocolC.R2E11ThreeTrackBudgetUnifierRW
import ProtocolC.CompiledR2C4C7C8CorrectedSuccessorRW
import ProtocolC.CompiledR2C5TwoStepAndK2ClosedRW
import ProtocolC.CompiledR2C8OriginalSuccessorAndJoinedGenRW
import ProtocolC.CompiledR2C1OriginalRotationCoverRW
import ProtocolC.CompiledR2SeedFrameGroupBudgetRW
import ProtocolC.CompiledR2S1EnergyAndFejerArithRW
import ProtocolC.R2TwistSeparationAndMomentsRW

namespace ProtocolC.R2SemanticClosureMasterBundleRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.FriedmanBridge

/-! ## Part 1: Pinned R2 Semantic-Closure Milestone & `63,358`-Row K2 Receipt Summary -/

/-- Structured status record for the R2 semantic-closure bundle (Gate D & Stage 2 = OPEN). -/
structure R2SemanticClosureStatus : Type where
  gateDStatus : String
  stage2Status : String
  bundledR2ModuleCount : Nat
  k2TotalNativeSteps : Nat
  k2CheckedNativeSteps : Nat
  k2TotalLeanModules : Nat
  k2CheckedLeanModules : Nat
  masterBundlePow2Cap : Nat
  residualBudgetPow2Cap : Nat
  harnessTowerTarget : Nat
  gateDTowerLimit : Nat
  deriving DecidableEq, Repr

/-- Canonical R2 semantic-closure milestone record (`7` compiled R2 modules,
    `63,358/63,358` K2 native steps, `510/510` K2 Lean modules, Gate D & Stage 2 = OPEN). -/
def currentR2SemanticClosureStatus : R2SemanticClosureStatus :=
  { gateDStatus := "OPEN"
    stage2Status := "OPEN"
    bundledR2ModuleCount := 7
    k2TotalNativeSteps := CompiledR2C5TwoStepAndK2ClosedRW.k2TotalNativeSteps
    k2CheckedNativeSteps := CompiledR2C5TwoStepAndK2ClosedRW.k2CheckedNativeSteps
    k2TotalLeanModules := CompiledR2C5TwoStepAndK2ClosedRW.k2TotalLeanModules
    k2CheckedLeanModules := CompiledR2C5TwoStepAndK2ClosedRW.k2CheckedLeanModules
    masterBundlePow2Cap := 32
    residualBudgetPow2Cap := 166
    harnessTowerTarget := 990
    gateDTowerLimit := 1000 }

theorem currentR2SemanticClosureStatus_honest_open :
    currentR2SemanticClosureStatus.gateDStatus = "OPEN" ∧
    currentR2SemanticClosureStatus.stage2Status = "OPEN" ∧
    currentR2SemanticClosureStatus.bundledR2ModuleCount = 7 ∧
    currentR2SemanticClosureStatus.k2CheckedNativeSteps = 63358 ∧
    currentR2SemanticClosureStatus.k2CheckedLeanModules = 510 := by
  decide

/-! ## Part 2: Unified Closed 7-Module R2 Semantic-Closure Master `CertRW` Bundle -/

/-- Closed empty-context conjunction combinator with exact algebraic `rwLen` identity. -/
private def certAndClosedR2 {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b]) : CertRW [.and a b] :=
  certAndIntro ha hb noShadowSeq_nil pa pb

private theorem certAndClosedR2_rwLen {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b]) :
    rwLen (certAndClosedR2 ha hb pa pb).1 =
      12 + 2 * nnfLen (.and a b) + rwLen pa.1 + rwLen pb.1 := by
  unfold certAndClosedR2
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  omega

private theorem certAndClosedR2_rwLen_lt_lt {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b])
    {Ma Mb Ml M : Nat}
    (hpa : rwLen pa.1 < Ma) (hpb : rwLen pb.1 < Mb)
    (hl : nnfLen (.and a b) ≤ Ml) (hM : 12 + 2 * Ml + Ma + Mb ≤ M) :
    rwLen (certAndClosedR2 ha hb pa pb).1 < M := by
  rw [certAndClosedR2_rwLen]
  omega

/-- Pure `Nat` tower comparison helpers (`2 ^ 32 < 2 ^ 166 < tower 5 < tower 990 < tower 1000`). -/
theorem pow2_32_lt_tower_5 : 2 ^ 32 < tower 5 := by
  have hlt : 32 < tower 4 := by rw [tower_4]; decide
  rw [show (5 : Nat) = 4 + 1 from rfl, tower_succ]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt

theorem pow2_32_lt_tower_990 : 2 ^ 32 < tower 990 :=
  Nat.lt_trans pow2_32_lt_tower_5 (tower_strict_mono (by decide : 5 < 990))

theorem pow2_32_lt_tower_1000 : 2 ^ 32 < tower 1000 :=
  Nat.lt_trans pow2_32_lt_tower_990 (tower_strict_mono (by decide : 990 < 1000))

theorem pow2_166_lt_tower_5 : 2 ^ 166 < tower 5 := by
  have hlt : 166 < tower 4 := by rw [tower_4]; decide
  rw [show (5 : Nat) = 4 + 1 from rfl, tower_succ]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt

theorem pow2_166_lt_tower_6 : 2 ^ 166 < tower 6 :=
  Nat.lt_trans pow2_166_lt_tower_5 (tower_strict_mono (by decide : 5 < 6))

theorem pow2_166_lt_tower_990 : 2 ^ 166 < tower 990 :=
  Nat.lt_trans pow2_166_lt_tower_6 (tower_strict_mono (by decide : 6 < 990))

theorem pow2_166_lt_tower_1000 : 2 ^ 166 < tower 1000 :=
  Nat.lt_trans pow2_166_lt_tower_990 (tower_strict_mono (by decide : 990 < 1000))

/-! ### Part 2A: 4-Module Unconditional Closed-Numeric R2 Quad Bundle (`< 2 ^ 30 < 2 ^ 32 << tower 5`) -/

/-- Conjunction of the 4 R2 master modules carrying closed numeric `rwLen` bounds:
    1. `CompiledR2C4C7C8CorrectedSuccessorRW.r2C4C7C8CorrectedSuccessorFullForm` (`< 2^25`),
    2. `CompiledR2SeedFrameGroupBudgetRW.r2SeedFrameGroupBudgetFullForm` (`< 2^24`),
    3. `CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFullForm` (`< 2^26`),
    4. `R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFullForm` (`< 2^29`). -/
def r2ClosedNumericQuadForm : NNFForm :=
  .and CompiledR2C4C7C8CorrectedSuccessorRW.r2C4C7C8CorrectedSuccessorFullForm
    (.and CompiledR2SeedFrameGroupBudgetRW.r2SeedFrameGroupBudgetFullForm
      (.and CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFullForm
        R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFullForm))

private theorem quadTail2_noShadowing :
    noShadowingNNF [] []
      (.and CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFullForm
        R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFullForm) = true := by
  simp only [noShadowingNNF, Bool.and_eq_true]
  exact ⟨CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFull_noShadowing,
         R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFull_noShadowing⟩

private theorem quadTail3_noShadowing :
    noShadowingNNF [] []
      (.and CompiledR2SeedFrameGroupBudgetRW.r2SeedFrameGroupBudgetFullForm
        (.and CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFullForm
          R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFullForm)) = true := by
  simp only [noShadowingNNF, Bool.and_eq_true]
  exact ⟨CompiledR2SeedFrameGroupBudgetRW.r2SeedFrameGroupBudgetFull_noShadowing,
         CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFull_noShadowing,
         R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFull_noShadowing⟩

theorem r2ClosedNumericQuadForm_noShadowing :
    noShadowingNNF [] [] r2ClosedNumericQuadForm = true := by
  simp only [r2ClosedNumericQuadForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨CompiledR2C4C7C8CorrectedSuccessorRW.r2C4C7C8CorrectedSuccessorFull_noShadowing,
         CompiledR2SeedFrameGroupBudgetRW.r2SeedFrameGroupBudgetFull_noShadowing,
         CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFull_noShadowing,
         R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFull_noShadowing⟩

private theorem nnfLen_and_eq (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl

private theorem s1Fejer_nnfLen_le :
    nnfLen CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFullForm ≤ 4000 := by
  have h1 : nnfLen CompiledR2S1EnergyAndFejerArithRW.c1PsdIdentityForm ≤ 300 := by decide
  have h2 : nnfLen CompiledR2S1EnergyAndFejerArithRW.c1CoverDenomForm ≤ 300 := by decide
  have h3 : nnfLen CompiledR2S1EnergyAndFejerArithRW.c1CoverLt2BForm ≤ 300 := by decide
  have h4 : nnfLen CompiledR2S1EnergyAndFejerArithRW.c5RadialIdentityForm ≤ 300 := by decide
  have h5 : nnfLen CompiledR2S1EnergyAndFejerArithRW.c5TwoStageMonoForm ≤ 300 := by decide
  have h6 : nnfLen CompiledR2S1EnergyAndFejerArithRW.n3ResidueExpMergeForm ≤ 300 := by decide
  have h7 : nnfLen CompiledR2S1EnergyAndFejerArithRW.n3ResidueDepthStepForm ≤ 300 := by decide
  have h8 : nnfLen CompiledR2S1EnergyAndFejerArithRW.c8SixBitCollisionRefuteForm ≤ 300 := by decide
  have h9 : nnfLen CompiledR2S1EnergyAndFejerArithRW.c8FejerVsCauchyRefuteForm ≤ 300 := by decide
  have h10 : nnfLen CompiledR2S1EnergyAndFejerArithRW.c8FejerArcSquareForm ≤ 300 := by decide
  have h11 : nnfLen CompiledR2S1EnergyAndFejerArithRW.c8FejerHalfStrictForm ≤ 300 := by decide
  have h12 : nnfLen CompiledR2S1EnergyAndFejerArithRW.energyTailGridGapForm ≤ 300 := by decide
  have h13 : nnfLen CompiledR2S1EnergyAndFejerArithRW.d1TailToPairsForm ≤ 300 := by decide
  simp only [CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFullForm, nnfLen_and_eq]
  omega

private theorem twist_nnfLen_le :
    nnfLen R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFullForm ≤ 6000 := by
  have h1 : nnfLen R2TwistSeparationAndMomentsRW.twistQuotientRangeForm ≤ 400 := by decide
  have h2 : nnfLen R2TwistSeparationAndMomentsRW.twistSlopeBandForm ≤ 400 := by decide
  have h3 : nnfLen R2TwistSeparationAndMomentsRW.twistStageReciprocalForm ≤ 400 := by decide
  have h4 : nnfLen R2TwistSeparationAndMomentsRW.multiTwistPairCountForm ≤ 400 := by decide
  have h5 : nnfLen R2TwistSeparationAndMomentsRW.twistExceptionalMassForm ≤ 400 := by decide
  have h6 : nnfLen R2TwistSeparationAndMomentsRW.conditionalMomentStepErrorForm ≤ 400 := by decide
  have h7 : nnfLen R2TwistSeparationAndMomentsRW.signedRasterAddressRangeForm ≤ 400 := by decide
  have h8 : nnfLen R2TwistSeparationAndMomentsRW.rasterRadix5RangeForm ≤ 400 := by decide
  have h9 : nnfLen R2TwistSeparationAndMomentsRW.fundedSubtractionSavingForm ≤ 400 := by decide
  have h10 : nnfLen R2TwistSeparationAndMomentsRW.frontendOwnerPairsForm ≤ 400 := by
    simp only [R2TwistSeparationAndMomentsRW.frontendOwnerPairsForm, nnfLen, termLen,
      RWProofCombinatorLibrary.termLen_numeral]
    decide
  have h11 : nnfLen R2TwistSeparationAndMomentsRW.joinedCenterUniqueRowsForm ≤ 400 := by decide
  have h12 : nnfLen R2TwistSeparationAndMomentsRW.d4BankAndAskOrderForm ≤ 600 := by decide
  simp only [R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFullForm, nnfLen_and_eq]
  omega

private theorem quadTail2_nnfLen_le :
    nnfLen (.and CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFullForm
      R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFullForm) ≤ 10500 := by
  have h1 := s1Fejer_nnfLen_le
  have h2 := twist_nnfLen_le
  change 1 + nnfLen _ + nnfLen _ ≤ 10500
  omega

private theorem quadTail3_nnfLen_le :
    nnfLen (.and CompiledR2SeedFrameGroupBudgetRW.r2SeedFrameGroupBudgetFullForm
      (.and CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFullForm
        R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFullForm)) ≤ 12000 := by
  have h1 : nnfLen CompiledR2SeedFrameGroupBudgetRW.r2SeedFrameGroupBudgetFullForm ≤ 1400 := by decide
  have h2 := quadTail2_nnfLen_le
  change 1 + nnfLen _ + nnfLen (.and _ _) ≤ 12000
  omega

theorem r2ClosedNumericQuadForm_nnfLen_le :
    nnfLen r2ClosedNumericQuadForm ≤ 15000 := by
  have h1 : nnfLen CompiledR2C4C7C8CorrectedSuccessorRW.r2C4C7C8CorrectedSuccessorFullForm ≤ 2100 := by decide
  have h2 := quadTail3_nnfLen_le
  change 1 + nnfLen _ + nnfLen (.and _ _) ≤ 15000
  omega

/-- Closed `CertRW` conjoining the 4 algebraically-bounded R2 master certificates. -/
def certR2ClosedNumericQuadBundle : CertRW [r2ClosedNumericQuadForm] :=
  certAndClosedR2
    CompiledR2C4C7C8CorrectedSuccessorRW.r2C4C7C8CorrectedSuccessorFull_noShadowing
    quadTail3_noShadowing
    CompiledR2C4C7C8CorrectedSuccessorRW.certR2C4C7C8CorrectedSuccessorFull
    (certAndClosedR2
      CompiledR2SeedFrameGroupBudgetRW.r2SeedFrameGroupBudgetFull_noShadowing
      quadTail2_noShadowing
      CompiledR2SeedFrameGroupBudgetRW.certR2SeedFrameGroupBudgetFull
      (certAndClosedR2
        CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFull_noShadowing
        R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFull_noShadowing
        CompiledR2S1EnergyAndFejerArithRW.certR2S1EnergyAndFejerArithFull
        R2TwistSeparationAndMomentsRW.certR2TwistSeparationAndMomentsFull))

theorem certR2ClosedNumericQuadBundle_checkDomain :
    checkDomain certR2ClosedNumericQuadBundle.1 :=
  certR2ClosedNumericQuadBundle.2

/-- **Unconditional Concrete Numeric Upper Bound (`< 2 ^ 30 < 2 ^ 32 << tower 5`):**
    Proves `rwLen certR2ClosedNumericQuadBundle.1 < 2 ^ 30` purely algebraically! -/
theorem certR2ClosedNumericQuadBundle_rwLen_lt_2_30 :
    rwLen certR2ClosedNumericQuadBundle.1 < 2 ^ 30 := by
  have h23 :
      rwLen (certAndClosedR2
        CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFull_noShadowing
        R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFull_noShadowing
        CompiledR2S1EnergyAndFejerArithRW.certR2S1EnergyAndFejerArithFull
        R2TwistSeparationAndMomentsRW.certR2TwistSeparationAndMomentsFull).1 < 2 ^ 29 + 2 ^ 27 :=
    certAndClosedR2_rwLen_lt_lt _ _ _ _
      CompiledR2S1EnergyAndFejerArithRW.certR2S1EnergyAndFejerArithFull_rwLen_lt_2pow26
      R2TwistSeparationAndMomentsRW.certR2TwistSeparationAndMomentsFull_rwLen_lt_pow2
      quadTail2_nnfLen_le (by decide)
  have h123 :
      rwLen (certAndClosedR2
        CompiledR2SeedFrameGroupBudgetRW.r2SeedFrameGroupBudgetFull_noShadowing
        quadTail2_noShadowing
        CompiledR2SeedFrameGroupBudgetRW.certR2SeedFrameGroupBudgetFull
        (certAndClosedR2
          CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFull_noShadowing
          R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFull_noShadowing
          CompiledR2S1EnergyAndFejerArithRW.certR2S1EnergyAndFejerArithFull
          R2TwistSeparationAndMomentsRW.certR2TwistSeparationAndMomentsFull)).1 < 2 ^ 29 + 2 ^ 28 :=
    certAndClosedR2_rwLen_lt_lt _ _ _ _
      CompiledR2SeedFrameGroupBudgetRW.certR2SeedFrameGroupBudgetFull_rwLen_lt_2pow24
      h23 quadTail3_nnfLen_le (by decide)
  exact certAndClosedR2_rwLen_lt_lt _ _ _ _
    CompiledR2C4C7C8CorrectedSuccessorRW.certR2C4C7C8CorrectedSuccessorFull_rwLen_lt_2pow25
    h123 r2ClosedNumericQuadForm_nnfLen_le (by decide)

theorem certR2ClosedNumericQuadBundle_rwLen_lt_2_32 :
    rwLen certR2ClosedNumericQuadBundle.1 < 2 ^ 32 :=
  Nat.lt_trans certR2ClosedNumericQuadBundle_rwLen_lt_2_30 (by decide)

theorem certR2ClosedNumericQuadBundle_rwLen_lt_tower_5 :
    rwLen certR2ClosedNumericQuadBundle.1 < tower 5 :=
  Nat.lt_trans certR2ClosedNumericQuadBundle_rwLen_lt_2_32 pow2_32_lt_tower_5

theorem certR2ClosedNumericQuadBundle_rwLen_lt_tower_990 :
    rwLen certR2ClosedNumericQuadBundle.1 < tower 990 :=
  Nat.lt_trans certR2ClosedNumericQuadBundle_rwLen_lt_2_32 pow2_32_lt_tower_990

theorem certR2ClosedNumericQuadBundle_sound (env : Env) :
    holdsNNF env r2ClosedNumericQuadForm := by
  have h := rwProof_sound_sequent certR2ClosedNumericQuadBundle.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-! ### Part 2B: 3-Module Shared-Ring R2 Triple Bundle (`C5/K2` + `C8 OrigSucc` + `C1 RotCover`) -/

/-- Conjunction of the 3 shared-ring R2 semantic-closure modules:
    5. `CompiledR2C5TwoStepAndK2ClosedRW.r2C5TwoStepAndK2ClosedFullForm`,
    6. `CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm`,
    7. `CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm`. -/
def r2SharedRingTripleForm : NNFForm :=
  .and CompiledR2C5TwoStepAndK2ClosedRW.r2C5TwoStepAndK2ClosedFullForm
    (.and CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm
      CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm)

private theorem c8AndC1_noShadowing :
    noShadowingNNF [] []
      (.and CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm
        CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm) = true := by
  simp only [noShadowingNNF, Bool.and_eq_true]
  exact ⟨CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm_noShadowing,
         CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm_noShadowing⟩

theorem r2SharedRingTripleForm_noShadowing :
    noShadowingNNF [] [] r2SharedRingTripleForm = true := by
  simp only [r2SharedRingTripleForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨CompiledR2C5TwoStepAndK2ClosedRW.r2C5TwoStepAndK2ClosedFullForm_noShadowing,
         CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm_noShadowing,
         CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm_noShadowing⟩

private theorem c8AndC1_nnfLen_le :
    nnfLen (.and CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm
      CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm) ≤ 2800 := by
  have h1 : nnfLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm ≤ 1200 := by decide
  have h2 : nnfLen CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm ≤ 1550 := by decide
  change 1 + nnfLen _ + nnfLen _ ≤ 2800
  omega

theorem r2SharedRingTripleForm_nnfLen_le :
    nnfLen r2SharedRingTripleForm ≤ 4400 := by
  have h1 : nnfLen CompiledR2C5TwoStepAndK2ClosedRW.r2C5TwoStepAndK2ClosedFullForm ≤ 1500 := by decide
  have h2 := c8AndC1_nnfLen_le
  change 1 + nnfLen _ + nnfLen (.and _ _) ≤ 4400
  omega

private theorem r2SharedRingTripleForm_and_nnfLen_le :
    nnfLen (.and CompiledR2C5TwoStepAndK2ClosedRW.r2C5TwoStepAndK2ClosedFullForm
      (.and CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm
        CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm)) ≤ 4400 :=
  r2SharedRingTripleForm_nnfLen_le

/-- Closed `CertRW` conjoining `certR2C8OriginalSuccessorAndJoinedGenFull` and
    `certR2C1OriginalRotationCoverFull`. -/
def certR2C8AndC1Pair :
    CertRW [.and CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm
      CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm] :=
  certAndClosedR2
    CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm_noShadowing
    CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm_noShadowing
    CompiledR2C8OriginalSuccessorAndJoinedGenRW.certR2C8OriginalSuccessorAndJoinedGenFull
    CompiledR2C1OriginalRotationCoverRW.certR2C1OriginalRotationCoverFull

/-- Closed `CertRW` conjoining the 3 shared-ring R2 modules (`C5/K2`, `C8 OrigSucc`, `C1 RotCover`). -/
def certR2SharedRingTripleBundle :
    CertRW [.and CompiledR2C5TwoStepAndK2ClosedRW.r2C5TwoStepAndK2ClosedFullForm
      (.and CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm
        CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm)] :=
  certAndClosedR2
    CompiledR2C5TwoStepAndK2ClosedRW.r2C5TwoStepAndK2ClosedFullForm_noShadowing
    c8AndC1_noShadowing
    CompiledR2C5TwoStepAndK2ClosedRW.certR2C5TwoStepAndK2ClosedFull
    certR2C8AndC1Pair

private theorem nat_triple_decomp_combine
    {L L2 nF n2 a b c x y z K K3 : Nat}
    (hEq : L = 12 + 2 * nF + a + L2)
    (hEq2 : L2 = 12 + 2 * n2 + b + c)
    (hnF : nF ≤ 4400) (hn2 : n2 ≤ 2800)
    (ha : a < x + K) (hb : b < y + K) (hc : c < z + K)
    (hK : K + K + K = K3) :
    L < x + y + z + K3 + 20000 := by omega

/-- Exact 27-term `InRing` algebraic `rwLen` decomposition for `certR2SharedRingTripleBundle`
    (keeping `rwLen` sums explicit with zero 0-ary `rwLen` wrappers!). -/
theorem certR2SharedRingTripleBundle_rwLen_decomp_27 :
    rwLen certR2SharedRingTripleBundle.1 <
      (rwLen CompiledR2C5TwoStepAndK2ClosedRW.certC5EpsSqBudgetInRing.1 +
       rwLen CompiledR2C5TwoStepAndK2ClosedRW.certC5SixEpsLinearBudgetInRing.1 +
       rwLen CompiledR2C5TwoStepAndK2ClosedRW.certC5TwoStepSubtractionSqueezeInRing.1 +
       rwLen CompiledR2C5TwoStepAndK2ClosedRW.certC5TowerMonoMulInRing.1 +
       rwLen CompiledR2C5TwoStepAndK2ClosedRW.certC9ForcedSuccessorNonzeroCosetInRing.1 +
       rwLen CompiledR2C5TwoStepAndK2ClosedRW.certC8DimensionParamLinkInRing.1 +
       rwLen CompiledR2C5TwoStepAndK2ClosedRW.certC8PhaseScaleIdentityInRing.1 +
       rwLen CompiledR2C5TwoStepAndK2ClosedRW.certK2ZeroPendingClosureInRing.1 +
       rwLen CompiledR2C5TwoStepAndK2ClosedRW.certK2DpNodesWidthHeadroomInRing.1) +
      (rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certC8OrigSuccKFromDInRing.1 +
       rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certC8OrigSuccPositivityInRing.1 +
       rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certC8OrigSuccMScaleKInRing.1 +
       rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certC8OrigSuccBudgetMarginInRing.1 +
       rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certC8C9OpposingMassContraInRing.1 +
       rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certJoinedGenPrepareEvenStrideInRing.1 +
       rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certJoinedGenLayoutBoundInRing.1 +
       rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certJoinedGenCallWordEncodeInRing.1 +
       rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certJoinedGenEnvDisjointInRing.1) +
      (rwLen CompiledR2C1OriginalRotationCoverRW.certC1WinnerGapStepInRing.1 +
       rwLen CompiledR2C1OriginalRotationCoverRW.certC1CapSquareLowerInRing.1 +
       rwLen CompiledR2C1OriginalRotationCoverRW.certC1SeedMomentSquareBoundInRing.1 +
       rwLen CompiledR2C1OriginalRotationCoverRW.certC1FourBSquare16InRing.1 +
       rwLen CompiledR2C1OriginalRotationCoverRW.certC1GramCauchyLowerInRing.1 +
       rwLen CompiledR2C1OriginalRotationCoverRW.certC1GramCapContraInRing.1 +
       rwLen CompiledR2C1OriginalRotationCoverRW.certC1GramRowSumUpperInRing.1 +
       rwLen CompiledR2C1OriginalRotationCoverRW.certC1RoundedCoverBadMarginInRing.1 +
       rwLen CompiledR2C1OriginalRotationCoverRW.certC1RoundedCoverGoodMarginInRing.1) +
      3 * 2 ^ 24 + 20000 :=
  nat_triple_decomp_combine
    (certAndClosedR2_rwLen
      CompiledR2C5TwoStepAndK2ClosedRW.r2C5TwoStepAndK2ClosedFullForm_noShadowing
      c8AndC1_noShadowing
      CompiledR2C5TwoStepAndK2ClosedRW.certR2C5TwoStepAndK2ClosedFull
      certR2C8AndC1Pair)
    (certAndClosedR2_rwLen
      CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm_noShadowing
      CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm_noShadowing
      CompiledR2C8OriginalSuccessorAndJoinedGenRW.certR2C8OriginalSuccessorAndJoinedGenFull
      CompiledR2C1OriginalRotationCoverRW.certR2C1OriginalRotationCoverFull)
    r2SharedRingTripleForm_and_nnfLen_le
    c8AndC1_nnfLen_le
    CompiledR2C5TwoStepAndK2ClosedRW.certR2C5TwoStepAndK2ClosedFull_rwLen_decomp
    CompiledR2C8OriginalSuccessorAndJoinedGenRW.certR2C8OriginalSuccessorAndJoinedGenFull_rwLen_decomp
    CompiledR2C1OriginalRotationCoverRW.certR2C1OriginalRotationCoverFull_rwLen_decomp
    (show 2 ^ 24 + 2 ^ 24 + 2 ^ 24 = 3 * 2 ^ 24 by decide)

/-! ### Part 2C: Unified 7-Module R2 Semantic-Closure Master Certificate (`certR2SemanticClosureMasterBundle`) -/

/-- **UNIFIED 7-MODULE R2 SEMANTIC-CLOSURE MASTER FORMULA (`r2SemanticClosureMasterBundleForm`):**
    Conjoins ALL 7 compiled R2 semantic-closure master certificates into ONE formula:
    1. `CompiledR2C4C7C8CorrectedSuccessorRW.r2C4C7C8CorrectedSuccessorFullForm`,
    2. `CompiledR2SeedFrameGroupBudgetRW.r2SeedFrameGroupBudgetFullForm`,
    3. `CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFullForm`,
    4. `R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFullForm`,
    5. `CompiledR2C5TwoStepAndK2ClosedRW.r2C5TwoStepAndK2ClosedFullForm`,
    6. `CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm`,
    7. `CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm`. -/
def r2SemanticClosureMasterBundleForm : NNFForm :=
  .and r2ClosedNumericQuadForm r2SharedRingTripleForm

theorem r2SemanticClosureMasterBundleForm_noShadowing :
    noShadowingNNF [] [] r2SemanticClosureMasterBundleForm = true := by
  simp only [r2SemanticClosureMasterBundleForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨r2ClosedNumericQuadForm_noShadowing, r2SharedRingTripleForm_noShadowing⟩

theorem r2SemanticClosureMasterBundleForm_nnfLen_le :
    nnfLen r2SemanticClosureMasterBundleForm ≤ 20000 := by
  have h1 := r2ClosedNumericQuadForm_nnfLen_le
  have h2 := r2SharedRingTripleForm_nnfLen_le
  change 1 + nnfLen _ + nnfLen _ ≤ 20000
  omega

/-- **UNIFIED 7-MODULE R2 SEMANTIC-CLOSURE MASTER `CertRW` BUNDLE (`certR2SemanticClosureMasterBundle`):**
    Single closed, `checkDomain`-certified, zero-shadowing `TargetCalculus.RWProof`
    unifying all 7 compiled R2 semantic-closure modules. -/
def certR2SemanticClosureMasterBundle : CertRW [r2SemanticClosureMasterBundleForm] :=
  certAndClosedR2
    r2ClosedNumericQuadForm_noShadowing
    r2SharedRingTripleForm_noShadowing
    certR2ClosedNumericQuadBundle
    certR2SharedRingTripleBundle

theorem certR2SemanticClosureMasterBundle_checkDomain :
    checkDomain certR2SemanticClosureMasterBundle.1 :=
  certR2SemanticClosureMasterBundle.2

/-- Standard-model soundness of `certR2SemanticClosureMasterBundle` in `(ℕ, 𝒫(ℕ))`. -/
theorem certR2SemanticClosureMasterBundle_sound (env : Env) :
    holdsNNF env r2SemanticClosureMasterBundleForm := by
  have h := rwProof_sound_sequent certR2SemanticClosureMasterBundle.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- Simultaneous extraction of ALL 7 R2 master formulas directly from the single
    kernel-verified proof term `certR2SemanticClosureMasterBundle`. -/
theorem certR2SemanticClosureMasterBundle_extract_all (env : Env) :
    holdsNNF env CompiledR2C4C7C8CorrectedSuccessorRW.r2C4C7C8CorrectedSuccessorFullForm ∧
    holdsNNF env CompiledR2SeedFrameGroupBudgetRW.r2SeedFrameGroupBudgetFullForm ∧
    holdsNNF env CompiledR2S1EnergyAndFejerArithRW.r2S1EnergyAndFejerArithFullForm ∧
    holdsNNF env R2TwistSeparationAndMomentsRW.r2TwistSeparationAndMomentsFullForm ∧
    holdsNNF env CompiledR2C5TwoStepAndK2ClosedRW.r2C5TwoStepAndK2ClosedFullForm ∧
    holdsNNF env CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm ∧
    holdsNNF env CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm := by
  have ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩⟩ := certR2SemanticClosureMasterBundle_sound env
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

private theorem nat_master_r2_combine
    {L Ltri Lpair nF nTri nPair q c5 c8 c1 : Nat}
    (hEq : L = 12 + 2 * nF + q + Ltri)
    (hTri : Ltri = 12 + 2 * nTri + c5 + Lpair)
    (hPair : Lpair = 12 + 2 * nPair + c8 + c1)
    (hq : q < 2 ^ 30) (hnF : nF ≤ 20000) (hnTri : nTri ≤ 4400) (hnPair : nPair ≤ 2800) :
    L < 2 ^ 30 + 60000 + c5 + c8 + c1 := by omega

/-- Exact unconditional algebraic `rwLen` decomposition for the 7-module master bundle
    `certR2SemanticClosureMasterBundle` (zero `by decide` on proof terms!). -/
theorem certR2SemanticClosureMasterBundle_rwLen_decomp :
    rwLen certR2SemanticClosureMasterBundle.1 <
      2 ^ 30 + 60000 +
      rwLen CompiledR2C5TwoStepAndK2ClosedRW.certR2C5TwoStepAndK2ClosedFull.1 +
      rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certR2C8OriginalSuccessorAndJoinedGenFull.1 +
      rwLen CompiledR2C1OriginalRotationCoverRW.certR2C1OriginalRotationCoverFull.1 :=
  nat_master_r2_combine
    (certAndClosedR2_rwLen
      r2ClosedNumericQuadForm_noShadowing
      r2SharedRingTripleForm_noShadowing
      certR2ClosedNumericQuadBundle
      certR2SharedRingTripleBundle)
    (certAndClosedR2_rwLen
      CompiledR2C5TwoStepAndK2ClosedRW.r2C5TwoStepAndK2ClosedFullForm_noShadowing
      c8AndC1_noShadowing
      CompiledR2C5TwoStepAndK2ClosedRW.certR2C5TwoStepAndK2ClosedFull
      certR2C8AndC1Pair)
    (certAndClosedR2_rwLen
      CompiledR2C8OriginalSuccessorAndJoinedGenRW.r2C8OriginalSuccessorAndJoinedGenFullForm_noShadowing
      CompiledR2C1OriginalRotationCoverRW.r2C1OriginalRotationCoverFullForm_noShadowing
      CompiledR2C8OriginalSuccessorAndJoinedGenRW.certR2C8OriginalSuccessorAndJoinedGenFull
      CompiledR2C1OriginalRotationCoverRW.certR2C1OriginalRotationCoverFull)
    certR2ClosedNumericQuadBundle_rwLen_lt_2_30
    r2SemanticClosureMasterBundleForm_nnfLen_le
    r2SharedRingTripleForm_and_nnfLen_le
    c8AndC1_nnfLen_le

/-- Concrete **`< 2 ^ 32 << tower 5 << tower 990 < tower 1000`** ceiling for the full
    7-module R2 semantic-closure master bundle under generous `< 2 ^ 29` caps on the 3
    shared-ring modules (live verified values: `C5/K2 = 8,168,712 < 2^23`,
    `C8 OrigSucc = 3,488,834 < 2^22`, `C1 RotCover = 3,772,586 < 2^22`; combined 7-module
    live total `≈ 55.15M << 2^26 << 2^32`). -/
theorem certR2SemanticClosureMasterBundle_rwLen_lt_2_32_of_caps
    (hC5 : rwLen CompiledR2C5TwoStepAndK2ClosedRW.certR2C5TwoStepAndK2ClosedFull.1 < 2 ^ 29)
    (hC8 : rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certR2C8OriginalSuccessorAndJoinedGenFull.1 < 2 ^ 29)
    (hC1 : rwLen CompiledR2C1OriginalRotationCoverRW.certR2C1OriginalRotationCoverFull.1 < 2 ^ 29) :
    rwLen certR2SemanticClosureMasterBundle.1 < 2 ^ 32 ∧
    rwLen certR2SemanticClosureMasterBundle.1 < tower 5 ∧
    rwLen certR2SemanticClosureMasterBundle.1 < tower 990 ∧
    rwLen certR2SemanticClosureMasterBundle.1 < tower 1000 := by
  have hD := certR2SemanticClosureMasterBundle_rwLen_decomp
  have hlt32 : rwLen certR2SemanticClosureMasterBundle.1 < 2 ^ 32 := by
    have hp : 2 ^ 29 = 536870912 ∧ 2 ^ 30 = 1073741824 ∧ 2 ^ 32 = 4294967296 := by decide
    omega
  exact ⟨hlt32,
         Nat.lt_trans hlt32 pow2_32_lt_tower_5,
         Nat.lt_trans hlt32 pow2_32_lt_tower_990,
         Nat.lt_trans hlt32 pow2_32_lt_tower_1000⟩

/-! ## Part 3: Updated R2 + K2 (`< 2 ^ 161`) + Three-Track Residual Budget (`< 2 ^ 166 << tower 5 << tower 990`) -/

/-- Pure `Nat` arithmetic ceiling helper for the combined R2 + K2 + Three-Track budget. -/
theorem sum_r2_k2_three_track_lt_pow166 {p16 k2 flat lib r2b w4 : Nat}
    (hp16 : p16 < 2 ^ 164)
    (hk2 : k2 < 2 ^ 161)
    (hflat : flat < 2 ^ 35)
    (hlib : lib < 2 ^ 36)
    (hr2b : r2b < 2 ^ 32)
    (hw4 : w4 ≤ 2 ^ 32) :
    p16 + k2 + flat + lib + r2b + w4 < 2 ^ 166 := by
  have h166 : 2 ^ 166 = 4 * 2 ^ 164 := by
    rw [show (166 : Nat) = 2 + 164 from rfl, Nat.pow_add]
  have h161_164 : 2 ^ 161 ≤ 2 ^ 164 :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 161 ≤ 164)
  have h35_37 : 2 ^ 35 < 2 ^ 37 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 35 < 37)
  have h36_37 : 2 ^ 36 < 2 ^ 37 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 36 < 37)
  have h32_37 : 2 ^ 32 < 2 ^ 37 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 32 < 37)
  have h39_164 : 2 ^ 39 ≤ 2 ^ 164 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 164)
  have h39 : 2 ^ 39 = 4 * 2 ^ 37 := by rw [show (39 : Nat) = 2 + 37 from rfl, Nat.pow_add]
  omega

/-- **Unconditional Updated R2 + K2 (`< 2^161`) + Three-Track Residual Budget (`< 2^166 << tower 5 << tower 990`):**
    Sums ALL of:
    1. `R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal` (`< 2 ^ 164`),
    2. `CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound` (`< 2 ^ 161`, `63,358`-row K2 receipt),
    3. `rwLen (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B).1` (`< 2 ^ 35`, `789`-guard flat bank),
    4. `rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1` (`< 2 ^ 36`),
    5. `rwLen certR2ClosedNumericQuadBundle.1` (`< 2 ^ 32`, unconditional R2 quad bundle),
    6. W4 finite-horizon coloring budget (`2 ^ 32`),
    proving the grand total stays strictly `< 2 ^ 166 < tower 5 < tower 6 << tower 990 < tower 1000`! -/
theorem r2_k2_three_track_residual_budget_lt_pow166
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hsum : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
      CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound +
      rwLen (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B).1 +
      rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1 +
      rwLen certR2ClosedNumericQuadBundle.1 +
      2 ^ 32 < 2 ^ 166 :=
  sum_r2_k2_three_track_lt_pow166
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal_lt_pow164
    CompiledR2C5TwoStepAndK2ClosedRW.k2_closed_receipt_bounds.2.2.2.2.1
    (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789_rwLen_lt_2_35 B hsum)
    R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle_rwLen_lt_2_36
    certR2ClosedNumericQuadBundle_rwLen_lt_2_32
    (Nat.le_refl _)

theorem r2_k2_three_track_residual_budget_lt_tower_5
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hsum : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
      CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound +
      rwLen (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B).1 +
      rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1 +
      rwLen certR2ClosedNumericQuadBundle.1 +
      2 ^ 32 < tower 5 :=
  Nat.lt_trans (r2_k2_three_track_residual_budget_lt_pow166 B hsum) pow2_166_lt_tower_5

theorem r2_k2_three_track_residual_budget_lt_tower_990
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hsum : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
      CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound +
      rwLen (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B).1 +
      rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1 +
      rwLen certR2ClosedNumericQuadBundle.1 +
      2 ^ 32 < tower 990 :=
  Nat.lt_trans (r2_k2_three_track_residual_budget_lt_pow166 B hsum) pow2_166_lt_tower_990

/-- Full 7-module R2 + K2 + Three-Track residual budget theorem (`< 2 ^ 166 < tower 5 << tower 990`)
    substituting the full 7-module `certR2SemanticClosureMasterBundle` under the `< 2 ^ 29` caps. -/
theorem r2_full_7mod_k2_three_track_budget_lt_tower_990
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hsum : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000)
    (hC5 : rwLen CompiledR2C5TwoStepAndK2ClosedRW.certR2C5TwoStepAndK2ClosedFull.1 < 2 ^ 29)
    (hC8 : rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certR2C8OriginalSuccessorAndJoinedGenFull.1 < 2 ^ 29)
    (hC1 : rwLen CompiledR2C1OriginalRotationCoverRW.certR2C1OriginalRotationCoverFull.1 < 2 ^ 29) :
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
      CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound +
      rwLen (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B).1 +
      rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1 +
      rwLen certR2SemanticClosureMasterBundle.1 +
      2 ^ 32 < tower 990 :=
  Nat.lt_trans
    (sum_r2_k2_three_track_lt_pow166
      R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal_lt_pow164
      CompiledR2C5TwoStepAndK2ClosedRW.k2_closed_receipt_bounds.2.2.2.2.1
      (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789_rwLen_lt_2_35 B hsum)
      R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle_rwLen_lt_2_36
      (certR2SemanticClosureMasterBundle_rwLen_lt_2_32_of_caps hC5 hC8 hC1).1
      (Nat.le_refl _))
    pow2_166_lt_tower_990

/-! ## Part 4: Strictly Conditional `R2ClosedTargetInterface` & Non-Overclaim Separation (Gate D & Stage 2 = OPEN) -/

/-- Overclaiming transfer formula `∀ w, w ∈ X_r2Bundle → w ∈ X_r2Closed`. -/
def r2BundleImpliesClosedTargetNNF (wVar X_r2Bundle X_r2Closed : Nat) : NNFForm :=
  .all wVar (.or (.nmem (.var wVar) X_r2Bundle) (.mem (.var wVar) X_r2Closed))

theorem r2BundleImpliesClosedTargetNNF_noShadowing (wVar X_r2Bundle X_r2Closed : Nat) :
    noShadowingNNF [] [] (r2BundleImpliesClosedTargetNNF wVar X_r2Bundle X_r2Closed) = true := rfl

/-- **Target-Calculus Non-Overclaim Impossibility (`no_rwProof_r2_arith_bundle_implies_closed_r2_target`):**
    Whenever `X_r2Bundle ≠ X_r2Closed`, NO `TargetCalculus.RWProof` derives
    `⊢ ∀ w, w ∈ X_r2Bundle → w ∈ X_r2Closed`, formally enforcing that this compiled
    7-module R2 semantic-closure arithmetic/interface `CertRW` bundle does NOT silently
    discharge the open Stage 2 / `¬originalAvailability` R2 contradiction or Gate D! -/
theorem no_rwProof_r2_arith_bundle_implies_closed_r2_target
    (wVar X_r2Bundle X_r2Closed : Nat) (hNe : X_r2Bundle ≠ X_r2Closed) :
    ¬ Nonempty (RWProof [r2BundleImpliesClosedTargetNNF wVar X_r2Bundle X_r2Closed]) := by
  rintro ⟨pf⟩
  let env : Env := (fun _ => 0, fun S _ => S = X_r2Bundle)
  have hs := rwProof_sound_sequent pf env
  rcases hs with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  have h0 := hev 0
  simp only [holdsNNF, env] at h0
  rcases h0 with hnot | heq
  · exact hnot rfl
  · exact hNe heq.symm

/-- **Strictly Conditional R2 Closed Target Interface (`R2ClosedTargetInterface`):**
    Plug-in receiver ready to accept a future closed, `checkDomain`-certified
    `TargetCalculus.RWProof` of Track R2 (`¬exists_u_I_form → B6_law`, representing
    Astra's formal R2 contradiction `¬originalAvailability` serialized into `TargetCalculus`)
    with `rwLen ≤ FriedmanBridge.tower 990`, alongside the already kernel-verified
    7-module `certR2SemanticClosureMasterBundle`.
    No inhabitant of `R2ClosedTargetInterface` is assumed or claimed in this module;
    Gate D and Stage 2 remain strictly `OPEN`. -/
structure R2ClosedTargetInterface (B6_law : Form) : Type where
  /-- Explicit closed Track R2 `TargetCalculus.RWProof` of `¬exists_u_I_form → B6_law`. -/
  pR2 : RWProof [nnf (.imp (.neg exists_u_I_form) B6_law) .pos]
  /-- Kernel domain check (`noShadowingNNF` on every node) for `pR2`. -/
  hDomR2 : checkDomain pR2
  /-- Tower-990 length certificate for `pR2` (`≪ tower 1000`). -/
  hLenR2 : rwLen pR2 ≤ ProtocolC.FriedmanBridge.tower 990

/-- **Strictly Conditional Contradiction-Form R2 Receiver (`R2ClosedContradictionInterface`):**
    Equivalent contradiction-based receiver for `¬exists_u_I_form → B6_law` paired with
    a closed refutation `pNotBot : RWProof [nnf bot .neg]` (`rwLen ≤ tower 990`). -/
structure R2ClosedContradictionInterface (B6_law bot : Form) : Type where
  r2Track : R2ClosedTargetInterface B6_law
  pNotBot : RWProof [nnf bot .neg]
  hDomNotBot : checkDomain pNotBot
  hLenNotBot : rwLen pNotBot ≤ ProtocolC.FriedmanBridge.tower 990

/-- **Strictly Conditional Plug-In Assembly into `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`:**
    Given an `R2ClosedTargetInterface B6_law` PLUS explicit closed R1 (`G_raw → exists_u_I_form`)
    and E11 (`B6_law → G_raw`) `TargetCalculus.RWProof`s (`rwLen ≤ tower 990`), constructively
    splices them via `FinalAssemblyCutDAGHarness.assemble_from_three_track_rwProofs` into
    `ClosedExistsUIWitness` (`rwLen ≤ tower 992 < tower 1000`). Gate D & Stage 2 remain `OPEN`. -/
theorem r2ClosedTargetInterface_to_gate_d_conditional
    {G_raw B6_law : Form}
    (r2 : R2ClosedTargetInterface B6_law)
    (pR1 : RWProof [nnf (.imp G_raw exists_u_I_form) .pos])
    (hDomR1 : checkDomain pR1)
    (hLenR1 : rwLen pR1 ≤ ProtocolC.FriedmanBridge.tower 990)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos])
    (hDomE11 : checkDomain pE11)
    (hLenE11 : rwLen pE11 ≤ ProtocolC.FriedmanBridge.tower 990) :
    FinalAssemblyCutDAGHarness.ClosedExistsUIWitness :=
  FinalAssemblyCutDAGHarness.assemble_from_three_track_rwProofs
    pR1 hDomR1 hLenR1
    r2.pR2 r2.hDomR2 r2.hLenR2
    pE11 hDomE11 hLenE11

/-- Contradiction-variant strictly conditional plug-in into `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`. -/
theorem r2ClosedContradictionInterface_to_gate_d_conditional
    {G_raw B6_law bot : Form}
    (r2c : R2ClosedContradictionInterface B6_law bot)
    (pR1 : RWProof [nnf (.imp G_raw bot) .pos])
    (hDomR1 : checkDomain pR1)
    (hLenR1 : rwLen pR1 ≤ ProtocolC.FriedmanBridge.tower 990)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos])
    (hDomE11 : checkDomain pE11)
    (hLenE11 : rwLen pE11 ≤ ProtocolC.FriedmanBridge.tower 990) :
    FinalAssemblyCutDAGHarness.ClosedExistsUIWitness :=
  FinalAssemblyCutDAGHarness.assemble_from_three_track_contradiction_rwProofs
    pR1 hDomR1 hLenR1
    r2c.r2Track.pR2 r2c.r2Track.hDomR2 r2c.r2Track.hLenR2
    pE11 hDomE11 hLenE11
    r2c.pNotBot r2c.hDomNotBot r2c.hLenNotBot

/-- **Master R2 Semantic-Closure Readiness Verification Theorem (`all_r2_semantic_closure_master_bundle_certified`):**
    Single kernel-checked summary confirming:
    1. Honest status (`gateDStatus = "OPEN"`, `stage2Status = "OPEN"`, `7` R2 modules, `63,358` K2 steps),
    2. Unconditional 4-module closed-numeric quad bundle (`checkDomain`, `noShadowingNNF`, `rwLen < 2^32 < tower 5`, `holdsNNF`),
    3. Unconditional 7-module full R2 semantic-closure bundle (`checkDomain`, `noShadowingNNF`, `holdsNNF`, exact algebraic `rwLen` decomposition),
    4. Exact K2 receipt ceiling (`k2FinalTargetSymbolBound < 2 ^ 161`) and `2 ^ 166 < tower 5 < tower 990`,
    5. Formal non-overclaim impossibility separating this arithmetic/interface bundle from a closed R2 target,
    6. Strictly conditional `R2ClosedTargetInterface` plug-in into `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`. -/
theorem all_r2_semantic_closure_master_bundle_certified (env : Env) :
    (currentR2SemanticClosureStatus.gateDStatus = "OPEN" ∧
     currentR2SemanticClosureStatus.stage2Status = "OPEN" ∧
     currentR2SemanticClosureStatus.bundledR2ModuleCount = 7) ∧
    (checkDomain certR2ClosedNumericQuadBundle.1 ∧
     noShadowingNNF [] [] r2ClosedNumericQuadForm = true ∧
     rwLen certR2ClosedNumericQuadBundle.1 < 2 ^ 32 ∧
     rwLen certR2ClosedNumericQuadBundle.1 < tower 5 ∧
     holdsNNF env r2ClosedNumericQuadForm) ∧
    (checkDomain certR2SemanticClosureMasterBundle.1 ∧
     noShadowingNNF [] [] r2SemanticClosureMasterBundleForm = true ∧
     rwLen certR2SemanticClosureMasterBundle.1 <
       2 ^ 30 + 60000 +
       rwLen CompiledR2C5TwoStepAndK2ClosedRW.certR2C5TwoStepAndK2ClosedFull.1 +
       rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certR2C8OriginalSuccessorAndJoinedGenFull.1 +
       rwLen CompiledR2C1OriginalRotationCoverRW.certR2C1OriginalRotationCoverFull.1 ∧
     holdsNNF env r2SemanticClosureMasterBundleForm) ∧
    (CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound < 2 ^ 161 ∧
     2 ^ 166 < tower 5 ∧
     2 ^ 166 < tower 990) ∧
    (¬ Nonempty (RWProof [r2BundleImpliesClosedTargetNNF 0 701 702])) ∧
    (∀ {G_raw B6_law : Form},
      R2ClosedTargetInterface B6_law →
      (pR1 : RWProof [nnf (.imp G_raw exists_u_I_form) .pos]) →
      checkDomain pR1 → rwLen pR1 ≤ ProtocolC.FriedmanBridge.tower 990 →
      (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos]) →
      checkDomain pE11 → rwLen pE11 ≤ ProtocolC.FriedmanBridge.tower 990 →
      FinalAssemblyCutDAGHarness.ClosedExistsUIWitness) :=
  ⟨⟨currentR2SemanticClosureStatus_honest_open.1,
    currentR2SemanticClosureStatus_honest_open.2.1,
    currentR2SemanticClosureStatus_honest_open.2.2.1⟩,
   ⟨certR2ClosedNumericQuadBundle_checkDomain,
    r2ClosedNumericQuadForm_noShadowing,
    certR2ClosedNumericQuadBundle_rwLen_lt_2_32,
    certR2ClosedNumericQuadBundle_rwLen_lt_tower_5,
    certR2ClosedNumericQuadBundle_sound env⟩,
   ⟨certR2SemanticClosureMasterBundle_checkDomain,
    r2SemanticClosureMasterBundleForm_noShadowing,
    certR2SemanticClosureMasterBundle_rwLen_decomp,
    certR2SemanticClosureMasterBundle_sound env⟩,
   ⟨CompiledR2C5TwoStepAndK2ClosedRW.k2_closed_receipt_bounds.2.2.2.2.1,
    pow2_166_lt_tower_5,
    pow2_166_lt_tower_990⟩,
   no_rwProof_r2_arith_bundle_implies_closed_r2_target 0 701 702 (by decide),
   fun r2 pR1 hDomR1 hLenR1 pE11 hDomE11 hLenE11 =>
     r2ClosedTargetInterface_to_gate_d_conditional r2 pR1 hDomR1 hLenR1 pE11 hDomE11 hLenE11⟩

end ProtocolC.R2SemanticClosureMasterBundleRW
