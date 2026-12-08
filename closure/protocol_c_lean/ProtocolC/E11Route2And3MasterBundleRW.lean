/-
  Protocol C — Unified E11 Route-2 / Route-III Master `CertRW` Bundle, Joint R1 + R2 +
  K2 (`< 2^161`) + E11 Route-2/III Total Budget (`< 2^765 << tower 5 << tower 900`),
  and Strictly Conditional `JointR2AndE1103b32cc9GateDPlugIn` into
  `FinalAssemblyCutDAGHarness` (`CP-E11-ROUTE-2-AND-3-MASTER-BUNDLE-RW`).

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + existing `ProtocolC.*` ONLY — zero external
  libraries, zero edits to existing files, zero custom postulates, zero unchecked
  reflection, zero `by decide` on proof terms; every public declaration depends
  strictly on standard Lean foundations `{propext, Classical.choice, Quot.sound}`).

  HONESTY & GATE D / STAGE 2 SCOPE NOTICE:
  Both Gate D (`FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`) and Stage 2 remain
  strictly `OPEN`. This module unifies ALL 6 newly landed E11 Route-2/III `CertRW`
  modules into ONE closed, `checkDomain`-certified, zero-shadowing
  `TargetCalculus.RWProof`, certifies the joint R1 + R2 + K2 + E11 Route-2/III total
  budget `< 2^765 << tower 5 << tower 900 < tower 1000`, and packages a strictly
  conditional `JointR2AndE1103b32cc9GateDPlugIn` pairing
  `R2SemanticClosureMasterBundleRW.R2ClosedTargetInterface` with
  `E8BareSquareTo03b32cc9BankContractRW.RouteIIIGuarded03b32cc9Contract`.
-/

import ProtocolC.R2SemanticClosureMasterBundleRW
import ProtocolC.E8BareSquareAndPureSideACA0RW
import ProtocolC.E11Route2LimitingColouringChainRW
import ProtocolC.E11GeoSoundRank549ToAdjacentRW
import ProtocolC.E8BareSquareTo03b32cc9BankContractRW
import ProtocolC.CompiledE11SpatialMatchingPiecesRW
import ProtocolC.E11MesoscopicWidthConsumerRW

namespace ProtocolC.E11Route2And3MasterBundleRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.FriedmanBridge

/-! ## Part 1: Structured E11 Route-2 / Route-III Bundle Status (`Gate D & Stage 2 = OPEN`) -/

/-- Machine-auditable status record for the E11 Route-2/III master bundle. -/
structure E11Route2And3Status : Type where
  gateDStatus : String
  stage2Status : String
  bundledE11ModuleCount : Nat
  masterBundlePow2Cap : Nat
  cut600b9b9eExp : Nat
  cut2dfb5fe8Exp : Nat
  cut71308ec2Exp : Nat
  jointTotalBudgetPow2Cap : Nat
  routeIIITowerCap : Nat
  gateDTowerLimit : Nat
  deriving DecidableEq, Repr

/-- Canonical E11 Route-2/III status record (`6` compiled E11 modules, Gate D & Stage 2 = OPEN). -/
def currentE11Route2And3Status : E11Route2And3Status :=
  { gateDStatus := "OPEN"
    stage2Status := "OPEN"
    bundledE11ModuleCount := 6
    masterBundlePow2Cap := 30
    cut600b9b9eExp := E11GeoSoundRank549ToAdjacentRW.cut600b9b9eOneSidedExp
    cut2dfb5fe8Exp := E11GeoSoundRank549ToAdjacentRW.cut2dfb5fe8OneSidedExp
    cut71308ec2Exp := 763
    jointTotalBudgetPow2Cap := 765
    routeIIITowerCap := 900
    gateDTowerLimit := 1000 }

theorem currentE11Route2And3Status_honest_open :
    currentE11Route2And3Status.gateDStatus = "OPEN" ∧
    currentE11Route2And3Status.stage2Status = "OPEN" ∧
    currentE11Route2And3Status.bundledE11ModuleCount = 6 ∧
    currentE11Route2And3Status.cut600b9b9eExp = 675 ∧
    currentE11Route2And3Status.cut2dfb5fe8Exp = 672 ∧
    currentE11Route2And3Status.cut71308ec2Exp = 763 := by
  decide

/-! ## Part 2: Unified Closed 6-Module E11 Route-2 / Route-III Master `CertRW` Bundle -/

/-- Closed empty-context conjunction combinator with exact algebraic `rwLen` identity. -/
private def certAndClosedE11 {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b]) : CertRW [.and a b] :=
  certAndIntro ha hb noShadowSeq_nil pa pb

private theorem certAndClosedE11_rwLen {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b]) :
    rwLen (certAndClosedE11 ha hb pa pb).1 =
      12 + 2 * nnfLen (.and a b) + rwLen pa.1 + rwLen pb.1 := by
  unfold certAndClosedE11
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  omega

private theorem certAndClosedE11_rwLen_lt_lt {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b])
    {Ma Mb Ml M : Nat}
    (hpa : rwLen pa.1 < Ma) (hpb : rwLen pb.1 < Mb)
    (hl : nnfLen (.and a b) ≤ Ml) (hM : 12 + 2 * Ml + Ma + Mb ≤ M) :
    rwLen (certAndClosedE11 ha hb pa pb).1 < M := by
  rw [certAndClosedE11_rwLen]
  omega

private theorem nnfLen_and_eq_e11 (a b : NNFForm) :
    nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl

/-- Pure `Nat` tower comparison helpers (`2 ^ 30 < 2 ^ 765 < tower 5 < tower 900 < tower 1000`). -/
theorem pow2_30_lt_tower_5 : 2 ^ 30 < tower 5 := by
  have hlt : 30 < tower 4 := by rw [tower_4]; decide
  rw [show (5 : Nat) = 4 + 1 from rfl, tower_succ]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt

theorem pow2_30_lt_tower_900 : 2 ^ 30 < tower 900 :=
  Nat.lt_trans pow2_30_lt_tower_5 (tower_strict_mono (by decide : 5 < 900))

theorem pow2_30_lt_tower_1000 : 2 ^ 30 < tower 1000 :=
  Nat.lt_trans pow2_30_lt_tower_900 (tower_strict_mono (by decide : 900 < 1000))

private theorem two_pow_lt_tower5_of_lt {k : Nat} (hk : k < tower 4) : 2 ^ k < tower 5 := by
  rw [show (5 : Nat) = 4 + 1 from rfl, tower_succ]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hk

theorem pow2_765_lt_tower_5 : 2 ^ 765 < tower 5 :=
  two_pow_lt_tower5_of_lt (by rw [tower_4]; decide)

theorem pow2_765_lt_tower_900 : 2 ^ 765 < tower 900 :=
  Nat.lt_trans pow2_765_lt_tower_5 (tower_strict_mono (by decide : 5 < 900))

theorem pow2_765_lt_tower_1000 : 2 ^ 765 < tower 1000 :=
  Nat.lt_trans pow2_765_lt_tower_900 (tower_strict_mono (by decide : 900 < 1000))

/-! ### Part 2A: 3-Module Unconditional Closed-Numeric E11 Route-III Triple (`< 2 ^ 28 < 2 ^ 30 << tower 5`) -/

/-- Conjunction of the 3 E11 Route-III / Spatial / Mesoscopic modules carrying closed
    algebraic numeric `rwLen` bounds:
    1. `E8BareSquareTo03b32cc9BankContractRW.e8To03b32cc9ContractFullForm` (`< 2^25`),
    2. `CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm` (`< 2^25`),
    3. `E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm` (`< 2^27`). -/
def e11Route3ClosedNumericTripleForm : NNFForm :=
  .and E8BareSquareTo03b32cc9BankContractRW.e8To03b32cc9ContractFullForm
    (.and CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm
      E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm)

private theorem spatialAndMeso_noShadowing :
    noShadowingNNF [] []
      (.and CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm
        E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm) = true := by
  simp only [noShadowingNNF, Bool.and_eq_true]
  exact ⟨CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm_noShadowing,
         E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm_noShadowing⟩

theorem e11Route3ClosedNumericTripleForm_noShadowing :
    noShadowingNNF [] [] e11Route3ClosedNumericTripleForm = true := by
  simp only [e11Route3ClosedNumericTripleForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨E8BareSquareTo03b32cc9BankContractRW.e8To03b32cc9ContractFull_noShadowing,
         CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm_noShadowing,
         E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm_noShadowing⟩

private theorem e8Bank_nnfLen_le :
    nnfLen E8BareSquareTo03b32cc9BankContractRW.e8To03b32cc9ContractFullForm ≤ 6000 := by
  have h1 : nnfLen E8BareSquareTo03b32cc9BankContractRW.e8Cycle37PartitionForm ≤ 600 := by decide
  have h2 : nnfLen E8BareSquareTo03b32cc9BankContractRW.e8TriangleSixMapAndPentagonForm ≤ 600 := by decide
  have h3 : nnfLen E8BareSquareTo03b32cc9BankContractRW.geoSoundRank549PairingForm ≤ 600 := by decide
  have h4 : nnfLen E8BareSquareTo03b32cc9BankContractRW.bank704Union339Equals799Form ≤ 1200 := by decide
  have h5 : nnfLen E8BareSquareTo03b32cc9BankContractRW.routeIIICutBudgetDominanceForm ≤ 1200 := by decide
  have h6 : nnfLen E8BareSquareTo03b32cc9BankContractRW.finiteHorizonWidthAndCarryForm ≤ 600 := by decide
  have h7 : nnfLen E8BareSquareTo03b32cc9BankContractRW.guardedPathDenialImpliesCutoffForm ≤ 500 := by decide
  simp only [E8BareSquareTo03b32cc9BankContractRW.e8To03b32cc9ContractFullForm, nnfLen_and_eq_e11]
  omega

private theorem spatial_nnfLen_le :
    nnfLen CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm ≤ 9000 := by
  have h1 : nnfLen CompiledE11SpatialMatchingPiecesRW.spindleTransitionReserveAndThreeColForm ≤ 600 := by decide
  have h2 : nnfLen CompiledE11SpatialMatchingPiecesRW.endpointTranslationLossForm ≤ 600 := by decide
  have h3 : nnfLen CompiledE11SpatialMatchingPiecesRW.roundedChord11Edge7ChordBudgetForm ≤ 600 := by decide
  have h4 : nnfLen CompiledE11SpatialMatchingPiecesRW.annularOverlapAndSpindleRadiusForm ≤ 1200 := by decide
  have h5 : nnfLen CompiledE11SpatialMatchingPiecesRW.wideRepeatedFeeAndReserveForm ≤ 1200 := by decide
  have h6 : nnfLen CompiledE11SpatialMatchingPiecesRW.landedSupportMeetingForm ≤ 600 := by decide
  have h7 : nnfLen CompiledE11SpatialMatchingPiecesRW.eventualZeroGapDecayForm ≤ 600 := by decide
  have h8 : nnfLen CompiledE11SpatialMatchingPiecesRW.repeatedReceiverPolarizationAndRectForm ≤ 1200 := by decide
  have h9 : nnfLen CompiledE11SpatialMatchingPiecesRW.unitPerturbationResidualForm ≤ 600 := by decide
  have h10 : nnfLen CompiledE11SpatialMatchingPiecesRW.matchedTurnSlopeLowerForm ≤ 550 := by decide
  simp only [CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm, nnfLen_and_eq_e11]
  omega

private theorem meso_nnfLen_le :
    nnfLen E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm ≤ 3500 := by
  have h1 : nnfLen E11MesoscopicWidthConsumerRW.e11MesoscopicCombBlockForm ≤ 1500 := by decide
  have h2 : nnfLen E11MesoscopicWidthConsumerRW.e11MesoscopicArithBlockForm ≤ 1900 := by decide
  simp only [E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm, nnfLen_and_eq_e11]
  omega

private theorem spatialAndMeso_nnfLen_le :
    nnfLen (.and CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm
      E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm) ≤ 13000 := by
  have h1 := spatial_nnfLen_le
  have h2 := meso_nnfLen_le
  change 1 + nnfLen _ + nnfLen _ ≤ 13000
  omega

theorem e11Route3ClosedNumericTripleForm_nnfLen_le :
    nnfLen e11Route3ClosedNumericTripleForm ≤ 20000 := by
  have h1 := e8Bank_nnfLen_le
  have h2 := spatialAndMeso_nnfLen_le
  change 1 + nnfLen _ + nnfLen (.and _ _) ≤ 20000
  omega

/-- Closed `CertRW` conjoining the 3 algebraically-bounded E11 Route-III / Spatial / Mesoscopic modules. -/
def certE11Route3ClosedNumericTripleBundle : CertRW [e11Route3ClosedNumericTripleForm] :=
  certAndClosedE11
    E8BareSquareTo03b32cc9BankContractRW.e8To03b32cc9ContractFull_noShadowing
    spatialAndMeso_noShadowing
    E8BareSquareTo03b32cc9BankContractRW.certE8To03b32cc9ContractFull
    (certAndClosedE11
      CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm_noShadowing
      E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm_noShadowing
      CompiledE11SpatialMatchingPiecesRW.certCompiledE11SpatialMatchingPieces
      E11MesoscopicWidthConsumerRW.certE11MesoscopicConsumerFull)

theorem certE11Route3ClosedNumericTripleBundle_checkDomain :
    checkDomain certE11Route3ClosedNumericTripleBundle.1 :=
  certE11Route3ClosedNumericTripleBundle.2

/-- **Unconditional Concrete Numeric Upper Bound (`< 2 ^ 28 < 2 ^ 30 << tower 5`):**
    Proves `rwLen certE11Route3ClosedNumericTripleBundle.1 < 2 ^ 28` purely algebraically! -/
theorem certE11Route3ClosedNumericTripleBundle_rwLen_lt_2_28 :
    rwLen certE11Route3ClosedNumericTripleBundle.1 < 2 ^ 28 := by
  have hSM :
      rwLen (certAndClosedE11
        CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm_noShadowing
        E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm_noShadowing
        CompiledE11SpatialMatchingPiecesRW.certCompiledE11SpatialMatchingPieces
        E11MesoscopicWidthConsumerRW.certE11MesoscopicConsumerFull).1 < 2 ^ 27 + 2 ^ 26 :=
    certAndClosedE11_rwLen_lt_lt _ _ _ _
      CompiledE11SpatialMatchingPiecesRW.certCompiledE11SpatialMatchingPieces_rwLen_lt_2_25
      E11MesoscopicWidthConsumerRW.certE11MesoscopicConsumerFull_rwLen_lt_2_27
      spatialAndMeso_nnfLen_le (by decide)
  exact certAndClosedE11_rwLen_lt_lt _ _ _ _
    E8BareSquareTo03b32cc9BankContractRW.certE8To03b32cc9ContractFull_rwLen_lt_2pow25
    hSM e11Route3ClosedNumericTripleForm_nnfLen_le (by decide)

theorem certE11Route3ClosedNumericTripleBundle_rwLen_lt_2_30 :
    rwLen certE11Route3ClosedNumericTripleBundle.1 < 2 ^ 30 :=
  Nat.lt_trans certE11Route3ClosedNumericTripleBundle_rwLen_lt_2_28 (by decide)

theorem certE11Route3ClosedNumericTripleBundle_rwLen_lt_tower_5 :
    rwLen certE11Route3ClosedNumericTripleBundle.1 < tower 5 :=
  Nat.lt_trans certE11Route3ClosedNumericTripleBundle_rwLen_lt_2_30 pow2_30_lt_tower_5

theorem certE11Route3ClosedNumericTripleBundle_sound (env : Env) :
    holdsNNF env e11Route3ClosedNumericTripleForm := by
  have h := rwProof_sound_sequent certE11Route3ClosedNumericTripleBundle.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-! ### Part 2B: 3-Module Shared-Ring E11 Route-2 Triple (`E8 Bare` + `Route2 Chain` + `GeoSound 549`) -/

/-- Conjunction of the 3 shared-ring E11 Route-2 modules:
    4. `E8BareSquareAndPureSideACA0RW.e8BareSquareAndPureSideFullForm`,
    5. `E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm`,
    6. `E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm`. -/
def e11Route2SharedRingTripleForm : NNFForm :=
  .and E8BareSquareAndPureSideACA0RW.e8BareSquareAndPureSideFullForm
    (.and E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm
      E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm)

private theorem route2AndGeo549_noShadowing :
    noShadowingNNF [] []
      (.and E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm
        E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm) = true := by
  simp only [noShadowingNNF, Bool.and_eq_true]
  exact ⟨E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm_noShadowing,
         E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm_noShadowing⟩

theorem e11Route2SharedRingTripleForm_noShadowing :
    noShadowingNNF [] [] e11Route2SharedRingTripleForm = true := by
  simp only [e11Route2SharedRingTripleForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨E8BareSquareAndPureSideACA0RW.e8BareSquareAndPureSideFullForm_noShadowing,
         E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm_noShadowing,
         E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm_noShadowing⟩

private theorem route2AndGeo549_nnfLen_le :
    nnfLen (.and E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm
      E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm) ≤ 3200 := by
  have h1 : nnfLen E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm ≤ 1400 := by decide
  have h2 : nnfLen E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm ≤ 1750 := by decide
  change 1 + nnfLen _ + nnfLen _ ≤ 3200
  omega

theorem e11Route2SharedRingTripleForm_nnfLen_le :
    nnfLen e11Route2SharedRingTripleForm ≤ 4400 := by
  have h1 : nnfLen E8BareSquareAndPureSideACA0RW.e8BareSquareAndPureSideFullForm ≤ 1100 := by decide
  have h2 := route2AndGeo549_nnfLen_le
  change 1 + nnfLen _ + nnfLen (.and _ _) ≤ 4400
  omega

private theorem e11Route2SharedRingTripleForm_and_nnfLen_le :
    nnfLen (.and E8BareSquareAndPureSideACA0RW.e8BareSquareAndPureSideFullForm
      (.and E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm
        E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm)) ≤ 4400 :=
  e11Route2SharedRingTripleForm_nnfLen_le

/-- Closed `CertRW` conjoining `certE11Route2LimitingChainFull` and `certE11GeoSoundRank549Full`. -/
def certE11Route2AndGeo549Pair :
    CertRW [.and E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm
      E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm] :=
  certAndClosedE11
    E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm_noShadowing
    E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm_noShadowing
    E11Route2LimitingColouringChainRW.certE11Route2LimitingChainFull
    E11GeoSoundRank549ToAdjacentRW.certE11GeoSoundRank549Full

/-- Closed `CertRW` conjoining the 3 shared-ring E11 Route-2 modules (`E8 Bare`, `Route2`, `GeoSound 549`). -/
def certE11Route2SharedRingTripleBundle :
    CertRW [.and E8BareSquareAndPureSideACA0RW.e8BareSquareAndPureSideFullForm
      (.and E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm
        E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm)] :=
  certAndClosedE11
    E8BareSquareAndPureSideACA0RW.e8BareSquareAndPureSideFullForm_noShadowing
    route2AndGeo549_noShadowing
    E8BareSquareAndPureSideACA0RW.certE8BareSquareAndPureSideFull
    certE11Route2AndGeo549Pair

private theorem nat_e11_triple_decomp_combine
    {L L2 nF n2 a b c x y z K K3 : Nat}
    (hEq : L = 12 + 2 * nF + a + L2)
    (hEq2 : L2 = 12 + 2 * n2 + b + c)
    (hnF : nF ≤ 4400) (hn2 : n2 ≤ 3200)
    (ha : a < x + K) (hb : b < y + K) (hc : c < z + K)
    (hK : K + K + K = K3) :
    L < x + y + z + K3 + 20000 := by omega

/-- Exact 27-term `InRing` algebraic `rwLen` decomposition for `certE11Route2SharedRingTripleBundle`
    (keeping `rwLen` sums explicit with zero 0-ary `rwLen` wrappers!). -/
theorem certE11Route2SharedRingTripleBundle_rwLen_decomp_27 :
    rwLen certE11Route2SharedRingTripleBundle.1 <
      (rwLen E8BareSquareAndPureSideACA0RW.certE8OutsiderSumUniqueInRing.1 +
       rwLen E8BareSquareAndPureSideACA0RW.certE8BareSquareDiagTableInRing.1 +
       rwLen E8BareSquareAndPureSideACA0RW.certE8PentagonHalfTurnInRing.1 +
       rwLen E8BareSquareAndPureSideACA0RW.certE8CycleLengthDichotomyInRing.1 +
       rwLen E8BareSquareAndPureSideACA0RW.certE11PureSideOuterSqInRing.1 +
       rwLen E8BareSquareAndPureSideACA0RW.certD4MeshDivTransInRing.1 +
       rwLen E8BareSquareAndPureSideACA0RW.certD4MeshPosStepInRing.1 +
       rwLen E8BareSquareAndPureSideACA0RW.certD4FiniteObstructionHorizonInRing.1 +
       rwLen E8BareSquareAndPureSideACA0RW.certD4ModulusPrefixStepInRing.1) +
      (rwLen E11Route2LimitingColouringChainRW.certE11SpatialFourStepEqInRing.1 +
       rwLen E11Route2LimitingColouringChainRW.certE11Route2ZeroDefectInRing.1 +
       rwLen E11Route2LimitingColouringChainRW.certE11SamePathBoxMarginInRing.1 +
       rwLen E11Route2LimitingColouringChainRW.certE11SamePathChargeHeadroomInRing.1 +
       rwLen E11Route2LimitingColouringChainRW.certE8GapRotationThirdSpanInRing.1 +
       rwLen E11Route2LimitingColouringChainRW.certD4ScheduleMeshMonoInRing.1 +
       rwLen E11Route2LimitingColouringChainRW.certD4BaseTapeRadixStepInRing.1 +
       rwLen E11Route2LimitingColouringChainRW.certD4LeAntisymInRing.1 +
       rwLen E11Route2LimitingColouringChainRW.certD4CofinalShiftPosInRing.1) +
      (rwLen E11GeoSoundRank549ToAdjacentRW.certPairInjInRing.1 +
       rwLen E11GeoSoundRank549ToAdjacentRW.certRank549Ne414InRing.1 +
       rwLen E11GeoSoundRank549ToAdjacentRW.certAdjacentDvdChainInRing.1 +
       rwLen E11GeoSoundRank549ToAdjacentRW.certAdjacentUnitCircleScaleInRing.1 +
       rwLen E11GeoSoundRank549ToAdjacentRW.certAdjacentCapAndGridSideInRing.1 +
       rwLen E11GeoSoundRank549ToAdjacentRW.certF503MulOneFactorInRing.1 +
       rwLen E11GeoSoundRank549ToAdjacentRW.certBankInclusion704To706And799InRing.1 +
       rwLen E11GeoSoundRank549ToAdjacentRW.certBankUnion799ArithmeticInRing.1 +
       rwLen E11GeoSoundRank549ToAdjacentRW.certCutChainBudgetMonoInRing.1) +
      3 * 2 ^ 24 + 20000 :=
  nat_e11_triple_decomp_combine
    (certAndClosedE11_rwLen
      E8BareSquareAndPureSideACA0RW.e8BareSquareAndPureSideFullForm_noShadowing
      route2AndGeo549_noShadowing
      E8BareSquareAndPureSideACA0RW.certE8BareSquareAndPureSideFull
      certE11Route2AndGeo549Pair)
    (certAndClosedE11_rwLen
      E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm_noShadowing
      E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm_noShadowing
      E11Route2LimitingColouringChainRW.certE11Route2LimitingChainFull
      E11GeoSoundRank549ToAdjacentRW.certE11GeoSoundRank549Full)
    e11Route2SharedRingTripleForm_and_nnfLen_le
    route2AndGeo549_nnfLen_le
    E8BareSquareAndPureSideACA0RW.certE8BareSquareAndPureSideFull_rwLen_decomp
    E11Route2LimitingColouringChainRW.certE11Route2LimitingChainFull_rwLen_decomp
    E11GeoSoundRank549ToAdjacentRW.certE11GeoSoundRank549Full_rwLen_decomp
    (show 2 ^ 24 + 2 ^ 24 + 2 ^ 24 = 3 * 2 ^ 24 by decide)

/-! ### Part 2C: Unified 6-Module E11 Route-2 / Route-III Master Certificate (`certE11Route2And3MasterBundle`) -/

/-- **UNIFIED 6-MODULE E11 ROUTE-2 / ROUTE-III MASTER FORMULA (`e11Route2And3MasterBundleForm`):**
    Conjoins ALL 6 newly landed E11 Route-2/III master certificates:
    1. `E8BareSquareTo03b32cc9BankContractRW.e8To03b32cc9ContractFullForm`,
    2. `CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm`,
    3. `E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm`,
    4. `E8BareSquareAndPureSideACA0RW.e8BareSquareAndPureSideFullForm`,
    5. `E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm`,
    6. `E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm`. -/
def e11Route2And3MasterBundleForm : NNFForm :=
  .and e11Route3ClosedNumericTripleForm e11Route2SharedRingTripleForm

theorem e11Route2And3MasterBundleForm_noShadowing :
    noShadowingNNF [] [] e11Route2And3MasterBundleForm = true := by
  simp only [e11Route2And3MasterBundleForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨e11Route3ClosedNumericTripleForm_noShadowing, e11Route2SharedRingTripleForm_noShadowing⟩

theorem e11Route2And3MasterBundleForm_nnfLen_le :
    nnfLen e11Route2And3MasterBundleForm ≤ 25000 := by
  have h1 := e11Route3ClosedNumericTripleForm_nnfLen_le
  have h2 := e11Route2SharedRingTripleForm_nnfLen_le
  change 1 + nnfLen _ + nnfLen _ ≤ 25000
  omega

/-- **UNIFIED 6-MODULE E11 ROUTE-2 / ROUTE-III MASTER `CertRW` BUNDLE (`certE11Route2And3MasterBundle`):**
    Single closed, `checkDomain`-certified, zero-shadowing `TargetCalculus.RWProof`
    unifying all 6 E11 Route-2/III master consumer certificates. -/
def certE11Route2And3MasterBundle : CertRW [e11Route2And3MasterBundleForm] :=
  certAndClosedE11
    e11Route3ClosedNumericTripleForm_noShadowing
    e11Route2SharedRingTripleForm_noShadowing
    certE11Route3ClosedNumericTripleBundle
    certE11Route2SharedRingTripleBundle

theorem certE11Route2And3MasterBundle_checkDomain :
    checkDomain certE11Route2And3MasterBundle.1 :=
  certE11Route2And3MasterBundle.2

/-- Standard-model soundness of `certE11Route2And3MasterBundle` in `(ℕ, 𝒫(ℕ))`. -/
theorem certE11Route2And3MasterBundle_sound (env : Env) :
    holdsNNF env e11Route2And3MasterBundleForm := by
  have h := rwProof_sound_sequent certE11Route2And3MasterBundle.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- Simultaneous extraction of ALL 6 E11 Route-2/III master formulas directly from the single
    kernel-verified proof term `certE11Route2And3MasterBundle`. -/
theorem certE11Route2And3MasterBundle_extract_all (env : Env) :
    holdsNNF env E8BareSquareTo03b32cc9BankContractRW.e8To03b32cc9ContractFullForm ∧
    holdsNNF env CompiledE11SpatialMatchingPiecesRW.compiledE11SpatialMatchingPiecesForm ∧
    holdsNNF env E11MesoscopicWidthConsumerRW.e11MesoscopicConsumerFullForm ∧
    holdsNNF env E8BareSquareAndPureSideACA0RW.e8BareSquareAndPureSideFullForm ∧
    holdsNNF env E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm ∧
    holdsNNF env E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm := by
  have ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩⟩ := certE11Route2And3MasterBundle_sound env
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem nat_master_e11_combine
    {L Ltri Lpair nF nTri nPair t3 e8 r2 g549 : Nat}
    (hEq : L = 12 + 2 * nF + t3 + Ltri)
    (hTri : Ltri = 12 + 2 * nTri + e8 + Lpair)
    (hPair : Lpair = 12 + 2 * nPair + r2 + g549)
    (ht3 : t3 < 2 ^ 28) (hnF : nF ≤ 25000) (hnTri : nTri ≤ 4400) (hnPair : nPair ≤ 3200) :
    L < 2 ^ 28 + 70000 + e8 + r2 + g549 := by omega

/-- Exact unconditional algebraic `rwLen` decomposition for the 6-module E11 master bundle
    `certE11Route2And3MasterBundle` (zero `by decide` on proof terms!). -/
theorem certE11Route2And3MasterBundle_rwLen_decomp :
    rwLen certE11Route2And3MasterBundle.1 <
      2 ^ 28 + 70000 +
      rwLen E8BareSquareAndPureSideACA0RW.certE8BareSquareAndPureSideFull.1 +
      rwLen E11Route2LimitingColouringChainRW.certE11Route2LimitingChainFull.1 +
      rwLen E11GeoSoundRank549ToAdjacentRW.certE11GeoSoundRank549Full.1 :=
  nat_master_e11_combine
    (certAndClosedE11_rwLen
      e11Route3ClosedNumericTripleForm_noShadowing
      e11Route2SharedRingTripleForm_noShadowing
      certE11Route3ClosedNumericTripleBundle
      certE11Route2SharedRingTripleBundle)
    (certAndClosedE11_rwLen
      E8BareSquareAndPureSideACA0RW.e8BareSquareAndPureSideFullForm_noShadowing
      route2AndGeo549_noShadowing
      E8BareSquareAndPureSideACA0RW.certE8BareSquareAndPureSideFull
      certE11Route2AndGeo549Pair)
    (certAndClosedE11_rwLen
      E11Route2LimitingColouringChainRW.e11Route2LimitingChainFullForm_noShadowing
      E11GeoSoundRank549ToAdjacentRW.e11GeoSoundRank549FullForm_noShadowing
      E11Route2LimitingColouringChainRW.certE11Route2LimitingChainFull
      E11GeoSoundRank549ToAdjacentRW.certE11GeoSoundRank549Full)
    certE11Route3ClosedNumericTripleBundle_rwLen_lt_2_28
    e11Route2And3MasterBundleForm_nnfLen_le
    e11Route2SharedRingTripleForm_and_nnfLen_le
    route2AndGeo549_nnfLen_le

/-- Concrete **`< 2 ^ 30 << tower 5 << tower 900 < tower 1000`** ceiling for the full
    6-module E11 Route-2/III master bundle under generous `< 2 ^ 27` caps on the 3
    shared-ring modules (live verified values: `E8 Bare = 2,049,983 < 2^21`,
    `Route2 = 3,471,948 < 2^22`, `GeoSound 549 = 11,197,836 < 2^24`; combined 6-module
    live total `≈ 60.63M << 2^26 << 2^30`). -/
theorem certE11Route2And3MasterBundle_rwLen_lt_2_30_of_caps
    (hE8 : rwLen E8BareSquareAndPureSideACA0RW.certE8BareSquareAndPureSideFull.1 < 2 ^ 27)
    (hR2 : rwLen E11Route2LimitingColouringChainRW.certE11Route2LimitingChainFull.1 < 2 ^ 27)
    (hG5 : rwLen E11GeoSoundRank549ToAdjacentRW.certE11GeoSoundRank549Full.1 < 2 ^ 27) :
    rwLen certE11Route2And3MasterBundle.1 < 2 ^ 30 ∧
    rwLen certE11Route2And3MasterBundle.1 < tower 5 ∧
    rwLen certE11Route2And3MasterBundle.1 < tower 900 ∧
    rwLen certE11Route2And3MasterBundle.1 < tower 1000 := by
  have hD := certE11Route2And3MasterBundle_rwLen_decomp
  have hlt30 : rwLen certE11Route2And3MasterBundle.1 < 2 ^ 30 := by
    have hp : 2 ^ 27 = 134217728 ∧ 2 ^ 28 = 268435456 ∧ 2 ^ 30 = 1073741824 := by decide
    omega
  exact ⟨hlt30,
         Nat.lt_trans hlt30 pow2_30_lt_tower_5,
         Nat.lt_trans hlt30 pow2_30_lt_tower_900,
         Nat.lt_trans hlt30 pow2_30_lt_tower_1000⟩

/-! ## Part 3: Joint R1 + R2 + K2 (`< 2^161`) + E11 Route-2/III Total Budget (`< 2^765 << tower 5 << tower 900 < tower 1000`) -/

private theorem nat_sum9_lt_4mul {a1 a2 a3 a4 a5 a6 a7 a8 a9 M B : Nat}
    (h1 : a1 < M) (h2 : a2 < M) (h3 : a3 < M) (h4 : a4 < M) (h5 : a5 < M)
    (h6 : a6 < M) (h7 : a7 ≤ M) (h8 : a8 ≤ M) (h9 : a9 ≤ B)
    (h8M : 8 * M < B) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 < 4 * B := by
  omega

/-- Pure `Nat` arithmetic ceiling helper for the joint R1 + R2 + K2 + E11 Route-2/III total budget. -/
theorem sum_joint_r1_r2_k2_e11_lt_pow765
    {p16 k2 lib r2b e11b flatW14 c600 c2df c713 : Nat}
    (hp16 : p16 < 2 ^ 164)
    (hk2 : k2 < 2 ^ 161)
    (hlib : lib < 2 ^ 36)
    (hr2b : r2b < 2 ^ 32)
    (he11b : e11b < 2 ^ 30)
    (hflatW14 : flatW14 < 2 ^ 36)
    (hc600 : c600 ≤ 2 ^ 675)
    (hc2df : c2df ≤ 2 ^ 672)
    (hc713 : c713 ≤ 2 ^ 763) :
    p16 + k2 + lib + r2b + e11b + flatW14 + c600 + c2df + c713 < 2 ^ 765 := by
  have h164 : p16 < 2 ^ 675 :=
    Nat.lt_trans hp16 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 164 < 675))
  have h161 : k2 < 2 ^ 675 :=
    Nat.lt_trans hk2 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 161 < 675))
  have h36 : lib < 2 ^ 675 :=
    Nat.lt_trans hlib (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 36 < 675))
  have h32 : r2b < 2 ^ 675 :=
    Nat.lt_trans hr2b (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 32 < 675))
  have h30 : e11b < 2 ^ 675 :=
    Nat.lt_trans he11b (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 30 < 675))
  have hW14 : flatW14 < 2 ^ 675 :=
    Nat.lt_trans hflatW14 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 36 < 675))
  have h672 : c2df ≤ 2 ^ 675 :=
    Nat.le_trans hc2df (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 672 ≤ 675))
  have h8x675 : 8 * 2 ^ 675 < 2 ^ 763 := by
    have h8 : 8 * 2 ^ 675 = 2 ^ 678 := by
      rw [show (8 : Nat) = 2 ^ 3 from rfl, ← Nat.pow_add]
    rw [h8]
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 678 < 763)
  have h4eq : 4 * 2 ^ 763 = 2 ^ 765 := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
  exact h4eq ▸ nat_sum9_lt_4mul h164 h161 h36 h32 h30 hW14 hc600 h672 hc713 h8x675

/-- **Unconditional Joint R1 + R2 + K2 + E11 Route-2/III Total Budget Theorem (`< 2^765 << tower 5 << tower 900 < tower 1000`):**
    Simultaneously sums EVERY verified track & cut-chain budget across the entire closure architecture:
    1. `R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal` (`< 2 ^ 164`),
    2. `CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound` (`< 2 ^ 161`, `63,358`-row K2),
    3. `rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1` (`< 2 ^ 36`),
    4. `rwLen R2SemanticClosureMasterBundleRW.certR2ClosedNumericQuadBundle.1` (`< 2 ^ 32`),
    5. `rwLen certE11Route3ClosedNumericTripleBundle.1` (`< 2 ^ 30`),
    6. `rwLen (D4GeometryFullW1ToW4InstantiatedRW.certD4FullW1ToW4OnFlat789 B).1` (`< 2 ^ 36`, flat-`789` W1–W4),
    7. `600b9b9e` cut budget (`2 ^ 675`),
    8. `2dfb5fe8` finite-horizon cut budget (`2 ^ 672`),
    9. `71308ec2` R1 / cut-chain budget (`2 ^ 763`),
    proving the ENTIRE grand sum stays strictly **`< 2 ^ 765 < tower 5 < tower 900 < tower 1000`**! -/
theorem joint_r1_r2_k2_e11_total_budget_lt_pow765
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hB : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
      CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound +
      rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1 +
      rwLen R2SemanticClosureMasterBundleRW.certR2ClosedNumericQuadBundle.1 +
      rwLen certE11Route3ClosedNumericTripleBundle.1 +
      rwLen (D4GeometryFullW1ToW4InstantiatedRW.certD4FullW1ToW4OnFlat789 B).1 +
      2 ^ 675 + 2 ^ 672 + 2 ^ 763 < 2 ^ 765 :=
  sum_joint_r1_r2_k2_e11_lt_pow765
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal_lt_pow164
    CompiledR2C5TwoStepAndK2ClosedRW.k2_closed_receipt_bounds.2.2.2.2.1
    R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle_rwLen_lt_2_36
    R2SemanticClosureMasterBundleRW.certR2ClosedNumericQuadBundle_rwLen_lt_2_32
    certE11Route3ClosedNumericTripleBundle_rwLen_lt_2_30
    (D4GeometryFullW1ToW4InstantiatedRW.certD4FullW1ToW4OnFlat789_rwLen_lt_2_36 B hB)
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

theorem joint_r1_r2_k2_e11_total_budget_lt_tower_5
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hB : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
      CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound +
      rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1 +
      rwLen R2SemanticClosureMasterBundleRW.certR2ClosedNumericQuadBundle.1 +
      rwLen certE11Route3ClosedNumericTripleBundle.1 +
      rwLen (D4GeometryFullW1ToW4InstantiatedRW.certD4FullW1ToW4OnFlat789 B).1 +
      2 ^ 675 + 2 ^ 672 + 2 ^ 763 < tower 5 :=
  Nat.lt_trans (joint_r1_r2_k2_e11_total_budget_lt_pow765 B hB) pow2_765_lt_tower_5

theorem joint_r1_r2_k2_e11_total_budget_lt_tower_900
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hB : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
      CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound +
      rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1 +
      rwLen R2SemanticClosureMasterBundleRW.certR2ClosedNumericQuadBundle.1 +
      rwLen certE11Route3ClosedNumericTripleBundle.1 +
      rwLen (D4GeometryFullW1ToW4InstantiatedRW.certD4FullW1ToW4OnFlat789 B).1 +
      2 ^ 675 + 2 ^ 672 + 2 ^ 763 < tower 900 :=
  Nat.lt_trans (joint_r1_r2_k2_e11_total_budget_lt_pow765 B hB) pow2_765_lt_tower_900

theorem joint_r1_r2_k2_e11_total_budget_lt_tower_1000
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hB : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
      CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound +
      rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1 +
      rwLen R2SemanticClosureMasterBundleRW.certR2ClosedNumericQuadBundle.1 +
      rwLen certE11Route3ClosedNumericTripleBundle.1 +
      rwLen (D4GeometryFullW1ToW4InstantiatedRW.certD4FullW1ToW4OnFlat789 B).1 +
      2 ^ 675 + 2 ^ 672 + 2 ^ 763 < tower 1000 :=
  Nat.lt_trans (joint_r1_r2_k2_e11_total_budget_lt_pow765 B hB) pow2_765_lt_tower_1000

/-- Full 7-module R2 + 6-module E11 Route-2/III + K2 + flat-`789` W1–W4 + cut-chain total
    budget theorem (`< 2^765 << tower 5 << tower 900 < tower 1000`) under the live-verified caps. -/
theorem joint_full_13mod_r2_e11_k2_total_budget_lt_tower_900
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hB : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000)
    (hC5 : rwLen CompiledR2C5TwoStepAndK2ClosedRW.certR2C5TwoStepAndK2ClosedFull.1 < 2 ^ 29)
    (hC8 : rwLen CompiledR2C8OriginalSuccessorAndJoinedGenRW.certR2C8OriginalSuccessorAndJoinedGenFull.1 < 2 ^ 29)
    (hC1 : rwLen CompiledR2C1OriginalRotationCoverRW.certR2C1OriginalRotationCoverFull.1 < 2 ^ 29)
    (hE8 : rwLen E8BareSquareAndPureSideACA0RW.certE8BareSquareAndPureSideFull.1 < 2 ^ 27)
    (hR2 : rwLen E11Route2LimitingColouringChainRW.certE11Route2LimitingChainFull.1 < 2 ^ 27)
    (hG5 : rwLen E11GeoSoundRank549ToAdjacentRW.certE11GeoSoundRank549Full.1 < 2 ^ 27) :
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
      CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound +
      rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1 +
      rwLen R2SemanticClosureMasterBundleRW.certR2SemanticClosureMasterBundle.1 +
      rwLen certE11Route2And3MasterBundle.1 +
      rwLen (D4GeometryFullW1ToW4InstantiatedRW.certD4FullW1ToW4OnFlat789 B).1 +
      2 ^ 675 + 2 ^ 672 + 2 ^ 763 < tower 900 :=
  Nat.lt_trans
    (sum_joint_r1_r2_k2_e11_lt_pow765
      R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal_lt_pow164
      CompiledR2C5TwoStepAndK2ClosedRW.k2_closed_receipt_bounds.2.2.2.2.1
      R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle_rwLen_lt_2_36
      (R2SemanticClosureMasterBundleRW.certR2SemanticClosureMasterBundle_rwLen_lt_2_32_of_caps hC5 hC8 hC1).1
      (certE11Route2And3MasterBundle_rwLen_lt_2_30_of_caps hE8 hR2 hG5).1
      (D4GeometryFullW1ToW4InstantiatedRW.certD4FullW1ToW4OnFlat789_rwLen_lt_2_36 B hB)
      (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
    pow2_765_lt_tower_900

/-! ## Part 4: Strictly Conditional `JointR2AndE1103b32cc9GateDPlugIn` & Non-Overclaim Separation (Gate D & Stage 2 = OPEN) -/

/-- Overclaiming transfer formula `∀ w, w ∈ X_e11Bundle → w ∈ X_gateD`. -/
def e11BundleImpliesGateDNNF (wVar X_e11Bundle X_gateD : Nat) : NNFForm :=
  .all wVar (.or (.nmem (.var wVar) X_e11Bundle) (.mem (.var wVar) X_gateD))

theorem e11BundleImpliesGateDNNF_noShadowing (wVar X_e11Bundle X_gateD : Nat) :
    noShadowingNNF [] [] (e11BundleImpliesGateDNNF wVar X_e11Bundle X_gateD) = true := rfl

/-- **Target-Calculus Non-Overclaim Impossibility (`no_rwProof_e11_route23_bundle_implies_closed_gate_d`):**
    Whenever `X_e11Bundle ≠ X_gateD`, NO `TargetCalculus.RWProof` derives
    `⊢ ∀ w, w ∈ X_e11Bundle → w ∈ X_gateD`, formally enforcing that this compiled
    6-module E11 Route-2/III master `CertRW` bundle does NOT silently discharge the open
    bank-guarded `03b32cc9` / `7c8e7c1d` denial, Stage 2, or Gate D! -/
theorem no_rwProof_e11_route23_bundle_implies_closed_gate_d
    (wVar X_e11Bundle X_gateD : Nat) (hNe : X_e11Bundle ≠ X_gateD) :
    ¬ Nonempty (RWProof [e11BundleImpliesGateDNNF wVar X_e11Bundle X_gateD]) := by
  rintro ⟨pf⟩
  let env : Env := (fun _ => 0, fun S _ => S = X_e11Bundle)
  have hs := rwProof_sound_sequent pf env
  rcases hs with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  have h0 := hev 0
  simp only [holdsNNF, env] at h0
  rcases h0 with hnot | heq
  · exact hnot rfl
  · exact hNe heq.symm

/-- **Strictly Conditional Joint R2 + E11 Route-III (`03b32cc9`) Gate D Plug-In (`JointR2AndE1103b32cc9GateDPlugIn`):**
    Pairs BOTH unassumed open interfaces:
    1. `r2Interface : R2SemanticClosureMasterBundleRW.R2ClosedTargetInterface B6_law`
       (closed Track R2 `RWProof` with `rwLen ≤ tower 990`), AND
    2. `routeIIIContract : E8BareSquareTo03b32cc9BankContractRW.RouteIIIGuarded03b32cc9Contract`
       (bank-guarded `03b32cc9`/`7c8e7c1d` Route-III denial + cut splice to `ClosedExistsUIWitness`).
    No inhabitant of `JointR2AndE1103b32cc9GateDPlugIn` is assumed or claimed in this module;
    Gate D and Stage 2 remain strictly `OPEN`. -/
structure JointR2AndE1103b32cc9GateDPlugIn (B6_law : Form) : Type where
  r2Interface : R2SemanticClosureMasterBundleRW.R2ClosedTargetInterface B6_law
  routeIIIContract : E8BareSquareTo03b32cc9BankContractRW.RouteIIIGuarded03b32cc9Contract

/-- **Strictly Conditional Route-III Cut-Splice Plug-In into `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`:**
    Consumes `JointR2AndE1103b32cc9GateDPlugIn` via its Route-III contract splice (`Gate D = OPEN`). -/
theorem jointR2AndE1103b32cc9GateDPlugIn_to_gate_d
    {B6_law : Form}
    (plug : JointR2AndE1103b32cc9GateDPlugIn B6_law) :
    FinalAssemblyCutDAGHarness.ClosedExistsUIWitness :=
  plug.routeIIIContract.cutToExistsUI plug.routeIIIContract.guardedDenialOpen

/-- **Strictly Conditional Three-Track Splice Plug-In from `JointR2AndE1103b32cc9GateDPlugIn`:**
    Alternative plug-in consuming `plug.r2Interface` together with explicit closed R1 and E11
    `TargetCalculus.RWProof`s (`rwLen ≤ tower 990`) via `FinalAssemblyCutDAGHarness.assemble_from_three_track_rwProofs`. -/
theorem jointR2AndE1103b32cc9GateDPlugIn_three_track_to_gate_d
    {G_raw B6_law : Form}
    (plug : JointR2AndE1103b32cc9GateDPlugIn B6_law)
    (pR1 : RWProof [nnf (.imp G_raw exists_u_I_form) .pos])
    (hDomR1 : checkDomain pR1)
    (hLenR1 : rwLen pR1 ≤ ProtocolC.FriedmanBridge.tower 990)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos])
    (hDomE11 : checkDomain pE11)
    (hLenE11 : rwLen pE11 ≤ ProtocolC.FriedmanBridge.tower 990) :
    FinalAssemblyCutDAGHarness.ClosedExistsUIWitness :=
  R2SemanticClosureMasterBundleRW.r2ClosedTargetInterface_to_gate_d_conditional
    plug.r2Interface pR1 hDomR1 hLenR1 pE11 hDomE11 hLenE11

/-- **Master E11 Route-2 / Route-III Readiness Theorem (`all_e11_route2_and_3_master_bundle_certified`):**
    Single kernel-checked summary confirming:
    1. Honest status (`gateDStatus = "OPEN"`, `stage2Status = "OPEN"`, `6` E11 modules),
    2. Unconditional 3-module closed-numeric Route-III bundle (`checkDomain`, `noShadowingNNF`, `rwLen < 2^30 < tower 5`, `holdsNNF`),
    3. Unconditional 6-module full E11 Route-2/III bundle (`checkDomain`, `noShadowingNNF`, `holdsNNF`, exact algebraic `rwLen` decomposition),
    4. Joint R1 + R2 + K2 + E11 Route-2/III total budget `< 2^765 << tower 5 << tower 900 < tower 1000`,
    5. Formal non-overclaim impossibility separating this bundle from closed Gate D,
    6. Strictly conditional `JointR2AndE1103b32cc9GateDPlugIn → ClosedExistsUIWitness`. -/
theorem all_e11_route2_and_3_master_bundle_certified
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hB : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000)
    (env : Env) :
    (currentE11Route2And3Status.gateDStatus = "OPEN" ∧
     currentE11Route2And3Status.stage2Status = "OPEN" ∧
     currentE11Route2And3Status.bundledE11ModuleCount = 6) ∧
    (checkDomain certE11Route3ClosedNumericTripleBundle.1 ∧
     noShadowingNNF [] [] e11Route3ClosedNumericTripleForm = true ∧
     rwLen certE11Route3ClosedNumericTripleBundle.1 < 2 ^ 30 ∧
     rwLen certE11Route3ClosedNumericTripleBundle.1 < tower 5 ∧
     holdsNNF env e11Route3ClosedNumericTripleForm) ∧
    (checkDomain certE11Route2And3MasterBundle.1 ∧
     noShadowingNNF [] [] e11Route2And3MasterBundleForm = true ∧
     rwLen certE11Route2And3MasterBundle.1 <
       2 ^ 28 + 70000 +
       rwLen E8BareSquareAndPureSideACA0RW.certE8BareSquareAndPureSideFull.1 +
       rwLen E11Route2LimitingColouringChainRW.certE11Route2LimitingChainFull.1 +
       rwLen E11GeoSoundRank549ToAdjacentRW.certE11GeoSoundRank549Full.1 ∧
     holdsNNF env e11Route2And3MasterBundleForm) ∧
    (R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
       CompiledR2C5TwoStepAndK2ClosedRW.k2FinalTargetSymbolBound +
       rwLen R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle.1 +
       rwLen R2SemanticClosureMasterBundleRW.certR2ClosedNumericQuadBundle.1 +
       rwLen certE11Route3ClosedNumericTripleBundle.1 +
       rwLen (D4GeometryFullW1ToW4InstantiatedRW.certD4FullW1ToW4OnFlat789 B).1 +
       2 ^ 675 + 2 ^ 672 + 2 ^ 763 < 2 ^ 765 ∧
     2 ^ 765 < tower 5 ∧
     2 ^ 765 < tower 900 ∧
     2 ^ 765 < tower 1000) ∧
    (¬ Nonempty (RWProof [e11BundleImpliesGateDNNF 0 801 802])) ∧
    (∀ {B6_law : Form},
      JointR2AndE1103b32cc9GateDPlugIn B6_law →
      FinalAssemblyCutDAGHarness.ClosedExistsUIWitness) :=
  ⟨⟨currentE11Route2And3Status_honest_open.1,
    currentE11Route2And3Status_honest_open.2.1,
    currentE11Route2And3Status_honest_open.2.2.1⟩,
   ⟨certE11Route3ClosedNumericTripleBundle_checkDomain,
    e11Route3ClosedNumericTripleForm_noShadowing,
    certE11Route3ClosedNumericTripleBundle_rwLen_lt_2_30,
    certE11Route3ClosedNumericTripleBundle_rwLen_lt_tower_5,
    certE11Route3ClosedNumericTripleBundle_sound env⟩,
   ⟨certE11Route2And3MasterBundle_checkDomain,
    e11Route2And3MasterBundleForm_noShadowing,
    certE11Route2And3MasterBundle_rwLen_decomp,
    certE11Route2And3MasterBundle_sound env⟩,
   ⟨joint_r1_r2_k2_e11_total_budget_lt_pow765 B hB,
    pow2_765_lt_tower_5,
    pow2_765_lt_tower_900,
    pow2_765_lt_tower_1000⟩,
   no_rwProof_e11_route23_bundle_implies_closed_gate_d 0 801 802 (by decide),
   fun plug => jointR2AndE1103b32cc9GateDPlugIn_to_gate_d plug⟩

end ProtocolC.E11Route2And3MasterBundleRW
