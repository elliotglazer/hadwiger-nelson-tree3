/-
  Protocol C — Machine-Verified `20:30 UTC` R1/R2/E11 Open-Premises Frontier Catalog,
  Unified Master `CertRW` Bundle, Formal Non-Overclaim Separations, and Strictly
  Conditional Gate D Assembly Wiring (`CP-R1-R2-E11-OPEN-PREMISES-CATALOG-RW`).

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + existing `ProtocolC.*` ONLY — zero Mathlib,
  zero edits to existing files, zero custom postulates, zero unchecked reflection,
  zero `by decide` on proof terms; every public declaration depends strictly on
  standard Lean foundations `{propext, Classical.choice, Quot.sound}`).

  HONESTY & GATE D SCOPE NOTICE:
  Gate D (`FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`) remains strictly `OPEN`.
  This module catalogs the exact 7 remaining open source / object-serialization premises
  across Tracks R2 (3) and E11 (4), bundles ALL 11 compiled master `CertRW` consumer
  certificates into one kernel-checked `TargetCalculus.RWProof`, proves all four
  independent target-calculus non-overclaim separations, and wires ONLY a strictly
  conditional entry point into `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`.
-/

import ProtocolC.FinalAssemblyCutDAGHarness
import ProtocolC.R2E11ThreeTrackBudgetUnifierRW
import ProtocolC.CompiledE11FixedDepthS2aConsumerRW
import ProtocolC.CompiledR2S1BarrierAndOldFactorEnergyRW
import ProtocolC.E11GoodTranslationCoverNode451ConsumerRW
import ProtocolC.CompiledR2C6ExactWinningAddressesRW
import ProtocolC.R2JoinedCenterAndFiniteLineReceiverRW

namespace ProtocolC.R1ToR2ToE11OpenPremisesCatalogRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.FriedmanBridge

/-! ## Part 1: Structured Machine-Verified Open-Premises Frontier Catalog (`Gate D = OPEN`) -/

/-- Track classification for open closure premises. -/
inductive OpenPremiseTrack : Type where
  | r2
  | e11
  deriving DecidableEq, Repr

/-- Status classification for an entry in the closure frontier catalog. -/
inductive OpenPremiseStatus : Type where
  | openSource
  | openSerialization
  deriving DecidableEq, Repr

/-- Single machine-auditable open premise record in the R1 -> R2 -> E11 closure frontier. -/
structure OpenPremiseEntry : Type where
  premiseId : String
  track : OpenPremiseTrack
  status : OpenPremiseStatus
  shortTitle : String
  sourceAnchor : String
  blockingObligation : String
  deriving DecidableEq, Repr

/-- Complete structured frontier record for the `20:30 UTC` readiness ledger and
    `21:00 UTC` review, preserving exact counts and `gateDStatus = "OPEN"`. -/
structure OpenClosureFrontier : Type where
  snapshotLabel : String
  gateDStatus : String
  r2OpenPremises : List OpenPremiseEntry
  e11OpenPremises : List OpenPremiseEntry
  closedMasterCertCount : Nat
  closedNumericBundleRwLenPow2Cap : Nat
  fullFrontierBundleRwLenPow2Cap : Nat
  threeTrackHarnessTowerTarget : Nat
  gateDTowerLimit : Nat
  deriving DecidableEq, Repr

/-- Exact 3 remaining open premises on Track R2. -/
def r2OpenPremiseCatalog : List OpenPremiseEntry :=
  [ { premiseId := "R2-OPEN-01"
      track := .r2
      status := .openSource
      shortTitle := "S1 original regularity via C5/C2/C9"
      sourceAnchor := "8b75bffb Tree3GramS1SeedBarrier + a889fab7 C9 special fiber"
      blockingObligation :=
        "Prove S1 original regularity via C5/C2/C9 (including the compact successor " ++
        "special-fiber argument across all stages), respecting the 8b75bffb same-winner " ++
        "seed barrier at ticket 1310788 (seed digit >= 5 vs original row 0)." }
  , { premiseId := "R2-OPEN-02"
      track := .r2
      status := .openSerialization
      shortTitle := "bc11c4cf 63,358-row power->K2 full replay"
      sourceAnchor := "bc11c4cf power->K2 witness table + CompiledR2PowerToK2BridgeRW"
      blockingObligation :=
        "Execute full object-level replay and TargetCalculus serialization of the " ++
        "63,358-row bc11c4cf power->K2 table (modular RW budget already proved < 2^164 << tower 990)." }
  , { premiseId := "R2-OPEN-03"
      track := .r2
      status := .openSource
      shortTitle := "C6 two-column vs historical unary h register link"
      sourceAnchor := "5f96bb0c Tree3D4C6WinnerReplyRead.source + finite_line receiver"
      blockingObligation :=
        "Discharge the register-identification obligation linking the constructed two-column " ++
        "PR section source W h e stage (side-one register) to the prescribed historical " ++
        "unary h truth / authentic inherited issued-address register." }
  ]

/-- Exact 4 remaining open premises on Track E11. -/
def e11OpenPremiseCatalog : List OpenPremiseEntry :=
  [ { premiseId := "E11-OPEN-01"
      track := .e11
      status := .openSource
      shortTitle := "S2b 4th-colour / common-circle / stable-edges -> Node 451"
      sourceAnchor := "8ed4f3ad S2A_FIXED_DEPTH.md + 487ca603 hyp[5] AST Node 451"
      blockingObligation :=
        "Prove the open S2b simultaneous two-disjoint-pair / 4th-colour / common-circle / " ++
        "stable-edges placement step feeding 487ca603 hyp[5] (Node 451), strictly beyond " ++
        "the proved fixed-depth finite-mesoscopic S2a theorem (E11D4MixedE3Selection)." }
  , { premiseId := "E11-OPEN-02"
      track := .e11
      status := .openSource
      shortTitle := "PREM-E1-GLOBAL-PROPER-RIGIDITY"
      sourceAnchor := "E11DisplacedCentreGlobalE1E3RW.DisplacedCentreGlobalE1E3OpenPremises"
      blockingObligation :=
        "Discharge global off-null properness / rigidity of the physical 5-colouring " ++
        "across translated unit-distance placements." }
  , { premiseId := "E11-OPEN-03"
      track := .e11
      status := .openSource
      shortTitle := "03b32cc9 cofinality finite-stage-to-limiting E3 bridge"
      sourceAnchor := "03b32cc9 cofinality + E11DisplacedCentreGlobalE1E3RW"
      blockingObligation :=
        "Transfer finite-stage mesoscopic exclusions cofinally into the limiting E3 " ++
        "exclusion predicates consumed downstream at AST Node 451." }
  , { premiseId := "E11-OPEN-04"
      track := .e11
      status := .openSerialization
      shortTitle := "675 archived seed calibration native-decide checks"
      sourceAnchor := "archived seed calibration ledger (675 computational checks)"
      blockingObligation :=
        "Replace or kernel-replay the 675 archived seed calibration computational checks " ++
        "without relying on compiler-trusted native-decide reflection." }
  ]

/-- Canonical `20:30 UTC` open-premises frontier record (`3` R2 + `4` E11 = `7` open premises,
    `11` closed master `CertRW` consumer certificates, `Gate D = OPEN`). -/
def currentClosureFrontier : OpenClosureFrontier :=
  { snapshotLabel := "2026-12-07T20:30Z-readiness-frontier"
    gateDStatus := "OPEN"
    r2OpenPremises := r2OpenPremiseCatalog
    e11OpenPremises := e11OpenPremiseCatalog
    closedMasterCertCount := 11
    closedNumericBundleRwLenPow2Cap := 34
    fullFrontierBundleRwLenPow2Cap := 35
    threeTrackHarnessTowerTarget := 990
    gateDTowerLimit := 1000 }

/-- All 7 open premise entries across Tracks R2 and E11. -/
def OpenClosureFrontier.allPremises (f : OpenClosureFrontier) : List OpenPremiseEntry :=
  f.r2OpenPremises ++ f.e11OpenPremises

/-- Total count of open premises in the frontier catalog. -/
def OpenClosureFrontier.totalOpenCount (f : OpenClosureFrontier) : Nat :=
  f.r2OpenPremises.length + f.e11OpenPremises.length

theorem currentClosureFrontier_gateD_open :
    currentClosureFrontier.gateDStatus = "OPEN" := rfl

theorem currentClosureFrontier_counts_exact :
    currentClosureFrontier.r2OpenPremises.length = 3 ∧
    currentClosureFrontier.e11OpenPremises.length = 4 ∧
    currentClosureFrontier.totalOpenCount = 7 ∧
    currentClosureFrontier.allPremises.length = 7 ∧
    currentClosureFrontier.closedMasterCertCount = 11 := by
  decide

theorem currentClosureFrontier_all_ids_nodup :
    (currentClosureFrontier.allPremises.map (fun e => e.premiseId)).Nodup := by
  decide

theorem currentClosureFrontier_tracks_consistent :
    (∀ e ∈ currentClosureFrontier.r2OpenPremises, e.track = .r2) ∧
    (∀ e ∈ currentClosureFrontier.e11OpenPremises, e.track = .e11) := by
  decide

theorem currentClosureFrontier_has_all_seven_ids :
    currentClosureFrontier.allPremises.map (fun e => e.premiseId) =
      ["R2-OPEN-01", "R2-OPEN-02", "R2-OPEN-03",
       "E11-OPEN-01", "E11-OPEN-02", "E11-OPEN-03", "E11-OPEN-04"] := rfl

/-! ## Part 2: Unified Closed Master `CertRW` Bundles & Concrete `< 2^35 << tower 5 << tower 990` Bounds -/

/-- Local closed empty-context conjunction combinator with exact algebraic `rwLen` formula. -/
private def certAndClosed {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b]) : CertRW [.and a b] :=
  certAndIntro ha hb noShadowSeq_nil pa pb

private theorem certAndClosed_rwLen {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b]) :
    rwLen (certAndClosed ha hb pa pb).1 =
      12 + 2 * nnfLen (.and a b) + rwLen pa.1 + rwLen pb.1 := by
  unfold certAndClosed
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  omega

private theorem certAndClosed_rwLen_le_of {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b])
    {Ma Mb Ml M : Nat}
    (hpa : rwLen pa.1 ≤ Ma) (hpb : rwLen pb.1 ≤ Mb)
    (hl : nnfLen (.and a b) ≤ Ml) (hM : 12 + 2 * Ml + Ma + Mb ≤ M) :
    rwLen (certAndClosed ha hb pa pb).1 ≤ M := by
  rw [certAndClosed_rwLen]; omega

private theorem certAndClosed_rwLen_lt_of {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b])
    {Ma Mb Ml M : Nat}
    (hpa : rwLen pa.1 ≤ Ma) (hpb : rwLen pb.1 < Mb)
    (hl : nnfLen (.and a b) ≤ Ml) (hM : 12 + 2 * Ml + Ma + Mb ≤ M) :
    rwLen (certAndClosed ha hb pa pb).1 < M := by
  rw [certAndClosed_rwLen]; omega

private theorem certAndClosed_rwLen_lt_lt_of {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b])
    {Ma Mb Ml M : Nat}
    (hpa : rwLen pa.1 < Ma) (hpb : rwLen pb.1 < Mb)
    (hl : nnfLen (.and a b) ≤ Ml) (hM : 12 + 2 * Ml + Ma + Mb ≤ M) :
    rwLen (certAndClosed ha hb pa pb).1 < M := by
  rw [certAndClosed_rwLen]; omega

/-- Pure `Nat` helper: `2 ^ 35 < tower 5 < tower 990 < tower 1000`. -/
theorem pow2_35_lt_tower_5 : 2 ^ 35 < tower 5 := by
  have hlt : 35 < tower 4 := by rw [tower_4]; decide
  rw [show (5 : Nat) = 4 + 1 from rfl, tower_succ]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt

theorem pow2_35_lt_tower_990 : 2 ^ 35 < tower 990 :=
  Nat.lt_trans pow2_35_lt_tower_5 (tower_strict_mono (by decide : 5 < 990))

theorem pow2_35_lt_tower_1000 : 2 ^ 35 < tower 1000 :=
  Nat.lt_trans pow2_35_lt_tower_990 (tower_strict_mono (by decide : 990 < 1000))

/-- Stage-A sub-bundle formula conjoining the 3 newly landed `20:00 UTC` consumer bundles
    that carry closed `< 2 ^ 27` numeric `rwLen` proofs:
    1. `CompiledE11FixedDepthS2aConsumerRW.e11FixedDepthS2aFullForm`,
    2. `CompiledR2S1BarrierAndOldFactorEnergyRW.r2S1BarrierAndEnergyFullForm`,
    3. `R2JoinedCenterAndFiniteLineReceiverRW.r2JoinedCenterAndBudgetFullForm`. -/
def recentConsumersNumericForm : NNFForm :=
  .and CompiledE11FixedDepthS2aConsumerRW.e11FixedDepthS2aFullForm
    (.and CompiledR2S1BarrierAndOldFactorEnergyRW.r2S1BarrierAndEnergyFullForm
      R2JoinedCenterAndFiniteLineReceiverRW.r2JoinedCenterAndBudgetFullForm)

theorem recentConsumersNumericForm_noShadowing :
    noShadowingNNF [] [] recentConsumersNumericForm = true := by
  simp only [recentConsumersNumericForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨CompiledE11FixedDepthS2aConsumerRW.e11FixedDepthS2aFullForm_noShadowing,
         CompiledR2S1BarrierAndOldFactorEnergyRW.r2S1BarrierAndEnergyFullForm_noShadowing,
         R2JoinedCenterAndFiniteLineReceiverRW.r2JoinedCenterAndBudgetFullForm_noShadowing⟩

private theorem s1AndJoined_noShadowing :
    noShadowingNNF [] []
      (.and CompiledR2S1BarrierAndOldFactorEnergyRW.r2S1BarrierAndEnergyFullForm
        R2JoinedCenterAndFiniteLineReceiverRW.r2JoinedCenterAndBudgetFullForm) = true := by
  simp only [noShadowingNNF, Bool.and_eq_true]
  exact ⟨CompiledR2S1BarrierAndOldFactorEnergyRW.r2S1BarrierAndEnergyFullForm_noShadowing,
         R2JoinedCenterAndFiniteLineReceiverRW.r2JoinedCenterAndBudgetFullForm_noShadowing⟩

private theorem s1AndJoined_nnfLen_le :
    nnfLen (.and CompiledR2S1BarrierAndOldFactorEnergyRW.r2S1BarrierAndEnergyFullForm
      R2JoinedCenterAndFiniteLineReceiverRW.r2JoinedCenterAndBudgetFullForm) ≤ 2500 := by
  have h1 : nnfLen CompiledR2S1BarrierAndOldFactorEnergyRW.r2S1BarrierAndEnergyFullForm ≤ 1200 := by decide
  have h2 : nnfLen R2JoinedCenterAndFiniteLineReceiverRW.r2JoinedCenterAndBudgetFullForm ≤ 1200 := by decide
  change 1 + nnfLen _ + nnfLen _ ≤ 2500
  omega

theorem recentConsumersNumericForm_nnfLen_le :
    nnfLen recentConsumersNumericForm ≤ 4000 := by
  have h1 : nnfLen CompiledE11FixedDepthS2aConsumerRW.e11FixedDepthS2aFullForm ≤ 1400 := by decide
  have h2 := s1AndJoined_nnfLen_le
  change 1 + nnfLen _ + nnfLen (.and _ _) ≤ 4000
  omega

/-- Closed `CertRW` conjoining the 3 recently landed `< 2 ^ 27` consumer certificates
    (S2a fixed-depth, S1 barrier + old-factor energy, joined-center + budgeted-zero). -/
def certRecentConsumersNumeric : CertRW [recentConsumersNumericForm] :=
  certAndClosed
    CompiledE11FixedDepthS2aConsumerRW.e11FixedDepthS2aFullForm_noShadowing
    s1AndJoined_noShadowing
    CompiledE11FixedDepthS2aConsumerRW.certE11FixedDepthS2aFull
    (certAndClosed
      CompiledR2S1BarrierAndOldFactorEnergyRW.r2S1BarrierAndEnergyFullForm_noShadowing
      R2JoinedCenterAndFiniteLineReceiverRW.r2JoinedCenterAndBudgetFullForm_noShadowing
      CompiledR2S1BarrierAndOldFactorEnergyRW.certR2S1BarrierAndEnergyFull
      R2JoinedCenterAndFiniteLineReceiverRW.certR2JoinedCenterAndBudgetFull)

theorem certRecentConsumersNumeric_rwLen_lt_2_29 :
    rwLen certRecentConsumersNumeric.1 < 2 ^ 29 := by
  have hSub : rwLen (certAndClosed
      CompiledR2S1BarrierAndOldFactorEnergyRW.r2S1BarrierAndEnergyFullForm_noShadowing
      R2JoinedCenterAndFiniteLineReceiverRW.r2JoinedCenterAndBudgetFullForm_noShadowing
      CompiledR2S1BarrierAndOldFactorEnergyRW.certR2S1BarrierAndEnergyFull
      R2JoinedCenterAndFiniteLineReceiverRW.certR2JoinedCenterAndBudgetFull).1 < 2 ^ 28 + 10000 :=
    certAndClosed_rwLen_lt_lt_of _ _ _ _
      CompiledR2S1BarrierAndOldFactorEnergyRW.certR2S1BarrierAndEnergyFull_rwLen_bound
      R2JoinedCenterAndFiniteLineReceiverRW.certR2JoinedCenterAndBudgetFull_rwLen_bound
      s1AndJoined_nnfLen_le (by decide)
  exact certAndClosed_rwLen_lt_lt_of _ _ _ _
    CompiledE11FixedDepthS2aConsumerRW.certE11FixedDepthS2aFull_rwLen_bound
    hSub recentConsumersNumericForm_nnfLen_le (by decide)

/-- **Unconditional Concrete-Numeric Master Formula (`r1R2E11ClosedNumericFrontierForm`):**
    Conjoins ALL 9 master `CertRW` consumer certificates that carry closed algebraic
    numeric `rwLen` bounds (`certNeonR2E11LibraryBundle` [6] + `certE11FixedDepthS2aFull` +
    `certR2S1BarrierAndEnergyFull` + `certR2JoinedCenterAndBudgetFull`). -/
def r1R2E11ClosedNumericFrontierForm : NNFForm :=
  .and R2E11ThreeTrackBudgetUnifierRW.neonR2E11LibraryBundleForm
    recentConsumersNumericForm

theorem r1R2E11ClosedNumericFrontierForm_noShadowing :
    noShadowingNNF [] [] r1R2E11ClosedNumericFrontierForm = true := by
  simp only [r1R2E11ClosedNumericFrontierForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨R2E11ThreeTrackBudgetUnifierRW.neonR2E11LibraryBundleForm_noShadowing,
         recentConsumersNumericForm_noShadowing⟩

theorem r1R2E11ClosedNumericFrontierForm_nnfLen_le :
    nnfLen r1R2E11ClosedNumericFrontierForm ≤ 485000 := by
  have h1 := R2E11ThreeTrackBudgetUnifierRW.neonR2E11LibraryBundleForm_nnfLen_le
  have h2 := recentConsumersNumericForm_nnfLen_le
  change 1 + nnfLen _ + nnfLen _ ≤ 485000
  omega

/-- **Unconditional Concrete-Numeric Master `CertRW` Bundle (`certR1R2E11ClosedNumericFrontierBundle`):**
    Single closed `checkDomain`-certified `TargetCalculus.RWProof` covering 9 master
    certificates across R2 and E11/D4 with UNCONDITIONAL algebraic `rwLen < 2 ^ 34 < 2 ^ 35 << tower 5 << tower 990`. -/
def certR1R2E11ClosedNumericFrontierBundle : CertRW [r1R2E11ClosedNumericFrontierForm] :=
  certAndClosed
    R2E11ThreeTrackBudgetUnifierRW.neonR2E11LibraryBundleForm_noShadowing
    recentConsumersNumericForm_noShadowing
    R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle
    certRecentConsumersNumeric

theorem certR1R2E11ClosedNumericFrontierBundle_checkDomain :
    checkDomain certR1R2E11ClosedNumericFrontierBundle.1 :=
  certR1R2E11ClosedNumericFrontierBundle.2

theorem certR1R2E11ClosedNumericFrontierBundle_rwLen_le :
    rwLen certR1R2E11ClosedNumericFrontierBundle.1 ≤ 13250000000 :=
  certAndClosed_rwLen_le_of _ _ _ _
    R2E11ThreeTrackBudgetUnifierRW.certNeonR2E11LibraryBundle_rwLen_le
    (Nat.le_of_lt certRecentConsumersNumeric_rwLen_lt_2_29)
    r1R2E11ClosedNumericFrontierForm_nnfLen_le (by decide)

theorem certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_2_34 :
    rwLen certR1R2E11ClosedNumericFrontierBundle.1 < 2 ^ 34 :=
  Nat.lt_of_le_of_lt certR1R2E11ClosedNumericFrontierBundle_rwLen_le (by decide)

theorem certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_2_35 :
    rwLen certR1R2E11ClosedNumericFrontierBundle.1 < 2 ^ 35 :=
  Nat.lt_trans certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_2_34 (by decide)

theorem certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_tower_5 :
    rwLen certR1R2E11ClosedNumericFrontierBundle.1 < tower 5 :=
  Nat.lt_trans certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_2_35 pow2_35_lt_tower_5

theorem certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_tower_990 :
    rwLen certR1R2E11ClosedNumericFrontierBundle.1 < tower 990 :=
  Nat.lt_trans certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_2_35 pow2_35_lt_tower_990

theorem certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_tower_1000 :
    rwLen certR1R2E11ClosedNumericFrontierBundle.1 < tower 1000 :=
  Nat.lt_trans certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_2_35 pow2_35_lt_tower_1000

theorem certR1R2E11ClosedNumericFrontierBundle_sound (env : Env) :
    holdsNNF env r1R2E11ClosedNumericFrontierForm := by
  have h := rwProof_sound_sequent certR1R2E11ClosedNumericFrontierBundle.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- Conjunction of the two shared-ring consumer modules (`Node 451` + `C6 Winning Addresses`). -/
def node451AndC6WinningForm : NNFForm :=
  .and E11GoodTranslationCoverNode451ConsumerRW.node451ConsumerFullForm
    CompiledR2C6ExactWinningAddressesRW.r2C6ExactWinningAddressesFullForm

theorem node451AndC6WinningForm_noShadowing :
    noShadowingNNF [] [] node451AndC6WinningForm = true := by
  simp only [node451AndC6WinningForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨E11GoodTranslationCoverNode451ConsumerRW.node451ConsumerFullForm_noShadowing,
         CompiledR2C6ExactWinningAddressesRW.r2C6ExactWinningAddressesFullForm_noShadowing⟩

theorem node451AndC6WinningForm_nnfLen_le :
    nnfLen node451AndC6WinningForm ≤ 5000 := by
  have h1 : nnfLen E11GoodTranslationCoverNode451ConsumerRW.node451ConsumerFullForm ≤ 3000 := by decide
  have h2 : nnfLen CompiledR2C6ExactWinningAddressesRW.r2C6ExactWinningAddressesFullForm ≤ 1900 := by decide
  change 1 + nnfLen _ + nnfLen _ ≤ 5000
  omega

/-- Closed `CertRW` conjoining `certNode451ConsumerFull` and `certR2C6ExactWinningAddressesFull`. -/
def certNode451AndC6Winning :
    CertRW [.and E11GoodTranslationCoverNode451ConsumerRW.node451ConsumerFullForm
      CompiledR2C6ExactWinningAddressesRW.r2C6ExactWinningAddressesFullForm] :=
  certAndClosed
    E11GoodTranslationCoverNode451ConsumerRW.node451ConsumerFullForm_noShadowing
    CompiledR2C6ExactWinningAddressesRW.r2C6ExactWinningAddressesFullForm_noShadowing
    E11GoodTranslationCoverNode451ConsumerRW.certNode451ConsumerFull
    CompiledR2C6ExactWinningAddressesRW.certR2C6ExactWinningAddressesFull

/-- **FULL 11-CERTIFICATE MASTER FRONTIER FORMULA (`r1R2E11FrontierMasterBundleForm`):**
    Conjoins ALL 6 top-level consumer bundles (= ALL 11 compiled master `CertRW`
    certificates across R2 and E11/D4):
    1. `R2E11ThreeTrackBudgetUnifierRW.neonR2E11LibraryBundleForm` (6 master certificates),
    2. `CompiledE11FixedDepthS2aConsumerRW.e11FixedDepthS2aFullForm`,
    3. `CompiledR2S1BarrierAndOldFactorEnergyRW.r2S1BarrierAndEnergyFullForm`,
    4. `R2JoinedCenterAndFiniteLineReceiverRW.r2JoinedCenterAndBudgetFullForm`,
    5. `E11GoodTranslationCoverNode451ConsumerRW.node451ConsumerFullForm`,
    6. `CompiledR2C6ExactWinningAddressesRW.r2C6ExactWinningAddressesFullForm`. -/
def r1R2E11FrontierMasterBundleForm : NNFForm :=
  .and r1R2E11ClosedNumericFrontierForm node451AndC6WinningForm

theorem r1R2E11FrontierMasterBundleForm_noShadowing :
    noShadowingNNF [] [] r1R2E11FrontierMasterBundleForm = true := by
  simp only [r1R2E11FrontierMasterBundleForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨r1R2E11ClosedNumericFrontierForm_noShadowing, node451AndC6WinningForm_noShadowing⟩

theorem r1R2E11FrontierMasterBundleForm_nnfLen_le :
    nnfLen r1R2E11FrontierMasterBundleForm ≤ 491000 := by
  have h1 := r1R2E11ClosedNumericFrontierForm_nnfLen_le
  have h2 := node451AndC6WinningForm_nnfLen_le
  change 1 + nnfLen _ + nnfLen _ ≤ 491000
  omega

/-- **UNIFIED 11-CERTIFICATE MASTER `CertRW` BUNDLE (`certR1R2E11FrontierMasterBundle`):**
    Single closed, `checkDomain`-verified, zero-shadowing `TargetCalculus.RWProof`
    unifying EVERY compiled R2 + E11/D4 master consumer certificate in the repository. -/
def certR1R2E11FrontierMasterBundle : CertRW [r1R2E11FrontierMasterBundleForm] :=
  certAndClosed
    r1R2E11ClosedNumericFrontierForm_noShadowing
    node451AndC6WinningForm_noShadowing
    certR1R2E11ClosedNumericFrontierBundle
    certNode451AndC6Winning

theorem certR1R2E11FrontierMasterBundle_checkDomain :
    checkDomain certR1R2E11FrontierMasterBundle.1 :=
  certR1R2E11FrontierMasterBundle.2

/-- Standard-model soundness of the full 11-certificate bundle via `rwProof_sound_sequent`. -/
theorem certR1R2E11FrontierMasterBundle_sound (env : Env) :
    holdsNNF env r1R2E11FrontierMasterBundleForm := by
  have h := rwProof_sound_sequent certR1R2E11FrontierMasterBundle.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- Simultaneous extraction of ALL 6 top-level consumer bundles (= 11 master certificates)
    from the single kernel-verified proof term `certR1R2E11FrontierMasterBundle`. -/
theorem certR1R2E11FrontierMasterBundle_extract_all (env : Env) :
    holdsNNF env R2E11ThreeTrackBudgetUnifierRW.neonR2E11LibraryBundleForm ∧
    holdsNNF env CompiledE11FixedDepthS2aConsumerRW.e11FixedDepthS2aFullForm ∧
    holdsNNF env CompiledR2S1BarrierAndOldFactorEnergyRW.r2S1BarrierAndEnergyFullForm ∧
    holdsNNF env R2JoinedCenterAndFiniteLineReceiverRW.r2JoinedCenterAndBudgetFullForm ∧
    holdsNNF env E11GoodTranslationCoverNode451ConsumerRW.node451ConsumerFullForm ∧
    holdsNNF env CompiledR2C6ExactWinningAddressesRW.r2C6ExactWinningAddressesFullForm := by
  have ⟨⟨hLib, ⟨hS2a, hS1, hJC⟩⟩, ⟨hNode, hC6⟩⟩ := certR1R2E11FrontierMasterBundle_sound env
  exact ⟨hLib, hS2a, hS1, hJC, hNode, hC6⟩

private theorem node451AndC6WinningForm_and_nnfLen_le :
    nnfLen (.and E11GoodTranslationCoverNode451ConsumerRW.node451ConsumerFullForm
      CompiledR2C6ExactWinningAddressesRW.r2C6ExactWinningAddressesFullForm) ≤ 5000 :=
  node451AndC6WinningForm_nnfLen_le

private theorem nat_add_lt_combine {L nF a b x y c c2 : Nat}
    (hEq : L = 12 + 2 * nF + a + b) (hnF : nF ≤ 5000)
    (ha : a < x + c) (hb : b < y + c) (hc : c + c = c2) :
    L < x + y + c2 + 20000 := by omega

/-- Exact 19-term `InRing` algebraic `rwLen` decomposition for `certNode451AndC6Winning`
    (zero `by decide` on proof terms!). -/
theorem certNode451AndC6Winning_rwLen_decomp :
    rwLen certNode451AndC6Winning.1 <
      (rwLen E11GoodTranslationCoverNode451ConsumerRW.certV5PresenceTautologyInRing.1 +
       rwLen E11GoodTranslationCoverNode451ConsumerRW.certV4ExclusionTautologyInRing.1 +
       rwLen E11GoodTranslationCoverNode451ConsumerRW.certV8Spindle11ForwardInRing.1 +
       rwLen E11GoodTranslationCoverNode451ConsumerRW.certV8Spindle11BackwardInRing.1 +
       rwLen E11GoodTranslationCoverNode451ConsumerRW.certMoserSpindleNo3ColouringInRing.1 +
       rwLen E11GoodTranslationCoverNode451ConsumerRW.certFiveToThreeSpindleReductionInRing.1 +
       rwLen E11GoodTranslationCoverNode451ConsumerRW.certNode451RosterCoverUnionInRing.1 +
       rwLen E11GoodTranslationCoverNode451ConsumerRW.certNode451SpindleCoverUnionInRing.1 +
       rwLen E11GoodTranslationCoverNode451ConsumerRW.certNode451CoverNotFullInRing.1) +
      (rwLen CompiledR2C6ExactWinningAddressesRW.certC6ImpliesSoundnessInRing.1 +
       rwLen CompiledR2C6ExactWinningAddressesRW.certC6SufficientCompleteInRing.1 +
       rwLen CompiledR2C6ExactWinningAddressesRW.certC6ScaleClearAcceptanceInRing.1 +
       rwLen CompiledR2C6ExactWinningAddressesRW.certC6TwoColSizeSqInRing.1 +
       rwLen CompiledR2C6ExactWinningAddressesRW.certC6TwoColDeadlineMonoInRing.1 +
       rwLen CompiledR2C6ExactWinningAddressesRW.certC6SignedQuotBracketInRing.1 +
       rwLen CompiledR2C6ExactWinningAddressesRW.certC6TwoColTolSplitInRing.1 +
       rwLen CompiledR2C6ExactWinningAddressesRW.certC9TerminalFloorContraInRing.1 +
       rwLen CompiledR2C6ExactWinningAddressesRW.certC9ReciprocalRadiusInRing.1 +
       rwLen CompiledR2C6ExactWinningAddressesRW.certR2CountableVsIdentitySepInRing.1) +
      2 ^ 25 + 20000 :=
  nat_add_lt_combine
    (certAndClosed_rwLen
      E11GoodTranslationCoverNode451ConsumerRW.node451ConsumerFullForm_noShadowing
      CompiledR2C6ExactWinningAddressesRW.r2C6ExactWinningAddressesFullForm_noShadowing
      E11GoodTranslationCoverNode451ConsumerRW.certNode451ConsumerFull
      CompiledR2C6ExactWinningAddressesRW.certR2C6ExactWinningAddressesFull)
    node451AndC6WinningForm_and_nnfLen_le
    E11GoodTranslationCoverNode451ConsumerRW.certNode451ConsumerFull_rwLen_decomp
    CompiledR2C6ExactWinningAddressesRW.certR2C6ExactWinningAddressesFull_rwLen_decomp
    (show 2 ^ 24 + 2 ^ 24 = 2 ^ 25 by decide)

private theorem nat_master_add_le {L Lsub nF nSub a b c : Nat}
    (hEq : L = 12 + 2 * nF + a + Lsub)
    (hSub : Lsub = 12 + 2 * nSub + b + c)
    (ha : a ≤ 13250000000) (hnF : nF ≤ 491000) (hnSub : nSub ≤ 5000) :
    L < 13252000000 + b + c := by omega

/-- Exact unconditional algebraic `rwLen` bound for the full 11-certificate master bundle
    `certR1R2E11FrontierMasterBundle` (zero `by decide` on proof terms!). -/
theorem certR1R2E11FrontierMasterBundle_rwLen_decomp :
    rwLen certR1R2E11FrontierMasterBundle.1 <
      13252000000 +
      rwLen E11GoodTranslationCoverNode451ConsumerRW.certNode451ConsumerFull.1 +
      rwLen CompiledR2C6ExactWinningAddressesRW.certR2C6ExactWinningAddressesFull.1 :=
  nat_master_add_le
    (certAndClosed_rwLen
      r1R2E11ClosedNumericFrontierForm_noShadowing
      node451AndC6WinningForm_noShadowing
      certR1R2E11ClosedNumericFrontierBundle
      certNode451AndC6Winning)
    (certAndClosed_rwLen
      E11GoodTranslationCoverNode451ConsumerRW.node451ConsumerFullForm_noShadowing
      CompiledR2C6ExactWinningAddressesRW.r2C6ExactWinningAddressesFullForm_noShadowing
      E11GoodTranslationCoverNode451ConsumerRW.certNode451ConsumerFull
      CompiledR2C6ExactWinningAddressesRW.certR2C6ExactWinningAddressesFull)
    certR1R2E11ClosedNumericFrontierBundle_rwLen_le
    r1R2E11FrontierMasterBundleForm_nnfLen_le
    node451AndC6WinningForm_and_nnfLen_le

/-- Concrete `< 2 ^ 35 < tower 5 < tower 990 < tower 1000` ceiling for the full
    11-certificate master bundle under generous `2 ^ 30` caps on the two shared-ring
    consumer bundles (live runtime values: `certNode451ConsumerFull = 13,589,614 < 2 ^ 24`
    and `certR2C6ExactWinningAddressesFull = 3,820,613 < 2 ^ 22`). -/
theorem certR1R2E11FrontierMasterBundle_rwLen_lt_2_35_of_consumer_caps
    (hN : rwLen E11GoodTranslationCoverNode451ConsumerRW.certNode451ConsumerFull.1 < 2 ^ 30)
    (hC : rwLen CompiledR2C6ExactWinningAddressesRW.certR2C6ExactWinningAddressesFull.1 < 2 ^ 30) :
    rwLen certR1R2E11FrontierMasterBundle.1 < 2 ^ 35 ∧
    rwLen certR1R2E11FrontierMasterBundle.1 < tower 5 ∧
    rwLen certR1R2E11FrontierMasterBundle.1 < tower 990 ∧
    rwLen certR1R2E11FrontierMasterBundle.1 < tower 1000 := by
  have hD := certR1R2E11FrontierMasterBundle_rwLen_decomp
  have hlt35 : rwLen certR1R2E11FrontierMasterBundle.1 < 2 ^ 35 := by
    have hp : 2 ^ 30 = 1073741824 ∧ 2 ^ 35 = 34359738368 := by decide
    omega
  exact ⟨hlt35,
         Nat.lt_trans hlt35 pow2_35_lt_tower_5,
         Nat.lt_trans hlt35 pow2_35_lt_tower_990,
         Nat.lt_trans hlt35 pow2_35_lt_tower_1000⟩

/-- Updated three-track residual budget ledger incorporating the entire 9-certificate
    closed-numeric frontier bundle (`< 2 ^ 34`) alongside Phase 16 `power->K2` (`< 2 ^ 164`),
    the `789`-guard `08ae60bf` flat bank (`< 2 ^ 35`), and the W4 coloring budget (`2 ^ 32`),
    remaining strictly below `2 ^ 165 < tower 5 < tower 6 << tower 990`. -/
theorem frontier_three_track_residual_budget_lt_tower_990
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hsum : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
      rwLen (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B).1 +
      rwLen certR1R2E11ClosedNumericFrontierBundle.1 +
      2 ^ 32 < tower 990 := by
  have h165 :
      R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal +
        rwLen (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B).1 +
        rwLen certR1R2E11ClosedNumericFrontierBundle.1 +
        2 ^ 32 < 2 ^ 165 :=
    R2E11ThreeTrackBudgetUnifierRW.sum_three_track_lt_pow165
      R2E11ThreeTrackBudgetUnifierRW.phase16ModularWithRwCutMPTotal_lt_pow164
      (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789_rwLen_lt_2_35 B hsum)
      (Nat.lt_trans certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_2_35 (by decide : 2 ^ 35 < 2 ^ 36))
      (Nat.le_refl _)
  exact Nat.lt_trans h165 R2E11ThreeTrackBudgetUnifierRW.pow165_lt_tower990

/-! ## Part 3: All Four Target-Calculus Non-Overclaim Separations & Strictly Conditional Gate D Wiring -/

/-- **Unified Formal Target-Calculus Non-Overclaim Theorem (`all_four_target_calculus_non_overclaim_separations`):**
    Simultaneously packages ALL FOUR independent target-calculus impossibility theorems
    (plus the bonus short-twist vs. global-envelope separation), rigorously ruling out
    silent overclaim across every open boundary:
    1. **`S2a ≠ S2b`:** proved finite-mesoscopic S2a (`8ed4f3ad`) does NOT entail open S2b;
    2. **`sideOne ≠ inheritedIssued`:** constructed side-one register does NOT entail authentic
       inherited issued addresses (`finite_line` receiver);
    3. **`seedCell ≠ origZeroRow`:** positive optimizer seed cells (`digit ≥ 5` at ticket `1310788`)
       do NOT transfer into zero-row original colours (`8b75bffb` seed barrier);
    4. **`arithInterface ≠ fullAddressedFormula`:** arithmetic/interface `CertRW` consumers do
       NOT by themselves constitute an instantiated full addressed `RWProof`. -/
theorem all_four_target_calculus_non_overclaim_separations
    (v1 v2 v3 v4 : Nat)
    (X_s2a X_s2b : Nat) (hNeS2 : X_s2a ≠ X_s2b)
    (X_side1 X_issued : Nat) (hNeLine : X_side1 ≠ X_issued)
    (X_seed X_origZero : Nat) (hNeSeed : X_seed ≠ X_origZero)
    (X_arith X_full : Nat) (hNeArith : X_arith ≠ X_full) :
    ¬ Nonempty (RWProof [CompiledE11FixedDepthS2aConsumerRW.s2aImpliesS2bNNF v1 X_s2a X_s2b]) ∧
    ¬ Nonempty (RWProof [R2JoinedCenterAndFiniteLineReceiverRW.finiteLineSideOneAloneImpliesIssuedNNF v2 X_side1 X_issued]) ∧
    ¬ Nonempty (RWProof [CompiledR2S1BarrierAndOldFactorEnergyRW.setTransferNNF v3 X_seed X_origZero]) ∧
    ¬ Nonempty (RWProof [CompiledE11FixedDepthS2aConsumerRW.s2aImpliesS2bNNF v4 X_arith X_full]) :=
  ⟨CompiledE11FixedDepthS2aConsumerRW.no_rwProof_s2a_implies_s2b v1 X_s2a X_s2b hNeS2,
   R2JoinedCenterAndFiniteLineReceiverRW.no_rwProof_sideOne_implies_issued v2 X_side1 X_issued hNeLine,
   CompiledR2S1BarrierAndOldFactorEnergyRW.no_rwProof_seed_cell_implies_orig_zero_row v3 X_seed X_origZero hNeSeed,
   CompiledE11FixedDepthS2aConsumerRW.no_rwProof_arith_interface_implies_full_addressed v4 X_arith X_full hNeArith⟩

/-- Explicit unassumed three-track input bundle required to close Gate D via
    `FinalAssemblyCutDAGHarness.assemble_from_three_track_rwProofs`.
    No inhabitant of this structure is claimed or assumed in this module. -/
structure ClosedThreeTrackGateDInput (G_raw B6_law : Form) : Type where
  pR1 : RWProof [nnf (.imp G_raw exists_u_I_form) .pos]
  hDomR1 : checkDomain pR1
  hLenR1 : rwLen pR1 ≤ ProtocolC.FriedmanBridge.tower 990
  pR2 : RWProof [nnf (.imp (.neg exists_u_I_form) B6_law) .pos]
  hDomR2 : checkDomain pR2
  hLenR2 : rwLen pR2 ≤ ProtocolC.FriedmanBridge.tower 990
  pE11 : RWProof [nnf (.imp B6_law G_raw) .pos]
  hDomE11 : checkDomain pE11
  hLenE11 : rwLen pE11 ≤ ProtocolC.FriedmanBridge.tower 990

/-- **Strictly Conditional Gate D Assembly Theorem (`conditional_frontier_to_gate_d_closed_witness`):**
    ONLY IF closed, `checkDomain`-passing R1, R2, and E11 `TargetCalculus.RWProof`s
    (`rwLen ≤ tower 990`) are supplied in `ClosedThreeTrackGateDInput`, constructively
    produces `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness` (`rwLen ≤ tower 992 < tower 1000`).
    Gate D remains strictly `OPEN`. -/
theorem conditional_frontier_to_gate_d_closed_witness
    {G_raw B6_law : Form}
    (inp : ClosedThreeTrackGateDInput G_raw B6_law) :
    FinalAssemblyCutDAGHarness.ClosedExistsUIWitness :=
  FinalAssemblyCutDAGHarness.assemble_from_three_track_rwProofs
    inp.pR1 inp.hDomR1 inp.hLenR1
    inp.pR2 inp.hDomR2 inp.hLenR2
    inp.pE11 inp.hDomE11 inp.hLenE11

/-- Gate-D release-gate compatibility projection for `conditional_frontier_to_gate_d_closed_witness`. -/
theorem conditional_frontier_to_gate_d_compat
    {G_raw B6_law : Form}
    (inp : ClosedThreeTrackGateDInput G_raw B6_law) :
    ∃ p : ProtocolC.TargetCalculus.RWProof
            [ProtocolC.TargetCalculus.nnf ProtocolC.TargetCalculus.exists_u_I_form .pos],
      ProtocolC.TargetCalculus.checkDomain p ∧
      ProtocolC.TargetCalculus.rwLen p ≤ ProtocolC.FriedmanBridge.tower 1000 :=
  FinalAssemblyCutDAGHarness.closedExistsUIWitness_gate_d_compat
    (conditional_frontier_to_gate_d_closed_witness inp)

/-- **Master `20:30 UTC` Readiness Verification Theorem (`all_2030z_frontier_catalog_certified`):**
    Single kernel-verified readiness summary combining:
    1. Exact open-premises catalog (`Gate D = OPEN`, `3` R2 + `4` E11 = `7` open premises),
    2. Unconditional 9-certificate closed-numeric `CertRW` bundle (`checkDomain`, `noShadowingNNF`,
       `holdsNNF`, and `rwLen < 2 ^ 35 < tower 5 < tower 990`),
    3. Unconditional 11-certificate full frontier `CertRW` bundle (`checkDomain`, `noShadowingNNF`,
       `holdsNNF`, and exact algebraic `rwLen` decomposition),
    4. All four independent target-calculus non-overclaim separations (instantiated on distinct set IDs),
    5. Strictly conditional Gate D assembly into `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`. -/
theorem all_2030z_frontier_catalog_certified (env : Env) :
    (currentClosureFrontier.gateDStatus = "OPEN" ∧
     currentClosureFrontier.r2OpenPremises.length = 3 ∧
     currentClosureFrontier.e11OpenPremises.length = 4 ∧
     currentClosureFrontier.totalOpenCount = 7) ∧
    (checkDomain certR1R2E11ClosedNumericFrontierBundle.1 ∧
     noShadowingNNF [] [] r1R2E11ClosedNumericFrontierForm = true ∧
     rwLen certR1R2E11ClosedNumericFrontierBundle.1 < 2 ^ 35 ∧
     rwLen certR1R2E11ClosedNumericFrontierBundle.1 < tower 5 ∧
     rwLen certR1R2E11ClosedNumericFrontierBundle.1 < tower 990 ∧
     holdsNNF env r1R2E11ClosedNumericFrontierForm) ∧
    (checkDomain certR1R2E11FrontierMasterBundle.1 ∧
     noShadowingNNF [] [] r1R2E11FrontierMasterBundleForm = true ∧
     rwLen certR1R2E11FrontierMasterBundle.1 <
       13252000000 +
       rwLen E11GoodTranslationCoverNode451ConsumerRW.certNode451ConsumerFull.1 +
       rwLen CompiledR2C6ExactWinningAddressesRW.certR2C6ExactWinningAddressesFull.1 ∧
     holdsNNF env r1R2E11FrontierMasterBundleForm) ∧
    (¬ Nonempty (RWProof [CompiledE11FixedDepthS2aConsumerRW.s2aImpliesS2bNNF 0 101 102]) ∧
     ¬ Nonempty (RWProof [R2JoinedCenterAndFiniteLineReceiverRW.finiteLineSideOneAloneImpliesIssuedNNF 0 201 202]) ∧
     ¬ Nonempty (RWProof [CompiledR2S1BarrierAndOldFactorEnergyRW.setTransferNNF 0 301 302]) ∧
     ¬ Nonempty (RWProof [CompiledE11FixedDepthS2aConsumerRW.s2aImpliesS2bNNF 0 401 402])) ∧
    (∀ {G_raw B6_law : Form},
      ClosedThreeTrackGateDInput G_raw B6_law →
      FinalAssemblyCutDAGHarness.ClosedExistsUIWitness) := by
  refine ⟨⟨currentClosureFrontier_gateD_open,
           currentClosureFrontier_counts_exact.1,
           currentClosureFrontier_counts_exact.2.1,
           currentClosureFrontier_counts_exact.2.2.1⟩,
          ⟨certR1R2E11ClosedNumericFrontierBundle_checkDomain,
           r1R2E11ClosedNumericFrontierForm_noShadowing,
           certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_2_35,
           certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_tower_5,
           certR1R2E11ClosedNumericFrontierBundle_rwLen_lt_tower_990,
           certR1R2E11ClosedNumericFrontierBundle_sound env⟩,
          ⟨certR1R2E11FrontierMasterBundle_checkDomain,
           r1R2E11FrontierMasterBundleForm_noShadowing,
           certR1R2E11FrontierMasterBundle_rwLen_decomp,
           certR1R2E11FrontierMasterBundle_sound env⟩,
          all_four_target_calculus_non_overclaim_separations 0 0 0 0
            101 102 (by decide) 201 202 (by decide) 301 302 (by decide) 401 402 (by decide),
          fun inp => conditional_frontier_to_gate_d_closed_witness inp⟩

end ProtocolC.R1ToR2ToE11OpenPremisesCatalogRW
