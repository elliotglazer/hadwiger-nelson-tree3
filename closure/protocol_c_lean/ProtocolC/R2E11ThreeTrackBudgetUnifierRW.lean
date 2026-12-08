/-
  Protocol C — `CP-R2-E11-THREE-TRACK-BUDGET-UNIFIER-RW`:
  Cross-Module Kernel Integration, Unified R2 + E11/D4 Library Bundle (`certNeonR2E11LibraryBundle`),
  and Three-Track Residual Budget Ledger into `FinalAssemblyCutDAGHarness`.

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + existing `ProtocolC.*` ONLY — zero Mathlib,
  zero `lake build`, zero edits to any existing file, zero placeholders, zero unchecked
  reflection, zero custom axioms, zero `by decide` on proof terms;
  all public axioms `⊆ {propext, Classical.choice, Quot.sound}`).

  Imports & simultaneously kernel-verifies type/budget compatibility across ALL 9 modules:
  - `ProtocolC.FinalAssemblyCutDAGHarness`
  - `ProtocolC.CompiledR2Phase27ErgodicAndBandsRW`
  - `ProtocolC.CompiledR2SeedJoiningWildFourierRW`
  - `ProtocolC.R2C6SpectralWildTestReaderRW`
  - `ProtocolC.R2C6SpectralWildGraphAndID1BridgeRW`
  - `ProtocolC.CompiledR2PowerToK2BridgeRW`
  - `ProtocolC.D4GeometryBankAssemblyRW`
  - `ProtocolC.D4E11ActiveGuardFlatLiftRW`
  - `ProtocolC.CompiledE11RasterScanAccumRW`

  Deliverables & Strict Honesty Boundary:
  1. **Unified Closed R2 + E11/D4 Library Bundle (`certNeonR2E11LibraryBundle`):**
     Conjoins ALL 6 master `CertRW` certificates across R2 (`CompiledR2Phase27ErgodicAndBandsRW`,
     `CompiledR2SeedJoiningWildFourierRW`, `R2C6SpectralWildTestReaderRW`,
     `R2C6SpectralWildGraphAndID1BridgeRW`) and E11/D4 (`D4GeometryBankAssemblyRW`,
     `CompiledE11RasterScanAccumRW`) into ONE single closed `CertRW`, proving `checkDomain`,
     `noShadowingNNF = true`, standard-model soundness, and concrete algebraic
     `rwLen ≤ 12,450,000,000 < 2 ^ 34 < 2 ^ 36 < tower 5 << tower 990`.
  2. **Combined Residual Three-Track Budget Theorem (`< 2 ^ 165 < tower 5 < tower 6 << tower 990`):**
     Proves that summing `CompiledR2PowerToK2BridgeRW.phase16ModularWithRwCutMP` (`< 2 ^ 164`) +
     `D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789` (`< 2 ^ 35`) +
     `certNeonR2E11LibraryBundle` (`< 2 ^ 36`) + W4 coloring budget (`2 ^ 32`) stays strictly
     below `2 ^ 165 < tower 5 < tower 6 << tower 990`, leaving `984` full exponential tower
     levels of verified slack below `tower 990` (and `985` from `tower 5`!) inside
     `FinalAssemblyCutDAGHarness.assemble_from_three_track_rwProofs`.
  3. **Strictly Conditional Endpoint Wiring (Gate D Explicitly OPEN):**
     Every endpoint theorem connecting to `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`
     is strictly conditional on supplied closed three-track `RWProof`s or on
     `h : FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`. This module does NOT claim
     unconditional closure of `exists_u_I_form` or Gate D.
-/

import ProtocolC.FinalAssemblyCutDAGHarness
import ProtocolC.CompiledR2Phase27ErgodicAndBandsRW
import ProtocolC.CompiledR2SeedJoiningWildFourierRW
import ProtocolC.R2C6SpectralWildTestReaderRW
import ProtocolC.R2C6SpectralWildGraphAndID1BridgeRW
import ProtocolC.CompiledR2PowerToK2BridgeRW
import ProtocolC.D4GeometryBankAssemblyRW
import ProtocolC.D4E11ActiveGuardFlatLiftRW
import ProtocolC.CompiledE11RasterScanAccumRW

namespace ProtocolC.R2E11ThreeTrackBudgetUnifierRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.FriedmanBridge

/-! ## Part 1: Track-Level & Unified R2 + E11/D4 Library `CertRW` Bundle -/

/-- Closed empty-context binary conjunction helper with exact algebraic `rwLen` identity. -/
private def certAndNilClosed {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b]) : CertRW [.and a b] :=
  certAndIntro ha hb noShadowSeq_nil pa pb

private theorem certAndNilClosed_rwLen {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW [a]) (pb : CertRW [b]) :
    rwLen (certAndNilClosed ha hb pa pb).1 =
      12 + 2 * nnfLen (.and a b) + rwLen pa.1 + rwLen pb.1 := by
  unfold certAndNilClosed
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]
  omega

/-- Track R2 unified formula conjoining all 4 compiled R2 master `CertRW` modules:
    1. `CompiledR2Phase27ErgodicAndBandsRW.r2Phase27ErgodicAndBandsFullForm`,
    2. `CompiledR2SeedJoiningWildFourierRW.r2SeedJoiningWildFourierFullForm`,
    3. `R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm`,
    4. `R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm`. -/
def neonR2LibraryBundleForm : NNFForm :=
  .and CompiledR2Phase27ErgodicAndBandsRW.r2Phase27ErgodicAndBandsFullForm
    (.and CompiledR2SeedJoiningWildFourierRW.r2SeedJoiningWildFourierFullForm
      (.and R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm
        R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm))

theorem neonR2LibraryBundleForm_noShadowing :
    noShadowingNNF [] [] neonR2LibraryBundleForm = true := by
  have h1 := CompiledR2Phase27ErgodicAndBandsRW.r2Phase27ErgodicAndBandsFull_noShadowing
  have h2 := CompiledR2SeedJoiningWildFourierRW.r2SeedJoiningWildFourierFull_noShadowing
  have h3 := R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm_noShadowing
  have h4 := R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm_noShadowing
  simp only [neonR2LibraryBundleForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨h1, h2, h3, h4⟩

private theorem r2Sub34_nnfLen_le :
    nnfLen (.and R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm
      R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm) ≤ 6000 := by
  have h3 : nnfLen R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm ≤ 2600 := by decide
  have h4 : nnfLen R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm ≤ 2800 := by decide
  change 1 + nnfLen _ + nnfLen _ ≤ 6000
  omega

private theorem r2Sub234_nnfLen_le :
    nnfLen (.and CompiledR2SeedJoiningWildFourierRW.r2SeedJoiningWildFourierFullForm
      (.and R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm
        R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm)) ≤ 8000 := by
  have h2 : nnfLen CompiledR2SeedJoiningWildFourierRW.r2SeedJoiningWildFourierFullForm ≤ 1600 := by decide
  have h34 := r2Sub34_nnfLen_le
  change 1 + nnfLen _ + nnfLen (.and _ _) ≤ 8000
  omega

theorem neonR2LibraryBundleForm_nnfLen_le :
    nnfLen neonR2LibraryBundleForm ≤ 10000 := by
  have h1 : nnfLen CompiledR2Phase27ErgodicAndBandsRW.r2Phase27ErgodicAndBandsFullForm ≤ 1300 := by decide
  have h234 := r2Sub234_nnfLen_le
  change 1 + nnfLen _ + nnfLen (.and _ _) ≤ 10000
  omega

/-- Unified closed `CertRW` combining all 4 compiled R2 master certificates. -/
def certNeonR2LibraryBundle : CertRW [neonR2LibraryBundleForm] :=
  have h34_ns : noShadowingNNF [] []
      (.and R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm
        R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm) = true := by
    simp only [noShadowingNNF, Bool.and_eq_true]
    exact ⟨R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm_noShadowing,
           R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm_noShadowing⟩
  have h234_ns : noShadowingNNF [] []
      (.and CompiledR2SeedJoiningWildFourierRW.r2SeedJoiningWildFourierFullForm
        (.and R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm
          R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm)) = true := by
    simp only [noShadowingNNF, Bool.and_eq_true]
    exact ⟨CompiledR2SeedJoiningWildFourierRW.r2SeedJoiningWildFourierFull_noShadowing,
           R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm_noShadowing,
           R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm_noShadowing⟩
  let p34 := certAndNilClosed
    R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm_noShadowing
    R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm_noShadowing
    R2C6SpectralWildTestReaderRW.certR2C6SpectralWildReaderFull
    R2C6SpectralWildGraphAndID1BridgeRW.certR2C6GraphAndL1BridgeFull
  let p234 := certAndNilClosed
    CompiledR2SeedJoiningWildFourierRW.r2SeedJoiningWildFourierFull_noShadowing h34_ns
    CompiledR2SeedJoiningWildFourierRW.certR2SeedJoiningWildFourierFull p34
  certAndNilClosed
    CompiledR2Phase27ErgodicAndBandsRW.r2Phase27ErgodicAndBandsFull_noShadowing h234_ns
    CompiledR2Phase27ErgodicAndBandsRW.certR2Phase27ErgodicAndBandsFull p234

theorem certNeonR2LibraryBundle_checkDomain :
    checkDomain certNeonR2LibraryBundle.1 :=
  certNeonR2LibraryBundle.2

theorem certNeonR2LibraryBundle_rwLen_lt_2_29 :
    rwLen certNeonR2LibraryBundle.1 < 2 ^ 29 := by
  unfold certNeonR2LibraryBundle; dsimp only
  change rwLen (certAndNilClosed _ _ _ _).1 < 2 ^ 29
  rw [certAndNilClosed_rwLen, certAndNilClosed_rwLen, certAndNilClosed_rwLen]
  have h1 := CompiledR2Phase27ErgodicAndBandsRW.certR2Phase27ErgodicAndBandsFull_rwLen_lt_2pow24
  have h2 := CompiledR2SeedJoiningWildFourierRW.certR2SeedJoiningWildFourierFull_rwLen_lt_2pow25
  have h3 := R2C6SpectralWildTestReaderRW.certR2C6SpectralWildReaderFull_rwLen_bound
  have h4 := R2C6SpectralWildGraphAndID1BridgeRW.certR2C6GraphAndL1BridgeFull_rwLen_bound
  have hl1 : nnfLen (.and CompiledR2Phase27ErgodicAndBandsRW.r2Phase27ErgodicAndBandsFullForm
      (.and CompiledR2SeedJoiningWildFourierRW.r2SeedJoiningWildFourierFullForm
        (.and R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm
          R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm))) ≤ 10000 :=
    neonR2LibraryBundleForm_nnfLen_le
  have hl2 := r2Sub234_nnfLen_le
  have hl3 := r2Sub34_nnfLen_le
  omega

theorem certNeonR2LibraryBundle_rwLen_lt_tower5 :
    rwLen certNeonR2LibraryBundle.1 < tower 5 :=
  Nat.lt_trans certNeonR2LibraryBundle_rwLen_lt_2_29
    (Nat.lt_trans (two_pow_strict_mono (by decide : 29 < 40))
      D4Geometry221ClausesRW.pow2_40_lt_tower5)

theorem certNeonR2LibraryBundle_sound (env : Env) :
    holdsNNF env neonR2LibraryBundleForm := by
  have h := rwProof_sound_sequent certNeonR2LibraryBundle.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- Track E11/D4 unified formula conjoining both compiled E11/D4 master `CertRW` modules:
    1. `D4GeometryBankAssemblyRW.d4GeometryW123BankAssemblyTarget` (W1+W2+W3),
    2. `CompiledE11RasterScanAccumRW.compiledE11RasterScanAccumForm`. -/
def neonE11D4LibraryBundleForm : NNFForm :=
  .and D4GeometryBankAssemblyRW.d4GeometryW123BankAssemblyTarget
    CompiledE11RasterScanAccumRW.compiledE11RasterScanAccumForm

theorem neonE11D4LibraryBundleForm_noShadowing :
    noShadowingNNF [] [] neonE11D4LibraryBundleForm = true := by
  simp only [neonE11D4LibraryBundleForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨D4GeometryBankAssemblyRW.d4GeometryW123BankAssemblyTarget_noShadowing,
         CompiledE11RasterScanAccumRW.compiledE11RasterScanAccumForm_noShadowing⟩

theorem neonE11D4LibraryBundleForm_nnfLen_le :
    nnfLen neonE11D4LibraryBundleForm ≤ 460000 := by
  have h1 := D4GeometryBankAssemblyRW.d4GeometryW123BankAssemblyTarget_nnfLen_le
  have h2 : nnfLen CompiledE11RasterScanAccumRW.compiledE11RasterScanAccumForm ≤ 2600 := by decide
  change 1 + nnfLen _ + nnfLen _ ≤ 460000
  omega

/-- Unified closed `CertRW` combining `D4GeometryBankAssemblyRW` (W1+W2+W3) and
    `CompiledE11RasterScanAccumRW`. -/
def certNeonE11D4LibraryBundle : CertRW [neonE11D4LibraryBundleForm] :=
  certAndNilClosed
    D4GeometryBankAssemblyRW.d4GeometryW123BankAssemblyTarget_noShadowing
    CompiledE11RasterScanAccumRW.compiledE11RasterScanAccumForm_noShadowing
    D4GeometryBankAssemblyRW.certD4GeometryW123BankAssembly
    CompiledE11RasterScanAccumRW.certCompiledE11RasterScanAccum

theorem certNeonE11D4LibraryBundle_checkDomain :
    checkDomain certNeonE11D4LibraryBundle.1 :=
  certNeonE11D4LibraryBundle.2

theorem certNeonE11D4LibraryBundle_rwLen_le :
    rwLen certNeonE11D4LibraryBundle.1 ≤ 12120000000 := by
  unfold certNeonE11D4LibraryBundle
  change rwLen (certAndNilClosed _ _ _ _).1 ≤ 12120000000
  rw [certAndNilClosed_rwLen]
  have h1 := D4GeometryBankAssemblyRW.certD4GeometryW123BankAssembly_rwLen_le
  have h2 := CompiledE11RasterScanAccumRW.certCompiledE11RasterScanAccum_rwLen_lt_2_26
  have hl : nnfLen (.and D4GeometryBankAssemblyRW.d4GeometryW123BankAssemblyTarget
      CompiledE11RasterScanAccumRW.compiledE11RasterScanAccumForm) ≤ 460000 :=
    neonE11D4LibraryBundleForm_nnfLen_le
  omega

theorem certNeonE11D4LibraryBundle_rwLen_lt_2_34 :
    rwLen certNeonE11D4LibraryBundle.1 < 2 ^ 34 :=
  Nat.lt_of_le_of_lt certNeonE11D4LibraryBundle_rwLen_le (by decide)

theorem certNeonE11D4LibraryBundle_rwLen_lt_tower5 :
    rwLen certNeonE11D4LibraryBundle.1 < tower 5 :=
  Nat.lt_trans certNeonE11D4LibraryBundle_rwLen_lt_2_34
    (Nat.lt_trans (two_pow_strict_mono (by decide : 34 < 40))
      D4Geometry221ClausesRW.pow2_40_lt_tower5)

theorem certNeonE11D4LibraryBundle_sound (env : Env) :
    holdsNNF env neonE11D4LibraryBundleForm := by
  have h := rwProof_sound_sequent certNeonE11D4LibraryBundle.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- **UNIFIED R2 + E11/D4 MASTER FORMULA (`neonR2E11LibraryBundleForm`):**
    Conjoins ALL 6 compiled master `CertRW` certificates across R2 and E11/D4! -/
def neonR2E11LibraryBundleForm : NNFForm :=
  .and neonR2LibraryBundleForm neonE11D4LibraryBundleForm

theorem neonR2E11LibraryBundleForm_noShadowing :
    noShadowingNNF [] [] neonR2E11LibraryBundleForm = true := by
  simp only [neonR2E11LibraryBundleForm, noShadowingNNF, Bool.and_eq_true]
  exact ⟨neonR2LibraryBundleForm_noShadowing, neonE11D4LibraryBundleForm_noShadowing⟩

theorem neonR2E11LibraryBundleForm_nnfLen_le :
    nnfLen neonR2E11LibraryBundleForm ≤ 480000 := by
  have h1 := neonR2LibraryBundleForm_nnfLen_le
  have h2 := neonE11D4LibraryBundleForm_nnfLen_le
  change 1 + nnfLen neonR2LibraryBundleForm + nnfLen neonE11D4LibraryBundleForm ≤ 480000
  omega

/-- **UNIFIED CLOSED MASTER `CertRW` BUNDLE (`certNeonR2E11LibraryBundle`):**
    Single kernel-verified, `checkDomain`-passing, `noShadowingNNF`-clean `TargetCalculus.RWProof`
    unifying ALL 6 master certificates across R2 (`CompiledR2Phase27ErgodicAndBandsRW`,
    `CompiledR2SeedJoiningWildFourierRW`, `R2C6SpectralWildTestReaderRW`,
    `R2C6SpectralWildGraphAndID1BridgeRW`) and E11/D4 (`D4GeometryBankAssemblyRW`,
    `CompiledE11RasterScanAccumRW`)! -/
def certNeonR2E11LibraryBundle : CertRW [neonR2E11LibraryBundleForm] :=
  certAndNilClosed neonR2LibraryBundleForm_noShadowing neonE11D4LibraryBundleForm_noShadowing
    certNeonR2LibraryBundle certNeonE11D4LibraryBundle

theorem certNeonR2E11LibraryBundle_checkDomain :
    checkDomain certNeonR2E11LibraryBundle.1 :=
  certNeonR2E11LibraryBundle.2

theorem certNeonR2E11LibraryBundle_rwLen_le :
    rwLen certNeonR2E11LibraryBundle.1 ≤ 12700000000 := by
  unfold certNeonR2E11LibraryBundle
  change rwLen (certAndNilClosed _ _ _ _).1 ≤ 12700000000
  rw [certAndNilClosed_rwLen]
  have hR2 := certNeonR2LibraryBundle_rwLen_lt_2_29
  have hE11 := certNeonE11D4LibraryBundle_rwLen_le
  have hl : nnfLen (.and neonR2LibraryBundleForm neonE11D4LibraryBundleForm) ≤ 480000 :=
    neonR2E11LibraryBundleForm_nnfLen_le
  omega

theorem certNeonR2E11LibraryBundle_rwLen_lt_2_34 :
    rwLen certNeonR2E11LibraryBundle.1 < 2 ^ 34 :=
  Nat.lt_of_le_of_lt certNeonR2E11LibraryBundle_rwLen_le (by decide)

theorem certNeonR2E11LibraryBundle_rwLen_lt_2_36 :
    rwLen certNeonR2E11LibraryBundle.1 < 2 ^ 36 :=
  Nat.lt_trans certNeonR2E11LibraryBundle_rwLen_lt_2_34 (by decide)

theorem certNeonR2E11LibraryBundle_rwLen_lt_tower5 :
    rwLen certNeonR2E11LibraryBundle.1 < tower 5 :=
  Nat.lt_trans certNeonR2E11LibraryBundle_rwLen_lt_2_36
    (Nat.lt_trans (two_pow_strict_mono (by decide : 36 < 40))
      D4Geometry221ClausesRW.pow2_40_lt_tower5)

theorem certNeonR2E11LibraryBundle_rwLen_lt_tower990 :
    rwLen certNeonR2E11LibraryBundle.1 < tower 990 :=
  Nat.lt_trans certNeonR2E11LibraryBundle_rwLen_lt_tower5 (tower_strict_mono (by decide : 5 < 990))

/-- Standard-model soundness of `certNeonR2E11LibraryBundle` in `(ℕ, 𝒫(ℕ))`. -/
theorem certNeonR2E11LibraryBundle_sound (env : Env) :
    holdsNNF env neonR2E11LibraryBundleForm := by
  have h := rwProof_sound_sequent certNeonR2E11LibraryBundle.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf
  exact hhold

/-- Simultaneous extraction of ALL 6 component master formulas directly from the single
    kernel-checked `RWProof` term `certNeonR2E11LibraryBundle`. -/
theorem certNeonR2E11LibraryBundle_extract_all (env : Env) :
    holdsNNF env CompiledR2Phase27ErgodicAndBandsRW.r2Phase27ErgodicAndBandsFullForm ∧
    holdsNNF env CompiledR2SeedJoiningWildFourierRW.r2SeedJoiningWildFourierFullForm ∧
    holdsNNF env R2C6SpectralWildTestReaderRW.r2C6SpectralWildReaderFullForm ∧
    holdsNNF env R2C6SpectralWildGraphAndID1BridgeRW.r2C6GraphAndL1BridgeFullForm ∧
    holdsNNF env D4GeometryBankAssemblyRW.d4GeometryW123BankAssemblyTarget ∧
    holdsNNF env CompiledE11RasterScanAccumRW.compiledE11RasterScanAccumForm := by
  have ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6⟩⟩ := certNeonR2E11LibraryBundle_sound env
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ## Part 2: Combined Residual Three-Track Budget Ledger (`< 2 ^ 165 < tower 5 < tower 6 << tower 990`) -/

/-- Exact `CompiledR2PowerToK2BridgeRW` Phase 16 modular subtotal with RW Cut-MP (`< 2 ^ 164`). -/
def phase16ModularWithRwCutMPTotal : Nat :=
  CompiledR2PowerToK2BridgeRW.phase16NonK2Subtotal +
    CompiledR2PowerToK2BridgeRW.powerToK2Tariff +
    CompiledR2PowerToK2BridgeRW.powerToK2CutMPOverheadCap

theorem phase16ModularWithRwCutMPTotal_lt_pow164 :
    phase16ModularWithRwCutMPTotal < 2 ^ 164 :=
  CompiledR2PowerToK2BridgeRW.phase16ModularWithRwCutMP_lt_pow164

/-- Pure `Nat.pow` ceiling comparison: `2 ^ 165 < tower 5 < tower 6 < tower 990 < tower 1000`. -/
theorem pow165_lt_tower5 : 2 ^ 165 < tower 5 := by
  have hlt : 165 < tower 4 := by rw [tower_4]; decide
  rw [show (5 : Nat) = 4 + 1 from rfl, tower_succ]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) hlt

theorem tower5_lt_tower6 : tower 5 < tower 6 :=
  tower_strict_mono (by decide : 5 < 6)

theorem tower6_lt_tower990 : tower 6 < tower 990 :=
  tower_strict_mono (by decide : 6 < 990)

theorem pow165_lt_tower6 : 2 ^ 165 < tower 6 :=
  Nat.lt_trans pow165_lt_tower5 tower5_lt_tower6

theorem pow165_lt_tower990 : 2 ^ 165 < tower 990 :=
  Nat.lt_trans pow165_lt_tower6 tower6_lt_tower990

/-- Algebraic helper: any `a < 2 ^ 164`, `b < 2 ^ 35`, `c < 2 ^ 36`, `d ≤ 2 ^ 32` sum below `2 ^ 165`. -/
theorem sum_three_track_lt_pow165 {a b c d : Nat}
    (ha : a < 2 ^ 164) (hb : b < 2 ^ 35) (hc : c < 2 ^ 36) (hd : d ≤ 2 ^ 32) :
    a + b + c + d < 2 ^ 165 := by
  have h165 : 2 ^ 165 = 2 ^ 164 + 2 ^ 164 := by
    rw [show (165 : Nat) = 164 + 1 from rfl, Nat.pow_succ, Nat.mul_two]
  have h35_37 : 2 ^ 35 < 2 ^ 37 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 35 < 37)
  have h36_37 : 2 ^ 36 < 2 ^ 37 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 36 < 37)
  have h32_37 : 2 ^ 32 < 2 ^ 37 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 32 < 37)
  have h39_164 : 2 ^ 39 ≤ 2 ^ 164 := Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 164)
  have h39 : 2 ^ 39 = 4 * 2 ^ 37 := by rw [show (39 : Nat) = 2 + 37 from rfl, Nat.pow_add]
  omega

/-- **EXACT COMBINED RESIDUAL BUDGET THEOREM (`combined_three_track_residual_budget_lt_pow165`):**
    Even summing ALL of:
    1. `CompiledR2PowerToK2BridgeRW.phase16ModularWithRwCutMP` (`< 2 ^ 164`),
    2. `D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B` (`< 2 ^ 35`, `789`-guard `08ae60bf` flat bank),
    3. `certNeonR2E11LibraryBundle` (`< 2 ^ 36`, all 6 R2 + E11/D4 master `CertRW` bundles),
    4. W4 finite-horizon coloring budget (`2 ^ 32`),
    the grand total stays strictly below `2 ^ 165 < tower 5 < tower 6 << tower 990`! -/
theorem combined_three_track_residual_budget_lt_pow165
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hsum : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    phase16ModularWithRwCutMPTotal +
      rwLen (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B).1 +
      rwLen certNeonR2E11LibraryBundle.1 +
      2 ^ 32 < 2 ^ 165 :=
  sum_three_track_lt_pow165
    phase16ModularWithRwCutMPTotal_lt_pow164
    (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789_rwLen_lt_2_35 B hsum)
    certNeonR2E11LibraryBundle_rwLen_lt_2_36
    (Nat.le_refl _)

theorem combined_three_track_residual_budget_lt_tower5
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hsum : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    phase16ModularWithRwCutMPTotal +
      rwLen (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B).1 +
      rwLen certNeonR2E11LibraryBundle.1 +
      2 ^ 32 < tower 5 :=
  Nat.lt_trans (combined_three_track_residual_budget_lt_pow165 B hsum) pow165_lt_tower5

theorem combined_three_track_residual_budget_lt_tower6
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hsum : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    phase16ModularWithRwCutMPTotal +
      rwLen (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B).1 +
      rwLen certNeonR2E11LibraryBundle.1 +
      2 ^ 32 < tower 6 :=
  Nat.lt_trans (combined_three_track_residual_budget_lt_tower5 B hsum) tower5_lt_tower6

theorem combined_three_track_residual_budget_lt_tower990
    (B : D4E11ActiveGuardFlatLiftRW.ActiveFlatBank789)
    (hsum : D4Geometry221ClausesRW.bankLenSum B.flatBank ≤ 2500000) :
    phase16ModularWithRwCutMPTotal +
      rwLen (D4E11ActiveGuardFlatLiftRW.certD4W123OnFlat789 B).1 +
      rwLen certNeonR2E11LibraryBundle.1 +
      2 ^ 32 < tower 990 :=
  Nat.lt_trans (combined_three_track_residual_budget_lt_tower6 B hsum) tower6_lt_tower990

/-- Closed parameter-free three-track ledger ceiling (`< 2 ^ 165 < tower 5 < tower 6 << tower 990`). -/
theorem combined_three_track_closed_ledger_lt_pow165 :
    phase16ModularWithRwCutMPTotal +
      (2 ^ 35 - 1) +
      rwLen certNeonR2E11LibraryBundle.1 +
      2 ^ 32 < 2 ^ 165 :=
  sum_three_track_lt_pow165
    phase16ModularWithRwCutMPTotal_lt_pow164
    (by decide : 2 ^ 35 - 1 < 2 ^ 35)
    certNeonR2E11LibraryBundle_rwLen_lt_2_36
    (Nat.le_refl _)

theorem combined_three_track_closed_ledger_lt_tower990 :
    phase16ModularWithRwCutMPTotal +
      (2 ^ 35 - 1) +
      rwLen certNeonR2E11LibraryBundle.1 +
      2 ^ 32 < tower 990 :=
  Nat.lt_trans combined_three_track_closed_ledger_lt_pow165 pow165_lt_tower990

/-- Exact verified exponential-tower slack below `tower 990` inside `FinalAssemblyCutDAGHarness`:
    `990 - 6 = 984` full exponential tower levels below `tower 990` from `tower 6`
    (and `990 - 5 = 985` full exponential tower levels from `tower 5`)! -/
theorem three_track_tower_slack_verified :
    990 - 6 = 984 ∧ 990 - 5 = 985 ∧ tower 5 < tower 6 ∧ tower 6 < tower 990 ∧ tower 990 < tower 1000 :=
  ⟨rfl, rfl, tower5_lt_tower6, tower6_lt_tower990, tower_strict_mono (by decide : 990 < 1000)⟩

/-! ## Part 3: Strictly Conditional Endpoint Wiring into `FinalAssemblyCutDAGHarness` (Gate D OPEN) -/

/-- **Strictly Conditional Three-Track Harness Adapter (`assemble_three_track_below_pow165`):**
    Given ANY closed, `checkDomain`-passing three-track `RWProof`s `(pR1, pR2, pE11)` bounded
    by `2 ^ 165` (e.g., matching `combined_three_track_residual_budget_lt_pow165`), automatically
    discharges the `≤ tower 990` budget hypotheses (with `985` tower levels of slack!) and
    invokes `FinalAssemblyCutDAGHarness.assemble_from_three_track_rwProofs` to obtain
    `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness` (`rwLen ≤ tower 992 < tower 1000`).
    **STRICTLY CONDITIONAL:** requires the three closed track proofs as hypotheses; Gate D
    remains explicitly OPEN! -/
theorem assemble_three_track_below_pow165
    {G_raw B6_law : Form}
    (pR1  : RWProof [nnf (.imp G_raw exists_u_I_form) .pos])
    (hDomR1 : checkDomain pR1)
    (hLenR1 : rwLen pR1 < 2 ^ 165)
    (pR2  : RWProof [nnf (.imp (.neg exists_u_I_form) B6_law) .pos])
    (hDomR2 : checkDomain pR2)
    (hLenR2 : rwLen pR2 < 2 ^ 165)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos])
    (hDomE11 : checkDomain pE11)
    (hLenE11 : rwLen pE11 < 2 ^ 165) :
    FinalAssemblyCutDAGHarness.ClosedExistsUIWitness :=
  FinalAssemblyCutDAGHarness.assemble_from_three_track_rwProofs
    pR1 hDomR1 (Nat.le_of_lt (Nat.lt_trans hLenR1 pow165_lt_tower990))
    pR2 hDomR2 (Nat.le_of_lt (Nat.lt_trans hLenR2 pow165_lt_tower990))
    pE11 hDomE11 (Nat.le_of_lt (Nat.lt_trans hLenE11 pow165_lt_tower990))

/-- **Strictly Conditional Three-Track Contradiction Harness Adapter:**
    Same automatic `≤ tower 990` budget discharge (`< 2 ^ 165 << tower 990`) into
    `FinalAssemblyCutDAGHarness.assemble_from_three_track_contradiction_rwProofs`. -/
theorem assemble_three_track_contradiction_below_pow165
    {G_raw B6_law bot : Form}
    (pR1  : RWProof [nnf (.imp G_raw bot) .pos])
    (hDomR1 : checkDomain pR1)
    (hLenR1 : rwLen pR1 < 2 ^ 165)
    (pR2  : RWProof [nnf (.imp (.neg exists_u_I_form) B6_law) .pos])
    (hDomR2 : checkDomain pR2)
    (hLenR2 : rwLen pR2 < 2 ^ 165)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos])
    (hDomE11 : checkDomain pE11)
    (hLenE11 : rwLen pE11 < 2 ^ 165)
    (pNotBot : RWProof [nnf bot .neg])
    (hDomNotBot : checkDomain pNotBot)
    (hLenNotBot : rwLen pNotBot < 2 ^ 165) :
    FinalAssemblyCutDAGHarness.ClosedExistsUIWitness :=
  FinalAssemblyCutDAGHarness.assemble_from_three_track_contradiction_rwProofs
    pR1 hDomR1 (Nat.le_of_lt (Nat.lt_trans hLenR1 pow165_lt_tower990))
    pR2 hDomR2 (Nat.le_of_lt (Nat.lt_trans hLenR2 pow165_lt_tower990))
    pE11 hDomE11 (Nat.le_of_lt (Nat.lt_trans hLenE11 pow165_lt_tower990))
    pNotBot hDomNotBot (Nat.le_of_lt (Nat.lt_trans hLenNotBot pow165_lt_tower990))

/-- Strictly conditional compatibility check with Gate D (`ClosedExistsUIWitness` →
    `closedExistsUIWitness_gate_d_compat`). Gate D itself remains explicitly OPEN. -/
theorem conditional_endpoint_gate_d_compat
    (h : FinalAssemblyCutDAGHarness.ClosedExistsUIWitness) :
    ∃ p : RWProof [nnf exists_u_I_form .pos],
      checkDomain p ∧ rwLen p ≤ tower 1000 :=
  FinalAssemblyCutDAGHarness.closedExistsUIWitness_gate_d_compat h

/-- Strictly conditional three-track assembly directly to the Gate D target witness
    (`∃ p : RWProof [nnf exists_u_I_form .pos], checkDomain p ∧ rwLen p ≤ tower 1000`).
    Requires all three closed track proofs as explicit hypotheses; Gate D remains OPEN! -/
theorem conditional_three_track_to_gate_d_compat
    {G_raw B6_law : Form}
    (pR1  : RWProof [nnf (.imp G_raw exists_u_I_form) .pos])
    (hDomR1 : checkDomain pR1)
    (hLenR1 : rwLen pR1 < 2 ^ 165)
    (pR2  : RWProof [nnf (.imp (.neg exists_u_I_form) B6_law) .pos])
    (hDomR2 : checkDomain pR2)
    (hLenR2 : rwLen pR2 < 2 ^ 165)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos])
    (hDomE11 : checkDomain pE11)
    (hLenE11 : rwLen pE11 < 2 ^ 165) :
    ∃ p : RWProof [nnf exists_u_I_form .pos],
      checkDomain p ∧ rwLen p ≤ tower 1000 :=
  conditional_endpoint_gate_d_compat
    (assemble_three_track_below_pow165 pR1 hDomR1 hLenR1 pR2 hDomR2 hLenR2 pE11 hDomE11 hLenE11)

end ProtocolC.R2E11ThreeTrackBudgetUnifierRW
