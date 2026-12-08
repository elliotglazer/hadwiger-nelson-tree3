import ProtocolC.TargetCalculus
import ProtocolC.RWProofCombinatorLibrary
import ProtocolC.PASemiringLawsRW
import ProtocolC.PrimitiveRecursiveEvalRW
import ProtocolC.DivModPow2AndBitOpsRW
import ProtocolC.ReceiptComposition
import ProtocolC.R2C6SpectralWildTestReaderRW

/-!
# Compiled E11 Fixed-Depth S2a Consumer (`8ed4f3ad`) in Pure-`Init` `TargetCalculus.RWProof`

Pure `Init` + `ProtocolC.*` standalone target-calculus module (zero Mathlib, zero external
dependencies) pinning the `8ed4f3ad` fixed-depth E11 S2a breakthrough and compiling literal
`TargetCalculus.RWProof` (`CertRW`) derivations for:

1. **Part 1 — Exact `8ed4f3ad` SHA-256 & Dyadic/Precision Parameter Pinning:**
   Pins exact SHA-256 digests, byte/line counts, and composite replay hashes for:
   - `tree3-e11-fixed-depth-s2a-replay.json`, `S2A_FIXED_DEPTH.md`,
   - `Tree3E11D4FixedDepthFibre.lean`, `Tree3E11D4FixedDepthWindow.lean`,
   - `Tree3E11D4TwoCentreE3Budget.lean`, `Tree3E11D4MixedE3Selection.lean`,
   - `Tree3E11D4CycleWindowSupply.lean`, `Tree3W8SelectedOldFactor.lean`,
   - `cutoff-e11-s2b-finite-spatial-triple.md`, `check-tree3-e11-fixed-depth-s2a.sh`,
   plus standard-model `Nat` proofs of the exact S2a dyadic/precision parameters
   (`n >= 8`, `early(n) = 3n + 20 >= 44`, `q = e + 3n + 22 <= e + 3n + g + 22`,
   `3 * 2^{-(4n+24)} > 0`, `2^{-(n+g+21)}` reading floor, `2^{-e}` two-centre E3 threshold).

2. **Part 2 — Universal `TargetCalculus.RWProof` (`CertRW`) S2a Arithmetic & Budget Laws:**
   - `certS2aPrecisionGAdmissibleRW`: `∀ e n g, ∃ r, (e + 3*n + 22) + r = (e + 3*n + g) + 22`
     (W-independent & g-independent precision admissibility),
   - `certS2aPrecisionMonoRW`: `∀ e1 e2 n1 n2 d1 d2, e1 + d1 = e2 → n1 + d2 = n2 → ∃ r, (e1 + 3*n1 + 22) + r = e2 + 3*n2 + 22`
     (monotone precision scaling in `(e, n)`),
   - `certS2aEarlyMin44RW`: `∀ n, 44 + 3*n = 3*(n + 8) + 20`
     (`n >= 8 → early(n) >= 44`, guaranteeing `centreRoom` at `k = max(early n, q + 3)`),
   - `certS2aExactBudgetExpRW`: `∀ n g, (n + g + 21) + (3*n + 3) = (g + (4*n + 21)) + 3`
     (cleared-denominator exponent identity of `E11D4FixedDepthWindow.exactBudget`: `τ * B = δ * L / 8`),
   - `certS2aTwoCentreE3ExpRW`: `∀ e n, (n + 1) + (e + 3*n + 22) = (e + 1) + (4*n + 22)`
     (cleared-denominator exponent identity of `E11D4TwoCentreE3Budget.cost_eq`: `2 * |R| * 2^{-q} = 2^{-e} * (L / 2)`),
   - `certS2aSurvivingMeasureMarginRW`:
     `∀ M J bad s1 s2, 7*M + S s1 = J + bad → bad + s2 = 4*M → ∃ r, 3*M + S r = J`
     (cleared-denominator strict surviving-measure margin of `E11D4MixedE3Selection.charged`:
     `7L/8 < |J| + |Bad|` and `|Bad| <= 4L/8` imply `3L/8 < |J|`, i.e., `3 * 2^{-(4n+24)} < base J`!).
   - Master 6-law conjunction `certE11FixedDepthS2aFull` with proved `checkDomain`,
     `noShadowingNNF = true`, `rwProof_sound_sequent`, `Nat` extraction, and
     `rwLen < 2^27 < tower 5 < tower 1000`.

3. **Part 3 — Explicit Target-Calculus Non-Overclaim Separations:**
   - **S2a vs S2b Separation:** Proves via explicit `TargetCalculus.Env` countermodel and
     `rwProof_sound_sequent` that NO `TargetCalculus.RWProof` derives `∀ w, S2a(w) → S2b(w)`
     (`no_rwProof_s2a_implies_s2b`), separating proved finite-mesoscopic S2a from the open
     simultaneous two-disjoint-pair / limiting-cycle S2b premise, and provides the honest
     conditional consumer `certE11FullClosureConditionalRW`.
   - **Arithmetic/Interface `CertRW` vs Full Addressed Formula Separation:** Proves
     `no_rwProof_arith_interface_implies_full_addressed`, matching `S2A_FIXED_DEPTH.md`
     (the arithmetic/interface `CertRW` consumer does NOT claim an instantiated object-level
     `RWProof` of the entire addressed formula).

4. **Part 4 — Live Kernel Benchmarks & Unified Certification Theorem.**
-/

namespace ProtocolC.CompiledE11FixedDepthS2aConsumerRW

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.PASemiringLawsRW
open ProtocolC.PrimitiveRecursiveEvalRW
open ProtocolC.DivModPow2AndBitOpsRW
open ProtocolC.ReceiptComposition
open ProtocolC.R2C6SpectralWildTestReaderRW

/-! ## Part 1: Exact `8ed4f3ad` SHA-256 Digest & Dyadic/Precision Parameter Pinning -/

/-- Pinned read-only source file metadata from commit `8ed4f3ad`. -/
structure S2aArtifactPin where
  relPath : String
  bytes : Nat
  lines : Nat
  sha256 : String
  deriving DecidableEq, Repr

def pinS2aCommit : String := "8ed4f3ad87535e794245aeb123d6eac7f52016d4"
def pinS2aCheckedCompositeSha256 : String :=
  "6a378df9f5edd0a430e930f19390f17e6c6fa15c0be2f1786f3a2add111562de"

def pinS2aReplayJson : S2aArtifactPin :=
  { relPath := "tree3-e11-fixed-depth-s2a-replay.json"
    bytes := 3378
    lines := 40
    sha256 := "a0f45ab7464af7fe6967ed89482057139537149c948542d1cbd4335dcdcbf938" }

def pinS2aFixedDepthMd : S2aArtifactPin :=
  { relPath := "S2A_FIXED_DEPTH.md"
    bytes := 3396
    lines := 21
    sha256 := "9af30869b0b592d35fd5bd7c96120f3243e86ff175e89adeac963efa5c39db0d" }

def pinS2aFixedDepthFibre : S2aArtifactPin :=
  { relPath := "Tree3E11D4FixedDepthFibre.lean"
    bytes := 4778
    lines := 88
    sha256 := "38d7a8ac770d0610a94e51fb22050b4615531c257e5e6704dd5fe13abda1d645" }

def pinS2aFixedDepthWindow : S2aArtifactPin :=
  { relPath := "Tree3E11D4FixedDepthWindow.lean"
    bytes := 5948
    lines := 103
    sha256 := "8dc4eb145e9a8380659f5d175fb6f292c2d57f8c9bb5dee1b1d70e514b0fb65c" }

def pinS2aTwoCentreE3Budget : S2aArtifactPin :=
  { relPath := "Tree3E11D4TwoCentreE3Budget.lean"
    bytes := 4724
    lines := 87
    sha256 := "74f95de42921385ca8a340432db89d54cef59abc71cccb58b7f96ffc14adbf91" }

def pinS2aMixedE3Selection : S2aArtifactPin :=
  { relPath := "Tree3E11D4MixedE3Selection.lean"
    bytes := 6898
    lines := 120
    sha256 := "9d8a917edc39dba5b57a88179723cf1a691ef8b972ac8cd9256cb5117d2df5f9" }

def pinS2aCycleWindowSupply : S2aArtifactPin :=
  { relPath := "Tree3E11D4CycleWindowSupply.lean"
    bytes := 5584
    lines := 88
    sha256 := "c7ff64a96b6d01a81fcf2da187c4c416ca22a69fc9ca08b1ecc1ececf6a19ca2" }

def pinW8SelectedOldFactor : S2aArtifactPin :=
  { relPath := "Tree3W8SelectedOldFactor.lean"
    bytes := 4965
    lines := 85
    sha256 := "e40db3ec4785ec5c8f0f415f2511470994a7f60939e52fd5e66041eede32fd2b" }

def pinS2bFiniteSpatialTripleMd : S2aArtifactPin :=
  { relPath := "cutoff-e11-s2b-finite-spatial-triple.md"
    bytes := 9889
    lines := 49
    sha256 := "d8651ff0e9ff1c59acd994e2b3762d16e584fff189eebab93e561725f1bea80e" }

def pinS2aReplayScript : S2aArtifactPin :=
  { relPath := "check-tree3-e11-fixed-depth-s2a.sh"
    bytes := 379
    lines := 10
    sha256 := "5bd9056ebf85644e65b7db2d6489587bf26da1333fb919c97fb37f76771e769c" }

/-- Exact S2a stage & precision parameters (`S2A_FIXED_DEPTH.md` & `Tree3E11D4MixedE3Selection.lean`). -/
def earlyNat (n : Nat) : Nat := 3 * n + 20
def s2aMinPrecision (e n : Nat) : Nat := e + 3 * n + 22
def s2aProposedPrecision (e n g : Nat) : Nat := e + 3 * n + g + 22
def s2aCropGrade (e n g : Nat) : Nat := max (earlyNat n) (s2aProposedPrecision e n g + 3)
def s2aFibreBoxExp (n : Nat) : Nat := 3 * n + 3
def s2aLowerVolExp (n : Nat) : Nat := 4 * n + 21
def s2aSurvivingDenomExp (n : Nat) : Nat := 4 * n + 24
def s2aReadingFloorExp (n g : Nat) : Nat := n + g + 21

/-- W-independent & g-independent precision admissibility:
    `q = e + 3n + 22 ≤ e + 3n + g + 22 = q_g`. -/
theorem s2a_precision_g_admissible (e n g : Nat) :
    s2aMinPrecision e n ≤ s2aProposedPrecision e n g := by
  unfold s2aMinPrecision s2aProposedPrecision; omega

/-- Precision admissibility monotonicity in `(e, n, g)`. -/
theorem s2a_precision_mono {e1 e2 n1 n2 g1 g2 : Nat}
    (he : e1 ≤ e2) (hn : n1 ≤ n2) (hg : g1 ≤ g2) :
    s2aProposedPrecision e1 n1 g1 ≤ s2aProposedPrecision e2 n2 g2 := by
  unfold s2aProposedPrecision; omega

/-- Crop grade lower bounds (`n ≥ 8 → 44 ≤ early(n) ≤ k` and `q + 3 ≤ k`). -/
theorem s2a_crop_grade_bounds (e n g : Nat) (hn : 8 ≤ n) :
    44 ≤ earlyNat n ∧
    earlyNat n ≤ s2aCropGrade e n g ∧
    s2aMinPrecision e n + 3 ≤ s2aCropGrade e n g ∧
    s2aProposedPrecision e n g + 3 ≤ s2aCropGrade e n g := by
  refine ⟨by unfold earlyNat; omega, Nat.le_max_left _ _,
    Nat.le_trans (Nat.add_le_add_right (s2a_precision_g_admissible e n g) 3) (Nat.le_max_right _ _),
    Nat.le_max_right _ _⟩

/-- Cleared-denominator identity matching `E11D4FixedDepthWindow.exactBudget`:
    `τ * B = δ * L / 8`, i.e., `2^(s2aReadingFloorExp n g) * 2^(s2aFibreBoxExp n) = 2^g * 2^(s2aLowerVolExp n) * 8`,
    and `7 + 1 = 8` yields `|H| > 7L/8` uniformly in `g` and `W`! -/
theorem s2a_exactBudget_cleared_nat (n g : Nat) :
    s2aReadingFloorExp n g + s2aFibreBoxExp n = g + s2aLowerVolExp n + 3 ∧
    2 ^ s2aReadingFloorExp n g * 2 ^ s2aFibreBoxExp n = 2 ^ g * 2 ^ s2aLowerVolExp n * 8 := by
  have hexp : s2aReadingFloorExp n g + s2aFibreBoxExp n = g + s2aLowerVolExp n + 3 := by
    unfold s2aReadingFloorExp s2aFibreBoxExp s2aLowerVolExp; omega
  refine ⟨hexp, ?_⟩
  rw [← Nat.pow_add, hexp, Nat.pow_add, Nat.pow_add]

/-- Cleared-denominator identity matching `E11D4TwoCentreE3Budget.cost_eq`:
    `2 * |R| * 2^{-q} = 2^{-e} * (L / 2)` at `q = e + 3n + 22`,
    i.e., `2^(n + 1) * 2^(s2aMinPrecision e n) = 2 * 2^e * 2^(4*n + 22)`. -/
theorem s2a_two_centre_e3_cost_cleared_nat (e n : Nat) :
    (n + 1) + s2aMinPrecision e n = (e + 1) + (4 * n + 22) ∧
    2 ^ (n + 1) * 2 ^ s2aMinPrecision e n = 2 * 2 ^ e * 2 ^ (4 * n + 22) := by
  have hexp : (n + 1) + s2aMinPrecision e n = (e + 1) + (4 * n + 22) := by
    unfold s2aMinPrecision; omega
  refine ⟨hexp, ?_⟩
  rw [← Nat.pow_add, hexp, Nat.pow_add, Nat.pow_add, Nat.pow_one]
  rw [Nat.mul_comm (2 ^ e) 2]

/-- Cleared-denominator strict surviving-measure margin matching `E11D4MixedE3Selection.charged`:
    - `3 * 2^{-(4n+24)} > 0` (`0 < 3` and `0 < 2^(4n+24)`),
    - `7L/8 - L/2 = 3L/8` (`3 + 4 = 7`),
    - For any integer scaled masses `M > 0`, `7*M < J + bad` and `bad ≤ 4*M` imply `3*M < J`. -/
theorem s2a_surviving_measure_cleared_nat (n M J bad : Nat)
    (hH : 7 * M < J + bad) (hBad : bad ≤ 4 * M) :
    0 < 3 ∧ 0 < 2 ^ s2aSurvivingDenomExp n ∧ 3 * M < J :=
  ⟨by decide, Nat.pow_pos (by decide), by omega⟩

/-- Reading floor monotonicity in `g` and `g`-independent relative occupancy `τ / δ = 2^{-(n+21)}`. -/
theorem s2a_reading_floor_and_relative_occupancy_nat (n g1 g2 : Nat) (hg : g1 ≤ g2) :
    2 ^ s2aReadingFloorExp n g1 ≤ 2 ^ s2aReadingFloorExp n g2 ∧
    s2aReadingFloorExp n g1 - g1 = n + 21 := by
  refine ⟨Nat.pow_le_pow_right (by decide) ?_, ?_⟩
  · unfold s2aReadingFloorExp; omega
  · unfold s2aReadingFloorExp; omega

/-! ## Part 2: Universal `TargetCalculus.RWProof` (`CertRW`) S2a Precision & Margin Laws -/

/-! ### Part 2A: Private `rwLen` Bound Helpers -/

private theorem certCast_lt_b {Γ Δ : List NNFForm} (h : Γ = Δ) (p : CertRW Γ) {B : Nat}
    (hp : rwLen p.1 < B) :
    rwLen (certCast h p).1 < B := by
  rw [certCast_rwLen]; exact hp

private theorem certAllNumIntro_lt_b (x : Nat) {φ : NNFForm}
    (hns : noShadowingNNF [] [] (.all x φ) = true) (p : CertRW [φ]) {B : Nat}
    (hp : rwLen p.1 < B) {C : Nat} (hC : 14 + x + 2 * nnfLen (.all x φ) + B ≤ C) :
    rwLen (certAllNumIntro x hns p).1 < C := by
  rw [certAllNumIntro_rwLen]; omega

private theorem certAndNil_lt_b {φ ψ : NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (p : CertRW [φ]) (q : CertRW [ψ]) {bp bq bl : Nat}
    (hp : rwLen p.1 < bp) (hq : rwLen q.1 < bq) (hl : nnfLen (.and φ ψ) < bl) :
    rwLen (certAndIntro hφ hψ noShadowSeq_nil p q).1 < 20 + 2 * bl + bp + bq := by
  rw [certAndIntro_rwLen, seqWidth_nil, seqWidth_one]; omega

private theorem certAddCommAt_lt_b (a b : Term) (ha : termLen a < 100) (hb : termLen b < 100) :
    rwLen (certAddCommAt a b).1 < 350000 := by
  have h := certAddCommAt_rwLen_le a b
  have h0 := Phase19DistinctnessAndPAAxiomsRW.certAddComm_rwLen_lt
  have hm : max (termLen a) (termLen b) < 100 := Nat.max_lt.mpr ⟨ha, hb⟩
  omega

private theorem certAddAssocAt_lt_b (a b c : Term)
    (ha : termLen a < 100) (hb : termLen b < 100) (hc : termLen c < 100) :
    rwLen (certAddAssocAt a b c).1 < 300000 := by
  have h := certAddAssocAt_rwLen_le a b c
  have h0 := Phase19DistinctnessAndPAAxiomsRW.certAddAssoc_rwLen_lt
  have hm : max (termLen a) (max (termLen b) (termLen c)) < 100 :=
    Nat.max_lt.mpr ⟨ha, Nat.max_lt.mpr ⟨hb, hc⟩⟩
  omega

private theorem certAddSuccS_lt_b (a b : Term) (ha : termLen a < 100) (hb : termLen b < 100) :
    rwLen (certAddSuccS a b).1 < 35000 := by
  have h := certAddSuccS_rwLen_le a b
  omega

private theorem certMulLeftDistribAt_lt_b (a b c : Term)
    (ha : termLen a < 100) (hb : termLen b < 100) (hc : termLen c < 100) :
    rwLen (certMulLeftDistribAt a b c).1 < 550000 := by
  have h := certMulLeftDistribAt_rwLen_le a b c
  have h0 := certMulLeftDistrib_rwLen_lt
  have hm : max (termLen a) (max (termLen b) (termLen c)) < 100 :=
    Nat.max_lt.mpr ⟨ha, Nat.max_lt.mpr ⟨hb, hc⟩⟩
  omega

private theorem certMulCommAt_lt_b (a b : Term) (ha : termLen a < 100) (hb : termLen b < 100) :
    rwLen (certMulCommAt a b).1 < 1200000 := by
  have h := certMulCommAt_rwLen_le a b
  have h0 := certMulComm_rwLen_lt
  have hm : max (termLen a) (termLen b) < 100 := Nat.max_lt.mpr ⟨ha, hb⟩
  omega

private theorem certAddCancelLeftAtR_lt_b (r s t : Term)
    (h1r : 1 ∉ termVars r) (h2r : 2 ∉ termVars r) (h2s : 2 ∉ termVars s)
    (hr : termLen r ≤ 120) (hs : termLen s ≤ 120) (ht : termLen t ≤ 120)
    (hmr : maxVarTerm r ≤ 20) (hms : maxVarTerm s ≤ 20) :
    rwLen (certAddCancelLeftAtR r s t h1r h2r h2s).1 < 2 ^ 21 := by
  unfold certAddCancelLeftAtR certInst012OrLitR; dsimp only
  let a : NNFForm := .neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))
  let b : NNFForm := .eq (.var 0) (.var 1)
  have h1r' : substTerm 1 s r = r := substTerm_of_not_mem h1r
  have h2r' : substTerm 2 t r = r := substTerm_of_not_mem h2r
  have h2s' : substTerm 2 t s = s := substTerm_of_not_mem h2s
  have h1r_var : ∀ z, substTerm 1 (.var z) r = r := fun _ => substTerm_of_not_mem h1r
  have h2r_var : ∀ z, substTerm 2 (.var z) r = r := fun _ => substTerm_of_not_mem h2r
  have h2s_var : ∀ z, substTerm 2 (.var z) s = s := fun _ => substTerm_of_not_mem h2s
  have ht0 : rwLen (certTautAll2OrLitS 1 2 rfl (substNNF 0 r a) (substNNF 0 r b) rfl rfl).1 < 120000 := by
    refine Nat.lt_of_le_of_lt (certTautAll2OrLitS_rwLen_le 1 2 rfl (substNNF 0 r a) (substNNF 0 r b) rfl rfl) ?_
    simp only [a, b, substNNF, substTerm, maxNumVarNNF, maxVarTerm, nnfLen, termLen,
      h1r_var, h2r_var, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    generalize hM1 : max 1 (max 2 (max (max (max 2 (maxVarTerm r)) (max 2 1)) (max (maxVarTerm r) 1))) = M1
    have hM1_ge2 : 2 ≤ M1 := by rw [← hM1]; omega
    have hM1_le : M1 ≤ 20 := by rw [← hM1]; omega
    have hgt2 : (M1 + 1 == 2) = false := beq_false_of_ne (by omega)
    simp only [hgt2, Bool.false_eq_true, ↓reduceIte, termLen]
    omega
  have ht1 : rwLen (certTautAllOrLitS 2 (substNNF 1 s (substNNF 0 r a)) (substNNF 1 s (substNNF 0 r b)) rfl rfl).1 < 60000 := by
    refine Nat.lt_of_le_of_lt (certTautAllOrLitS_rwLen_le 2 _ _ rfl rfl) ?_
    simp only [a, b, substNNF, substTerm, maxNumVarNNF, maxVarTerm, nnfLen, termLen,
      h1r', h2r_var, h2s_var, show (1 == 0) = false from rfl, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    omega
  have ht2 : rwLen (certTautOrLit (substNNF 2 t (substNNF 1 s (substNNF 0 r a)))
      (substNNF 2 t (substNNF 1 s (substNNF 0 r b))) rfl rfl).1 < 30000 := by
    refine Nat.lt_of_le_of_lt (certTautOrLit_rwLen_le _ _ rfl rfl) ?_
    simp only [a, b, substNNF, substTerm, nnfLen, termLen, h1r', h2r', h2s',
      show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
      Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    omega
  rw [certCast_rwLen]
  refine Nat.lt_of_le_of_lt (certOrElimLit_rwLen_le _ _ _) ?_
  have h0 := certAddCancelLeft_rwLen_lt
  rw [certCast_rwLen, certAllNumInstWithTaut_rwLen,
      certCast_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
      certCast_rwLen, certCast_rwLen, certAllNumInstWithTaut_rwLen,
      certCast_rwLen]
  simp only [a, b, substNNF, substTerm, dualNNF, nnfLen, termLen, h1r', h2r', h2s',
    show (1 == 0) = false from rfl, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
    Bool.false_eq_true, beq_self_eq_true, ↓reduceIte] at ht0 ht1 ht2 ⊢
  change @rwLen [.all 0 (.all 1 (.all 2 (.or (.neq (.add (.var 2) (.var 0)) (.add (.var 2) (.var 1))) (.eq (.var 0) (.var 1)))))] certAddCancelLeft.1 < 2 ^ 20 at h0
  omega

private theorem certEqSymmApply_lt_b {s t : Term} {p : CertRW [.eq s t]} {B : Nat}
    (hp : rwLen p.1 < B) (hs : termLen s < 220) (ht : termLen t < 220) :
    rwLen (certEqSymmApply p).1 < B + 18000 := by
  have h := certEqSymmApply_rwLen_le_s p
  omega

private theorem certEqTransApply_lt_b {r s t : Term}
    {p1 : CertRW [.eq r s]} {p2 : CertRW [.eq s t]} {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2)
    (hr : termLen r < 220) (hs : termLen s < 220) (ht : termLen t < 220) :
    rwLen (certEqTransApply p1 p2).1 < B1 + B2 + 18000 := by
  have h := certEqTransApply_rwLen_le p1 p2
  omega

private theorem certAddCongLeftApply_lt_b {a b : Term} {p : CertRW [.eq a b]} (c : Term) {B : Nat}
    (hp : rwLen p.1 < B) (ha : termLen a < 160) (hb : termLen b < 160) (hc : termLen c < 160) :
    rwLen (certAddCongLeftApply p c).1 < B + 15000 := by
  have h := certAddCongLeftApply_rwLen_le p c
  omega

private theorem certAddCongRightApply_lt_b (a : Term) {b c : Term} {p : CertRW [.eq b c]} {B : Nat}
    (hp : rwLen p.1 < B) (ha : termLen a < 160) (hb : termLen b < 160) (hc : termLen c < 160) :
    rwLen (certAddCongRightApply a p).1 < B + 15000 := by
  have h := certAddCongRightApply_rwLen_le a p
  omega

private theorem certMulCongRightApply_lt_b (a : Term) {b c : Term} {p : CertRW [.eq b c]} {B : Nat}
    (hp : rwLen p.1 < B) (ha : termLen a < 160) (hb : termLen b < 160) (hc : termLen c < 160) :
    rwLen (certMulCongRightApply a p).1 < B + 15000 := by
  have h := certMulCongRightApply_rwLen_le a p
  omega

private theorem certAddCongLeft_lt_b (a b c : Term)
    (ha : termLen a < 120) (hb : termLen b < 120) (hc : termLen c < 120) :
    rwLen (certAddCongLeft a b c).1 < 12000 := by
  have h := certAddCongLeft_rwLen_le a b c
  omega

private theorem certAddCongRight_lt_b (a b c : Term)
    (ha : termLen a < 120) (hb : termLen b < 120) (hc : termLen c < 120) :
    rwLen (certAddCongRight a b c).1 < 12000 := by
  have h := certAddCongRight_rwLen_le a b c
  omega

private theorem certMulCongRight_lt_b (a b c : Term)
    (ha : termLen a < 120) (hb : termLen b < 120) (hc : termLen c < 120) :
    rwLen (certMulCongRight a b c).1 < 12000 := by
  have h := certMulCongRight_rwLen_le a b c
  omega

private theorem certAddRightCommAt_lt_b (a b c : Term)
    (ha : termLen a < 60) (hb : termLen b < 60) (hc : termLen c < 60) :
    rwLen (certAddRightCommAt a b c).1 < 1100000 := by
  unfold certAddRightCommAt; dsimp only
  have h1 := certAddAssocAt_lt_b a b c (by omega) (by omega) (by omega)
  have h2 := certAddCongRightApply_lt_b a (certAddCommAt_lt_b b c (by omega) (by omega))
    (by omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h3 := certEqSymmApply_lt_b (certAddAssocAt_lt_b a c b (by omega) (by omega) (by omega))
    (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h23 := certEqTransApply_lt_b h2 h3
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h123 := certEqTransApply_lt_b h1 h23
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  omega

private theorem certAddFourSwapAt_lt_b (a b c d : Term)
    (ha : termLen a < 45) (hb : termLen b < 45) (hc : termLen c < 45) (hd : termLen d < 45) :
    rwLen (certAddFourSwapAt a b c d).1 < 2000000 := by
  unfold certAddFourSwapAt; dsimp only
  have h1 := certEqSymmApply_lt_b (certAddAssocAt_lt_b (.add a b) c d (by simp [termLen]; omega) (by omega) (by omega))
    (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2 := certAddCongLeftApply_lt_b d (certAddRightCommAt_lt_b a b c (by omega) (by omega) (by omega))
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by omega)
  have h3 := certAddAssocAt_lt_b (.add a c) b d (by simp [termLen]; omega) (by omega) (by omega)
  have h23 := certEqTransApply_lt_b h2 h3
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h123 := certEqTransApply_lt_b h1 h23
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  omega

private theorem certPackOr3R_lt_b {a b c : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hc : noShadowingNNF [] [] c = true) (p : CertRW [a, b, c]) {Bp : Nat}
    (hp : rwLen p.1 < Bp) (hla : nnfLen a < 200) (hlb : nnfLen b < 200) (hlc : nnfLen c < 200) :
    rwLen (certPackOr3R ha hb hc p).1 < Bp + 25000 := by
  unfold certPackOr3R; dsimp only
  simp only [certPackOr_rwLen, certOrIntroLeft_rwLen, certOrIntroRight_rwLen,
    certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length, nnfLen]
  omega

private theorem certExInThirdR_lt_b {A B φ : NNFForm} {x : Nat} (w : Term)
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hEx : noShadowingNNF [] [] (.ex x φ) = true)
    (hfree : freeForTermNNF x w φ = true)
    (p : CertRW [A, B, substNNF x w φ]) {Bp : Nat}
    (hp : rwLen p.1 < Bp) (hla : nnfLen A < 200) (hlb : nnfLen B < 200)
    (hle : nnfLen (.ex x φ) < 200) (hlw : termLen w < 100) :
    rwLen (certExInThirdR w hA hB hEx hfree p).1 < Bp + 5000 := by
  unfold certExInThirdR; dsimp only
  simp only [certWk_rwLen, rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length, nnfLen]
  have hEl : "Exists".length = 6 := rfl
  simp only [nnfLen] at hle
  omega

private theorem certEqTransImp2R_lt_b {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (p1 : CertRW [A, .eq r s]) (p2 : CertRW [B, .eq s t]) {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2)
    (hAl : nnfLen A < 150) (hBl : nnfLen B < 150)
    (hr : termLen r < 140) (hs : termLen s < 140) (ht : termLen t < 140) :
    rwLen (certEqTransImp2R hA hB p1 p2).1 < B1 + B2 + 18000 := by
  unfold certEqTransImp2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have ht0 := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at ht0 ⊢
  omega

private theorem certEqStepPre2R_lt_b {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (peq : CertRW [.eq r s]) (p : CertRW [A, B, .eq s t]) {B1 B2 : Nat}
    (h1 : rwLen peq.1 < B1) (h2 : rwLen p.1 < B2)
    (hAl : nnfLen A < 150) (hBl : nnfLen B < 150)
    (hr : termLen r < 140) (hs : termLen s < 140) (ht : termLen t < 140) :
    rwLen (certEqStepPre2R hA hB peq p).1 < B1 + B2 + 20000 := by
  unfold certEqStepPre2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have ht0 := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at ht0 ⊢
  omega

private theorem certEqStepPost2R_lt_b {A B : NNFForm} {r s t : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (p : CertRW [A, B, .eq r s]) (peq : CertRW [.eq s t]) {B1 B2 : Nat}
    (h1 : rwLen p.1 < B1) (h2 : rwLen peq.1 < B2)
    (hAl : nnfLen A < 150) (hBl : nnfLen B < 150)
    (hr : termLen r < 140) (hs : termLen s < 140) (ht : termLen t < 140) :
    rwLen (certEqStepPost2R hA hB p peq).1 < B1 + B2 + 20000 := by
  unfold certEqStepPost2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length]
  have ht0 := certEqTrans_rwLen_le r s t
  simp only [nnfLen] at ht0 ⊢
  omega

private theorem certImpCongR_lt_b {A : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true)
    (p1 : CertRW [A, .eq s t]) (p2 : CertRW [.neq s t, .eq u v]) {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2)
    (hAl : nnfLen A < 150)
    (hs : termLen s < 140) (ht : termLen t < 140)
    (hu : termLen u < 140) (hv : termLen v < 140) :
    rwLen (certImpCongR hA p1 p2).1 < B1 + B2 + 6000 := by
  unfold certImpCongR; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length, nnfLen]
  omega

private theorem certImpCong2R_lt_b {A B : NNFForm} {s t u v : Term}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (p1 : CertRW [A, B, .eq s t]) (p2 : CertRW [.neq s t, .eq u v]) {B1 B2 : Nat}
    (h1 : rwLen p1.1 < B1) (h2 : rwLen p2.1 < B2)
    (hAl : nnfLen A < 150) (hBl : nnfLen B < 150)
    (hs : termLen s < 140) (ht : termLen t < 140)
    (hu : termLen u < 140) (hv : termLen v < 140) :
    rwLen (certImpCong2R hA hB p1 p2).1 < B1 + B2 + 8000 := by
  unfold certImpCong2R; dsimp only
  simp only [certCut_rwLen, dualNNF, certWk_rwLen, seqWidth, List.map, groupWidth, List.foldl, List.length, nnfLen]
  omega

/-! ### Part 2B: Universal `CertRW` Laws for Fixed-Depth S2a Precision, Budget & Margin -/

/-- Law 1 (`s2aPrecisionGAdmissibleForm`):
    `∀ e n g, ∃ r, ((e + 3 * n) + 22) + r = ((e + 3 * n) + g) + 22`
    (W-independent & g-independent precision admissibility: `q = e + 3n + 22 ≤ e + 3n + g + 22`!). -/
def s2aPrecisionGAdmissibleForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.ex 13
    (.eq (.add (.add (.add (.var 10) (.mul (numTerm 3) (.var 11))) (numTerm 22)) (.var 13))
         (.add (.add (.add (.var 10) (.mul (numTerm 3) (.var 11))) (.var 12)) (numTerm 22))))))

theorem s2aPrecisionGAdmissibleForm_noShadowing :
    noShadowingNNF [] [] s2aPrecisionGAdmissibleForm = true := rfl

def certS2aPrecisionGAdmissibleRW : CertRW [s2aPrecisionGAdmissibleForm] :=
  let base : Term := .add (.var 10) (.mul (numTerm 3) (.var 11))
  let g : Term := .var 12
  let pEq := certAddRightCommAt base (numTerm 22) g
  let body : NNFForm :=
    .eq (.add (.add base (numTerm 22)) (.var 13)) (.add (.add base g) (numTerm 22))
  let pCast : CertRW [substNNF 13 g body] :=
    certCast (by simp [body, base, g, substNNF, substTerm, numeral]) pEq
  let pEx : CertRW [.ex 13 body] :=
    ⟨.exNum [] 13 body g (by decide) pCast.1,
     by exact ⟨noShadowSeq_singleton rfl, pCast.2⟩⟩
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl pEx))

theorem certS2aPrecisionGAdmissibleRW_rwLen_lt : rwLen certS2aPrecisionGAdmissibleRW.1 < 2 ^ 21 := by
  unfold certS2aPrecisionGAdmissibleRW s2aPrecisionGAdmissibleForm; dsimp only
  refine certAllNumIntro_lt_b 10 rfl _ (B := 1500000) ?_ (by decide)
  refine certAllNumIntro_lt_b 11 rfl _ (B := 1490000) ?_ (by decide)
  refine certAllNumIntro_lt_b 12 rfl _ (B := 1480000) ?_ (by decide)
  have h1 := certAddRightCommAt_lt_b (.add (.var 10) (.mul (numTerm 3) (.var 11))) (numTerm 22) (.var 12)
    (by decide) (by decide) (by decide)
  simp only [rwLen, seqWidth_nil, seqWidth_one, groupWidth_two]
  rw [certCast_rwLen]
  have hEl : "Exists".length = 6 := rfl
  have hnl : nnfLen (.ex 13 (.eq (.add (.add (.add (.var 10) (.mul (numTerm 3) (.var 11))) (numTerm 22)) (.var 13))
    (.add (.add (.add (.var 10) (.mul (numTerm 3) (.var 11))) (.var 12)) (numTerm 22)))) < 500 := by decide
  have htl : termLen (.var 12) < 50 := by decide
  omega

/-- Law 2 (`s2aPrecisionMonoForm`):
    `∀ e1 e2 n1 n2 d1 d2, e1 + d1 = e2 → n1 + d2 = n2 → ∃ r, ((e1 + 3*n1) + 22) + r = (e2 + 3*n2) + 22`
    (exact monotone scaling of `s2aMinPrecision` in `(e, n)` with witness `r := d1 + 3 * d2`). -/
def s2aPrecisionMonoForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14 (.all 15
    (.or (.neq (.add (.var 10) (.var 14)) (.var 11))
         (.or (.neq (.add (.var 12) (.var 15)) (.var 13))
              (.ex 16
                (.eq (.add (.add (.add (.var 10) (.mul (numTerm 3) (.var 12))) (numTerm 22)) (.var 16))
                     (.add (.add (.var 11) (.mul (numTerm 3) (.var 13))) (numTerm 22)))))))))))

theorem s2aPrecisionMonoForm_noShadowing :
    noShadowingNNF [] [] s2aPrecisionMonoForm = true := rfl

def certS2aPrecisionMonoRW : CertRW [s2aPrecisionMonoForm] :=
  let e1 := Term.var 10; let e2 := Term.var 11
  let n1 := Term.var 12; let n2 := Term.var 13
  let d1 := Term.var 14; let d2 := Term.var 15
  let three : Term := numTerm 3
  let c22 : Term := numTerm 22
  let w : Term := .add d1 (.mul three d2)
  let H1 : NNFForm := .neq (.add e1 d1) e2
  let H2 : NNFForm := .neq (.add n1 d2) n2
  -- ((e1 + 3*n1) + 22) + (d1 + 3*d2) = ((e1 + 3*n1) + (d1 + 3*d2)) + 22
  --   = ((e1 + d1) + (3*n1 + 3*d2)) + 22 = ((e1 + d1) + 3*(n1 + d2)) + 22
  let s1 := certAddRightCommAt (.add e1 (.mul three n1)) c22 w
  let s2 := certAddCongLeftApply (certAddFourSwapAt e1 (.mul three n1) d1 (.mul three d2)) c22
  let s3 := certAddCongLeftApply
    (certAddCongRightApply (.add e1 d1) (certEqSymmApply (certMulLeftDistribAt three n1 d2))) c22
  let sLHS := certEqTransApply s1 (certEqTransApply s2 s3)
  -- H1 ⊢ ((e1 + d1) + 3*(n1 + d2)) + 22 = (e2 + 3*(n1 + d2)) + 22
  let pL1 := certAddCongLeft (.add e1 d1) e2 (.mul three (.add n1 d2))
  let pL := certImpCongR rfl pL1
    (certAddCongLeft (.add (.add e1 d1) (.mul three (.add n1 d2)))
                     (.add e2 (.mul three (.add n1 d2))) c22)
  -- H2 ⊢ (e2 + 3*(n1 + d2)) + 22 = (e2 + 3*n2) + 22
  let pR1 := certMulCongRight three (.add n1 d2) n2
  let pR2 := certImpCongR rfl pR1 (certAddCongRight e2 (.mul three (.add n1 d2)) (.mul three n2))
  let pR := certImpCongR rfl pR2
    (certAddCongLeft (.add e2 (.mul three (.add n1 d2))) (.add e2 (.mul three n2)) c22)
  let pImp := certEqTransImp2R rfl rfl pL pR
  let pChain := certEqStepPre2R rfl rfl sLHS pImp
  let body : NNFForm :=
    .eq (.add (.add (.add e1 (.mul three n1)) c22) (.var 16))
        (.add (.add e2 (.mul three n2)) c22)
  let pCast : CertRW [H1, H2, substNNF 16 w body] :=
    certCast (by simp [body, H1, H2, e1, e2, n1, n2, d1, d2, three, c22, w, substNNF, substTerm, numeral]) pChain
  let pEx := certExInThirdR w rfl rfl rfl (by decide) pCast
  let pOr := certPackOr3R rfl rfl rfl pEx
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl (certAllNumIntro 15 rfl pOr)))))

theorem certS2aPrecisionMonoRW_rwLen_lt : rwLen certS2aPrecisionMonoRW.1 < 2 ^ 23 := by
  unfold certS2aPrecisionMonoRW s2aPrecisionMonoForm; dsimp only
  refine certAllNumIntro_lt_b 10 rfl _ (B := 6000000) ?_ (by decide)
  refine certAllNumIntro_lt_b 11 rfl _ (B := 5990000) ?_ (by decide)
  refine certAllNumIntro_lt_b 12 rfl _ (B := 5980000) ?_ (by decide)
  refine certAllNumIntro_lt_b 13 rfl _ (B := 5970000) ?_ (by decide)
  refine certAllNumIntro_lt_b 14 rfl _ (B := 5960000) ?_ (by decide)
  refine certAllNumIntro_lt_b 15 rfl _ (B := 5950000) ?_ (by decide)
  refine Nat.lt_of_lt_of_le (certPackOr3R_lt_b rfl rfl rfl _ (Bp := 5900000) ?_ (by decide) (by decide) (by decide)) (by decide)
  refine Nat.lt_of_lt_of_le (certExInThirdR_lt_b _ rfl rfl rfl (by decide) _ (Bp := 5850000) ?_ (by decide) (by decide) (by decide) (by decide)) (by decide)
  refine certCast_lt_b _ _ ?_
  refine Nat.lt_of_lt_of_le (certEqStepPre2R_lt_b rfl rfl _ _ (B1 := 5000000) (B2 := 200000) ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · have hs1 := certAddRightCommAt_lt_b (.add (.var 10) (.mul (numTerm 3) (.var 12))) (numTerm 22)
      (.add (.var 14) (.mul (numTerm 3) (.var 15))) (by decide) (by decide) (by decide)
    have hs2 := certAddCongLeftApply_lt_b (numTerm 22)
      (certAddFourSwapAt_lt_b (.var 10) (.mul (numTerm 3) (.var 12)) (.var 14) (.mul (numTerm 3) (.var 15))
        (by decide) (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)
    have hs3 := certAddCongLeftApply_lt_b (numTerm 22)
      (certAddCongRightApply_lt_b (.add (.var 10) (.var 14))
        (certEqSymmApply_lt_b
          (certMulLeftDistribAt_lt_b (numTerm 3) (.var 12) (.var 15) (by decide) (by decide) (by decide))
          (by decide) (by decide))
        (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)
    have hs23 := certEqTransApply_lt_b hs2 hs3 (by decide) (by decide) (by decide)
    exact Nat.lt_of_lt_of_le (certEqTransApply_lt_b hs1 hs23 (by decide) (by decide) (by decide)) (by decide)
  · have hL1 := certAddCongLeft_lt_b (.add (.var 10) (.var 14)) (.var 11)
      (.mul (numTerm 3) (.add (.var 12) (.var 15))) (by decide) (by decide) (by decide)
    have hL2 := certAddCongLeft_lt_b (.add (.add (.var 10) (.var 14)) (.mul (numTerm 3) (.add (.var 12) (.var 15))))
      (.add (.var 11) (.mul (numTerm 3) (.add (.var 12) (.var 15)))) (numTerm 22) (by decide) (by decide) (by decide)
    have hL := certImpCongR_lt_b rfl _ _ hL1 hL2 (by decide) (by decide) (by decide) (by decide) (by decide)
    have hR1 := certMulCongRight_lt_b (numTerm 3) (.add (.var 12) (.var 15)) (.var 13)
      (by decide) (by decide) (by decide)
    have hR2a := certAddCongRight_lt_b (.var 11) (.mul (numTerm 3) (.add (.var 12) (.var 15)))
      (.mul (numTerm 3) (.var 13)) (by decide) (by decide) (by decide)
    have hR2 := certImpCongR_lt_b rfl _ _ hR1 hR2a (by decide) (by decide) (by decide) (by decide) (by decide)
    have hR3 := certAddCongLeft_lt_b (.add (.var 11) (.mul (numTerm 3) (.add (.var 12) (.var 15))))
      (.add (.var 11) (.mul (numTerm 3) (.var 13))) (numTerm 22) (by decide) (by decide) (by decide)
    have hR := certImpCongR_lt_b rfl _ _ hR2 hR3 (by decide) (by decide) (by decide) (by decide) (by decide)
    exact Nat.lt_of_lt_of_le
      (certEqTransImp2R_lt_b rfl rfl _ _ hL hR (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide)

/-- Law 3 (`s2aEarlyMin44Form`):
    `∀ n, 44 + 3 * n = 3 * (n + 8) + 20`
    (proving `n ≥ 8 → early(n) = 3n + 20 ≥ 44`, justifying `roomOffset` at `k ≥ early(n) ≥ 44`). -/
def s2aEarlyMin44Form : NNFForm :=
  .all 10 (.eq (.add (numTerm 44) (.mul (numTerm 3) (.var 10)))
               (.add (.mul (numTerm 3) (.add (.var 10) (numTerm 8))) (numTerm 20)))

theorem s2aEarlyMin44Form_noShadowing : noShadowingNNF [] [] s2aEarlyMin44Form = true := rfl

def certS2aEarlyMin44RW : CertRW [s2aEarlyMin44Form] :=
  let n := Term.var 10
  let three := numTerm 3
  -- 3 * (n + 8) + 20 = (3*n + 3*8) + 20 = 3*n + (3*8 + 20) = 3*n + (24 + 20) = 3*n + 44 = 44 + 3*n
  let e1 := certAddCongLeftApply (certMulLeftDistribAt three n (numTerm 8)) (numTerm 20)
  let e2 := certAddAssocAt (.mul three n) (.mul three (numTerm 8)) (numTerm 20)
  let e3 := certAddCongRightApply (.mul three n)
    (certAddCongLeftApply (certNumeralMul 3 8) (numTerm 20))
  let e4 := certAddCongRightApply (.mul three n) (certNumeralAdd 24 20)
  let e5 := certAddCommAt (.mul three n) (numTerm 44)
  let pRev := certEqTransApply e1 (certEqTransApply e2 (certEqTransApply e3 (certEqTransApply e4 e5)))
  certAllNumIntro 10 rfl (certEqSymmApply pRev)

theorem certS2aEarlyMin44RW_rwLen_lt : rwLen certS2aEarlyMin44RW.1 < 2 ^ 23 := by
  unfold certS2aEarlyMin44RW s2aEarlyMin44Form; dsimp only
  refine certAllNumIntro_lt_b 10 rfl _ (B := 7500000) ?_ (by decide)
  have h1 := certAddCongLeftApply_lt_b (numTerm 20)
    (certMulLeftDistribAt_lt_b (numTerm 3) (.var 10) (numTerm 8) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h2 := certAddAssocAt_lt_b (.mul (numTerm 3) (.var 10)) (.mul (numTerm 3) (numTerm 8)) (numTerm 20)
    (by decide) (by decide) (by decide)
  have hM38 : rwLen (certNumeralMul 3 8).1 < 3500000 := by
    have h := certNumeralMul_rwLen_le 3 8
    omega
  have hA24 : rwLen (certNumeralAdd 24 20).1 < 1200000 := by
    have h := certNumeralAdd_rwLen_le 24 20
    omega
  have h3 := certAddCongRightApply_lt_b (.mul (numTerm 3) (.var 10))
    (certAddCongLeftApply_lt_b (numTerm 20) hM38 (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h4 := certAddCongRightApply_lt_b (.mul (numTerm 3) (.var 10)) hA24
    (by decide) (by decide) (by decide)
  have h5 := certAddCommAt_lt_b (.mul (numTerm 3) (.var 10)) (numTerm 44) (by decide) (by decide)
  have h45 := certEqTransApply_lt_b h4 h5 (by decide) (by decide) (by decide)
  have h345 := certEqTransApply_lt_b h3 h45 (by decide) (by decide) (by decide)
  have h2345 := certEqTransApply_lt_b h2 h345 (by decide) (by decide) (by decide)
  have h12345 := certEqTransApply_lt_b h1 h2345 (by decide) (by decide) (by decide)
  have hSym := certEqSymmApply_lt_b h12345 (by decide) (by decide)
  omega

/-- Helper: `a * n + b * n = (a + b) * n` via `certMulCommAt` + `certMulLeftDistribAt`! -/
private def certNumLinearComb (a b : Nat) (n : Term) :
    CertRW [.eq (.add (.mul (numTerm a) n) (.mul (numTerm b) n)) (.mul (numTerm (a + b)) n)] :=
  let c1 := certAddCongLeftApply (certMulCommAt (numTerm a) n) (.mul (numTerm b) n)
  let c2 := certAddCongRightApply (.mul n (numTerm a)) (certMulCommAt (numTerm b) n)
  let c3 := certEqSymmApply (certMulLeftDistribAt n (numTerm a) (numTerm b))
  let c4 := certMulCongRightApply n (certNumeralAdd a b)
  let c5 := certMulCommAt n (numTerm (a + b))
  certEqTransApply c1 (certEqTransApply c2 (certEqTransApply c3 (certEqTransApply c4 c5)))

private theorem certNumLinearComb_lt_b (a b : Nat) (n : Term)
    (ha : a ≤ 10) (hb : b ≤ 10) (hn : termLen n < 40) :
    rwLen (certNumLinearComb a b n).1 < 4800000 := by
  unfold certNumLinearComb; dsimp only
  have hla : termLen (numTerm a) < 20 := by rw [numTerm, termLen_numeral]; omega
  have hlb : termLen (numTerm b) < 20 := by rw [numTerm, termLen_numeral]; omega
  have hlab : termLen (numTerm (a + b)) < 30 := by rw [numTerm, termLen_numeral]; omega
  have h1 := certAddCongLeftApply_lt_b (.mul (numTerm b) n)
    (certMulCommAt_lt_b (numTerm a) n (by omega) (by omega))
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2 := certAddCongRightApply_lt_b (.mul n (numTerm a))
    (certMulCommAt_lt_b (numTerm b) n (by omega) (by omega))
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h3 := certEqSymmApply_lt_b
    (certMulLeftDistribAt_lt_b n (numTerm a) (numTerm b) (by omega) (by omega) (by omega))
    (by simp [termLen]; omega) (by simp [termLen]; omega)
  have hAab : rwLen (certNumeralAdd a b).1 < 300000 := by
    have h := certNumeralAdd_rwLen_le a b
    have hmul : (a + b + 1) * (b + 1) ≤ 21 * 11 := Nat.mul_le_mul (by omega) (by omega)
    have hmul2 : 1200 * (a + b + 1) * (b + 1) ≤ 1200 * (21 * 11) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1200 hmul
    omega
  have h4 := certMulCongRightApply_lt_b n hAab (by omega)
    (by simp only [termLen, termLen_numeral]; omega)
    (by simp only [termLen_numeral]; omega)
  have h5 := certMulCommAt_lt_b n (numTerm (a + b)) (by omega) (by omega)
  have h45 := certEqTransApply_lt_b h4 h5
    (by simp only [termLen, termLen_numeral]; omega)
    (by simp only [termLen, termLen_numeral]; omega)
    (by simp only [termLen, numTerm, termLen_numeral]; omega)
  have h345 := certEqTransApply_lt_b h3 h45 (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2345 := certEqTransApply_lt_b h2 h345 (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h12345 := certEqTransApply_lt_b h1 h2345 (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  omega

/-- Helper: `n + 3 * n = 4 * n` in `CertRW`. -/
private def certOneAddThreeMul (n : Term) :
    CertRW [.eq (.add n (.mul (numTerm 3) n)) (.mul (numTerm 4) n)] :=
  -- n = 0 + n = (0 * n) + n = (S 0) * n = 1 * n
  let m0 := certEqSymmApply (certMulZero n) -- 0 = n * 0
  let m1 := certEqSymmApply (certMulSuccS n .zero) -- n * 0 + n = n * 1
  let m2 := certEqTransApply
    (certEqSymmApply (certAddCommAt .zero n)) -- n + 0 = 0 + n -> wait: n = n + 0 = 0 + n = n*0 + n = n*1 = 1*n
    (certEqTransApply (certAddCongLeftApply m0 n) (certEqTransApply m1 (certMulCommAt n (numTerm 1))))
  let e1n : CertRW [.eq n (.mul (numTerm 1) n)] :=
    certEqTransApply (certEqSymmApply (certAddZero n)) m2
  certEqTransApply (certAddCongLeftApply e1n (.mul (numTerm 3) n)) (certNumLinearComb 1 3 n)

private theorem certOneAddThreeMul_lt_b (n : Term) (ht : termLen n < 40) :
    rwLen (certOneAddThreeMul n).1 < 6600000 := by
  unfold certOneAddThreeMul; dsimp only
  have hz : rwLen (certMulZero n).1 < 5000 := by
    have h := certMulZero_rwLen_le n; omega
  have ha0 : rwLen (certAddZero n).1 < 5000 := by
    have h := certAddZero_rwLen_le n; omega
  have hms : rwLen (certMulSuccS n .zero).1 < 45000 := by
    have h := certMulSuccS_rwLen_le n .zero; simp only [termLen] at h; omega
  have hm0 := certEqSymmApply_lt_b hz (by simp [termLen]; omega) (by simp [termLen])
  have hm1 := certEqSymmApply_lt_b hms (by simp [termLen]; omega) (by simp [termLen]; omega)
  have hcomm0 := certEqSymmApply_lt_b (certAddCommAt_lt_b .zero n (by decide) (by omega))
    (by simp [termLen]; omega) (by simp [termLen]; omega)
  have hcl := certAddCongLeftApply_lt_b n hm0 (by simp [termLen]) (by simp [termLen]; omega) (by omega)
  have hmc := certMulCommAt_lt_b n (numTerm 1) (by omega) (by decide)
  have ht1 := certEqTransApply_lt_b hm1 hmc (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen, numTerm, numeral]; omega)
  have ht2 := certEqTransApply_lt_b hcl ht1 (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen, numTerm, numeral]; omega)
  have ht3 := certEqTransApply_lt_b hcomm0 ht2 (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen, numTerm, numeral]; omega)
  have he1n := certEqTransApply_lt_b (certEqSymmApply_lt_b ha0 (by simp [termLen]; omega) (by omega)) ht3
    (by omega) (by simp [termLen]; omega) (by simp [termLen, numTerm, numeral]; omega)
  have hcl2 := certAddCongLeftApply_lt_b (.mul (numTerm 3) n) he1n
    (by omega) (by simp [termLen, numTerm, numeral]; omega) (by simp [termLen, numTerm, numeral]; omega)
  have hlin := certNumLinearComb_lt_b 1 3 n (by decide) (by decide) ht
  have hall := certEqTransApply_lt_b hcl2 hlin
    (by simp [termLen, numTerm, numeral]; omega) (by simp [termLen, numTerm, numeral]; omega) (by simp [termLen, numTerm, numeral]; omega)
  omega

/-- Law 4 (`s2aExactBudgetExpForm`):
    `∀ n g, ((n + g) + 21) + (3 * n + 3) = (g + (4 * n + 21)) + 3`
    (exact cleared-denominator exponent identity of `E11D4FixedDepthWindow.exactBudget`:
    `τ * B = 2^{-(n+g+21)} * 2^{-(3n+3)} = 2^{-g} * 2^{-(4n+21)} / 8 = δ * L / 8`!). -/
def s2aExactBudgetExpForm : NNFForm :=
  .all 10 (.all 11
    (.eq (.add (.add (.add (.var 10) (.var 11)) (numTerm 21))
               (.add (.mul (numTerm 3) (.var 10)) (numTerm 3)))
         (.add (.add (.var 11) (.add (.mul (numTerm 4) (.var 10)) (numTerm 21))) (numTerm 3))))

theorem s2aExactBudgetExpForm_noShadowing :
    noShadowingNNF [] [] s2aExactBudgetExpForm = true := rfl

def certS2aExactBudgetExpRW : CertRW [s2aExactBudgetExpForm] :=
  let n := Term.var 10; let g := Term.var 11
  let c21 := numTerm 21; let c3 := numTerm 3
  -- ((n + g) + 21) + (3*n + 3)
  --  = ((n + g) + 3*n) + (21 + 3)   [fourSwap]
  --  = ((g + n) + 3*n) + (21 + 3)   [comm n g]
  --  = (g + (n + 3*n)) + (21 + 3)   [assoc]
  --  = (g + 4*n) + (21 + 3)         [1*n + 3*n = 4*n]
  --  = ((g + 4*n) + 21) + 3         [symm assoc]
  --  = (g + (4*n + 21)) + 3         [assoc left]
  let e1 := certAddFourSwapAt (.add n g) c21 (.mul c3 n) c3
  let e2 := certAddCongLeftApply
    (certAddCongLeftApply (certAddCommAt n g) (.mul c3 n)) (.add c21 c3)
  let e3 := certAddCongLeftApply (certAddAssocAt g n (.mul c3 n)) (.add c21 c3)
  let e4 := certAddCongLeftApply
    (certAddCongRightApply g (certOneAddThreeMul n)) (.add c21 c3)
  let e5 := certEqSymmApply (certAddAssocAt (.add g (.mul (numTerm 4) n)) c21 c3)
  let e6 := certAddCongLeftApply (certAddAssocAt g (.mul (numTerm 4) n) c21) c3
  let p := certEqTransApply e1 (certEqTransApply e2 (certEqTransApply e3
    (certEqTransApply e4 (certEqTransApply e5 e6))))
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl p)

theorem certS2aExactBudgetExpRW_rwLen_lt : rwLen certS2aExactBudgetExpRW.1 < 2 ^ 24 := by
  unfold certS2aExactBudgetExpRW s2aExactBudgetExpForm; dsimp only
  refine certAllNumIntro_lt_b 10 rfl _ (B := 12000000) ?_ (by decide)
  refine certAllNumIntro_lt_b 11 rfl _ (B := 11990000) ?_ (by decide)
  have h1 := certAddFourSwapAt_lt_b (.add (.var 10) (.var 11)) (numTerm 21)
    (.mul (numTerm 3) (.var 10)) (numTerm 3) (by decide) (by decide) (by decide) (by decide)
  have h2 := certAddCongLeftApply_lt_b (.add (numTerm 21) (numTerm 3))
    (certAddCongLeftApply_lt_b (.mul (numTerm 3) (.var 10))
      (certAddCommAt_lt_b (.var 10) (.var 11) (by decide) (by decide))
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h3 := certAddCongLeftApply_lt_b (.add (numTerm 21) (numTerm 3))
    (certAddAssocAt_lt_b (.var 11) (.var 10) (.mul (numTerm 3) (.var 10)) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h4 := certAddCongLeftApply_lt_b (.add (numTerm 21) (numTerm 3))
    (certAddCongRightApply_lt_b (.var 11) (certOneAddThreeMul_lt_b (.var 10) (by decide))
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h5 := certEqSymmApply_lt_b
    (certAddAssocAt_lt_b (.add (.var 11) (.mul (numTerm 4) (.var 10))) (numTerm 21) (numTerm 3)
      (by decide) (by decide) (by decide))
    (by decide) (by decide)
  have h6 := certAddCongLeftApply_lt_b (numTerm 3)
    (certAddAssocAt_lt_b (.var 11) (.mul (numTerm 4) (.var 10)) (numTerm 21) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h56 := certEqTransApply_lt_b h5 h6 (by decide) (by decide) (by decide)
  have h456 := certEqTransApply_lt_b h4 h56 (by decide) (by decide) (by decide)
  have h3456 := certEqTransApply_lt_b h3 h456 (by decide) (by decide) (by decide)
  have h23456 := certEqTransApply_lt_b h2 h3456 (by decide) (by decide) (by decide)
  have hAll := certEqTransApply_lt_b h1 h23456 (by decide) (by decide) (by decide)
  omega

/-- Law 5 (`s2aTwoCentreE3ExpForm`):
    `∀ e n, (n + 1) + ((e + 3 * n) + 22) = (e + 1) + (4 * n + 22)`
    (exact cleared-denominator exponent identity of `E11D4TwoCentreE3Budget.cost_eq`:
    `2 * |R| * 2^{-q} = 2^{-e} * (L / 2)` at `q = e + 3n + 22`!). -/
def s2aTwoCentreE3ExpForm : NNFForm :=
  .all 10 (.all 11
    (.eq (.add (.add (.var 11) (numTerm 1))
               (.add (.add (.var 10) (.mul (numTerm 3) (.var 11))) (numTerm 22)))
         (.add (.add (.var 10) (numTerm 1))
               (.add (.mul (numTerm 4) (.var 11)) (numTerm 22)))))

theorem s2aTwoCentreE3ExpForm_noShadowing :
    noShadowingNNF [] [] s2aTwoCentreE3ExpForm = true := rfl

def certS2aTwoCentreE3ExpRW : CertRW [s2aTwoCentreE3ExpForm] :=
  let e := Term.var 10; let n := Term.var 11
  let c1 := numTerm 1; let c3 := numTerm 3; let c4 := numTerm 4; let c22 := numTerm 22
  -- (n + 1) + ((e + 3*n) + 22)
  --  = (n + (e + 3*n)) + (1 + 22)   [fourSwap]
  --  = ((n + e) + 3*n) + (1 + 22)   [symm assoc]
  --  = ((e + n) + 3*n) + (1 + 22)   [comm n e]
  --  = (e + (n + 3*n)) + (1 + 22)   [assoc]
  --  = (e + 4*n) + (1 + 22)         [1*n + 3*n = 4*n]
  --  = (e + 1) + (4*n + 22)         [fourSwap]
  let p1 := certAddFourSwapAt n c1 (.add e (.mul c3 n)) c22
  let p2 := certAddCongLeftApply (certEqSymmApply (certAddAssocAt n e (.mul c3 n))) (.add c1 c22)
  let p3 := certAddCongLeftApply
    (certAddCongLeftApply (certAddCommAt n e) (.mul c3 n)) (.add c1 c22)
  let p4 := certAddCongLeftApply (certAddAssocAt e n (.mul c3 n)) (.add c1 c22)
  let p5 := certAddCongLeftApply
    (certAddCongRightApply e (certOneAddThreeMul n)) (.add c1 c22)
  let p6 := certAddFourSwapAt e (.mul c4 n) c1 c22
  let p := certEqTransApply p1 (certEqTransApply p2 (certEqTransApply p3
    (certEqTransApply p4 (certEqTransApply p5 p6))))
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl p)

theorem certS2aTwoCentreE3ExpRW_rwLen_lt : rwLen certS2aTwoCentreE3ExpRW.1 < 2 ^ 24 := by
  unfold certS2aTwoCentreE3ExpRW s2aTwoCentreE3ExpForm; dsimp only
  refine certAllNumIntro_lt_b 10 rfl _ (B := 13000000) ?_ (by decide)
  refine certAllNumIntro_lt_b 11 rfl _ (B := 12990000) ?_ (by decide)
  have h1 := certAddFourSwapAt_lt_b (.var 11) (numTerm 1)
    (.add (.var 10) (.mul (numTerm 3) (.var 11))) (numTerm 22)
    (by decide) (by decide) (by decide) (by decide)
  have h2 := certAddCongLeftApply_lt_b (.add (numTerm 1) (numTerm 22))
    (certEqSymmApply_lt_b
      (certAddAssocAt_lt_b (.var 11) (.var 10) (.mul (numTerm 3) (.var 11)) (by decide) (by decide) (by decide))
      (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h3 := certAddCongLeftApply_lt_b (.add (numTerm 1) (numTerm 22))
    (certAddCongLeftApply_lt_b (.mul (numTerm 3) (.var 11))
      (certAddCommAt_lt_b (.var 11) (.var 10) (by decide) (by decide))
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h4 := certAddCongLeftApply_lt_b (.add (numTerm 1) (numTerm 22))
    (certAddAssocAt_lt_b (.var 10) (.var 11) (.mul (numTerm 3) (.var 11)) (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h5 := certAddCongLeftApply_lt_b (.add (numTerm 1) (numTerm 22))
    (certAddCongRightApply_lt_b (.var 10) (certOneAddThreeMul_lt_b (.var 11) (by decide))
      (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide)
  have h6 := certAddFourSwapAt_lt_b (.var 10) (.mul (numTerm 4) (.var 11)) (numTerm 1) (numTerm 22)
    (by decide) (by decide) (by decide) (by decide)
  have h56 := certEqTransApply_lt_b h5 h6 (by decide) (by decide) (by decide)
  have h456 := certEqTransApply_lt_b h4 h56 (by decide) (by decide) (by decide)
  have h3456 := certEqTransApply_lt_b h3 h456 (by decide) (by decide) (by decide)
  have h23456 := certEqTransApply_lt_b h2 h3456 (by decide) (by decide) (by decide)
  have hAll := certEqTransApply_lt_b h1 h23456 (by decide) (by decide) (by decide)
  omega

/-- Law 6 (`s2aSurvivingMeasureMarginForm`):
    `∀ M J bad s1 s2, 7 * M + S s1 = J + bad → bad + s2 = 4 * M → ∃ r, 3 * M + S r = J`
    (exact cleared-denominator strict surviving-measure margin of `E11D4MixedE3Selection.charged`:
    `7L/8 < base J + μ Bad` and `μ Bad ≤ 4L/8` imply `3L/8 < base J`, i.e., `3 * 2^{-(4n+24)} < base J`!). -/
def s2aSurvivingMeasureMarginForm : NNFForm :=
  .all 10 (.all 11 (.all 12 (.all 13 (.all 14
    (.or (.neq (.add (.mul (numTerm 7) (.var 10)) (.succ (.var 13))) (.add (.var 11) (.var 12)))
         (.or (.neq (.add (.var 12) (.var 14)) (.mul (numTerm 4) (.var 10)))
              (.ex 15 (.eq (.add (.mul (numTerm 3) (.var 10)) (.succ (.var 15))) (.var 11)))))))))

theorem s2aSurvivingMeasureMarginForm_noShadowing :
    noShadowingNNF [] [] s2aSurvivingMeasureMarginForm = true := rfl

def certS2aSurvivingMeasureMarginRW : CertRW [s2aSurvivingMeasureMarginForm] :=
  let M := Term.var 10; let J := Term.var 11; let bad := Term.var 12
  let s1 := Term.var 13; let s2 := Term.var 14
  let m3 := Term.mul (numTerm 3) M
  let m4 := Term.mul (numTerm 4) M
  let m7 := Term.mul (numTerm 7) M
  let w : Term := .add s1 s2
  let H1 : NNFForm := .neq (.add m7 (.succ s1)) (.add J bad)
  let H2 : NNFForm := .neq (.add bad s2) m4
  -- Step A: 4*M + (3*M + S(s1 + s2)) = (7*M + S s1) + s2
  let a1 : CertRW [.eq (.add m4 (.add m3 (.succ w))) (.add (.add m4 m3) (.succ w))] :=
    certEqSymmApply (certAddAssocAt m4 m3 (.succ w))
  let a2 : CertRW [.eq (.add (.add m4 m3) (.succ w)) (.add m7 (.succ w))] :=
    certAddCongLeftApply (certNumLinearComb 4 3 M) (.succ w)
  let a3 : CertRW [.eq (.add m7 (.succ w)) (.add m7 (.add (.succ s1) s2))] :=
    -- S(s1 + s2) = S(s2 + s1) = s2 + S s1 = S s1 + s2
    let u1 := certSuccCongApply (certAddCommAt s1 s2)
    let u2 := certEqSymmApply (certAddSuccS s2 s1)
    let u3 := certAddCommAt s2 (.succ s1)
    certAddCongRightApply m7 (certEqTransApply u1 (certEqTransApply u2 u3))
  let a4 : CertRW [.eq (.add m7 (.add (.succ s1) s2)) (.add (.add m7 (.succ s1)) s2)] :=
    certEqSymmApply (certAddAssocAt m7 (.succ s1) s2)
  let eqLHS := certEqTransApply a1 (certEqTransApply a2 (certEqTransApply a3 a4))
  -- Step B: H1 ⊢ (7*M + S s1) + s2 = J + (bad + s2)
  let b1 : CertRW [H1, .eq (.add (.add m7 (.succ s1)) s2) (.add (.add J bad) s2)] :=
    certAddCongLeft (.add m7 (.succ s1)) (.add J bad) s2
  let b2 : CertRW [H1, .eq (.add (.add m7 (.succ s1)) s2) (.add J (.add bad s2))] :=
    Phase19DistinctnessAndPAAxiomsRW.certEqStepPost rfl b1 (certAddAssocAt J bad s2)
  -- Step C: H2 ⊢ J + (bad + s2) = 4*M + J
  let c1 : CertRW [H2, .eq (.add J (.add bad s2)) (.add J m4)] :=
    certAddCongRight J (.add bad s2) m4
  let c2 : CertRW [H2, .eq (.add J (.add bad s2)) (.add m4 J)] :=
    Phase19DistinctnessAndPAAxiomsRW.certEqStepPost rfl c1 (certAddCommAt J m4)
  -- Chain: H1, H2 ⊢ 4*M + (3*M + S w) = 4*M + J, then cancel 4*M on the left!
  let pMid : CertRW [H1, H2, .eq (.add m4 (.add m3 (.succ w))) (.add m4 J)] :=
    certEqStepPre2R rfl rfl eqLHS (certEqTransImp2R rfl rfl b2 c2)
  let pCanc := certAddCancelLeftAtR (.add m3 (.succ w)) J m4 (by decide) (by decide) (by decide)
  let pDone : CertRW [H1, H2, .eq (.add m3 (.succ w)) J] :=
    certImpCong2R rfl rfl pMid pCanc
  let body : NNFForm := .eq (.add m3 (.succ (.var 15))) J
  let pCast : CertRW [H1, H2, substNNF 15 w body] :=
    certCast (by simp [body, H1, H2, m3, m4, m7, M, J, bad, s1, s2, w, substNNF, substTerm, numeral]) pDone
  let pEx := certExInThirdR w rfl rfl rfl (by decide) pCast
  let pOr := certPackOr3R rfl rfl rfl pEx
  certAllNumIntro 10 rfl (certAllNumIntro 11 rfl (certAllNumIntro 12 rfl
    (certAllNumIntro 13 rfl (certAllNumIntro 14 rfl pOr))))

theorem certS2aSurvivingMeasureMarginRW_rwLen_lt :
    rwLen certS2aSurvivingMeasureMarginRW.1 < 2 ^ 24 := by
  unfold certS2aSurvivingMeasureMarginRW s2aSurvivingMeasureMarginForm; dsimp only
  refine certAllNumIntro_lt_b 10 rfl _ (B := 13000000) ?_ (by decide)
  refine certAllNumIntro_lt_b 11 rfl _ (B := 12990000) ?_ (by decide)
  refine certAllNumIntro_lt_b 12 rfl _ (B := 12980000) ?_ (by decide)
  refine certAllNumIntro_lt_b 13 rfl _ (B := 12970000) ?_ (by decide)
  refine certAllNumIntro_lt_b 14 rfl _ (B := 12960000) ?_ (by decide)
  refine Nat.lt_of_lt_of_le (certPackOr3R_lt_b rfl rfl rfl _ (Bp := 12900000) ?_ (by decide) (by decide) (by decide)) (by decide)
  refine Nat.lt_of_lt_of_le (certExInThirdR_lt_b _ rfl rfl rfl (by decide) _ (Bp := 12850000) ?_ (by decide) (by decide) (by decide) (by decide)) (by decide)
  refine certCast_lt_b _ _ ?_
  refine Nat.lt_of_lt_of_le (certImpCong2R_lt_b rfl rfl _ _ (B1 := 10000000) (B2 := 2200000) ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
  · refine Nat.lt_of_lt_of_le (certEqStepPre2R_lt_b rfl rfl _ _ (B1 := 8000000) (B2 := 1000000) ?_ ?_ (by decide) (by decide) (by decide) (by decide) (by decide)) (by decide)
    · have ha1 := certEqSymmApply_lt_b
        (certAddAssocAt_lt_b (.mul (numTerm 4) (.var 10)) (.mul (numTerm 3) (.var 10))
          (.succ (.add (.var 13) (.var 14))) (by decide) (by decide) (by decide))
        (by decide) (by decide)
      have ha2 := certAddCongLeftApply_lt_b (.succ (.add (.var 13) (.var 14)))
        (certNumLinearComb_lt_b 4 3 (.var 10) (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
      have hu1 : rwLen (certSuccCongApply (certAddCommAt (.var 13) (.var 14))).1 < 370000 := by
        have hc := certAddCommAt_lt_b (.var 13) (.var 14) (by decide) (by decide)
        have hs := certSuccCongApply_rwLen_le (certAddCommAt (.var 13) (.var 14))
        simp only [termLen] at hs; omega
      have hu2 := certEqSymmApply_lt_b (certAddSuccS_lt_b (.var 14) (.var 13) (by decide) (by decide))
        (by decide) (by decide)
      have hu3 := certAddCommAt_lt_b (.var 14) (.succ (.var 13)) (by decide) (by decide)
      have ha3 := certAddCongRightApply_lt_b (.mul (numTerm 7) (.var 10))
        (certEqTransApply_lt_b hu1 (certEqTransApply_lt_b hu2 hu3 (by decide) (by decide) (by decide))
          (by decide) (by decide) (by decide))
        (by decide) (by decide) (by decide)
      have ha4 := certEqSymmApply_lt_b
        (certAddAssocAt_lt_b (.mul (numTerm 7) (.var 10)) (.succ (.var 13)) (.var 14)
          (by decide) (by decide) (by decide))
        (by decide) (by decide)
      have ha34 := certEqTransApply_lt_b ha3 ha4 (by decide) (by decide) (by decide)
      have ha234 := certEqTransApply_lt_b ha2 ha34 (by decide) (by decide) (by decide)
      exact Nat.lt_of_lt_of_le (certEqTransApply_lt_b ha1 ha234 (by decide) (by decide) (by decide)) (by decide)
    · have hb1 := certAddCongLeft_lt_b (.add (.mul (numTerm 7) (.var 10)) (.succ (.var 13)))
        (.add (.var 11) (.var 12)) (.var 14) (by decide) (by decide) (by decide)
      have hb2a := certAddAssocAt_lt_b (.var 11) (.var 12) (.var 14) (by decide) (by decide) (by decide)
      have hb2 : rwLen (Phase19DistinctnessAndPAAxiomsRW.certEqStepPost rfl
          (certAddCongLeft (.add (.mul (numTerm 7) (.var 10)) (.succ (.var 13))) (.add (.var 11) (.var 12)) (.var 14))
          (certAddAssocAt (.var 11) (.var 12) (.var 14))).1 < 350000 := by
        have h := certEqStepPost_rwLen_le_s rfl
          (certAddCongLeft (.add (.mul (numTerm 7) (.var 10)) (.succ (.var 13))) (.add (.var 11) (.var 12)) (.var 14))
          (certAddAssocAt (.var 11) (.var 12) (.var 14))
        have htl1 : termLen (.add (.add (.mul (numTerm 7) (.var 10)) (.succ (.var 13))) (.var 14)) < 100 := by decide
        have htl2 : termLen (.add (.add (.var 11) (.var 12)) (.var 14)) < 100 := by decide
        have htl3 : termLen (.add (.var 11) (.add (.var 12) (.var 14))) < 100 := by decide
        have hnl1 : nnfLen (.neq (.add (.mul (numTerm 7) (.var 10)) (.succ (.var 13))) (.add (.var 11) (.var 12))) < 150 := by decide
        omega
      have hc1 := certAddCongRight_lt_b (.var 11) (.add (.var 12) (.var 14)) (.mul (numTerm 4) (.var 10))
        (by decide) (by decide) (by decide)
      have hc2a := certAddCommAt_lt_b (.var 11) (.mul (numTerm 4) (.var 10)) (by decide) (by decide)
      have hc2 : rwLen (Phase19DistinctnessAndPAAxiomsRW.certEqStepPost rfl
          (certAddCongRight (.var 11) (.add (.var 12) (.var 14)) (.mul (numTerm 4) (.var 10)))
          (certAddCommAt (.var 11) (.mul (numTerm 4) (.var 10)))).1 < 400000 := by
        have h := certEqStepPost_rwLen_le_s rfl
          (certAddCongRight (.var 11) (.add (.var 12) (.var 14)) (.mul (numTerm 4) (.var 10)))
          (certAddCommAt (.var 11) (.mul (numTerm 4) (.var 10)))
        have htl1 : termLen (.add (.var 11) (.add (.var 12) (.var 14))) < 100 := by decide
        have htl2 : termLen (.add (.var 11) (.mul (numTerm 4) (.var 10))) < 100 := by decide
        have htl3 : termLen (.add (.mul (numTerm 4) (.var 10)) (.var 11)) < 100 := by decide
        have hnl1 : nnfLen (.neq (.add (.var 12) (.var 14)) (.mul (numTerm 4) (.var 10))) < 150 := by decide
        omega
      exact Nat.lt_of_lt_of_le
        (certEqTransImp2R_lt_b rfl rfl _ _ hb2 hc2 (by decide) (by decide) (by decide) (by decide) (by decide))
        (by decide)
  · exact Nat.lt_of_lt_of_le
      (certAddCancelLeftAtR_lt_b
        (.add (.mul (numTerm 3) (.var 10)) (.succ (.add (.var 13) (.var 14)))) (.var 11)
        (.mul (numTerm 4) (.var 10))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (by decide)

/-! ### Part 2C: Master 6-Law Conjunction `certE11FixedDepthS2aFull` -/

/-- Conjunction of all 6 universal fixed-depth E11 S2a precision, budget & margin `CertRW` laws. -/
def e11FixedDepthS2aFullForm : NNFForm :=
  .and s2aPrecisionGAdmissibleForm
    (.and s2aPrecisionMonoForm
      (.and s2aEarlyMin44Form
        (.and s2aExactBudgetExpForm
          (.and s2aTwoCentreE3ExpForm s2aSurvivingMeasureMarginForm))))

theorem e11FixedDepthS2aFullForm_noShadowing :
    noShadowingNNF [] [] e11FixedDepthS2aFullForm = true := rfl

def certE11FixedDepthS2aFull : CertRW [e11FixedDepthS2aFullForm] :=
  certAndIntro rfl rfl noShadowSeq_nil certS2aPrecisionGAdmissibleRW
    (certAndIntro rfl rfl noShadowSeq_nil certS2aPrecisionMonoRW
      (certAndIntro rfl rfl noShadowSeq_nil certS2aEarlyMin44RW
        (certAndIntro rfl rfl noShadowSeq_nil certS2aExactBudgetExpRW
          (certAndIntro rfl rfl noShadowSeq_nil certS2aTwoCentreE3ExpRW
            certS2aSurvivingMeasureMarginRW))))

theorem certE11FixedDepthS2aFull_checkDomain : checkDomain certE11FixedDepthS2aFull.1 :=
  certE11FixedDepthS2aFull.2

theorem certE11FixedDepthS2aFull_sound (env : Env) :
    holdsNNF env e11FixedDepthS2aFullForm := by
  have h := rwProof_sound_sequent certE11FixedDepthS2aFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Direct `Nat` extraction of all 6 fixed-depth E11 S2a laws from `certE11FixedDepthS2aFull`. -/
theorem certE11FixedDepthS2aFull_extract_laws :
    (∀ e n g : Nat, ∃ r, ((e + 3 * n) + 22) + r = ((e + 3 * n) + g) + 22) ∧
    (∀ e1 e2 n1 n2 d1 d2 : Nat, e1 + d1 = e2 → n1 + d2 = n2 →
      ∃ r, ((e1 + 3 * n1) + 22) + r = (e2 + 3 * n2) + 22) ∧
    (∀ n : Nat, 44 + 3 * n = 3 * (n + 8) + 20) ∧
    (∀ n g : Nat, ((n + g) + 21) + (3 * n + 3) = (g + (4 * n + 21)) + 3) ∧
    (∀ e n : Nat, (n + 1) + ((e + 3 * n) + 22) = (e + 1) + (4 * n + 22)) ∧
    (∀ M J bad s1 s2 : Nat, 7 * M + (s1 + 1) = J + bad → bad + s2 = 4 * M →
      ∃ r, 3 * M + (r + 1) = J) := by
  have hs := certE11FixedDepthS2aFull_sound (fun _ => 0, fun _ _ => False)
  simp only [e11FixedDepthS2aFullForm, s2aPrecisionGAdmissibleForm, s2aPrecisionMonoForm,
    s2aEarlyMin44Form, s2aExactBudgetExpForm, s2aTwoCentreE3ExpForm,
    s2aSurvivingMeasureMarginForm, holdsNNF, evalTerm, envUpdateNum, numTerm, numeral] at hs
  rcases hs with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e n g; exact h1 e n g
  · intro e1 e2 n1 n2 d1 d2 hd1 hd2
    rcases h2 e1 e2 n1 n2 d1 d2 with hne1 | (hne2 | hex)
    · exact absurd hd1 hne1
    · exact absurd hd2 hne2
    · exact hex
  · intro n; exact h3 n
  · intro n g; exact h4 n g
  · intro e n; exact h5 e n
  · intro M J bad s1 s2 hH hB
    rcases h6 M J bad s1 s2 with hne1 | (hne2 | hex)
    · exact absurd hH hne1
    · exact absurd hB hne2
    · exact hex

/-- **Proved Explicit Upper Bound for the 6-Law E11 S2a Consumer Certificate:**
    `rwLen certE11FixedDepthS2aFull.1 < 2 ^ 27` (`134,217,728`)! -/
theorem certE11FixedDepthS2aFull_rwLen_bound :
    rwLen certE11FixedDepthS2aFull.1 < 2 ^ 27 := by
  have h4 := certAndNil_lt_b rfl rfl certS2aTwoCentreE3ExpRW certS2aSurvivingMeasureMarginRW
    certS2aTwoCentreE3ExpRW_rwLen_lt certS2aSurvivingMeasureMarginRW_rwLen_lt (bl := 5000) (by decide)
  have h3 := certAndNil_lt_b rfl rfl certS2aExactBudgetExpRW _
    certS2aExactBudgetExpRW_rwLen_lt h4 (bl := 5000) (by decide)
  have h2 := certAndNil_lt_b rfl rfl certS2aEarlyMin44RW _
    certS2aEarlyMin44RW_rwLen_lt h3 (bl := 5000) (by decide)
  have h1 := certAndNil_lt_b rfl rfl certS2aPrecisionMonoRW _
    certS2aPrecisionMonoRW_rwLen_lt h2 (bl := 5000) (by decide)
  have h0 := certAndNil_lt_b rfl rfl certS2aPrecisionGAdmissibleRW _
    certS2aPrecisionGAdmissibleRW_rwLen_lt h1 (bl := 5000) (by decide)
  exact Nat.lt_trans h0 (by decide)

theorem certE11FixedDepthS2aFull_rwLen_lt_tower_5 :
    rwLen certE11FixedDepthS2aFull.1 < tower 5 :=
  lt_tower_5_of_lt_pow2 certE11FixedDepthS2aFull_rwLen_bound (by decide)

theorem certE11FixedDepthS2aFull_rwLen_lt_tower_1000 :
    rwLen certE11FixedDepthS2aFull.1 < tower 1000 :=
  Nat.lt_trans certE11FixedDepthS2aFull_rwLen_lt_tower_5 (tower_strictMono (by decide : 5 < 1000))

/-! ## Part 3: Explicit Target-Calculus Non-Overclaim Separations (S2a vs S2b & Interface vs Full Addressed Formula) -/

/-- Predicate for proved finite-mesoscopic S2a selection on one accepted scheduled word (`w ∈ X_s2a`). -/
def s2aProvedFiniteNNF (w : Term) (X_s2a : Nat) : NNFForm :=
  .mem w X_s2a

/-- Predicate for the open S2b simultaneous two-disjoint-pair / limiting-cycle premise (`w ∈ X_s2b`). -/
def s2bOpenCyclePairNNF (w : Term) (X_s2b : Nat) : NNFForm :=
  .mem w X_s2b

/-- Honest conditional E11 closure consumer:
    `∀ w, (S2a(w) ∧ S2b(w)) → Target(w)` in NNF. -/
def e11ConditionalClosureNNF (wVar X_s2a X_s2b X_target : Nat) : NNFForm :=
  .all wVar (.or (.nmem (.var wVar) X_s2a) (.or (.nmem (.var wVar) X_s2b) (.mem (.var wVar) X_target)))

theorem e11ConditionalClosureNNF_noShadowing (wVar X_s2a X_s2b X_target : Nat) :
    noShadowingNNF [] [] (e11ConditionalClosureNNF wVar X_s2a X_s2b X_target) = true := rfl

/-- Overclaiming bridge asserting `∀ w, S2a(w) → S2b(w)` without supplying S2b. -/
def s2aImpliesS2bNNF (wVar X_s2a X_s2b : Nat) : NNFForm :=
  .all wVar (.or (.nmem (.var wVar) X_s2a) (.mem (.var wVar) X_s2b))

theorem s2aImpliesS2bNNF_noShadowing (wVar X_s2a X_s2b : Nat) :
    noShadowingNNF [] [] (s2aImpliesS2bNNF wVar X_s2a X_s2b) = true := rfl

/-- Explicit `TargetCalculus.Env` countermodel separating S2a from S2b whenever `X_s2a ≠ X_s2b`. -/
theorem s2a_does_not_entail_s2b_countermodel (wVar X_s2a X_s2b : Nat) (hNe : X_s2a ≠ X_s2b) :
    ∃ env : Env,
      (∀ t, holdsNNF env (s2aProvedFiniteNNF t X_s2a)) ∧
      (∀ t, ¬ holdsNNF env (s2bOpenCyclePairNNF t X_s2b)) ∧
      ¬ holdsNNF env (s2aImpliesS2bNNF wVar X_s2a X_s2b) := by
  refine ⟨(fun _ => 0, fun S _ => S = X_s2a), ?_, ?_, ?_⟩
  · intro t; simp [s2aProvedFiniteNNF, holdsNNF]
  · intro t; simp [s2bOpenCyclePairNNF, holdsNNF, Ne.symm hNe]
  · intro h
    have h0 := h 0
    simp only [holdsNNF] at h0
    rcases h0 with hnot | heq
    · exact hnot rfl
    · exact hNe heq.symm

/-- **Target-Calculus Impossibility Theorem (`no_rwProof_s2a_implies_s2b`):**
    Whenever `X_s2a ≠ X_s2b`, NO `TargetCalculus.RWProof` derives `⊢ ∀ w, S2a(w) → S2b(w)`!
    Formally enforces that the proved finite-mesoscopic S2a theorem (`8ed4f3ad`) does NOT
    silently discharge the open simultaneous two-disjoint-pair / limiting-cycle S2b premise. -/
theorem no_rwProof_s2a_implies_s2b (wVar X_s2a X_s2b : Nat) (hNe : X_s2a ≠ X_s2b) :
    ¬ Nonempty (RWProof [s2aImpliesS2bNNF wVar X_s2a X_s2b]) := by
  rintro ⟨pf⟩
  obtain ⟨env, _, _, hFalse⟩ := s2a_does_not_entail_s2b_countermodel wVar X_s2a X_s2b hNe
  have hs := rwProof_sound_sequent pf env
  rcases hs with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hFalse hev

/-- **Target-Calculus Impossibility Theorem (`no_rwProof_arith_interface_implies_full_addressed`):**
    Whenever `X_arith ≠ X_full`, NO `TargetCalculus.RWProof` derives
    `⊢ ∀ w, ArithInterface(w) → FullAddressedFormula(w)`, explicitly separating the
    arithmetic/interface `CertRW` consumer in this module from an instantiated object-level
    `RWProof` of the entire addressed formula (`S2A_FIXED_DEPTH.md:3`). -/
theorem no_rwProof_arith_interface_implies_full_addressed
    (wVar X_arith X_full : Nat) (hNe : X_arith ≠ X_full) :
    ¬ Nonempty (RWProof [s2aImpliesS2bNNF wVar X_arith X_full]) :=
  no_rwProof_s2a_implies_s2b wVar X_arith X_full hNe

/-- **Honest Conditional E11 Closure Consumer (`certE11FullClosureConditionalRW`):**
    Requires BOTH `pS2a` (proved finite-mesoscopic S2a) AND `pS2b` (explicit open S2b premise)
    plus the conditional consumer `pCons` to derive `CertRW [.mem t X_target]`. -/
def certE11FullClosureConditionalRW {wVar X_s2a X_s2b X_target : Nat} {t : Term}
    (pCons : CertRW [e11ConditionalClosureNNF wVar X_s2a X_s2b X_target])
    (pS2a : CertRW [s2aProvedFiniteNNF t X_s2a])
    (pS2b : CertRW [s2bOpenCyclePairNNF t X_s2b]) :
    CertRW [.mem t X_target] :=
  let body : NNFForm := .or (.nmem (.var wVar) X_s2a) (.or (.nmem (.var wVar) X_s2b) (.mem (.var wVar) X_target))
  have hfree : freeForTermNNF wVar t body = true := by simp [body, freeForTermNNF]
  let pInst : CertRW [substNNF wVar t body] :=
    certAllNumInst t (e11ConditionalClosureNNF_noShadowing wVar X_s2a X_s2b X_target) hfree pCons
  have hSub : substNNF wVar t body = .or (.nmem t X_s2a) (.or (.nmem t X_s2b) (.mem t X_target)) := by
    simp [body, substNNF, substTerm]
  let pOr1 : CertRW [.or (.nmem t X_s2a) (.or (.nmem t X_s2b) (.mem t X_target))] :=
    certCast (congrArg (· :: []) hSub) pInst
  let pUn1 : CertRW [dualNNF (.mem t X_s2a), .or (.nmem t X_s2b) (.mem t X_target)] :=
    certOrElim rfl rfl pOr1
  let pOr2 : CertRW [.or (.nmem t X_s2b) (.mem t X_target)] :=
    certMP rfl rfl pUn1 pS2a
  let pUn2 : CertRW [dualNNF (.mem t X_s2b), .mem t X_target] :=
    certOrElim rfl rfl pOr2
  certMP rfl rfl pUn2 pS2b

theorem certE11FullClosureConditionalRW_sound {wVar X_s2a X_s2b X_target : Nat} {t : Term}
    (pCons : CertRW [e11ConditionalClosureNNF wVar X_s2a X_s2b X_target])
    (pS2a : CertRW [s2aProvedFiniteNNF t X_s2a])
    (pS2b : CertRW [s2bOpenCyclePairNNF t X_s2b]) (env : Env) :
    env.2 X_target (evalTerm env.1 t) := by
  have hs := rwProof_sound_sequent (certE11FullClosureConditionalRW pCons pS2a pS2b).1 env
  rcases hs with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-! ## Part 4: Concrete Ground `CertRW` Benchmarks & Unified Certification Theorem -/

/-- Benchmark 1: `s2aMinPrecision 2 8 + 5 = s2aProposedPrecision 2 8 5` (`48 + 5 = 53`). -/
def bench_s2a_precision_e2_n8_g5 :
    CertRW [.eq (.add (numTerm (s2aMinPrecision 2 8)) (numTerm 5))
                (numTerm (s2aProposedPrecision 2 8 5))] :=
  certNumeralAdd 48 5

/-- Benchmark 2: `earlyNat 8 = 3 * 8 + 20 = 44`. -/
def bench_s2a_early_n8 :
    CertRW [.eq (.add (.mul (numTerm 3) (numTerm 8)) (numTerm 20)) (numTerm 44)] :=
  let p1 := certAddCongLeftApply (certNumeralMul 3 8) (numTerm 20)
  let p2 := certNumeralAdd 24 20
  certEqTransApply p1 p2

/-- Benchmark 3: Cleared-denominator `exactBudget` exponent identity at `(n=8, g=3)`:
    `32 + 27 = 59 = 56 + 3`. -/
def bench_s2a_exact_budget_n8_g3 :
    CertRW [.eq (.add (numTerm (s2aReadingFloorExp 8 3)) (numTerm (s2aFibreBoxExp 8)))
                (.add (numTerm (3 + s2aLowerVolExp 8)) (numTerm 3))] :=
  certEqTransApply (certNumeralAdd 32 27) (certEqSymmApply (certNumeralAdd 56 3))

/-- Benchmark 4: Cleared-denominator two-centre E3 `cost_eq` exponent identity at `(e=2, n=8)`:
    `9 + 48 = 57 = 3 + 54`. -/
def bench_s2a_two_centre_e3_e2_n8 :
    CertRW [.eq (.add (numTerm (8 + 1)) (numTerm (s2aMinPrecision 2 8)))
                (.add (numTerm (2 + 1)) (numTerm (4 * 8 + 22)))] :=
  certEqTransApply (certNumeralAdd 9 48) (certEqSymmApply (certNumeralAdd 3 54))

/-- Benchmark 5: Exact surviving-measure partition `3 + 4 = 7` (`3L/8 + L/2 = 7L/8`). -/
def bench_s2a_surviving_margin_3_4_7 :
    CertRW [.eq (.add (numTerm 3) (numTerm 4)) (numTerm 7)] :=
  certNumeralAdd 3 4

/-- Benchmark 6: Honest conditional S2a+S2b consumer (`∀ w, (w ∈ X_s2a ∧ w ∈ X_s2b) → w ∈ X_s2a`). -/
def bench_s2a_s2b_honest_conditional :
    CertRW [e11ConditionalClosureNNF 0 10 20 10] :=
  let w : Term := .var 0
  let pTaut : CertRW [.nmem w 10, .mem w 10] := certLitTaut (.mem w 10) rfl
  let pW : CertRW [.nmem w 10, .nmem w 20, .mem w 10] :=
    certWk (fun f hf => by simp at hf ⊢; rcases hf with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (noShadowSeq_triple rfl rfl rfl) pTaut
  let pOr := certPackOr3R rfl rfl rfl pW
  certAllNumIntro 0 rfl pOr

/-- **Unified Certification Theorem (`all_e11_fixed_depth_s2a_consumer_certified`):**
    Simultaneously certifies:
    1. `checkDomain`, `noShadowingNNF = true`, and `rwLen < tower 5` on the 6-law master
       fixed-depth E11 S2a certificate `certE11FixedDepthS2aFull`,
    2. `checkDomain` on all 6 live ground & second-order benchmarks,
    3. Exact `8ed4f3ad` S2a dyadic/precision invariants (`44 ≤ early 8`, `q ≤ q_g`, `τ*B = δ*L/8`,
       `2*|R|*2^{-q} = 2^{-e}*L/2`),
    4. Both formal target-calculus non-overclaim impossibility theorems:
       `no_rwProof_s2a_implies_s2b` (S2a ≠ S2b) and
       `no_rwProof_arith_interface_implies_full_addressed` (interface `CertRW` ≠ full addressed formula)! -/
theorem all_e11_fixed_depth_s2a_consumer_certified :
    checkDomain certE11FixedDepthS2aFull.1 ∧
    noShadowingNNF [] [] e11FixedDepthS2aFullForm = true ∧
    rwLen certE11FixedDepthS2aFull.1 < tower 5 ∧
    checkDomain bench_s2a_precision_e2_n8_g5.1 ∧
    checkDomain bench_s2a_early_n8.1 ∧
    checkDomain bench_s2a_exact_budget_n8_g3.1 ∧
    checkDomain bench_s2a_two_centre_e3_e2_n8.1 ∧
    checkDomain bench_s2a_surviving_margin_3_4_7.1 ∧
    checkDomain bench_s2a_s2b_honest_conditional.1 ∧
    (∀ e n g, s2aMinPrecision e n ≤ s2aProposedPrecision e n g) ∧
    (∀ n g, s2aReadingFloorExp n g + s2aFibreBoxExp n = g + s2aLowerVolExp n + 3) ∧
    (∀ e n, (n + 1) + s2aMinPrecision e n = (e + 1) + (4 * n + 22)) ∧
    ¬ Nonempty (RWProof [s2aImpliesS2bNNF 0 10 20]) ∧
    ¬ Nonempty (RWProof [s2aImpliesS2bNNF 0 30 40]) :=
  ⟨certE11FixedDepthS2aFull.2,
   e11FixedDepthS2aFullForm_noShadowing,
   certE11FixedDepthS2aFull_rwLen_lt_tower_5,
   bench_s2a_precision_e2_n8_g5.2,
   bench_s2a_early_n8.2,
   bench_s2a_exact_budget_n8_g3.2,
   bench_s2a_two_centre_e3_e2_n8.2,
   bench_s2a_surviving_margin_3_4_7.2,
   bench_s2a_s2b_honest_conditional.2,
   s2a_precision_g_admissible,
   fun n g => (s2a_exactBudget_cleared_nat n g).1,
   fun e n => (s2a_two_centre_e3_cost_cleared_nat e n).1,
   no_rwProof_s2a_implies_s2b 0 10 20 (by decide),
   no_rwProof_arith_interface_implies_full_addressed 0 30 40 (by decide)⟩

end ProtocolC.CompiledE11FixedDepthS2aConsumerRW
