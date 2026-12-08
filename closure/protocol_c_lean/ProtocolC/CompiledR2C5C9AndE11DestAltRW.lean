/-
  Protocol C — Astra `aaf8c0fc` + `25076442` Receipts Compiled into Target Calculus `CertRW`:
  Literal, `checkDomain`-Certified `TargetCalculus.RWProof` Construction with
  Proved Explicit Concrete `rwLen < 2^26 < tower 5` (Zero Proxy Gap, Pure `Init` + `ProtocolC.*`):

  Compiles the subtraction-free PA / dyadic arithmetic and finite-combinatorial laws backing
  Astra commits `aaf8c0fc` (*Pin true tower monotonicity, original C9 stop, and two-list
  correlation receipts*) and `25076442` (*Pin literal E11 destination alternative and 26
  historical R2 cut roots*) into ONE single closed, zero-shadowing `CertRW` / `RWProof` term
  (`certR2C5C9AndE11DestAltFull`) sharing `D4AndE11BudgetInequalitiesRW.ringCtx`
  (discharged ONCE at the top, `< 2^26 < tower 5` RW symbols):

    **Part A — `aaf8c0fc` Tower Monotonicity, Original C9 Stop, C8 Price Gap, & Two-List Correlation:**
    1. `towerMonotoneTwoStepForm` (`Tree3GramC9StrictSubtraction.assemble` + `Tree3W8TowerProgress.monotone`):
         `(∀ a b c, a ≤ b → b ≤ c → a ≤ c) ∧ (∀ i t, i + 2 ≤ t → i < t ∧ i + 1 < t)`
    2. `c8PriceGapContradictionForm` (`Tree3GramC8PriceGap.impossible`, cleared-denominator PA refutation):
         `∀ d L M E dX, 1 ≤ d → 1 ≤ L → M = 8 * (L * d) → 16 * E ≤ M`
         `  → M ≤ dX + (L + (2 * E + d * L)) → 8 * dX + 1 ≤ 2 * M → False`
    3. `c8FejerAndHarmonicBillForm` (`Tree3GramC8Fejer.dominates` + `Tree3GramC8HarmonicBill.bill`):
         `(∀ N S, N ≤ 2 * S → N * N ≤ 4 * (S * S))`
         `∧ (∀ D w, 4 * ((32 * D) * w) = 128 * (D * w))`
         `∧ (∀ M, 1 ≤ M → 4 * M ≤ 4 * (M * M))`
    4. `twoListCorrelationLowerUpperForm` (`Tree3W8SourceAverages.lower`, `.upper`, `.squeeze`):
         `(∀ pq err A B C, pq ≤ C + err → B ≤ pq + err → 2 * C ≤ A + B → pq ≤ A + 3 * err)`
         `∧ (∀ m b r, b ≤ 1 → b * b ≤ m → (b + r) * (b + r) ≤ m + (2 * r + r * r))`
         `∧ ((2 * 1 + 1 * 1) + 3 * (1 * 1) = 6)`

    **Part B — `25076442` E11 Destination Alternative, Two-Bin Jacobian Margin, & 26-Root Ordinal Cuts:**
    5. `e11DestAreaAndAlternativeForm` (`Tree3E11D4ActualDestinationAlternative.big`, `.paid`, `.alternative`):
         `((7 * (512 * 512) + 253960 = 8 * (511 * 511)) ∧ (4 * 8 = 32 ∧ 32 < 64))`
         `∧ (∀ w A D fee, 7 * w ≤ 8 * (A + (D + fee)) → 8 * fee ≤ w → 2 * A < w → 4 * D ≤ w → False)`
    6. `e11FixedMoveAndDiameterForm` (`Tree3E11D4ActualDestinationAlternative.fixedMove` + `.diameter`):
         `((4 * (5 * 5) = 100 ∧ 4 * 100 < 512) ∧ (1 + 2 * 2 = 5))`
         `∧ ((∀ w M, 1 ≤ w → 512 * M ≤ 100 * w → w ≤ 4 * M → False) ∧ (∀ d, d + 4 * d = 5 * d))`
    7. `e11TwoBinJacobianMarginForm` (`Tree3E11D4SpernerSeparatedWindow.ordered`, `.slope`):
         `((8 * 2048 = 16384 ∧ 4 * 4096 = 16384) ∧ (∀ n, (n + 5) + 14 = n + 19))`
         `∧ (∀ d u v a b, d < 2048 * u → 16384 * a ≤ d → 16384 * b ≤ d → u ≤ a + (v + b) → 4096 * v ≤ d → False)`
    8. `d4C6FactorCouplingGateForm` (`tree3-d4-c6-factor-coupling.json` `k = 2, q = 7` gate separation):
         `(2 + 5 = 7 ∧ 2 * 16384 = 32768) ∧ (19 * 2 < 13 * 4 ∧ 13 * 64 < 431 * 2)`
         `∧ (6 * 64 + 63 = 447 ∧ 431 + 16 = 447) ∧ (6 * 16384 + 1 < 13 * 8192 + 4096)`
    9. `ordinal26RootsAccountingForm` (`tree3-d4-c6-original-ordinal.json` 26-root census & `within_three`):
         `(((((((1 + 2) + 5) + 3) + 4) + 5) + 5) + 1 = 26) ∧ (9 * 63 = 567)`
         `∧ (34287 < 65536 ∧ 1256253 < 2097152 ∧ 13895898 < 16777216)`
         `∧ (∀ x y z, x ≤ y + 1 → y ≤ z + 2 → x ≤ z + 3)`
   10. `e11FivePigmentSplitExclusionForm` (`E11D4FourDestinations.split` pointwise 5-pigment exclusion
       + pure-`Init` `e11_missing_fifth_pigment` covering `E11D4FourDestinations.missing`):
         `∀ c0 c1 c2 c3 X i0 i1 i2 i3, c0 = c1 → c0 = c2 → c0 = c3`
         `  → (c0 = X ∨ c0 = i0 ∨ c0 = i1 ∨ c0 = i2 ∨ c0 = i3)`
         `  → c0 ≠ i0 → c1 ≠ i1 → c2 ≠ i2 → c3 ≠ i3 → (c0 = X ∧ c1 = X ∧ c2 = X ∧ c3 = X)`

  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.*` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `native_decide`, ZERO custom axioms; `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  **Strict Conditional Scope Boundary (Zero Overclaim):**
  Every `CertRW` theorem here is a subtraction-free PA / dyadic arithmetic or finite-combinatorial
  sub-lemma. Upstream analytic and limiting-stage source obligations remain explicitly external:
  - C5 two-successor subtraction on strictly ordered positive original raw radii
    (`Tree3GramC9StrictSubtraction.assemble` strict nonzero ordered-radii premise),
  - C7/C8 equivariant barycentre/collision supply (single finite template list with small
    integrated predecessor error, exact harmonic identification on the predecessor, and
    short-frequency phase/cell geometry),
  - E11 limiting-scale disagreement estimate ruling out the `≥ 2^(-2g)/4` displaced-destination
    disagreement branch on one limiting colouring.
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
import ProtocolC.CalculusConversion

namespace ProtocolC.CompiledR2C5C9AndE11DestAltRW

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 800000

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.PAOrderAndInequalityLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.CompiledR2Phase27ErgodicAndBandsRW
open ProtocolC.CalculusConversion (tower tower_strictMono)

/-! ## Part 0: Exact SHA-256 Receipt Pins (`aaf8c0fc` + `25076442`) & Pure-`Init` Missing-5th Lemma -/

def commitHash_aaf8c0fc : String := "aaf8c0fcd862f30cfde2efabbc824ea4fc66ebe9"
def commitHash_25076442 : String := "25076442859509df9d010ca9377aa9427029434e"

def sha256_c8_weighted_receipt : String :=
  "a1802c407ba33a1e0f0070527b25256403b7d2c01ae5b638c9e664800e67156f"
def sha256_c9_actual_finite_stop_lean : String :=
  "2bc15c0d1280f436e7f9488a4c28530e98b207065ded9aa6c071dfc535fbd9e6"
def sha256_w8_source_averages_lean : String :=
  "2504a5e7907aefabff1e2b22464c166cf3aece54cfe23418dfada1e67d263d91"
def sha256_selector_return_slice : String :=
  "6d82388e51e48624207bb795536d39e7360d7399925c9573496945bd479975e6"
def sha256_selector_rational_kernel : String :=
  "80e96f00045e2e7fc99773550d006b21d42458c0ebe716b342373f9df1bb443f"
def sha256_e11_four_destinations_replay : String :=
  "2467438ba3807591f1b82d61628a73e45bc2dfc372577e40a22e899e779e6889"
def sha256_e11_sperner_separated_window_lean : String :=
  "90433f072f7526246a6bb4df273eaa0c149b58f2278f57c1fbad0bdb0daad6e7"
def sha256_d4_c6_factor_coupling : String :=
  "d6ca44da46c5bb5e6b0726614ddc8b9c465c2100637107a626b05b9c4a4eb211"
def sha256_d4_c6_original_ordinal : String :=
  "5d943c0eb4b0618973d5db0e82a25f75303be4e5fc90e18e971f1d62d5c9577c"
def sha256_prepack_bank02_price : String :=
  "5f3ab4b40086431a75b836afd040ae9ce1db574e54a3039433e7b6366a1f0dd3"
def sha256_shared_mass_reg11_price : String :=
  "d61e37b39a3ce0de8d4292c96b6c6880d45b8f2667b7f88c56c76be6326d8814"

/-- Exact 26-root count partition across the 8 archived source modules of
    `tree3-d4-c6-original-ordinal.json` (`1 + 2 + 5 + 3 + 4 + 5 + 5 + 1 = 26`). -/
def ordinal26RootGroupCounts : List Nat := [1, 2, 5, 3, 4, 5, 5, 1]

theorem ordinal26RootGroupCounts_sum :
    ordinal26RootGroupCounts.length = 8 ∧
    ordinal26RootGroupCounts.foldl (· + ·) 0 = 26 :=
  ⟨rfl, rfl⟩

private def fin5MissingElem (a0 a1 a2 a3 : Fin 5) : Fin 5 :=
  if (⟨0, by decide⟩ : Fin 5) ≠ a0 ∧ (⟨0, by decide⟩ : Fin 5) ≠ a1 ∧
     (⟨0, by decide⟩ : Fin 5) ≠ a2 ∧ (⟨0, by decide⟩ : Fin 5) ≠ a3 then ⟨0, by decide⟩
  else if (⟨1, by decide⟩ : Fin 5) ≠ a0 ∧ (⟨1, by decide⟩ : Fin 5) ≠ a1 ∧
          (⟨1, by decide⟩ : Fin 5) ≠ a2 ∧ (⟨1, by decide⟩ : Fin 5) ≠ a3 then ⟨1, by decide⟩
  else if (⟨2, by decide⟩ : Fin 5) ≠ a0 ∧ (⟨2, by decide⟩ : Fin 5) ≠ a1 ∧
          (⟨2, by decide⟩ : Fin 5) ≠ a2 ∧ (⟨2, by decide⟩ : Fin 5) ≠ a3 then ⟨2, by decide⟩
  else if (⟨3, by decide⟩ : Fin 5) ≠ a0 ∧ (⟨3, by decide⟩ : Fin 5) ≠ a1 ∧
          (⟨3, by decide⟩ : Fin 5) ≠ a2 ∧ (⟨3, by decide⟩ : Fin 5) ≠ a3 then ⟨3, by decide⟩
  else ⟨4, by decide⟩

private def fin5All (p : Fin 5 → Bool) : Bool :=
  p ⟨0, by decide⟩ && p ⟨1, by decide⟩ && p ⟨2, by decide⟩ && p ⟨3, by decide⟩ && p ⟨4, by decide⟩

private theorem fin5All_spec {p : Fin 5 → Bool} (h : fin5All p = true) (x : Fin 5) :
    p x = true := by
  simp only [fin5All, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  rcases x with ⟨k, hk⟩
  match k, hk with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4

private def fin5MissingCheck (a0 a1 a2 a3 : Fin 5) : Bool :=
  if a0 == a1 || a0 == a2 || a0 == a3 || a1 == a2 || a1 == a3 || a2 == a3 then true
  else
    let X := fin5MissingElem a0 a1 a2 a3
    (a0 != X) && (a1 != X) && (a2 != X) && (a3 != X) &&
    fin5All (fun z => (z == X) || (z == a0) || (z == a1) || (z == a2) || (z == a3))

private theorem fin5MissingCheck_all :
    fin5All (fun a0 => fin5All (fun a1 => fin5All (fun a2 => fin5All (fun a3 =>
      fin5MissingCheck a0 a1 a2 a3)))) = true := rfl

private theorem fin5_missing_fifth_spec (a0 a1 a2 a3 : Fin 5)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    let X := fin5MissingElem a0 a1 a2 a3
    (a0 ≠ X ∧ a1 ≠ X ∧ a2 ≠ X ∧ a3 ≠ X) ∧
    (∀ z : Fin 5, z ≠ X → z = a0 ∨ z = a1 ∨ z = a2 ∨ z = a3) := by
  have h := fin5All_spec (fin5All_spec (fin5All_spec (fin5All_spec fin5MissingCheck_all a0) a1) a2) a3
  have hne : (a0 == a1 || a0 == a2 || a0 == a3 || a1 == a2 || a1 == a3 || a2 == a3) = false := by
    simp [h01, h02, h03, h12, h13, h23]
  simp only [fin5MissingCheck, hne, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩, hcov⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact bne_iff_ne.mp hx0
  · exact bne_iff_ne.mp hx1
  · exact bne_iff_ne.mp hx2
  · exact bne_iff_ne.mp hx3
  · intro z hz
    have hz' := fin5All_spec hcov z
    simp only [Bool.or_eq_true, beq_iff_eq] at hz'
    rcases hz' with ((((heq | h0) | h1) | h2) | h3)
    · exact False.elim (hz heq)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h3))

/-- Pure-`Init` kernel-verified `E11D4FourDestinations.missing`:
    Every injective map `i : Fin 4 → Fin 5` misses a unique 5th pigment `X : Fin 5`
    such that every other pigment `z ≠ X` lies in the image of `i`. -/
theorem e11_missing_fifth_pigment (i : Fin 4 → Fin 5)
    (hinj : ∀ a b : Fin 4, i a = i b → a = b) :
    ∃ X : Fin 5, (∀ j : Fin 4, i j ≠ X) ∧ (∀ z : Fin 5, z ≠ X → ∃ j : Fin 4, i j = z) := by
  let a0 := i ⟨0, by decide⟩
  let a1 := i ⟨1, by decide⟩
  let a2 := i ⟨2, by decide⟩
  let a3 := i ⟨3, by decide⟩
  have h01 : a0 ≠ a1 := fun h => by have := hinj ⟨0, by decide⟩ ⟨1, by decide⟩ h; cases this
  have h02 : a0 ≠ a2 := fun h => by have := hinj ⟨0, by decide⟩ ⟨2, by decide⟩ h; cases this
  have h03 : a0 ≠ a3 := fun h => by have := hinj ⟨0, by decide⟩ ⟨3, by decide⟩ h; cases this
  have h12 : a1 ≠ a2 := fun h => by have := hinj ⟨1, by decide⟩ ⟨2, by decide⟩ h; cases this
  have h13 : a1 ≠ a3 := fun h => by have := hinj ⟨1, by decide⟩ ⟨3, by decide⟩ h; cases this
  have h23 : a2 ≠ a3 := fun h => by have := hinj ⟨2, by decide⟩ ⟨3, by decide⟩ h; cases this
  have ⟨⟨hx0, hx1, hx2, hx3⟩, hcov⟩ := fin5_missing_fifth_spec a0 a1 a2 a3 h01 h02 h03 h12 h13 h23
  refine ⟨fin5MissingElem a0 a1 a2 a3, ?_, ?_⟩
  · intro ⟨k, hk⟩
    match k, hk with
    | 0, _ => exact hx0
    | 1, _ => exact hx1
    | 2, _ => exact hx2
    | 3, _ => exact hx3
  · intro z hz
    rcases hcov z hz with h | h | h | h
    · exact ⟨⟨0, by decide⟩, h.symm⟩
    · exact ⟨⟨1, by decide⟩, h.symm⟩
    · exact ⟨⟨2, by decide⟩, h.symm⟩
    · exact ⟨⟨3, by decide⟩, h.symm⟩

/-! ## Part 1: Lightweight `RWB` Helpers (`bCap`, `bBinMul`, `bBinLt`, & Pure-FO Combinators) -/

/-- Replace an `RWB`'s symbolic `bound` with any kernel-proved concrete integer ceiling `B`,
    keeping the exact same `CertRW` proof term while preventing redundant `decide` re-reduction. -/
private def bCap {s : List NNFForm} (B : Nat) (p : RWB s) (h : p.bound < B) : RWB s :=
  ⟨p.cert, B, Nat.le_of_lt (Nat.lt_of_le_of_lt p.hle h)⟩

private theorem not_mem_tv_gt {v : Nat} {t : Term} (h : maxVarTerm t < v) : v ∉ termVars t :=
  fun hm => by have := termVars_le_maxVarTerm hm; omega

private theorem not_mem_fv_leW_loc {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (leFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_tv_gt ha ha'
    · exact hw hvw
  · exact not_mem_tv_gt hb h2

private theorem not_mem_fv_notLeW_loc {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLeFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_tv_gt ha ha'
    · exact hw hvw
  · exact not_mem_tv_gt hb h2

private theorem not_mem_fv_ltW_loc {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (ltFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_tv_gt ha ha'
    · exact hw hvw
  · exact not_mem_tv_gt hb h2

private theorem not_mem_fv_notLtW_loc {w v : Nat} {a b : Term} (hw : v ≠ w)
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (notLtFormW w a b) := by
  simp only [freeVarsNNF, List.mem_filter, List.mem_append, termVars,
    List.mem_cons, List.not_mem_nil, or_false]
  rintro ⟨h1 | h2, _⟩
  · rcases h1 with ha' | hvw
    · exact not_mem_tv_gt ha ha'
    · exact hw hvw
  · exact not_mem_tv_gt hb h2

private theorem not_mem_fv_neq_loc {v : Nat} {a b : Term}
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (.neq a b) := by
  simp only [freeVarsNNF, List.mem_append, not_or]
  exact ⟨not_mem_tv_gt ha, not_mem_tv_gt hb⟩

private theorem not_mem_fv_eq_loc {v : Nat} {a b : Term}
    (ha : maxVarTerm a < v) (hb : maxVarTerm b < v) : v ∉ freeVarsNNF (.eq a b) := by
  simp only [freeVarsNNF, List.mem_append, not_or]
  exact ⟨not_mem_tv_gt ha, not_mem_tv_gt hb⟩

/-- Budget-tracked `bAddFourMidLoc`: `(a + b) + (c + d) = (a + c) + (b + d)` inside `ringCtx`. -/
private def bAddFourMidLoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hc : maxVarTerm c < 20) :
    RWB (.eq (.add (.add a b) (.add c d)) (.add (.add a c) (.add b d)) :: side) :=
  let p1 := bAddAssoc hside hr a b (.add c d) ha hb
  let p2 := bAddCongR hside a
    (bTrans hside (bSymm hside (bAddAssoc hside hr b c d hb hc))
      (bTrans hside (bAddCongL hside d (bAddComm hside hr b c hb))
        (bAddAssoc hside hr c b d hc hb)))
  bTrans hside p1
    (bTrans hside p2
      (bSymm hside (bAddAssoc hside hr a c (.add b d) ha hc)))

private def bMulZeroRLoc {side : List NNFForm} (hside : noShadowSeq side) (t : Term) :
    RWB (.eq (.mul t .zero) .zero :: side) :=
  bLift rfl hside ⟨certMulZero t, 155 + 12 * termLen t, certMulZero_rwLen_le t⟩

private def bMulZeroLLoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (t : Term) :
    RWB (.eq (.mul .zero t) .zero :: side) :=
  bCast (by simp [substTerm])
    (bInst1Eq hside (.mul .zero (.var 20)) .zero t
      (hr _ (by simp [ringCtx, ringLaws, mulZeroL20Form])))

private def bBinMulStepLoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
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
    have hk : 2 * (q * b) = (2 * (q * b) - 2) + 2 := by omega
    rw [hk, binTerm_step]
    have hev : ((2 * (q * b) - 2) + 2) % 2 = 0 := by omega
    have hdiv : ((2 * (q * b) - 2) + 2) / 2 = q * b := by omega
    simp [hev, hdiv, t2]
  if ha : (a + 2) % 2 = 0 then
    have hmul : (a + 2) * b = 2 * (q * b) := by
      have : a + 2 = 2 * q := by omega
      rw [this, Nat.mul_assoc]
    bCast (by
      congr 1
      have hA : binTerm (a + 2) = .mul t2 (binTerm q) := by
        rw [binTerm_step a, beq_iff_eq.mpr ha]; rfl
      rw [hA, hmul, h2qb]) pDouble
  else
    have han : ((a + 2) % 2 == 0) = false := beq_false_of_ne ha
    have hmul : (a + 2) * b = 2 * (q * b) + b := by
      have : a + 2 = 2 * q + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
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

private theorem lt_two_pow_log2_succ (a : Nat) : a < 2 ^ (Nat.log2 a + 1) := by
  by_cases ha : a = 0
  · subst ha; decide
  · exact (Nat.log2_lt ha).mp (Nat.lt_succ_self _)

private def bBinMulAuxLoc {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    (fuel a b : Nat) → a < 2 ^ fuel →
    RWB (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side)
  | 0, 0, b, _ => bCast (by rw [Nat.zero_mul]; rfl) (bMulZeroLLoc hside hr (binTerm b))
  | 0, _ + 1, _, hfuel => False.elim (by omega)
  | _ + 1, 0, b, _ => bCast (by rw [Nat.zero_mul]; rfl) (bMulZeroLLoc hside hr (binTerm b))
  | _ + 1, 1, b, _ => bCast (by rw [Nat.one_mul]; rfl) (bMulOneL hside hr (binTerm b))
  | fuel + 1, a + 2, b, hfuel =>
    if hb0 : b = 0 then
      bCast (by subst hb0; rw [Nat.mul_zero]; rfl) (bMulZeroRLoc hside (binTerm (a + 2)))
    else
      bBinMulStepLoc hside hr a b hb0
        (bBinMulAuxLoc hside hr fuel ((a + 2) / 2) b (by rw [Nat.pow_succ] at hfuel; omega))

/-- Budget-tracked `O((log a) * log(a*b))` binary multiplication in `ringCtx`. -/
def bBinMul {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) (a b : Nat) :
    RWB (.eq (.mul (binTerm a) (binTerm b)) (binTerm (a * b)) :: side) :=
  bBinMulAuxLoc hside hr (Nat.log2 a + 1) a b (lt_two_pow_log2_succ a)

/-- Budget-tracked ground `<` witness `ltFormW w (binTerm a) (binTerm b)` for `a < b`. -/
def bBinLt {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (w a b : Nat) (h : a < b) : RWB (ltFormW w (binTerm a) (binTerm b) :: side) :=
  let d := b - a - 1
  have hab : a + (d + 1) = b := by omega
  let pEq : RWB (.eq (.add (binTerm a) (.succ (binTerm d))) (binTerm b) :: side) :=
    bCast (by rw [hab])
      (bTrans hside (bAddCongR hside (binTerm a) (bBinSucc hside hr d))
        (bBinAdd hside hr a (d + 1)))
  let pSub : RWB (substNNF w (binTerm d) (.eq (.add (binTerm a) (.succ (.var w))) (binTerm b)) :: side) :=
    bCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show w ∉ termVars (binTerm a) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show w ∉ termVars (binTerm b) by rw [termVars_binTerm]; simp)]) pEq
  bExNum w (.eq (.add (binTerm a) (.succ (.var w))) (binTerm b)) (binTerm d) rfl rfl hside pSub

/-- Budget-tracked `bLitHypK` helper for any `.neq s t ∈ side`: proves `.eq s t :: side`. -/
private def bLitHypMem {side : List NNFForm} (hside : noShadowSeq side) {s t : Term}
    (hmem : .neq s t ∈ side) : RWB (.eq s t :: side) :=
  bWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_of_mem _ hmem
    · exact List.mem_cons_self) (noShadowSeq_cons_of rfl hside) (bLitTaut (.eq s t) rfl)

/-- Helper: from `a + S(b) = 0` derive contradiction in `side` (using `bAddSuccR` + `bSuccEqZeroElim`). -/
private def bAddSuccEqZeroContra {side : List NNFForm} (hside : noShadowSeq side)
    {a b : Term} (p : RWB (.eq (.add a (.succ b)) .zero :: side)) : RWB side :=
  bSuccEqZeroElim hside (bTrans hside (bSymm hside (bAddSuccR hside a b)) p)

/-- Helper: `c * S(w) = S(c * w + (c - 1))` for concrete `c = k + 1` via `bMulSuccR` + `bAddSuccR`. -/
private def bMulSuccPos {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (k : Nat) (w : Term) :
    RWB (.eq (.mul (binTerm (k + 1)) (.succ w)) (.succ (.add (.mul (binTerm (k + 1)) w) (binTerm k))) :: side) :=
  bTrans hside (bMulSuccR hside (binTerm (k + 1)) w)
    (bTrans hside (bAddCongR hside (.mul (binTerm (k + 1)) w) (bSymm hside (bBinSucc hside hr k)))
      (bAddSuccR hside (.mul (binTerm (k + 1)) w) (binTerm k)))

/-- Helper: `0 = a` from `a = 0` inside `side`, then cancel `k` from `k + x = k` (`= k + 0`) to get `x = 0`. -/
private def bAddCancelEqSelf {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {k x : Term} (_hk : maxVarTerm k < 20) (hx : maxVarTerm x < 20)
    (p : RWB (.eq (.add k x) k :: side)) : RWB (.eq x .zero :: side) :=
  bAddCancelL hside hr hx (by decide)
    (bTrans hside p (bSymm hside (bAddZeroR hside k)))

/-- Disjunction of a nonempty list of `NNFForm`s (right-associated). -/
def orList : List NNFForm → NNFForm
  | [] => .eq .zero .zero
  | [f] => f
  | f :: fs => .or f (orList fs)

private theorem noShadow_orList : ∀ (fs : List NNFForm),
    (∀ f ∈ fs, noShadowingNNF [] [] f = true) → noShadowingNNF [] [] (orList fs) = true
  | [], _ => rfl
  | [f], h => h f List.mem_cons_self
  | f :: g :: fs, h => by
    simp only [orList, noShadowingNNF, Bool.and_eq_true]
    exact ⟨h f List.mem_cons_self, noShadow_orList (g :: fs) (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

/-- Pack any `RWB (fs ++ side)` into `RWB (orList fs :: side)` with tracked budget. -/
private def bPackOrList {side : List NNFForm} (hside : noShadowSeq side) :
    (fs : List NNFForm) → (hfs : ∀ f ∈ fs, noShadowingNNF [] [] f = true) →
    RWB (fs ++ side) → RWB (orList fs :: side)
  | [], _, _ => bRefl hside .zero
  | [f], _, p => p
  | f :: g :: fs, hfs, p =>
    have hf : noShadowingNNF [] [] f = true := hfs f List.mem_cons_self
    have hrest : ∀ x ∈ g :: fs, noShadowingNNF [] [] x = true :=
      fun x hx => hfs x (List.mem_cons_of_mem _ hx)
    have hOrRest : noShadowingNNF [] [] (orList (g :: fs)) = true := noShadow_orList (g :: fs) hrest
    let pRot : RWB ((g :: fs) ++ (f :: side)) :=
      bWk (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | ht
        · exact List.mem_append.mpr (.inr List.mem_cons_self)
        · rcases List.mem_append.mp ht with hIn | hSide
          · exact List.mem_append.mpr (.inl hIn)
          · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hSide)))
        (fun x hx => by
          rcases List.mem_append.mp hx with hIn | hSide
          · exact hrest x hIn
          · rcases List.mem_cons.mp hSide with rfl | hs
            · exact hf
            · exact hside x hs) p
    let pInner : RWB (orList (g :: fs) :: f :: side) :=
      bPackOrList (noShadowSeq_cons_of hf hside) (g :: fs) hrest pRot
    bPackOr2 hf hOrRest hside (bSwap2 hOrRest hf hside pInner)

/-! ## Part 2: `aaf8c0fc` — Tower Monotonicity, C9 Stop, C8 Price Gap, Fejér/Bill, & Two-List Correlation -/

/-! ### Theorem 1: Tower Monotonicity Transitivity & Two-Step Horizon (`Tree3GramC9StrictSubtraction.assemble`) -/

def towerMonotoneTwoStepForm : NNFForm :=
  .and (.all 0 (.all 1 (.all 2
         (.or (notLeFormW 10 (.var 0) (.var 1))
           (.or (notLeFormW 11 (.var 1) (.var 2))
                (leFormW 12 (.var 0) (.var 2)))))))
       (.all 0 (.all 1
         (.or (notLeFormW 10 (.add (.var 0) (binTerm 2)) (.var 1))
           (.and (ltFormW 11 (.var 0) (.var 1))
                 (ltFormW 12 (.add (.var 0) (binTerm 1)) (.var 1))))))

def bTowerMonotoneTwoStepInRing : RWB (towerMonotoneTwoStepForm :: ringCtx) :=
  -- Part 1: `a + w0 = b ∧ b + w1 = c → a + (w0 + w1) = c`
  let a := Term.var 0; let b := Term.var 1; let c := Term.var 2
  let w0 := Term.var 10; let w1 := Term.var 11
  let h0 : NNFForm := .neq (.add a w0) b
  let h1 : NNFForm := .neq (.add b w1) c
  let s2 : List NNFForm := h1 :: h0 :: ringCtx
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let pH0 : RWB (.eq (.add a w0) b :: s2) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add b w1) c :: s2) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pEq1 : RWB (.eq (.add a (.add w0 w1)) c :: s2) :=
    bTrans hs2 (bSymm hs2 (bAddAssoc hs2 hr2 a w0 w1 (by decide) (by decide)))
      (bTrans hs2 (bAddCongL hs2 w1 pH0) pH1)
  let pSub1 : RWB (substNNF 12 (.add w0 w1) (.eq (.add a (.var 12)) c) :: s2) :=
    bCast (by simp only [substNNF, substTerm, a, c, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]) pEq1
  let pLe1 := bExNum 12 (.eq (.add a (.var 12)) c) (.add w0 w1) rfl rfl hs2 pSub1
  let f1 := notLeFormW 11 b c; let f0 := notLeFormW 10 a b
  let pW1 : RWB (f1 :: leFormW 12 a c :: h0 :: ringCtx) :=
    bAllNum 11 (.neq (.add b (.var 11)) c) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · exact not_mem_fv_leW_loc (by decide) (by decide) (by decide)
        · rcases List.mem_cons.mp ht with rfl | hring
          · exact not_mem_fv_neq_loc (by decide) (by decide)
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pLe1))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW1
  let pW0 : RWB (f0 :: .or f1 (leFormW 12 a c) :: ringCtx) :=
    bAllNum 10 (.neq (.add a (.var 10)) b) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by decide),
                 not_mem_fv_leW_loc (by decide) (by decide) (by decide)⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pPart1 := bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bPackOr2 rfl rfl noShadowSeq_ringCtx pW0)))
  -- Part 2: `(i + 2) + w = t → (i + S(S(w)) = t ∧ (i + 1) + S(w) = t)`
  let iv := Term.var 0; let tv := Term.var 1; let w := Term.var 10
  let g0 : NNFForm := .neq (.add (.add iv (binTerm 2)) w) tv
  let sg1 : List NNFForm := g0 :: ringCtx
  have hsg1 : noShadowSeq sg1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hrg1 : HasRing sg1 := hasRing_cons hasRing_self
  let pG0 : RWB (.eq (.add (.add iv (binTerm 2)) w) tv :: sg1) := bLitHyp0 noShadowSeq_ringCtx
  -- `(i + 1) + S(w) = (i + (1 + 1)) + w = (i + 2) + w = t`
  let pLt2Eq : RWB (.eq (.add (.add iv (binTerm 1)) (.succ w)) tv :: sg1) :=
    bTrans hsg1 (bAddAssoc hsg1 hrg1 iv (binTerm 1) (.succ w) (by decide) (by decide))
      (bTrans hsg1 (bAddCongR hsg1 iv
        (bTrans hsg1 (bAddSuccR hsg1 (binTerm 1) w)
          (bTrans hsg1 (bSymm hsg1 (bAddSuccL hsg1 hrg1 (binTerm 1) w (by decide)))
            (bAddCongL hsg1 w (bBinSucc hsg1 hrg1 1)))))
        (bTrans hsg1 (bSymm hsg1 (bAddAssoc hsg1 hrg1 iv (binTerm 2) w (by decide) (by decide))) pG0))
  let pLt2Sub : RWB (substNNF 12 w (.eq (.add (.add iv (binTerm 1)) (.succ (.var 12))) tv) :: sg1) :=
    bCast (by
      simp only [substNNF, substTerm, iv, tv, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 1) by rw [termVars_binTerm]; simp)]) pLt2Eq
  let pLt2 := bExNum 12 (.eq (.add (.add iv (binTerm 1)) (.succ (.var 12))) tv) w rfl rfl hsg1 pLt2Sub
  -- `i + S(S(w)) = (i + 1) + S(w) = t`
  let pLt1Eq : RWB (.eq (.add iv (.succ (.succ w))) tv :: sg1) :=
    bTrans hsg1 (bAddCongR hsg1 iv
      (bSymm hsg1 (bTrans hsg1 (bAddSuccL hsg1 hrg1 .zero (.succ w) (by decide))
        (bSuccCong hsg1 (bAddZeroL hsg1 hrg1 (.succ w))))))
      (bTrans hsg1 (bSymm hsg1 (bAddAssoc hsg1 hrg1 iv (binTerm 1) (.succ w) (by decide) (by decide))) pLt2Eq)
  let pLt1Sub : RWB (substNNF 11 (.succ w) (.eq (.add iv (.succ (.var 11))) tv) :: sg1) :=
    bCast (by simp only [substNNF, substTerm, iv, tv, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]) pLt1Eq
  let pLt1 := bExNum 11 (.eq (.add iv (.succ (.var 11))) tv) (.succ w) rfl rfl hsg1 pLt1Sub
  let pBoth := bAndIntro rfl rfl hsg1 pLt1 pLt2
  let pGW0 : RWB (notLeFormW 10 (.add iv (binTerm 2)) tv ::
                  .and (ltFormW 11 iv tv) (ltFormW 12 (.add iv (binTerm 1)) tv) :: ringCtx) :=
    bAllNum 10 (.neq (.add (.add iv (binTerm 2)) (.var 10)) tv) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_ltW_loc (by decide) (by decide) (by decide),
                 not_mem_fv_ltW_loc (by decide) (by simp [maxVarTerm, iv, maxVarTerm_binTerm]) (by decide)⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pBoth))
  let pPart2 := bAllRing 0 rfl (bAllRing 1 rfl (bPackOr2 rfl rfl noShadowSeq_ringCtx pGW0))
  bAndIntro rfl rfl noShadowSeq_ringCtx pPart1 pPart2

theorem bTowerMonotoneTwoStepInRing_bound_lt : bTowerMonotoneTwoStepInRing.bound < 400000 := by decide

/-! ### Theorem 2: `Tree3GramC8PriceGap.impossible` Cleared-Denominator PA Refutation (`aaf8c0fc`) -/

/-- Exact subtraction-free cleared-denominator PA refutation of `Tree3GramC8PriceGap.impossible`:
    `∀ d L M E dX, 1 ≤ d → 1 ≤ L → M = 8 * (L * d) → 16 * E ≤ M`
    `  → M ≤ dX + (L + (2 * E + d * L)) → 8 * dX + 1 ≤ 2 * M → False`. -/
def c8PriceGapContradictionForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (.or (notLeFormW 10 (binTerm 1) (.var 0))
      (.or (notLeFormW 11 (binTerm 1) (.var 1))
        (.or (.neq (.var 2) (.mul (binTerm 8) (.mul (.var 1) (.var 0))))
          (.or (notLeFormW 12 (.mul (binTerm 16) (.var 3)) (.var 2))
            (.or (notLeFormW 13 (.var 2) (.add (.var 4) (.add (.var 1) (.add (.mul (binTerm 2) (.var 3)) (.mul (.var 0) (.var 1))))))
                 (notLeFormW 14 (.add (.mul (binTerm 8) (.var 4)) (binTerm 1)) (.mul (binTerm 2) (.var 2))))))))))))

def bC8PriceGapContradictionInRing : RWB (c8PriceGapContradictionForm :: ringCtx) :=
  let d := Term.var 0; let L := Term.var 1; let M := Term.var 2; let E := Term.var 3; let dX := Term.var 4
  let wd := Term.var 10; let wL := Term.var 11; let wE := Term.var 12; let wLow := Term.var 13; let wHi := Term.var 14
  let h0 : NNFForm := .neq (.add (binTerm 1) wd) d
  let h1 : NNFForm := .neq (.add (binTerm 1) wL) L
  let h2 : NNFForm := .neq M (.mul (binTerm 8) (.mul L d))
  let h3 : NNFForm := .neq (.add (.mul (binTerm 16) E) wE) M
  let h4 : NNFForm := .neq (.add M wLow) (.add dX (.add L (.add (.mul (binTerm 2) E) (.mul d L))))
  let h5 : NNFForm := .neq (.add (.add (.mul (binTerm 8) dX) (binTerm 1)) wHi) (.mul (binTerm 2) M)
  let s6 : List NNFForm := h5 :: h4 :: h3 :: h2 :: h1 :: h0 :: ringCtx
  have hs6 : noShadowSeq s6 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))))
  have hr6 : HasRing s6 :=
    hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))))
  let pH0 : RWB (.eq (.add (binTerm 1) wd) d :: s6) :=
    bLitHypMem hs6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  let pH2 : RWB (.eq M (.mul (binTerm 8) (.mul L d)) :: s6) :=
    bLitHypMem hs6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let pH3 : RWB (.eq (.add (.mul (binTerm 16) E) wE) M :: s6) :=
    bLitHypMem hs6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let pH4 : RWB (.eq (.add M wLow) (.add dX (.add L (.add (.mul (binTerm 2) E) (.mul d L)))) :: s6) :=
    bLitHypMem hs6 (List.mem_cons_of_mem _ List.mem_cons_self)
  let pH5 : RWB (.eq (.add (.add (.mul (binTerm 8) dX) (binTerm 1)) wHi) (.mul (binTerm 2) M) :: s6) :=
    bLitHypMem hs6 List.mem_cons_self
  -- Step 1: `8 * (d * L) = M` and `8 * L + 8 * (wd * L) = M`
  let p8dL : RWB (.eq (.mul (binTerm 8) (.mul d L)) M :: s6) :=
    bTrans hs6 (bMulCongR hs6 (binTerm 8) (bMulComm hs6 hr6 d L (by decide))) (bSymm hs6 pH2)
  let pLdL : RWB (.eq (.add L (.mul wd L)) (.mul d L) :: s6) :=
    bTrans hs6 (bAddCongL hs6 (.mul wd L) (bSymm hs6 (bMulOneL hs6 hr6 L)))
      (bTrans hs6 (bSymm hs6 (bMulRDist hs6 hr6 (binTerm 1) wd L (by decide) (by decide) (by decide)))
        (bMulCongL hs6 L pH0))
  let p8Lw : RWB (.eq (.add (.mul (binTerm 8) L) (.mul (binTerm 8) (.mul wd L))) M :: s6) :=
    bTrans hs6 (bSymm hs6 (bMulLDist hs6 hr6 (binTerm 8) L (.mul wd L) (by decide) (by decide)))
      (bTrans hs6 (bMulCongR hs6 (binTerm 8) pLdL) p8dL)
  -- Step 2: `8 * (2 * E) = 16 * E`
  let p8x2E : RWB (.eq (.mul (binTerm 8) (.mul (binTerm 2) E)) (.mul (binTerm 16) E) :: s6) :=
    bTrans hs6 (bSymm hs6 (bMulAssoc hs6 hr6 (binTerm 8) (binTerm 2) E (by decide) (by decide)))
      (bMulCongL hs6 E (bBinMul hs6 hr6 8 2))
  -- Step 3: Multiply `h4` by `8` and distribute:
  -- `8*M + 8*wLow = 8*dX + (8*L + (16*E + M))`
  let p8H4 : RWB (.eq (.add (.mul (binTerm 8) M) (.mul (binTerm 8) wLow))
                      (.add (.mul (binTerm 8) dX)
                            (.add (.mul (binTerm 8) L) (.add (.mul (binTerm 16) E) M))) :: s6) :=
    bTrans hs6 (bSymm hs6 (bMulLDist hs6 hr6 (binTerm 8) M wLow (by decide) (by decide)))
      (bTrans hs6 (bMulCongR hs6 (binTerm 8) pH4)
        (bTrans hs6 (bMulLDist hs6 hr6 (binTerm 8) dX (.add L (.add (.mul (binTerm 2) E) (.mul d L))) (by decide) (by decide))
          (bAddCongR hs6 (.mul (binTerm 8) dX)
            (bTrans hs6 (bMulLDist hs6 hr6 (binTerm 8) L (.add (.mul (binTerm 2) E) (.mul d L)) (by decide) (by decide))
              (bAddCongR hs6 (.mul (binTerm 8) L)
                (bTrans hs6 (bMulLDist hs6 hr6 (binTerm 8) (.mul (binTerm 2) E) (.mul d L)
                    (by decide) (by simp [maxVarTerm, E, maxVarTerm_binTerm]))
                  (bAddCong hs6 p8x2E p8dL)))))))
  -- Step 4: Add `k1 := 8*(wd*L) + wE` to both sides:
  -- `(8*L + (16*E + M)) + (8*(wd*L) + wE) = M + (M + M) = 3*M`
  let k1 := Term.add (.mul (binTerm 8) (.mul wd L)) wE
  have h8L : maxVarTerm (.mul (binTerm 8) L) < 20 := by simp [maxVarTerm, L, maxVarTerm_binTerm]
  have h16E : maxVarTerm (.mul (binTerm 16) E) < 20 := by simp [maxVarTerm, E, maxVarTerm_binTerm]
  have h8wdL : maxVarTerm (.mul (binTerm 8) (.mul wd L)) < 20 := by simp [maxVarTerm, wd, L, maxVarTerm_binTerm]
  have h8dX : maxVarTerm (.mul (binTerm 8) dX) < 20 := by simp [maxVarTerm, dX, maxVarTerm_binTerm]
  let p3M_eq : RWB (.eq (.add M (.add M M)) (.mul (binTerm 3) M) :: s6) :=
    bTrans hs6 (bAddCong hs6 (bSymm hs6 (bMulOneL hs6 hr6 M))
      (bTrans hs6 (bAddCong hs6 (bSymm hs6 (bMulOneL hs6 hr6 M)) (bSymm hs6 (bMulOneL hs6 hr6 M)))
        (bTrans hs6 (bSymm hs6 (bMulRDist hs6 hr6 (binTerm 1) (binTerm 1) M (by decide) (by decide) (by decide)))
          (bMulCongL hs6 M (bBinAdd hs6 hr6 1 1)))))
      (bTrans hs6 (bSymm hs6 (bMulRDist hs6 hr6 (binTerm 1) (binTerm 2) M (by decide) (by decide) (by decide)))
        (bMulCongL hs6 M (bBinAdd hs6 hr6 1 2)))
  let pTail3M : RWB (.eq (.add (.add (.mul (binTerm 8) L) (.add (.mul (binTerm 16) E) M)) k1)
                         (.mul (binTerm 3) M) :: s6) :=
    bTrans hs6 (bAddFourMidLoc hs6 hr6 (.mul (binTerm 8) L) (.add (.mul (binTerm 16) E) M)
        (.mul (binTerm 8) (.mul wd L)) wE h8L (by simp [maxVarTerm, E, M, maxVarTerm_binTerm]) h8wdL)
      (bTrans hs6 (bAddCong hs6 p8Lw
        (bTrans hs6 (bAddCongL hs6 wE (bAddComm hs6 hr6 (.mul (binTerm 16) E) M h16E))
          (bTrans hs6 (bAddAssoc hs6 hr6 M (.mul (binTerm 16) E) wE (by decide) h16E)
            (bAddCongR hs6 M pH3))))
        (bTrans hs6 (bAddCongR hs6 M (bAddComm hs6 hr6 M M (by decide))) p3M_eq))
  -- Combine into `3*M + (5*M + (8*wLow + k1)) = 3*M + 8*dX`, then cancel `3*M`!
  let k2 := Term.add (.mul (binTerm 8) wLow) k1
  let p8M_split : RWB (.eq (.mul (binTerm 8) M) (.add (.mul (binTerm 3) M) (.mul (binTerm 5) M)) :: s6) :=
    bTrans hs6 (bMulCongL hs6 M (bSymm hs6 (bBinAdd hs6 hr6 3 5)))
      (bMulRDist hs6 hr6 (binTerm 3) (binTerm 5) M (by decide) (by decide) (by decide))
  let pStep4 : RWB (.eq (.add (.mul (binTerm 3) M) (.add (.mul (binTerm 5) M) k2))
                        (.add (.mul (binTerm 3) M) (.mul (binTerm 8) dX)) :: s6) :=
    bTrans hs6 (bSymm hs6 (bAddAssoc hs6 hr6 (.mul (binTerm 3) M) (.mul (binTerm 5) M) k2
        (by simp [maxVarTerm, M, maxVarTerm_binTerm]) (by simp [maxVarTerm, M, maxVarTerm_binTerm])))
      (bTrans hs6 (bAddCongL hs6 k2 (bSymm hs6 p8M_split))
        (bTrans hs6 (bSymm hs6 (bAddAssoc hs6 hr6 (.mul (binTerm 8) M) (.mul (binTerm 8) wLow) k1
            (by simp [maxVarTerm, M, maxVarTerm_binTerm]) (by simp [maxVarTerm, wLow, maxVarTerm_binTerm])))
          (bTrans hs6 (bAddCongL hs6 k1 p8H4)
            (bTrans hs6 (bAddAssoc hs6 hr6 (.mul (binTerm 8) dX)
                (.add (.mul (binTerm 8) L) (.add (.mul (binTerm 16) E) M)) k1 h8dX
                (by simp [maxVarTerm, L, E, M, maxVarTerm_binTerm]))
              (bTrans hs6 (bAddCongR hs6 (.mul (binTerm 8) dX) pTail3M)
                (bAddComm hs6 hr6 (.mul (binTerm 8) dX) (.mul (binTerm 3) M) h8dX))))))
  let p5M : RWB (.eq (.add (.mul (binTerm 5) M) k2) (.mul (binTerm 8) dX) :: s6) :=
    bAddCancelL hs6 hr6
      (by simp [maxVarTerm, M, k2, k1, wLow, wd, L, wE, maxVarTerm_binTerm]) h8dX pStep4
  -- Step 5: Add `1 + wHi` to both sides and use `pH5`:
  -- `2*M + (3*M + (k2 + (1 + wHi))) = 2*M` ⇒ cancel `2*M` ⇒ `3*M + (k2 + S(wHi)) = 0` ⇒ `False`!
  let p5M_split : RWB (.eq (.mul (binTerm 5) M) (.add (.mul (binTerm 2) M) (.mul (binTerm 3) M)) :: s6) :=
    bTrans hs6 (bMulCongL hs6 M (bSymm hs6 (bBinAdd hs6 hr6 2 3)))
      (bMulRDist hs6 hr6 (binTerm 2) (binTerm 3) M (by decide) (by decide) (by decide))
  let pStep5 : RWB (.eq (.add (.mul (binTerm 2) M) (.add (.mul (binTerm 3) M) (.add k2 (.add (binTerm 1) wHi))))
                        (.mul (binTerm 2) M) :: s6) :=
    bTrans hs6 (bSymm hs6 (bAddAssoc hs6 hr6 (.mul (binTerm 2) M) (.mul (binTerm 3) M)
        (.add k2 (.add (binTerm 1) wHi))
        (by simp [maxVarTerm, M, maxVarTerm_binTerm]) (by simp [maxVarTerm, M, maxVarTerm_binTerm])))
      (bTrans hs6 (bAddCongL hs6 (.add k2 (.add (binTerm 1) wHi)) (bSymm hs6 p5M_split))
        (bTrans hs6 (bSymm hs6 (bAddAssoc hs6 hr6 (.mul (binTerm 5) M) k2 (.add (binTerm 1) wHi)
            (by simp [maxVarTerm, M, maxVarTerm_binTerm])
            (by simp [maxVarTerm, k2, k1, wLow, wd, L, wE, maxVarTerm_binTerm])))
          (bTrans hs6 (bAddCongL hs6 (.add (binTerm 1) wHi) p5M)
            (bTrans hs6 (bSymm hs6 (bAddAssoc hs6 hr6 (.mul (binTerm 8) dX) (binTerm 1) wHi h8dX (by decide))) pH5))))
  let pZero : RWB (.eq (.add (.mul (binTerm 3) M) (.add k2 (.add (binTerm 1) wHi))) .zero :: s6) :=
    bAddCancelEqSelf hs6 hr6 (by simp [maxVarTerm, M, maxVarTerm_binTerm])
      (by simp [maxVarTerm, M, k2, k1, wLow, wd, L, wE, wHi, maxVarTerm_binTerm]) pStep5
  let pOneS : RWB (.eq (.add (binTerm 1) wHi) (.succ wHi) :: s6) :=
    bTrans hs6 (bAddSuccL hs6 hr6 .zero wHi (by decide)) (bSuccCong hs6 (bAddZeroL hs6 hr6 wHi))
  let pContra : RWB s6 :=
    bAddSuccEqZeroContra hs6
      (bTrans hs6 (bAddCongR hs6 (.mul (binTerm 3) M)
        (bTrans hs6 (bSymm hs6 (bAddSuccR hs6 k2 wHi)) (bAddCongR hs6 k2 (bSymm hs6 pOneS)))) pZero)
  -- Close witnesses `14, 13, 12, 11, 10` and pack the 5 `.or`s!
  let f5 := notLeFormW 14 (.add (.mul (binTerm 8) dX) (binTerm 1)) (.mul (binTerm 2) M)
  let f4 := notLeFormW 13 M (.add dX (.add L (.add (.mul (binTerm 2) E) (.mul d L))))
  let f3 := notLeFormW 12 (.mul (binTerm 16) E) M
  let f1 := notLeFormW 11 (binTerm 1) L
  let f0 := notLeFormW 10 (binTerm 1) d
  let pW5 : RWB (f5 :: h4 :: h3 :: h2 :: h1 :: h0 :: ringCtx) :=
    bAllNum 14 (.neq (.add (.add (.mul (binTerm 8) dX) (binTerm 1)) (.var 14)) (.mul (binTerm 2) M)) 14 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq1
        · exact not_mem_fv_neq_loc (by decide) (by simp [maxVarTerm, dX, L, E, d, maxVarTerm_binTerm])
        · rcases List.mem_cons.mp hq1 with rfl | hq2
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, E, wE, maxVarTerm_binTerm]) (by decide)
          · rcases List.mem_cons.mp hq2 with rfl | hq3
            · exact not_mem_fv_neq_loc (by decide) (by simp [maxVarTerm, L, d, maxVarTerm_binTerm])
            · rcases List.mem_cons.mp hq3 with rfl | hq4
              · exact not_mem_fv_neq_loc (by simp [maxVarTerm, wL, maxVarTerm_binTerm]) (by decide)
              · rcases List.mem_cons.mp hq4 with rfl | hring
                · exact not_mem_fv_neq_loc (by simp [maxVarTerm, wd, maxVarTerm_binTerm]) (by decide)
                · exact ringCtx_freeVars_nil q hring 14)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))))
      (bCast (by rw [substNNF_self]) pContra)
  let pW4 : RWB (f4 :: f5 :: h3 :: h2 :: h1 :: h0 :: ringCtx) :=
    bAllNum 13 (.neq (.add M (.var 13)) (.add dX (.add L (.add (.mul (binTerm 2) E) (.mul d L))))) 13 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq1
        · exact not_mem_fv_notLeW_loc (by decide)
            (by simp [maxVarTerm, dX, maxVarTerm_binTerm]) (by simp [maxVarTerm, M, maxVarTerm_binTerm])
        · rcases List.mem_cons.mp hq1 with rfl | hq2
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, E, wE, maxVarTerm_binTerm]) (by decide)
          · rcases List.mem_cons.mp hq2 with rfl | hq3
            · exact not_mem_fv_neq_loc (by decide) (by simp [maxVarTerm, L, d, maxVarTerm_binTerm])
            · rcases List.mem_cons.mp hq3 with rfl | hq4
              · exact not_mem_fv_neq_loc (by simp [maxVarTerm, wL, maxVarTerm_binTerm]) (by decide)
              · rcases List.mem_cons.mp hq4 with rfl | hring
                · exact not_mem_fv_neq_loc (by simp [maxVarTerm, wd, maxVarTerm_binTerm]) (by decide)
                · exact ringCtx_freeVars_nil q hring 13)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))))
      (bCast (by rw [substNNF_self])
        (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
          (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))) pW5))
  let pOr45 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))) pW4
  let pW3 : RWB (f3 :: .or f4 f5 :: h2 :: h1 :: h0 :: ringCtx) :=
    bAllNum 12 (.neq (.add (.mul (binTerm 16) E) (.var 12)) M) 12 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq1
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by simp [maxVarTerm, dX, L, E, d, maxVarTerm_binTerm]),
                 not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, dX, maxVarTerm_binTerm])
                   (by simp [maxVarTerm, M, maxVarTerm_binTerm])⟩
        · rcases List.mem_cons.mp hq1 with rfl | hq2
          · exact not_mem_fv_neq_loc (by decide) (by simp [maxVarTerm, L, d, maxVarTerm_binTerm])
          · rcases List.mem_cons.mp hq2 with rfl | hq3
            · exact not_mem_fv_neq_loc (by simp [maxVarTerm, wL, maxVarTerm_binTerm]) (by decide)
            · rcases List.mem_cons.mp hq3 with rfl | hring
              · exact not_mem_fv_neq_loc (by simp [maxVarTerm, wd, maxVarTerm_binTerm]) (by decide)
              · exact ringCtx_freeVars_nil q hring 12)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
        (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))))
      (bCast (by rw [substNNF_self])
        (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
          (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pOr45))
  let pOr345 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
    (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pW3
  let pOr2 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
    (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pOr345)
  let pW1 : RWB (f1 :: .or h2 (.or f3 (.or f4 f5)) :: h0 :: ringCtx) :=
    bAllNum 11 (.neq (.add (binTerm 1) (.var 11)) L) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hq1
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_neq_loc (by decide) (by simp [maxVarTerm, L, d, maxVarTerm_binTerm]),
                 ⟨not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, E, maxVarTerm_binTerm]) (by decide),
                  ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by simp [maxVarTerm, dX, L, E, d, maxVarTerm_binTerm]),
                   not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, dX, maxVarTerm_binTerm])
                     (by simp [maxVarTerm, M, maxVarTerm_binTerm])⟩⟩⟩
        · rcases List.mem_cons.mp hq1 with rfl | hring
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, wd, maxVarTerm_binTerm]) (by decide)
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr2))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW1
  let pW0 : RWB (f0 :: .or f1 (.or h2 (.or f3 (.or f4 f5))) :: ringCtx) :=
    bAllNum 10 (.neq (.add (binTerm 1) (.var 10)) d) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by rw [maxVarTerm_binTerm]; omega) (by decide),
                 ⟨not_mem_fv_neq_loc (by decide) (by simp [maxVarTerm, L, d, maxVarTerm_binTerm]),
                  ⟨not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, E, maxVarTerm_binTerm]) (by decide),
                   ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by simp [maxVarTerm, dX, L, E, d, maxVarTerm_binTerm]),
                    not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, dX, maxVarTerm_binTerm])
                      (by simp [maxVarTerm, M, maxVarTerm_binTerm])⟩⟩⟩⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl
    (bPackOr2 rfl rfl noShadowSeq_ringCtx pW0)))))

theorem bC8PriceGapContradictionInRing_bound_lt : bC8PriceGapContradictionInRing.bound < 2150000 := by decide

/-! ### Theorem 3: `Tree3GramC8Fejer.dominates` & `Tree3GramC8HarmonicBill.bill` Algebra (`aaf8c0fc`) -/

def c8FejerAndHarmonicBillForm : NNFForm :=
  .and (.all 0 (.all 1
         (.or (notLeFormW 10 (.var 0) (.mul (binTerm 2) (.var 1)))
              (leFormW 11 (.mul (.var 0) (.var 0)) (.mul (binTerm 4) (.mul (.var 1) (.var 1)))))))
       (.and (.all 0 (.all 1
               (.eq (.mul (binTerm 4) (.mul (.mul (binTerm 32) (.var 0)) (.var 1)))
                    (.mul (binTerm 128) (.mul (.var 0) (.var 1))))))
             (.all 0
               (.or (notLeFormW 10 (binTerm 1) (.var 0))
                    (leFormW 11 (.mul (binTerm 4) (.var 0)) (.mul (binTerm 4) (.mul (.var 0) (.var 0)))))))

def bC8FejerAndHarmonicBillInRing : RWB (c8FejerAndHarmonicBillForm :: ringCtx) :=
  -- Part 1: `N + w = 2*S → N*N + ((2*(N*w) + w*w)) = 4*(S*S)`
  let N := Term.var 0; let S := Term.var 1; let w := Term.var 10
  let h0 : NNFForm := .neq (.add N w) (.mul (binTerm 2) S)
  let s1 : List NNFForm := h0 :: ringCtx
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr1 : HasRing s1 := hasRing_cons hasRing_self
  let pH0 : RWB (.eq (.add N w) (.mul (binTerm 2) S) :: s1) := bLitHyp0 noShadowSeq_ringCtx
  let wSq := Term.add (.mul (binTerm 2) (.mul N w)) (.mul w w)
  -- `(N + w) * (N + w) = N*N + (2*(N*w) + w*w)`
  let pExp : RWB (.eq (.mul (.add N w) (.add N w)) (.add (.mul N N) wSq) :: s1) :=
    bTrans hs1 (bMulRDist hs1 hr1 N w (.add N w) (by decide) (by decide) (by decide))
      (bTrans hs1 (bAddCong hs1
          (bMulLDist hs1 hr1 N N w (by decide) (by decide))
          (bMulLDist hs1 hr1 w N w (by decide) (by decide)))
        (bTrans hs1 (bAddAssoc hs1 hr1 (.mul N N) (.mul N w) (.add (.mul w N) (.mul w w)) (by decide) (by decide))
          (bAddCongR hs1 (.mul N N)
            (bTrans hs1 (bSymm hs1 (bAddAssoc hs1 hr1 (.mul N w) (.mul w N) (.mul w w) (by decide) (by decide)))
              (bAddCongL hs1 (.mul w w)
                (bTrans hs1 (bAddCongR hs1 (.mul N w) (bMulComm hs1 hr1 w N (by decide)))
                  (bTrans hs1 (bAddCong hs1 (bSymm hs1 (bMulOneL hs1 hr1 (.mul N w))) (bSymm hs1 (bMulOneL hs1 hr1 (.mul N w))))
                    (bTrans hs1 (bSymm hs1 (bMulRDist hs1 hr1 (binTerm 1) (binTerm 1) (.mul N w) (by decide) (by decide) (by decide)))
                      (bMulCongL hs1 (.mul N w) (bBinAdd hs1 hr1 1 1))))))))))
  -- `(2*S) * (2*S) = 4 * (S*S)`
  let p2S2 : RWB (.eq (.mul (.mul (binTerm 2) S) (.mul (binTerm 2) S)) (.mul (binTerm 4) (.mul S S)) :: s1) :=
    bTrans hs1 (bMulAssoc hs1 hr1 (binTerm 2) S (.mul (binTerm 2) S) (by decide) (by decide))
      (bTrans hs1 (bMulCongR hs1 (binTerm 2)
        (bTrans hs1 (bSymm hs1 (bMulAssoc hs1 hr1 S (binTerm 2) S (by decide) (by decide)))
          (bTrans hs1 (bMulCongL hs1 S (bMulComm hs1 hr1 S (binTerm 2) (by decide)))
            (bMulAssoc hs1 hr1 (binTerm 2) S S (by decide) (by decide)))))
        (bTrans hs1 (bSymm hs1 (bMulAssoc hs1 hr1 (binTerm 2) (binTerm 2) (.mul S S) (by decide) (by decide)))
          (bMulCongL hs1 (.mul S S) (bBinMul hs1 hr1 2 2))))
  let pSqEq : RWB (.eq (.add (.mul N N) wSq) (.mul (binTerm 4) (.mul S S)) :: s1) :=
    bTrans hs1 (bSymm hs1 pExp)
      (bTrans hs1 (bTrans hs1 (bMulCongL hs1 (.add N w) pH0) (bMulCongR hs1 (.mul (binTerm 2) S) pH0)) p2S2)
  let pSqSub : RWB (substNNF 11 wSq (.eq (.add (.mul N N) (.var 11)) (.mul (binTerm 4) (.mul S S))) :: s1) :=
    bCast (by
      simp only [substNNF, substTerm, N, S, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 11 ∉ termVars (binTerm 4) by rw [termVars_binTerm]; simp)]) pSqEq
  let pSqLe := bExNum 11 (.eq (.add (.mul N N) (.var 11)) (.mul (binTerm 4) (.mul S S))) wSq rfl rfl hs1 pSqSub
  let pPart1W : RWB (notLeFormW 10 N (.mul (binTerm 2) S) ::
                     leFormW 11 (.mul N N) (.mul (binTerm 4) (.mul S S)) :: ringCtx) :=
    bAllNum 10 (.neq (.add N (.var 10)) (.mul (binTerm 2) S)) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · exact not_mem_fv_leW_loc (by decide) (by decide) (by simp [maxVarTerm, S, maxVarTerm_binTerm])
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pSqLe))
  let pPart1 := bAllRing 0 rfl (bAllRing 1 rfl (bPackOr2 rfl rfl noShadowSeq_ringCtx pPart1W))
  -- Part 2: `4 * ((32 * D) * w) = 128 * (D * w)`
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let D := Term.var 0; let wv := Term.var 1
  let pPart2Eq : RWB (.eq (.mul (binTerm 4) (.mul (.mul (binTerm 32) D) wv))
                          (.mul (binTerm 128) (.mul D wv)) :: ringCtx) :=
    bTrans hR (bMulCongR hR (binTerm 4) (bMulAssoc hR hr (binTerm 32) D wv (by decide) (by decide)))
      (bTrans hR (bSymm hR (bMulAssoc hR hr (binTerm 4) (binTerm 32) (.mul D wv) (by decide) (by decide)))
        (bMulCongL hR (.mul D wv) (bBinMul hR hr 4 32)))
  let pPart2 := bAllRing 0 rfl (bAllRing 1 rfl pPart2Eq)
  -- Part 3: `1 + wm = M → 4*M + 4*(M*wm) = 4*(M*M)`
  let M := Term.var 0; let wm := Term.var 10
  let k0 : NNFForm := .neq (.add (binTerm 1) wm) M
  let sk1 : List NNFForm := k0 :: ringCtx
  have hsk1 : noShadowSeq sk1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hrk1 : HasRing sk1 := hasRing_cons hasRing_self
  let pK0 : RWB (.eq (.add (binTerm 1) wm) M :: sk1) := bLitHyp0 noShadowSeq_ringCtx
  let p3Eq : RWB (.eq (.add (.mul (binTerm 4) M) (.mul (binTerm 4) (.mul M wm)))
                      (.mul (binTerm 4) (.mul M M)) :: sk1) :=
    bTrans hsk1 (bSymm hsk1 (bMulLDist hsk1 hrk1 (binTerm 4) M (.mul M wm) (by decide) (by decide)))
      (bMulCongR hsk1 (binTerm 4)
        (bTrans hsk1 (bAddCongL hsk1 (.mul M wm) (bSymm hsk1 (bMulOneR hsk1 hrk1 M (by decide))))
          (bTrans hsk1 (bSymm hsk1 (bMulLDist hsk1 hrk1 M (binTerm 1) wm (by decide) (by decide)))
            (bMulCongR hsk1 M pK0))))
  let p3Sub : RWB (substNNF 11 (.mul (binTerm 4) (.mul M wm))
      (.eq (.add (.mul (binTerm 4) M) (.var 11)) (.mul (binTerm 4) (.mul M M))) :: sk1) :=
    bCast (by
      simp only [substNNF, substTerm, M, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 11 ∉ termVars (binTerm 4) by rw [termVars_binTerm]; simp)]) p3Eq
  let p3Le := bExNum 11 (.eq (.add (.mul (binTerm 4) M) (.var 11)) (.mul (binTerm 4) (.mul M M)))
    (.mul (binTerm 4) (.mul M wm)) rfl rfl hsk1 p3Sub
  let p3W : RWB (notLeFormW 10 (binTerm 1) M ::
                 leFormW 11 (.mul (binTerm 4) M) (.mul (binTerm 4) (.mul M M)) :: ringCtx) :=
    bAllNum 10 (.neq (.add (binTerm 1) (.var 10)) M) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · exact not_mem_fv_leW_loc (by decide) (by simp [maxVarTerm, M, maxVarTerm_binTerm])
            (by simp [maxVarTerm, M, maxVarTerm_binTerm])
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx p3Le))
  let pPart3 := bAllRing 0 rfl (bPackOr2 rfl rfl noShadowSeq_ringCtx p3W)
  bAndIntro rfl rfl hR pPart1 (bAndIntro rfl rfl hR pPart2 pPart3)

theorem bC8FejerAndHarmonicBillInRing_bound_lt : bC8FejerAndHarmonicBillInRing.bound < 850000 := by decide

/-! ### Theorem 4: `Tree3W8SourceAverages` Two-List Correlation Lower, Upper, & Squeeze (`aaf8c0fc`) -/

def twoListCorrelationLowerUpperForm : NNFForm :=
  .and (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
         (.or (notLeFormW 10 (.var 0) (.add (.var 4) (.var 1)))
           (.or (notLeFormW 11 (.var 3) (.add (.var 0) (.var 1)))
             (.or (notLeFormW 12 (.mul (binTerm 2) (.var 4)) (.add (.var 2) (.var 3)))
                  (leFormW 13 (.var 0) (.add (.var 2) (.mul (binTerm 3) (.var 1))))))))))))
       (.and (.all 0 (.all 1 (.all 2
               (.or (notLeFormW 10 (.var 1) (binTerm 1))
                 (.or (notLeFormW 11 (.mul (.var 1) (.var 1)) (.var 0))
                      (leFormW 12 (.mul (.add (.var 1) (.var 2)) (.add (.var 1) (.var 2)))
                                  (.add (.var 0) (.add (.mul (binTerm 2) (.var 2)) (.mul (.var 2) (.var 2))))))))))
             (.eq (.add (.add (.mul (binTerm 2) (binTerm 1)) (.mul (binTerm 1) (binTerm 1)))
                        (.mul (binTerm 3) (.mul (binTerm 1) (binTerm 1)))) (binTerm 6)))

def bTwoListCorrelationLowerUpperInRing : RWB (twoListCorrelationLowerUpperForm :: ringCtx) :=
  -- Part 1: `pq + w0 = C + err ∧ B + w1 = pq + err ∧ 2*C + w2 = A + B → pq + (2*w0 + (w2 + w1)) = A + 3*err`
  let pq := Term.var 0; let err := Term.var 1; let A := Term.var 2; let B := Term.var 3; let C := Term.var 4
  let w0 := Term.var 10; let w1 := Term.var 11; let w2 := Term.var 12
  let h0 : NNFForm := .neq (.add pq w0) (.add C err)
  let h1 : NNFForm := .neq (.add B w1) (.add pq err)
  let h2 : NNFForm := .neq (.add (.mul (binTerm 2) C) w2) (.add A B)
  let s3 : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hs3 : noShadowSeq s3 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let pH0 : RWB (.eq (.add pq w0) (.add C err) :: s3) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add B w1) (.add pq err) :: s3) := bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pH2 : RWB (.eq (.add (.mul (binTerm 2) C) w2) (.add A B) :: s3) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let wLow := Term.add (.mul (binTerm 2) w0) (.add w2 w1)
  have h2C : maxVarTerm (.mul (binTerm 2) C) < 20 := by simp [maxVarTerm, C, maxVarTerm_binTerm]
  have h2err : maxVarTerm (.mul (binTerm 2) err) < 20 := by simp [maxVarTerm, err, maxVarTerm_binTerm]
  -- `2*pq + 2*w0 = 2*C + 2*err`
  let p2H0 : RWB (.eq (.add (.mul (binTerm 2) pq) (.mul (binTerm 2) w0))
                      (.add (.mul (binTerm 2) C) (.mul (binTerm 2) err)) :: s3) :=
    bTrans hs3 (bSymm hs3 (bMulLDist hs3 hr3 (binTerm 2) pq w0 (by decide) (by decide)))
      (bTrans hs3 (bMulCongR hs3 (binTerm 2) pH0)
        (bMulLDist hs3 hr3 (binTerm 2) C err (by decide) (by decide)))
  -- `pq + (pq + wLow) = pq + (A + 3*err)`
  let p2pq : RWB (.eq (.add pq pq) (.mul (binTerm 2) pq) :: s3) :=
    bTrans hs3 (bAddCong hs3 (bSymm hs3 (bMulOneL hs3 hr3 pq)) (bSymm hs3 (bMulOneL hs3 hr3 pq)))
      (bTrans hs3 (bSymm hs3 (bMulRDist hs3 hr3 (binTerm 1) (binTerm 1) pq (by decide) (by decide) (by decide)))
        (bMulCongL hs3 pq (bBinAdd hs3 hr3 1 1)))
  let p3err : RWB (.eq (.add err (.mul (binTerm 2) err)) (.mul (binTerm 3) err) :: s3) :=
    bTrans hs3 (bAddCongL hs3 (.mul (binTerm 2) err) (bSymm hs3 (bMulOneL hs3 hr3 err)))
      (bTrans hs3 (bSymm hs3 (bMulRDist hs3 hr3 (binTerm 1) (binTerm 2) err (by decide) (by decide) (by decide)))
        (bMulCongL hs3 err (bBinAdd hs3 hr3 1 2)))
  let pBig : RWB (.eq (.add pq (.add pq wLow)) (.add pq (.add A (.mul (binTerm 3) err))) :: s3) :=
    bTrans hs3 (bSymm hs3 (bAddAssoc hs3 hr3 pq pq wLow (by decide) (by decide)))
      (bTrans hs3 (bAddCongL hs3 wLow p2pq)
        (bTrans hs3 (bSymm hs3 (bAddAssoc hs3 hr3 (.mul (binTerm 2) pq) (.mul (binTerm 2) w0) (.add w2 w1)
            (by simp [maxVarTerm, pq, maxVarTerm_binTerm]) (by simp [maxVarTerm, w0, maxVarTerm_binTerm])))
          (bTrans hs3 (bAddCongL hs3 (.add w2 w1) p2H0)
            (bTrans hs3 (bAddFourMidLoc hs3 hr3 (.mul (binTerm 2) C) (.mul (binTerm 2) err) w2 w1 h2C h2err (by decide))
              (bTrans hs3 (bAddCongL hs3 (.add (.mul (binTerm 2) err) w1) pH2)
                (bTrans hs3 (bAddAssoc hs3 hr3 A B (.add (.mul (binTerm 2) err) w1) (by decide) (by decide))
                  (bTrans hs3 (bAddCongR hs3 A
                    (bTrans hs3 (bAddCongR hs3 B (bAddComm hs3 hr3 (.mul (binTerm 2) err) w1 h2err))
                      (bTrans hs3 (bSymm hs3 (bAddAssoc hs3 hr3 B w1 (.mul (binTerm 2) err) (by decide) (by decide)))
                        (bTrans hs3 (bAddCongL hs3 (.mul (binTerm 2) err) pH1)
                          (bTrans hs3 (bAddAssoc hs3 hr3 pq err (.mul (binTerm 2) err) (by decide) (by decide))
                            (bAddCongR hs3 pq p3err))))))
                    (bTrans hs3 (bSymm hs3 (bAddAssoc hs3 hr3 A pq (.mul (binTerm 3) err) (by decide) (by decide)))
                      (bTrans hs3 (bAddCongL hs3 (.mul (binTerm 3) err) (bAddComm hs3 hr3 A pq (by decide)))
                        (bAddAssoc hs3 hr3 pq A (.mul (binTerm 3) err) (by decide) (by decide)))))))))))
  let pCancel1 : RWB (.eq (.add pq wLow) (.add A (.mul (binTerm 3) err)) :: s3) :=
    bAddCancelL hs3 hr3 (by simp [maxVarTerm, pq, wLow, w0, w2, w1, maxVarTerm_binTerm])
      (by simp [maxVarTerm, A, err, maxVarTerm_binTerm]) pBig
  let pSub1 : RWB (substNNF 13 wLow (.eq (.add pq (.var 13)) (.add A (.mul (binTerm 3) err))) :: s3) :=
    bCast (by
      simp only [substNNF, substTerm, pq, A, err, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 13 ∉ termVars (binTerm 3) by rw [termVars_binTerm]; simp)]) pCancel1
  let pLe1 := bExNum 13 (.eq (.add pq (.var 13)) (.add A (.mul (binTerm 3) err))) wLow rfl rfl hs3 pSub1
  let f2 := notLeFormW 12 (.mul (binTerm 2) C) (.add A B)
  let f1 := notLeFormW 11 B (.add pq err)
  let f0 := notLeFormW 10 pq (.add C err)
  let pW2 : RWB (f2 :: leFormW 13 pq (.add A (.mul (binTerm 3) err)) :: h1 :: h0 :: ringCtx) :=
    bAllNum 12 (.neq (.add (.mul (binTerm 2) C) (.var 12)) (.add A B)) 12 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · exact not_mem_fv_leW_loc (by decide) (by decide) (by simp [maxVarTerm, A, err, maxVarTerm_binTerm])
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact not_mem_fv_neq_loc (by decide) (by decide)
          · rcases List.mem_cons.mp ht2 with rfl | hring
            · exact not_mem_fv_neq_loc (by decide) (by decide)
            · exact ringCtx_freeVars_nil q hring 12)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pLe1))
  let pOr2 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pW2
  let pW1 : RWB (f1 :: .or f2 (leFormW 13 pq (.add A (.mul (binTerm 3) err))) :: h0 :: ringCtx) :=
    bAllNum 11 (.neq (.add B (.var 11)) (.add pq err)) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, C, maxVarTerm_binTerm]) (by decide),
                 not_mem_fv_leW_loc (by decide) (by decide) (by simp [maxVarTerm, A, err, maxVarTerm_binTerm])⟩
        · rcases List.mem_cons.mp ht with rfl | hring
          · exact not_mem_fv_neq_loc (by decide) (by decide)
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr2))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW1
  let pW0 : RWB (f0 :: .or f1 (.or f2 (leFormW 13 pq (.add A (.mul (binTerm 3) err)))) :: ringCtx) :=
    bAllNum 10 (.neq (.add pq (.var 10)) (.add C err)) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by decide),
                 ⟨not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, C, maxVarTerm_binTerm]) (by decide),
                  not_mem_fv_leW_loc (by decide) (by decide) (by simp [maxVarTerm, A, err, maxVarTerm_binTerm])⟩⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pPart1 := bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl
    (bPackOr2 rfl rfl noShadowSeq_ringCtx pW0)))))
  -- Part 2: `b + wb = 1 ∧ b*b + wm = m → (b+r)*(b+r) + (wm + 2*(wb*r)) = m + (2*r + r*r)`
  let m := Term.var 0; let b := Term.var 1; let r := Term.var 2
  let wb := Term.var 10; let wm := Term.var 11
  let g0 : NNFForm := .neq (.add b wb) (binTerm 1)
  let g1 : NNFForm := .neq (.add (.mul b b) wm) m
  let sg2 : List NNFForm := g1 :: g0 :: ringCtx
  have hsg2 : noShadowSeq sg2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hrg2 : HasRing sg2 := hasRing_cons (hasRing_cons hasRing_self)
  let pG0 : RWB (.eq (.add b wb) (binTerm 1) :: sg2) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pG1 : RWB (.eq (.add (.mul b b) wm) m :: sg2) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let wUp := Term.add wm (.mul (binTerm 2) (.mul wb r))
  -- `(b+r)*(b+r) = b*b + (2*(b*r) + r*r)`
  let pSqBR : RWB (.eq (.mul (.add b r) (.add b r))
                       (.add (.mul b b) (.add (.mul (binTerm 2) (.mul b r)) (.mul r r))) :: sg2) :=
    bTrans hsg2 (bMulRDist hsg2 hrg2 b r (.add b r) (by decide) (by decide) (by decide))
      (bTrans hsg2 (bAddCong hsg2 (bMulLDist hsg2 hrg2 b b r (by decide) (by decide))
          (bMulLDist hsg2 hrg2 r b r (by decide) (by decide)))
        (bTrans hsg2 (bAddAssoc hsg2 hrg2 (.mul b b) (.mul b r) (.add (.mul r b) (.mul r r)) (by decide) (by decide))
          (bAddCongR hsg2 (.mul b b)
            (bTrans hsg2 (bSymm hsg2 (bAddAssoc hsg2 hrg2 (.mul b r) (.mul r b) (.mul r r) (by decide) (by decide)))
              (bAddCongL hsg2 (.mul r r)
                (bTrans hsg2 (bAddCongR hsg2 (.mul b r) (bMulComm hsg2 hrg2 r b (by decide)))
                  (bTrans hsg2 (bAddCong hsg2 (bSymm hsg2 (bMulOneL hsg2 hrg2 (.mul b r)))
                      (bSymm hsg2 (bMulOneL hsg2 hrg2 (.mul b r))))
                    (bTrans hsg2 (bSymm hsg2 (bMulRDist hsg2 hrg2 (binTerm 1) (binTerm 1) (.mul b r) (by decide) (by decide) (by decide)))
                      (bMulCongL hsg2 (.mul b r) (bBinAdd hsg2 hrg2 1 1))))))))))
  let p2br : RWB (.eq (.add (.mul (binTerm 2) (.mul b r)) (.mul (binTerm 2) (.mul wb r)))
                      (.mul (binTerm 2) r) :: sg2) :=
    bTrans hsg2 (bSymm hsg2 (bMulLDist hsg2 hrg2 (binTerm 2) (.mul b r) (.mul wb r) (by decide) (by decide)))
      (bMulCongR hsg2 (binTerm 2)
        (bTrans hsg2 (bSymm hsg2 (bMulRDist hsg2 hrg2 b wb r (by decide) (by decide) (by decide)))
          (bTrans hsg2 (bMulCongL hsg2 r pG0) (bMulOneL hsg2 hrg2 r))))
  let pUpEq : RWB (.eq (.add (.mul (.add b r) (.add b r)) wUp)
                       (.add m (.add (.mul (binTerm 2) r) (.mul r r))) :: sg2) :=
    bTrans hsg2 (bAddCongL hsg2 wUp pSqBR)
      (bTrans hsg2 (bAddFourMidLoc hsg2 hrg2 (.mul b b) (.add (.mul (binTerm 2) (.mul b r)) (.mul r r))
          wm (.mul (binTerm 2) (.mul wb r)) (by decide)
          (by simp [maxVarTerm, b, r, maxVarTerm_binTerm]) (by decide))
        (bAddCong hsg2 pG1
          (bTrans hsg2 (bAddCongL hsg2 (.mul (binTerm 2) (.mul wb r))
              (bAddComm hsg2 hrg2 (.mul (binTerm 2) (.mul b r)) (.mul r r)
                (by simp [maxVarTerm, b, r, maxVarTerm_binTerm])))
            (bTrans hsg2 (bAddAssoc hsg2 hrg2 (.mul r r) (.mul (binTerm 2) (.mul b r))
                (.mul (binTerm 2) (.mul wb r)) (by decide)
                (by simp [maxVarTerm, b, r, maxVarTerm_binTerm]))
              (bTrans hsg2 (bAddCongR hsg2 (.mul r r) p2br)
                (bAddComm hsg2 hrg2 (.mul r r) (.mul (binTerm 2) r) (by decide)))))))
  let pUpSub : RWB (substNNF 12 wUp
      (.eq (.add (.mul (.add b r) (.add b r)) (.var 12))
           (.add m (.add (.mul (binTerm 2) r) (.mul r r)))) :: sg2) :=
    bCast (by
      simp only [substNNF, substTerm, m, b, r, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 2) by rw [termVars_binTerm]; simp)]) pUpEq
  let pUpLe := bExNum 12 (.eq (.add (.mul (.add b r) (.add b r)) (.var 12))
      (.add m (.add (.mul (binTerm 2) r) (.mul r r)))) wUp rfl rfl hsg2 pUpSub
  let u1 := notLeFormW 11 (.mul b b) m; let u0 := notLeFormW 10 b (binTerm 1)
  let pUW1 : RWB (u1 :: leFormW 12 (.mul (.add b r) (.add b r))
      (.add m (.add (.mul (binTerm 2) r) (.mul r r))) :: g0 :: ringCtx) :=
    bAllNum 11 (.neq (.add (.mul b b) (.var 11)) m) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · exact not_mem_fv_leW_loc (by decide) (by decide) (by simp [maxVarTerm, m, r, maxVarTerm_binTerm])
        · rcases List.mem_cons.mp ht with rfl | hring
          · exact not_mem_fv_neq_loc (by decide) (by rw [maxVarTerm_binTerm]; omega)
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pUpLe))
  let pUOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pUW1
  let pUW0 : RWB (u0 :: .or u1 (leFormW 12 (.mul (.add b r) (.add b r))
      (.add m (.add (.mul (binTerm 2) r) (.mul r r)))) :: ringCtx) :=
    bAllNum 10 (.neq (.add b (.var 10)) (binTerm 1)) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by decide),
                 not_mem_fv_leW_loc (by decide) (by decide) (by simp [maxVarTerm, m, r, maxVarTerm_binTerm])⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pUOr1))
  let pPart2 := bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bPackOr2 rfl rfl noShadowSeq_ringCtx pUW0)))
  -- Part 3: `(2*1 + 1*1) + 3*(1*1) = 6`
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let pPart3 : RWB (.eq (.add (.add (.mul (binTerm 2) (binTerm 1)) (.mul (binTerm 1) (binTerm 1)))
                              (.mul (binTerm 3) (.mul (binTerm 1) (binTerm 1)))) (binTerm 6) :: ringCtx) :=
    bTrans hR (bAddCong hR
        (bTrans hR (bAddCong hR (bMulOneR hR hr (binTerm 2) (by decide)) (bMulOneR hR hr (binTerm 1) (by decide)))
          (bBinAdd hR hr 2 1))
        (bTrans hR (bMulCongR hR (binTerm 3) (bMulOneR hR hr (binTerm 1) (by decide)))
          (bMulOneR hR hr (binTerm 3) (by decide))))
      (bBinAdd hR hr 3 3)
  bAndIntro rfl rfl hR pPart1 (bAndIntro rfl rfl hR pPart2 pPart3)

theorem bTwoListCorrelationLowerUpperInRing_bound_lt :
    bTwoListCorrelationLowerUpperInRing.bound < 1950000 := by decide

/-! ## Part 3: `25076442` — E11 Destination Alternative, Two-Bin Jacobian, Factor Gate, & 26-Root Cuts -/

/-! ### Theorem 5: E11 Destination Area `(511/512)^2 > 7/8`, Fee `4/64 < 1/8`, & Alternative (`25076442`) -/

def e11DestAreaAndAlternativeForm : NNFForm :=
  .and (.and (.eq (.add (.mul (binTerm 7) (.mul (binTerm 512) (binTerm 512))) (binTerm 253960))
                  (.mul (binTerm 8) (.mul (binTerm 511) (binTerm 511))))
             (.and (.eq (.mul (binTerm 4) (binTerm 8)) (binTerm 32))
                   (ltFormW 10 (binTerm 32) (binTerm 64))))
       (.all 0 (.all 1 (.all 2 (.all 3
         (.or (notLeFormW 10 (.mul (binTerm 7) (.var 0))
                             (.mul (binTerm 8) (.add (.var 1) (.add (.var 2) (.var 3)))))
           (.or (notLeFormW 11 (.mul (binTerm 8) (.var 3)) (.var 0))
             (.or (notLtFormW 12 (.mul (binTerm 2) (.var 1)) (.var 0))
                  (notLeFormW 13 (.mul (binTerm 4) (.var 2)) (.var 0)))))))))

private def bE11DestGroundP1 :
    RWB (.eq (.add (.mul (binTerm 7) (.mul (binTerm 512) (binTerm 512))) (binTerm 253960))
             (.mul (binTerm 8) (.mul (binTerm 511) (binTerm 511))) :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let s512 := Term.mul (binTerm 512) (binTerm 512)
  let s511 := Term.mul (binTerm 511) (binTerm 511)
  have h511 : maxVarTerm (binTerm 511) < 20 := by rw [maxVarTerm_binTerm]; omega
  have h512 : maxVarTerm (binTerm 512) < 20 := by rw [maxVarTerm_binTerm]; omega
  have h1 : maxVarTerm (binTerm 1) < 20 := by rw [maxVarTerm_binTerm]; omega
  have h511sq : maxVarTerm s511 < 20 := by simp [s511, maxVarTerm, maxVarTerm_binTerm]
  have h512sq : maxVarTerm s512 < 20 := by simp [s512, maxVarTerm, maxVarTerm_binTerm]
  -- `511 + 1 = 512` and `512 * 512 = 511 * 511 + 1023` (avoids 9-odd-bit `511 * 511`!)
  let p512 : RWB (.eq (.add (binTerm 511) (binTerm 1)) (binTerm 512) :: ringCtx) :=
    bBinAdd hR hr 511 1
  let p1023 : RWB (.eq (.add (binTerm 511) (.add (binTerm 511) (binTerm 1))) (binTerm 1023) :: ringCtx) :=
    bTrans hR (bAddCongR hR (binTerm 511) p512) (bBinAdd hR hr 511 512)
  let pExp : RWB (.eq s512 (.add s511 (binTerm 1023)) :: ringCtx) :=
    bTrans hR (bTrans hR (bMulCongL hR (binTerm 512) (bSymm hR p512))
        (bMulCongR hR (.add (binTerm 511) (binTerm 1)) (bSymm hR p512)))
      (bTrans hR (bMulRDist hR hr (binTerm 511) (binTerm 1) (.add (binTerm 511) (binTerm 1))
          h511 h1 (by simp [maxVarTerm, maxVarTerm_binTerm]))
        (bTrans hR (bAddCong hR
            (bTrans hR (bMulLDist hR hr (binTerm 511) (binTerm 511) (binTerm 1) h511 h511)
              (bAddCongR hR s511 (bMulOneR hR hr (binTerm 511) h511)))
            (bMulOneL hR hr (.add (binTerm 511) (binTerm 1))))
          (bTrans hR (bAddAssoc hR hr s511 (binTerm 511) (.add (binTerm 511) (binTerm 1)) h511sq h511)
            (bAddCongR hR s511 p1023))))
  -- `8 * (511 * 511) + 8184 = 8 * (512 * 512)`
  let pR8 : RWB (.eq (.add (.mul (binTerm 8) s511) (binTerm 8184)) (.mul (binTerm 8) s512) :: ringCtx) :=
    bTrans hR (bAddCongR hR (.mul (binTerm 8) s511) (bSymm hR (bBinMul hR hr 8 1023)))
      (bTrans hR (bSymm hR (bMulLDist hR hr (binTerm 8) s511 (binTerm 1023) (by decide) h511sq))
        (bMulCongR hR (binTerm 8) (bSymm hR pExp)))
  -- `(7 * (512 * 512) + 253960) + 8184 = 8 * (512 * 512)` (since `253960 + 8184 = 262144 = 512 * 512`)
  let pL8 : RWB (.eq (.add (.add (.mul (binTerm 7) s512) (binTerm 253960)) (binTerm 8184))
                     (.mul (binTerm 8) s512) :: ringCtx) :=
    bTrans hR (bAddAssoc hR hr (.mul (binTerm 7) s512) (binTerm 253960) (binTerm 8184)
        (by simp [maxVarTerm, s512, maxVarTerm_binTerm]) (by rw [maxVarTerm_binTerm]; omega))
      (bTrans hR (bAddCongR hR (.mul (binTerm 7) s512)
          (bTrans hR (bBinAdd hR hr 253960 8184)
            (bTrans hR (bSymm hR (bBinMul hR hr 512 512)) (bSymm hR (bMulOneL hR hr s512)))))
        (bTrans hR (bSymm hR (bMulRDist hR hr (binTerm 7) (binTerm 1) s512 (by decide) h1 h512sq))
          (bMulCongL hR s512 (bBinAdd hR hr 7 1))))
  -- Cancel `8184` from both sides!
  let lhs := Term.add (.mul (binTerm 7) s512) (binTerm 253960)
  let rhs := Term.mul (binTerm 8) s511
  have hL : maxVarTerm lhs < 20 := by simp [lhs, s512, maxVarTerm, maxVarTerm_binTerm]
  have hR_t : maxVarTerm rhs < 20 := by simp [rhs, s511, maxVarTerm, maxVarTerm_binTerm]
  bAddCancelL hR hr hL hR_t
    (bTrans hR (bAddComm hR hr (binTerm 8184) lhs (by rw [maxVarTerm_binTerm]; omega))
      (bTrans hR (bTrans hR pL8 (bSymm hR pR8)) (bAddComm hR hr rhs (binTerm 8184) hR_t)))

private theorem bE11DestGroundP1_bound_lt : bE11DestGroundP1.bound < 6000000 := by decide

def bE11DestAreaAndAlternativeInRing : RWB (e11DestAreaAndAlternativeForm :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let pG2 := bAndIntro rfl rfl hR (bBinMul hR hr 4 8) (bBinLt hR hr 10 32 64 (by decide))
  let pGround := bAndIntro rfl rfl hR (bCap 6000000 bE11DestGroundP1 bE11DestGroundP1_bound_lt) pG2
  -- Universal alternative:
  -- `7*w + w0 = 8*(A + (D + fee))`, `8*fee + w1 = w`, `2*A + S(w2) = w`, `4*D + w3 = w` → `False`!
  let w := Term.var 0; let A := Term.var 1; let D := Term.var 2; let fee := Term.var 3
  let w0 := Term.var 10; let w1 := Term.var 11; let w2 := Term.var 12; let w3 := Term.var 13
  let h0 : NNFForm := .neq (.add (.mul (binTerm 7) w) w0) (.mul (binTerm 8) (.add A (.add D fee)))
  let h1 : NNFForm := .neq (.add (.mul (binTerm 8) fee) w1) w
  let h2 : NNFForm := .neq (.add (.mul (binTerm 2) A) (.succ w2)) w
  let h3 : NNFForm := .neq (.add (.mul (binTerm 4) D) w3) w
  let s4 : List NNFForm := h3 :: h2 :: h1 :: h0 :: ringCtx
  have hs4 : noShadowSeq s4 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  have hr4 : HasRing s4 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let pH0 : RWB (.eq (.add (.mul (binTerm 7) w) w0) (.mul (binTerm 8) (.add A (.add D fee))) :: s4) :=
    bLitHypMem hs4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let pH1 : RWB (.eq (.add (.mul (binTerm 8) fee) w1) w :: s4) :=
    bLitHypMem hs4 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let pH2 : RWB (.eq (.add (.mul (binTerm 2) A) (.succ w2)) w :: s4) :=
    bLitHypMem hs4 (List.mem_cons_of_mem _ List.mem_cons_self)
  let pH3 : RWB (.eq (.add (.mul (binTerm 4) D) w3) w :: s4) := bLitHypMem hs4 List.mem_cons_self
  -- `8*A + 4*S(w2) = 4*w` and `8*D + 2*w3 = 2*w`
  let p8A : RWB (.eq (.add (.mul (binTerm 8) A) (.mul (binTerm 4) (.succ w2))) (.mul (binTerm 4) w) :: s4) :=
    bTrans hs4 (bAddCongL hs4 (.mul (binTerm 4) (.succ w2))
        (bTrans hs4 (bMulCongL hs4 A (bSymm hs4 (bBinMul hs4 hr4 4 2)))
          (bMulAssoc hs4 hr4 (binTerm 4) (binTerm 2) A (by decide) (by decide))))
      (bTrans hs4 (bSymm hs4 (bMulLDist hs4 hr4 (binTerm 4) (.mul (binTerm 2) A) (.succ w2)
          (by decide) (by simp [maxVarTerm, A, maxVarTerm_binTerm])))
        (bMulCongR hs4 (binTerm 4) pH2))
  let p8D : RWB (.eq (.add (.mul (binTerm 8) D) (.mul (binTerm 2) w3)) (.mul (binTerm 2) w) :: s4) :=
    bTrans hs4 (bAddCongL hs4 (.mul (binTerm 2) w3)
        (bTrans hs4 (bMulCongL hs4 D (bSymm hs4 (bBinMul hs4 hr4 2 4)))
          (bMulAssoc hs4 hr4 (binTerm 2) (binTerm 4) D (by decide) (by decide))))
      (bTrans hs4 (bSymm hs4 (bMulLDist hs4 hr4 (binTerm 2) (.mul (binTerm 4) D) w3
          (by decide) (by simp [maxVarTerm, D, maxVarTerm_binTerm])))
        (bMulCongR hs4 (binTerm 2) pH3))
  -- `4*w + (2*w + w) = 7*w`
  let p7w : RWB (.eq (.add (.mul (binTerm 4) w) (.add (.mul (binTerm 2) w) w)) (.mul (binTerm 7) w) :: s4) :=
    bTrans hs4 (bAddCongR hs4 (.mul (binTerm 4) w)
        (bTrans hs4 (bAddCongR hs4 (.mul (binTerm 2) w) (bSymm hs4 (bMulOneL hs4 hr4 w)))
          (bTrans hs4 (bSymm hs4 (bMulRDist hs4 hr4 (binTerm 2) (binTerm 1) w (by decide) (by decide) (by decide)))
            (bMulCongL hs4 w (bBinAdd hs4 hr4 2 1)))))
      (bTrans hs4 (bSymm hs4 (bMulRDist hs4 hr4 (binTerm 4) (binTerm 3) w (by decide) (by decide) (by decide)))
        (bMulCongL hs4 w (bBinAdd hs4 hr4 4 3)))
  -- `8*(A + (D + fee)) + (4*S(w2) + (2*w3 + w1)) = 7*w`
  let slack := Term.add (.mul (binTerm 4) (.succ w2)) (.add (.mul (binTerm 2) w3) w1)
  have h8A : maxVarTerm (.mul (binTerm 8) A) < 20 := by simp [maxVarTerm, A, maxVarTerm_binTerm]
  have h8D : maxVarTerm (.mul (binTerm 8) D) < 20 := by simp [maxVarTerm, D, maxVarTerm_binTerm]
  have h8f : maxVarTerm (.mul (binTerm 8) fee) < 20 := by simp [maxVarTerm, fee, maxVarTerm_binTerm]
  let pRHS7w : RWB (.eq (.add (.mul (binTerm 8) (.add A (.add D fee))) slack) (.mul (binTerm 7) w) :: s4) :=
    bTrans hs4 (bAddCongL hs4 slack
        (bTrans hs4 (bMulLDist hs4 hr4 (binTerm 8) A (.add D fee) (by decide) (by decide))
          (bAddCongR hs4 (.mul (binTerm 8) A) (bMulLDist hs4 hr4 (binTerm 8) D fee (by decide) (by decide)))))
      (bTrans hs4 (bAddFourMidLoc hs4 hr4 (.mul (binTerm 8) A) (.add (.mul (binTerm 8) D) (.mul (binTerm 8) fee))
          (.mul (binTerm 4) (.succ w2)) (.add (.mul (binTerm 2) w3) w1)
          h8A (by simp [maxVarTerm, D, fee, maxVarTerm_binTerm]) (by simp [maxVarTerm, w2, maxVarTerm_binTerm]))
        (bTrans hs4 (bAddCong hs4 p8A
          (bTrans hs4 (bAddFourMidLoc hs4 hr4 (.mul (binTerm 8) D) (.mul (binTerm 8) fee)
              (.mul (binTerm 2) w3) w1 h8D h8f (by simp [maxVarTerm, w3, maxVarTerm_binTerm]))
            (bAddCong hs4 p8D pH1))) p7w))
  let pZero : RWB (.eq (.add w0 slack) .zero :: s4) :=
    bAddCancelEqSelf hs4 hr4 (by simp [maxVarTerm, w, maxVarTerm_binTerm])
      (by simp [maxVarTerm, w0, slack, w2, w3, w1, maxVarTerm_binTerm])
      (bTrans hs4 (bSymm hs4 (bAddAssoc hs4 hr4 (.mul (binTerm 7) w) w0 slack
          (by simp [maxVarTerm, w, maxVarTerm_binTerm]) (by decide)))
        (bTrans hs4 (bAddCongL hs4 slack pH0) pRHS7w))
  -- Rewrite `4 * S(w2) = S(4*w2 + 3)` and derive contradiction via `bSuccEqZeroElim`!
  let p4Sw := bMulSuccPos hs4 hr4 3 w2
  let pContra : RWB s4 :=
    bAddSuccEqZeroContra hs4
      (bTrans hs4 (bAddCongR hs4 w0
        (bTrans hs4 (bSymm hs4 (bAddSuccL hs4 hr4 (.add (.mul (binTerm 4) w2) (binTerm 3))
            (.add (.mul (binTerm 2) w3) w1) (by simp [maxVarTerm, w2, maxVarTerm_binTerm])))
          (bAddCongL hs4 (.add (.mul (binTerm 2) w3) w1) (bSymm hs4 p4Sw)))) pZero)
  -- Close witnesses `13, 12, 11, 10`
  let f3 := notLeFormW 13 (.mul (binTerm 4) D) w
  let f2 := notLtFormW 12 (.mul (binTerm 2) A) w
  let f1 := notLeFormW 11 (.mul (binTerm 8) fee) w
  let f0 := notLeFormW 10 (.mul (binTerm 7) w) (.mul (binTerm 8) (.add A (.add D fee)))
  let pW3 : RWB (f3 :: h2 :: h1 :: h0 :: ringCtx) :=
    bAllNum 13 (.neq (.add (.mul (binTerm 4) D) (.var 13)) w) 13 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht1
        · exact not_mem_fv_neq_loc (by simp [maxVarTerm, A, w2, maxVarTerm_binTerm]) (by decide)
        · rcases List.mem_cons.mp ht1 with rfl | ht2
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, fee, w1, maxVarTerm_binTerm]) (by decide)
          · rcases List.mem_cons.mp ht2 with rfl | hring
            · exact not_mem_fv_neq_loc (by simp [maxVarTerm, w, w0, maxVarTerm_binTerm])
                (by simp [maxVarTerm, A, D, fee, maxVarTerm_binTerm])
            · exact ringCtx_freeVars_nil q hring 13)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      (bCast (by rw [substNNF_self]) pContra)
  let pW2 : RWB (f2 :: f3 :: h1 :: h0 :: ringCtx) :=
    bAllNum 12 (.neq (.add (.mul (binTerm 2) A) (.succ (.var 12))) w) 12 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht1
        · exact not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, D, maxVarTerm_binTerm]) (by decide)
        · rcases List.mem_cons.mp ht1 with rfl | ht2
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, fee, w1, maxVarTerm_binTerm]) (by decide)
          · rcases List.mem_cons.mp ht2 with rfl | hring
            · exact not_mem_fv_neq_loc (by simp [maxVarTerm, w, w0, maxVarTerm_binTerm])
                (by simp [maxVarTerm, A, D, fee, maxVarTerm_binTerm])
            · exact ringCtx_freeVars_nil q hring 12)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      (bCast (by rw [substNNF_self])
        (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pW3))
  let pOr2 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pW2
  let pW1 : RWB (f1 :: .or f2 f3 :: h0 :: ringCtx) :=
    bAllNum 11 (.neq (.add (.mul (binTerm 8) fee) (.var 11)) w) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht1
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLtW_loc (by decide) (by simp [maxVarTerm, A, maxVarTerm_binTerm]) (by decide),
                 not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, D, maxVarTerm_binTerm]) (by decide)⟩
        · rcases List.mem_cons.mp ht1 with rfl | hring
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, w, w0, maxVarTerm_binTerm])
              (by simp [maxVarTerm, A, D, fee, maxVarTerm_binTerm])
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr2))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW1
  let pW0 : RWB (f0 :: .or f1 (.or f2 f3) :: ringCtx) :=
    bAllNum 10 (.neq (.add (.mul (binTerm 7) w) (.var 10)) (.mul (binTerm 8) (.add A (.add D fee)))) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, fee, maxVarTerm_binTerm]) (by decide),
                 ⟨not_mem_fv_notLtW_loc (by decide) (by simp [maxVarTerm, A, maxVarTerm_binTerm]) (by decide),
                  not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, D, maxVarTerm_binTerm]) (by decide)⟩⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pUniv := bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl
    (bPackOr2 rfl rfl noShadowSeq_ringCtx pW0))))
  bAndIntro rfl rfl hR pGround pUniv

theorem bE11DestAreaAndAlternativeInRing_bound_lt :
    bE11DestAreaAndAlternativeInRing.bound < 8000000 := by decide

/-! ### Theorem 6: `E11D4ActualDestinationAlternative.fixedMove` (`100/512 < 1/4`) & Diameter (`5/8`) -/

def e11FixedMoveAndDiameterForm : NNFForm :=
  .and (.and (.and (.eq (.mul (binTerm 4) (.mul (binTerm 5) (binTerm 5))) (binTerm 100))
                   (ltFormW 10 (.mul (binTerm 4) (binTerm 100)) (binTerm 512)))
             (.eq (.add (binTerm 1) (.mul (binTerm 2) (binTerm 2))) (binTerm 5)))
       (.and (.all 0 (.all 1
               (.or (notLeFormW 10 (binTerm 1) (.var 0))
                 (.or (notLeFormW 11 (.mul (binTerm 512) (.var 1)) (.mul (binTerm 100) (.var 0)))
                      (notLeFormW 12 (.var 0) (.mul (binTerm 4) (.var 1)))))))
             (.all 0 (.eq (.add (.var 0) (.mul (binTerm 4) (.var 0))) (.mul (binTerm 5) (.var 0)))))

def bE11FixedMoveAndDiameterInRing : RWB (e11FixedMoveAndDiameterForm :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let p100 := bTrans hR (bMulCongR hR (binTerm 4) (bBinMul hR hr 5 5)) (bBinMul hR hr 4 25)
  let p400lt : RWB (ltFormW 10 (.mul (binTerm 4) (binTerm 100)) (binTerm 512) :: ringCtx) :=
    let pEq : RWB (.eq (.add (.mul (binTerm 4) (binTerm 100)) (.succ (binTerm 111))) (binTerm 512) :: ringCtx) :=
      bTrans hR (bAddCong hR (bBinMul hR hr 4 100) (bBinSucc hR hr 111)) (bBinAdd hR hr 400 112)
    let pSub : RWB (substNNF 10 (binTerm 111) (.eq (.add (.mul (binTerm 4) (binTerm 100)) (.succ (.var 10))) (binTerm 512)) :: ringCtx) :=
      bCast (by
        simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
          substTerm_of_not_mem (show 10 ∉ termVars (binTerm 4) by rw [termVars_binTerm]; simp),
          substTerm_of_not_mem (show 10 ∉ termVars (binTerm 100) by rw [termVars_binTerm]; simp),
          substTerm_of_not_mem (show 10 ∉ termVars (binTerm 512) by rw [termVars_binTerm]; simp)]) pEq
    bExNum 10 (.eq (.add (.mul (binTerm 4) (binTerm 100)) (.succ (.var 10))) (binTerm 512)) (binTerm 111) rfl rfl hR pSub
  let p5 := bTrans hR (bAddCongR hR (binTerm 1) (bBinMul hR hr 2 2)) (bBinAdd hR hr 1 4)
  let pGround := bAndIntro rfl rfl hR (bAndIntro rfl rfl hR p100 p400lt) p5
  -- Universal fixedMove: `1 + ww = w`, `512*M + w1 = 100*w`, `w + w2 = 4*M` → `False`!
  let w := Term.var 0; let M := Term.var 1; let ww := Term.var 10; let w1 := Term.var 11; let w2 := Term.var 12
  let h0 : NNFForm := .neq (.add (binTerm 1) ww) w
  let h1 : NNFForm := .neq (.add (.mul (binTerm 512) M) w1) (.mul (binTerm 100) w)
  let h2 : NNFForm := .neq (.add w w2) (.mul (binTerm 4) M)
  let s3 : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hs3 : noShadowSeq s3 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let pH0 : RWB (.eq (.add (binTerm 1) ww) w :: s3) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add (.mul (binTerm 512) M) w1) (.mul (binTerm 100) w) :: s3) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pH2 : RWB (.eq (.add w w2) (.mul (binTerm 4) M) :: s3) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  -- `128*w + (128*w2 + w1) = 512*M + w1 = 100*w` ⇒ `28*w + (128*w2 + w1) = 0` ⇒ `False`
  let p128H2 : RWB (.eq (.add (.mul (binTerm 128) w) (.mul (binTerm 128) w2)) (.mul (binTerm 512) M) :: s3) :=
    bTrans hs3 (bSymm hs3 (bMulLDist hs3 hr3 (binTerm 128) w w2 (by decide) (by decide)))
      (bTrans hs3 (bMulCongR hs3 (binTerm 128) pH2)
        (bTrans hs3 (bSymm hs3 (bMulAssoc hs3 hr3 (binTerm 128) (binTerm 4) M (by decide) (by decide)))
          (bMulCongL hs3 M (bBinMul hs3 hr3 128 4))))
  let p128Split : RWB (.eq (.mul (binTerm 128) w) (.add (.mul (binTerm 100) w) (.mul (binTerm 28) w)) :: s3) :=
    bTrans hs3 (bMulCongL hs3 w (bSymm hs3 (bBinAdd hs3 hr3 100 28)))
      (bMulRDist hs3 hr3 (binTerm 100) (binTerm 28) w (by decide) (by decide) (by decide))
  let pZero : RWB (.eq (.add (.mul (binTerm 28) w) (.add (.mul (binTerm 128) w2) w1)) .zero :: s3) :=
    bAddCancelEqSelf hs3 hr3 (by simp [maxVarTerm, w, maxVarTerm_binTerm])
      (by simp [maxVarTerm, w, w2, w1, maxVarTerm_binTerm])
      (bTrans hs3 (bSymm hs3 (bAddAssoc hs3 hr3 (.mul (binTerm 100) w) (.mul (binTerm 28) w)
          (.add (.mul (binTerm 128) w2) w1)
          (by simp [maxVarTerm, w, maxVarTerm_binTerm]) (by simp [maxVarTerm, w, maxVarTerm_binTerm])))
        (bTrans hs3 (bAddCongL hs3 (.add (.mul (binTerm 128) w2) w1) (bSymm hs3 p128Split))
          (bTrans hs3 (bSymm hs3 (bAddAssoc hs3 hr3 (.mul (binTerm 128) w) (.mul (binTerm 128) w2) w1
              (by simp [maxVarTerm, w, maxVarTerm_binTerm]) (by simp [maxVarTerm, w2, maxVarTerm_binTerm])))
            (bTrans hs3 (bAddCongL hs3 w1 p128H2) pH1))))
  let p28w : RWB (.eq (.mul (binTerm 28) w) (.succ (.add (.mul (binTerm 28) ww) (binTerm 27))) :: s3) :=
    bTrans hs3 (bMulCongR hs3 (binTerm 28)
        (bTrans hs3 (bSymm hs3 pH0)
          (bTrans hs3 (bAddSuccL hs3 hr3 .zero ww (by decide)) (bSuccCong hs3 (bAddZeroL hs3 hr3 ww)))))
      (bMulSuccPos hs3 hr3 27 ww)
  let pContra : RWB s3 :=
    bSuccEqZeroElim hs3
      (bTrans hs3 (bSymm hs3 (bAddSuccL hs3 hr3 (.add (.mul (binTerm 28) ww) (binTerm 27))
          (.add (.mul (binTerm 128) w2) w1) (by simp [maxVarTerm, ww, maxVarTerm_binTerm])))
        (bTrans hs3 (bAddCongL hs3 (.add (.mul (binTerm 128) w2) w1) (bSymm hs3 p28w)) pZero))
  let f2 := notLeFormW 12 w (.mul (binTerm 4) M)
  let f1 := notLeFormW 11 (.mul (binTerm 512) M) (.mul (binTerm 100) w)
  let f0 := notLeFormW 10 (binTerm 1) w
  let pW2 : RWB (f2 :: h1 :: h0 :: ringCtx) :=
    bAllNum 12 (.neq (.add w (.var 12)) (.mul (binTerm 4) M)) 12 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · exact not_mem_fv_neq_loc (by simp [maxVarTerm, M, w1, maxVarTerm_binTerm]) (by simp [maxVarTerm, w, maxVarTerm_binTerm])
        · rcases List.mem_cons.mp ht with rfl | hring
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, ww, maxVarTerm_binTerm]) (by decide)
          · exact ringCtx_freeVars_nil q hring 12)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) pContra)
  let pW1 : RWB (f1 :: f2 :: h0 :: ringCtx) :=
    bAllNum 11 (.neq (.add (.mul (binTerm 512) M) (.var 11)) (.mul (binTerm 100) w)) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · exact not_mem_fv_notLeW_loc (by decide) (by decide) (by simp [maxVarTerm, M, maxVarTerm_binTerm])
        · rcases List.mem_cons.mp ht with rfl | hring
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, ww, maxVarTerm_binTerm]) (by decide)
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW2))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW1
  let pW0 : RWB (f0 :: .or f1 f2 :: ringCtx) :=
    bAllNum 10 (.neq (.add (binTerm 1) (.var 10)) w) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, M, maxVarTerm_binTerm])
                   (by simp [maxVarTerm, w, maxVarTerm_binTerm]),
                 not_mem_fv_notLeW_loc (by decide) (by decide) (by simp [maxVarTerm, M, maxVarTerm_binTerm])⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pUniv1 := bAllRing 0 rfl (bAllRing 1 rfl (bPackOr2 rfl rfl noShadowSeq_ringCtx pW0))
  -- Universal diameter: `d + 4 * d = 5 * d`
  let dv := Term.var 0
  let pDiam := bAllRing 0 rfl
    (bTrans hR (bAddCongL hR (.mul (binTerm 4) dv) (bSymm hR (bMulOneL hR hr dv)))
      (bTrans hR (bSymm hR (bMulRDist hR hr (binTerm 1) (binTerm 4) dv (by decide) (by decide) (by decide)))
        (bMulCongL hR dv (bBinAdd hR hr 1 4))))
  bAndIntro rfl rfl hR pGround (bAndIntro rfl rfl hR pUniv1 pDiam)

theorem bE11FixedMoveAndDiameterInRing_bound_lt :
    bE11FixedMoveAndDiameterInRing.bound < 2800000 := by decide

/-! ### Theorem 7: `Tree3E11D4SpernerSeparatedWindow` Two-Bin Jacobian Margin (`25076442`) -/

def e11TwoBinJacobianMarginForm : NNFForm :=
  .and (.and (.and (.eq (.mul (binTerm 8) (binTerm 2048)) (binTerm 16384))
                   (.eq (.mul (binTerm 4) (binTerm 4096)) (binTerm 16384)))
             (.all 0 (.eq (.add (.add (.var 0) (binTerm 5)) (binTerm 14)) (.add (.var 0) (binTerm 19)))))
       (.all 0 (.all 1 (.all 2 (.all 3 (.all 4
         (.or (notLtFormW 10 (.var 0) (.mul (binTerm 2048) (.var 1)))
           (.or (notLeFormW 11 (.mul (binTerm 16384) (.var 3)) (.var 0))
             (.or (notLeFormW 12 (.mul (binTerm 16384) (.var 4)) (.var 0))
               (.or (notLeFormW 13 (.var 1) (.add (.var 3) (.add (.var 2) (.var 4))))
                    (notLeFormW 14 (.mul (binTerm 4096) (.var 2)) (.var 0)))))))))))

def bE11TwoBinJacobianMarginInRing : RWB (e11TwoBinJacobianMarginForm :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let pG1 := bAndIntro rfl rfl hR (bBinMul hR hr 8 2048) (bBinMul hR hr 4 4096)
  let nv := Term.var 0
  let pG2 := bAllRing 0 rfl
    (bTrans hR (bAddAssoc hR hr nv (binTerm 5) (binTerm 14) (by decide) (by decide))
      (bAddCongR hR nv (bBinAdd hR hr 5 14)))
  let pGround := bAndIntro rfl rfl hR pG1 pG2
  -- Universal triangle margin: `d + S(w0) = 2048*u`, `16384*a + w1 = d`, `16384*b + w2 = d`,
  -- `u + w3 = a + (v + b)`, `4096*v + w4 = d` → `False`!
  let d := Term.var 0; let u := Term.var 1; let v := Term.var 2; let a := Term.var 3; let b := Term.var 4
  let w0 := Term.var 10; let w1 := Term.var 11; let w2 := Term.var 12; let w3 := Term.var 13; let w4 := Term.var 14
  let h0 : NNFForm := .neq (.add d (.succ w0)) (.mul (binTerm 2048) u)
  let h1 : NNFForm := .neq (.add (.mul (binTerm 16384) a) w1) d
  let h2 : NNFForm := .neq (.add (.mul (binTerm 16384) b) w2) d
  let h3 : NNFForm := .neq (.add u w3) (.add a (.add v b))
  let h4 : NNFForm := .neq (.add (.mul (binTerm 4096) v) w4) d
  let s5 : List NNFForm := h4 :: h3 :: h2 :: h1 :: h0 :: ringCtx
  have hs5 : noShadowSeq s5 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))))
  have hr5 : HasRing s5 :=
    hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))))
  let pH0 : RWB (.eq (.add d (.succ w0)) (.mul (binTerm 2048) u) :: s5) :=
    bLitHypMem hs5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  let pH1 : RWB (.eq (.add (.mul (binTerm 16384) a) w1) d :: s5) :=
    bLitHypMem hs5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let pH2 : RWB (.eq (.add (.mul (binTerm 16384) b) w2) d :: s5) :=
    bLitHypMem hs5 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let pH3 : RWB (.eq (.add u w3) (.add a (.add v b)) :: s5) :=
    bLitHypMem hs5 (List.mem_cons_of_mem _ List.mem_cons_self)
  let pH4 : RWB (.eq (.add (.mul (binTerm 4096) v) w4) d :: s5) := bLitHypMem hs5 List.mem_cons_self
  -- `8*d + 8*S(w0) = 16384*u` and `16384*v + 4*w4 = 4*d`
  let p8H0 : RWB (.eq (.add (.mul (binTerm 8) d) (.mul (binTerm 8) (.succ w0))) (.mul (binTerm 16384) u) :: s5) :=
    bTrans hs5 (bSymm hs5 (bMulLDist hs5 hr5 (binTerm 8) d (.succ w0) (by decide) (by decide)))
      (bTrans hs5 (bMulCongR hs5 (binTerm 8) pH0)
        (bTrans hs5 (bSymm hs5 (bMulAssoc hs5 hr5 (binTerm 8) (binTerm 2048) u (by decide) (by decide)))
          (bMulCongL hs5 u (bBinMul hs5 hr5 8 2048))))
  let p4H4 : RWB (.eq (.add (.mul (binTerm 16384) v) (.mul (binTerm 4) w4)) (.mul (binTerm 4) d) :: s5) :=
    bTrans hs5 (bAddCongL hs5 (.mul (binTerm 4) w4)
        (bTrans hs5 (bMulCongL hs5 v (bSymm hs5 (bBinMul hs5 hr5 4 4096)))
          (bMulAssoc hs5 hr5 (binTerm 4) (binTerm 4096) v (by decide) (by decide))))
      (bTrans hs5 (bSymm hs5 (bMulLDist hs5 hr5 (binTerm 4) (.mul (binTerm 4096) v) w4
          (by decide) (by simp [maxVarTerm, v, maxVarTerm_binTerm])))
        (bMulCongR hs5 (binTerm 4) pH4))
  -- `16384*u + 16384*w3 = 16384*a + (16384*v + 16384*b)`
  let p16H3 : RWB (.eq (.add (.mul (binTerm 16384) u) (.mul (binTerm 16384) w3))
                       (.add (.mul (binTerm 16384) a) (.add (.mul (binTerm 16384) v) (.mul (binTerm 16384) b))) :: s5) :=
    bTrans hs5 (bSymm hs5 (bMulLDist hs5 hr5 (binTerm 16384) u w3 (by decide) (by decide)))
      (bTrans hs5 (bMulCongR hs5 (binTerm 16384) pH3)
        (bTrans hs5 (bMulLDist hs5 hr5 (binTerm 16384) a (.add v b) (by decide) (by decide))
          (bAddCongR hs5 (.mul (binTerm 16384) a) (bMulLDist hs5 hr5 (binTerm 16384) v b (by decide) (by decide)))))
  -- Add `k := w1 + (4*w4 + w2)` to RHS → `d + (4*d + d) = 6*d`!
  let k := Term.add w1 (.add (.mul (binTerm 4) w4) w2)
  have h16a : maxVarTerm (.mul (binTerm 16384) a) < 20 := by simp [maxVarTerm, a, maxVarTerm_binTerm]
  have h16v : maxVarTerm (.mul (binTerm 16384) v) < 20 := by simp [maxVarTerm, v, maxVarTerm_binTerm]
  have h16b : maxVarTerm (.mul (binTerm 16384) b) < 20 := by simp [maxVarTerm, b, maxVarTerm_binTerm]
  let p6d : RWB (.eq (.add d (.add (.mul (binTerm 4) d) d)) (.mul (binTerm 6) d) :: s5) :=
    bTrans hs5 (bAddCong hs5 (bSymm hs5 (bMulOneL hs5 hr5 d))
        (bTrans hs5 (bAddCongR hs5 (.mul (binTerm 4) d) (bSymm hs5 (bMulOneL hs5 hr5 d)))
          (bTrans hs5 (bSymm hs5 (bMulRDist hs5 hr5 (binTerm 4) (binTerm 1) d (by decide) (by decide) (by decide)))
            (bMulCongL hs5 d (bBinAdd hs5 hr5 4 1)))))
      (bTrans hs5 (bSymm hs5 (bMulRDist hs5 hr5 (binTerm 1) (binTerm 5) d (by decide) (by decide) (by decide)))
        (bMulCongL hs5 d (bBinAdd hs5 hr5 1 5)))
  let pRHS6d : RWB (.eq (.add (.add (.mul (binTerm 16384) a) (.add (.mul (binTerm 16384) v) (.mul (binTerm 16384) b))) k)
                        (.mul (binTerm 6) d) :: s5) :=
    bTrans hs5 (bAddFourMidLoc hs5 hr5 (.mul (binTerm 16384) a) (.add (.mul (binTerm 16384) v) (.mul (binTerm 16384) b))
        w1 (.add (.mul (binTerm 4) w4) w2) h16a (by simp [maxVarTerm, v, b, maxVarTerm_binTerm]) (by decide))
      (bTrans hs5 (bAddCong hs5 pH1
          (bTrans hs5 (bAddFourMidLoc hs5 hr5 (.mul (binTerm 16384) v) (.mul (binTerm 16384) b)
              (.mul (binTerm 4) w4) w2 h16v h16b (by simp [maxVarTerm, w4, maxVarTerm_binTerm]))
            (bAddCong hs5 p4H4 pH2))) p6d)
  -- `6*d + (2*d + (8*S(w0) + (16384*w3 + k))) = 6*d` ⇒ `False`!
  let tail := Term.add (.mul (binTerm 8) (.succ w0)) (.add (.mul (binTerm 16384) w3) k)
  let p8dSplit : RWB (.eq (.mul (binTerm 8) d) (.add (.mul (binTerm 6) d) (.mul (binTerm 2) d)) :: s5) :=
    bTrans hs5 (bMulCongL hs5 d (bSymm hs5 (bBinAdd hs5 hr5 6 2)))
      (bMulRDist hs5 hr5 (binTerm 6) (binTerm 2) d (by decide) (by decide) (by decide))
  let pZero : RWB (.eq (.add (.mul (binTerm 2) d) tail) .zero :: s5) :=
    bAddCancelEqSelf hs5 hr5 (by simp [maxVarTerm, d, maxVarTerm_binTerm])
      (by simp [maxVarTerm, d, tail, w0, w3, k, w1, w4, w2, maxVarTerm_binTerm])
      (bTrans hs5 (bSymm hs5 (bAddAssoc hs5 hr5 (.mul (binTerm 6) d) (.mul (binTerm 2) d) tail
          (by simp [maxVarTerm, d, maxVarTerm_binTerm]) (by simp [maxVarTerm, d, maxVarTerm_binTerm])))
        (bTrans hs5 (bAddCongL hs5 tail (bSymm hs5 p8dSplit))
          (bTrans hs5 (bSymm hs5 (bAddAssoc hs5 hr5 (.mul (binTerm 8) d) (.mul (binTerm 8) (.succ w0))
              (.add (.mul (binTerm 16384) w3) k)
              (by simp [maxVarTerm, d, maxVarTerm_binTerm]) (by simp [maxVarTerm, w0, maxVarTerm_binTerm])))
            (bTrans hs5 (bAddCongL hs5 (.add (.mul (binTerm 16384) w3) k) p8H0)
              (bTrans hs5 (bSymm hs5 (bAddAssoc hs5 hr5 (.mul (binTerm 16384) u) (.mul (binTerm 16384) w3) k
                  (by simp [maxVarTerm, u, maxVarTerm_binTerm]) (by simp [maxVarTerm, w3, maxVarTerm_binTerm])))
                (bTrans hs5 (bAddCongL hs5 k p16H3) pRHS6d))))))
  let p8Sw := bMulSuccPos hs5 hr5 7 w0
  let pContra : RWB s5 :=
    bAddSuccEqZeroContra hs5
      (bTrans hs5 (bAddCongR hs5 (.mul (binTerm 2) d)
        (bTrans hs5 (bSymm hs5 (bAddSuccL hs5 hr5 (.add (.mul (binTerm 8) w0) (binTerm 7))
            (.add (.mul (binTerm 16384) w3) k) (by simp [maxVarTerm, w0, maxVarTerm_binTerm])))
          (bAddCongL hs5 (.add (.mul (binTerm 16384) w3) k) (bSymm hs5 p8Sw)))) pZero)
  -- Close witnesses `14, 13, 12, 11, 10`
  let f4 := notLeFormW 14 (.mul (binTerm 4096) v) d
  let f3 := notLeFormW 13 u (.add a (.add v b))
  let f2 := notLeFormW 12 (.mul (binTerm 16384) b) d
  let f1 := notLeFormW 11 (.mul (binTerm 16384) a) d
  let f0 := notLtFormW 10 d (.mul (binTerm 2048) u)
  let pW4 : RWB (f4 :: h3 :: h2 :: h1 :: h0 :: ringCtx) :=
    bAllNum 14 (.neq (.add (.mul (binTerm 4096) v) (.var 14)) d) 14 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht1
        · exact not_mem_fv_neq_loc (by decide) (by decide)
        · rcases List.mem_cons.mp ht1 with rfl | ht2
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, b, w2, maxVarTerm_binTerm]) (by decide)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact not_mem_fv_neq_loc (by simp [maxVarTerm, a, w1, maxVarTerm_binTerm]) (by decide)
            · rcases List.mem_cons.mp ht3 with rfl | hring
              · exact not_mem_fv_neq_loc (by decide) (by simp [maxVarTerm, u, maxVarTerm_binTerm])
              · exact ringCtx_freeVars_nil q hring 14)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))))
      (bCast (by rw [substNNF_self]) pContra)
  let pW3 : RWB (f3 :: f4 :: h2 :: h1 :: h0 :: ringCtx) :=
    bAllNum 13 (.neq (.add u (.var 13)) (.add a (.add v b))) 13 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht1
        · exact not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, v, maxVarTerm_binTerm]) (by decide)
        · rcases List.mem_cons.mp ht1 with rfl | ht2
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, b, w2, maxVarTerm_binTerm]) (by decide)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact not_mem_fv_neq_loc (by simp [maxVarTerm, a, w1, maxVarTerm_binTerm]) (by decide)
            · rcases List.mem_cons.mp ht3 with rfl | hring
              · exact not_mem_fv_neq_loc (by decide) (by simp [maxVarTerm, u, maxVarTerm_binTerm])
              · exact ringCtx_freeVars_nil q hring 13)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))))
      (bCast (by rw [substNNF_self])
        (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pW4))
  let pOr3 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pW3
  let pW2 : RWB (f2 :: .or f3 f4 :: h1 :: h0 :: ringCtx) :=
    bAllNum 12 (.neq (.add (.mul (binTerm 16384) b) (.var 12)) d) 12 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht1
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by decide),
                 not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, v, maxVarTerm_binTerm]) (by decide)⟩
        · rcases List.mem_cons.mp ht1 with rfl | ht2
          · exact not_mem_fv_neq_loc (by simp [maxVarTerm, a, w1, maxVarTerm_binTerm]) (by decide)
          · rcases List.mem_cons.mp ht2 with rfl | hring
            · exact not_mem_fv_neq_loc (by decide) (by simp [maxVarTerm, u, maxVarTerm_binTerm])
            · exact ringCtx_freeVars_nil q hring 12)
      (by simp [freeVarsNNF]) rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      (bCast (by rw [substNNF_self])
        (bSwap2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pOr3))
  let pOr2 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pW2
  let pW1 : RWB (f1 :: .or f2 (.or f3 f4) :: h0 :: ringCtx) :=
    bAllNum 11 (.neq (.add (.mul (binTerm 16384) a) (.var 11)) d) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht1
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, b, maxVarTerm_binTerm]) (by decide),
                 ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by decide),
                  not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, v, maxVarTerm_binTerm]) (by decide)⟩⟩
        · rcases List.mem_cons.mp ht1 with rfl | hring
          · exact not_mem_fv_neq_loc (by decide) (by simp [maxVarTerm, u, maxVarTerm_binTerm])
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pOr2))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW1
  let pW0 : RWB (f0 :: .or f1 (.or f2 (.or f3 f4)) :: ringCtx) :=
    bAllNum 10 (.neq (.add d (.succ (.var 10))) (.mul (binTerm 2048) u)) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, a, maxVarTerm_binTerm]) (by decide),
                 ⟨not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, b, maxVarTerm_binTerm]) (by decide),
                  ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by decide),
                   not_mem_fv_notLeW_loc (by decide) (by simp [maxVarTerm, v, maxVarTerm_binTerm]) (by decide)⟩⟩⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pUniv := bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl
    (bPackOr2 rfl rfl noShadowSeq_ringCtx pW0)))))
  bAndIntro rfl rfl hR pGround pUniv

theorem bE11TwoBinJacobianMarginInRing_bound_lt :
    bE11TwoBinJacobianMarginInRing.bound < 2500000 := by decide

/-! ### Theorem 8: `tree3-d4-c6-factor-coupling.json` `k = 2, q = 7` Gate Separation (`25076442`) -/

def d4C6FactorCouplingGateForm : NNFForm :=
  .and (.and (.eq (.add (binTerm 2) (binTerm 5)) (binTerm 7))
             (.eq (.mul (binTerm 2) (binTerm 16384)) (binTerm 32768)))
       (.and (.and (ltFormW 10 (.mul (binTerm 19) (binTerm 2)) (.mul (binTerm 13) (binTerm 4)))
                   (ltFormW 11 (.mul (binTerm 13) (binTerm 64)) (.mul (binTerm 431) (binTerm 2))))
             (.and (.and (.eq (.add (.mul (binTerm 6) (binTerm 64)) (binTerm 63)) (binTerm 447))
                         (.eq (.add (binTerm 431) (binTerm 16)) (binTerm 447)))
                   (ltFormW 12 (.add (.mul (binTerm 6) (binTerm 16384)) (binTerm 1))
                               (.add (.mul (binTerm 13) (binTerm 8192)) (binTerm 4096)))))

private def bFactorGateP1 :
    RWB (.and (.eq (.add (binTerm 2) (binTerm 5)) (binTerm 7))
              (.eq (.mul (binTerm 2) (binTerm 16384)) (binTerm 32768)) :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  bAndIntro rfl rfl hR (bBinAdd hR hr 2 5) (bBinMul hR hr 2 16384)

private def bFactorGateP2 :
    RWB (.and (ltFormW 10 (.mul (binTerm 19) (binTerm 2)) (.mul (binTerm 13) (binTerm 4)))
              (ltFormW 11 (.mul (binTerm 13) (binTerm 64)) (.mul (binTerm 431) (binTerm 2))) :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  -- `19*2 + S(13) = 13*4` (`38 + 14 = 52`)
  let p19x2 := bTrans hR (bMulComm hR hr (binTerm 19) (binTerm 2) (by decide)) (bBinMul hR hr 2 19)
  let p13x4 := bTrans hR (bMulComm hR hr (binTerm 13) (binTerm 4) (by decide)) (bBinMul hR hr 4 13)
  let pEq1 : RWB (.eq (.add (.mul (binTerm 19) (binTerm 2)) (.succ (binTerm 13))) (.mul (binTerm 13) (binTerm 4)) :: ringCtx) :=
    bTrans hR (bAddCong hR p19x2 (bBinSucc hR hr 13)) (bTrans hR (bBinAdd hR hr 38 14) (bSymm hR p13x4))
  let pLt1 := bExNum 10 (.eq (.add (.mul (binTerm 19) (binTerm 2)) (.succ (.var 10))) (.mul (binTerm 13) (binTerm 4)))
    (binTerm 13) rfl rfl hR
    (bCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 10 ∉ termVars (binTerm 19) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 10 ∉ termVars (binTerm 2) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 10 ∉ termVars (binTerm 13) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 10 ∉ termVars (binTerm 4) by rw [termVars_binTerm]; simp)]) pEq1)
  -- `13*64 + S(29) = 431*2` (`832 + 30 = 862`)
  let p13x64 := bTrans hR (bMulComm hR hr (binTerm 13) (binTerm 64) (by decide)) (bBinMul hR hr 64 13)
  let p431x2 := bTrans hR (bMulComm hR hr (binTerm 431) (binTerm 2) (by decide)) (bBinMul hR hr 2 431)
  let pEq2 : RWB (.eq (.add (.mul (binTerm 13) (binTerm 64)) (.succ (binTerm 29))) (.mul (binTerm 431) (binTerm 2)) :: ringCtx) :=
    bTrans hR (bAddCong hR p13x64 (bBinSucc hR hr 29)) (bTrans hR (bBinAdd hR hr 832 30) (bSymm hR p431x2))
  let pLt2 := bExNum 11 (.eq (.add (.mul (binTerm 13) (binTerm 64)) (.succ (.var 11))) (.mul (binTerm 431) (binTerm 2)))
    (binTerm 29) rfl rfl hR
    (bCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 11 ∉ termVars (binTerm 13) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 11 ∉ termVars (binTerm 64) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 11 ∉ termVars (binTerm 431) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 11 ∉ termVars (binTerm 2) by rw [termVars_binTerm]; simp)]) pEq2)
  bAndIntro rfl rfl hR pLt1 pLt2

private def bFactorGateP3 :
    RWB (.and (.and (.eq (.add (.mul (binTerm 6) (binTerm 64)) (binTerm 63)) (binTerm 447))
                    (.eq (.add (binTerm 431) (binTerm 16)) (binTerm 447)))
              (ltFormW 12 (.add (.mul (binTerm 6) (binTerm 16384)) (binTerm 1))
                          (.add (.mul (binTerm 13) (binTerm 8192)) (binTerm 4096))) :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let p447a := bTrans hR (bAddCongL hR (binTerm 63) (bBinMul hR hr 6 64))
    (bBinAdd hR hr 384 63)
  let p447b := bBinAdd hR hr 431 16
  -- `6*16384 + 1 = 98305`, `13*8192 + 4096 = 110592`, `98305 + S(12286) = 110592`
  let pLHS := bTrans hR (bAddCongL hR (binTerm 1) (bBinMul hR hr 6 16384))
    (bBinAdd hR hr 98304 1)
  let pRHS := bTrans hR (bAddCongL hR (binTerm 4096) (bBinMul hR hr 13 8192))
    (bBinAdd hR hr 106496 4096)
  let pEq : RWB (.eq (.add (.add (.mul (binTerm 6) (binTerm 16384)) (binTerm 1)) (.succ (binTerm 12286)))
                     (.add (.mul (binTerm 13) (binTerm 8192)) (binTerm 4096)) :: ringCtx) :=
    bTrans hR (bAddCong hR pLHS (bBinSucc hR hr 12286))
      (bTrans hR (bBinAdd hR hr 98305 12287) (bSymm hR pRHS))
  let pLt := bExNum 12 (.eq (.add (.add (.mul (binTerm 6) (binTerm 16384)) (binTerm 1)) (.succ (.var 12)))
      (.add (.mul (binTerm 13) (binTerm 8192)) (binTerm 4096))) (binTerm 12286) rfl rfl hR
    (bCast (by
      simp only [substNNF, substTerm, beq_self_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 6) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 16384) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 1) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 13) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 8192) by rw [termVars_binTerm]; simp),
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 4096) by rw [termVars_binTerm]; simp)]) pEq)
  bAndIntro rfl rfl hR (bAndIntro rfl rfl hR p447a p447b) pLt

private theorem bFactorGateP1_bound_lt : bFactorGateP1.bound < 120000 := by decide
private theorem bFactorGateP2_bound_lt : bFactorGateP2.bound < 1150000 := by decide
private theorem bFactorGateP3_bound_lt : bFactorGateP3.bound < 5400000 := by decide

def bD4C6FactorCouplingGateInRing : RWB (d4C6FactorCouplingGateForm :: ringCtx) :=
  let hR := noShadowSeq_ringCtx
  bAndIntro rfl rfl hR (bCap 120000 bFactorGateP1 bFactorGateP1_bound_lt)
    (bAndIntro rfl rfl hR (bCap 1150000 bFactorGateP2 bFactorGateP2_bound_lt)
      (bCap 5400000 bFactorGateP3 bFactorGateP3_bound_lt))

theorem bD4C6FactorCouplingGateInRing_bound_lt :
    bD4C6FactorCouplingGateInRing.bound < 6750000 := by decide

/-! ### Theorem 9: `tree3-d4-c6-original-ordinal.json` 26-Root Census & `within_three` (`25076442`) -/

def ordinal26RootsAccountingForm : NNFForm :=
  .and (.and (.eq (.add (.add (.add (.add (.add (.add (.add (binTerm 1) (binTerm 2)) (binTerm 5))
                                                (binTerm 3)) (binTerm 4)) (binTerm 5)) (binTerm 5)) (binTerm 1))
                  (binTerm 26))
             (.eq (.mul (binTerm 9) (binTerm 63)) (binTerm 567)))
       (.and (.and (ltFormW 10 (binTerm 34287) (binTerm 65536))
                   (.and (ltFormW 11 (binTerm 1256253) (binTerm 2097152))
                         (ltFormW 12 (binTerm 13895898) (binTerm 16777216))))
             (.all 0 (.all 1 (.all 2
               (.or (notLeFormW 10 (.var 0) (.add (.var 1) (binTerm 1)))
                 (.or (notLeFormW 11 (.var 1) (.add (.var 2) (binTerm 2)))
                      (leFormW 12 (.var 0) (.add (.var 2) (binTerm 3)))))))))

private def bOrd26Ground1 :
    RWB (.and (.eq (.add (.add (.add (.add (.add (.add (.add (binTerm 1) (binTerm 2)) (binTerm 5))
                                                 (binTerm 3)) (binTerm 4)) (binTerm 5)) (binTerm 5)) (binTerm 1))
                   (binTerm 26))
              (.eq (.mul (binTerm 9) (binTerm 63)) (binTerm 567)) :: ringCtx) :=
  let hR := noShadowSeq_ringCtx; let hr := hasRing_self
  let s1 := bBinAdd hR hr 1 2
  let s2 := bTrans hR (bAddCongL hR (binTerm 5) s1) (bBinAdd hR hr 3 5)
  let s3 := bTrans hR (bAddCongL hR (binTerm 3) s2) (bBinAdd hR hr 8 3)
  let s4 := bTrans hR (bAddCongL hR (binTerm 4) s3) (bBinAdd hR hr 11 4)
  let s5 := bTrans hR (bAddCongL hR (binTerm 5) s4) (bBinAdd hR hr 15 5)
  let s6 := bTrans hR (bAddCongL hR (binTerm 5) s5) (bBinAdd hR hr 20 5)
  let s7 := bTrans hR (bAddCongL hR (binTerm 1) s6) (bBinAdd hR hr 25 1)
  bAndIntro rfl rfl hR s7 (bBinMul hR hr 9 63)

private def bOrd26Lt1 : RWB (ltFormW 10 (binTerm 34287) (binTerm 65536) :: ringCtx) :=
  bBinLt noShadowSeq_ringCtx hasRing_self 10 34287 65536 (by decide)

private def bOrd26Lt2 : RWB (ltFormW 11 (binTerm 1256253) (binTerm 2097152) :: ringCtx) :=
  bBinLt noShadowSeq_ringCtx hasRing_self 11 1256253 2097152 (by decide)

private def bOrd26Lt3 : RWB (ltFormW 12 (binTerm 13895898) (binTerm 16777216) :: ringCtx) :=
  bBinLt noShadowSeq_ringCtx hasRing_self 12 13895898 16777216 (by decide)

private theorem bOrd26Ground1_bound_lt : bOrd26Ground1.bound < 2000000 := by decide
private theorem bOrd26Lt1_bound_lt : bOrd26Lt1.bound < 2150000 := by decide
private theorem bOrd26Lt2_bound_lt : bOrd26Lt2.bound < 3150000 := by decide
private theorem bOrd26Lt3_bound_lt : bOrd26Lt3.bound < 3750000 := by decide

def bOrdinal26RootsAccountingInRing : RWB (ordinal26RootsAccountingForm :: ringCtx) :=
  let hR := noShadowSeq_ringCtx
  -- Universal `within_three`: `x + w0 = y + 1 ∧ y + w1 = z + 2 → x + (w0 + w1) = z + 3`
  let x := Term.var 0; let y := Term.var 1; let z := Term.var 2
  let w0 := Term.var 10; let w1 := Term.var 11
  let h0 : NNFForm := .neq (.add x w0) (.add y (binTerm 1))
  let h1 : NNFForm := .neq (.add y w1) (.add z (binTerm 2))
  let s2 : List NNFForm := h1 :: h0 :: ringCtx
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons hasRing_self)
  let pH0 : RWB (.eq (.add x w0) (.add y (binTerm 1)) :: s2) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add y w1) (.add z (binTerm 2)) :: s2) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pEq : RWB (.eq (.add x (.add w0 w1)) (.add z (binTerm 3)) :: s2) :=
    bTrans hs2 (bSymm hs2 (bAddAssoc hs2 hr2 x w0 w1 (by decide) (by decide)))
      (bTrans hs2 (bAddCongL hs2 w1 pH0)
        (bTrans hs2 (bAddAssoc hs2 hr2 y (binTerm 1) w1 (by decide) (by decide))
          (bTrans hs2 (bAddCongR hs2 y (bAddComm hs2 hr2 (binTerm 1) w1 (by decide)))
            (bTrans hs2 (bSymm hs2 (bAddAssoc hs2 hr2 y w1 (binTerm 1) (by decide) (by decide)))
              (bTrans hs2 (bAddCongL hs2 (binTerm 1) pH1)
                (bTrans hs2 (bAddAssoc hs2 hr2 z (binTerm 2) (binTerm 1) (by decide) (by decide))
                  (bAddCongR hs2 z (bBinAdd hs2 hr2 2 1))))))))
  let pSub : RWB (substNNF 12 (.add w0 w1) (.eq (.add x (.var 12)) (.add z (binTerm 3))) :: s2) :=
    bCast (by
      simp only [substNNF, substTerm, x, z, Nat.reduceBEq, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
        substTerm_of_not_mem (show 12 ∉ termVars (binTerm 3) by rw [termVars_binTerm]; simp)]) pEq
  let pLe := bExNum 12 (.eq (.add x (.var 12)) (.add z (binTerm 3))) (.add w0 w1) rfl rfl hs2 pSub
  let f1 := notLeFormW 11 y (.add z (binTerm 2)); let f0 := notLeFormW 10 x (.add y (binTerm 1))
  let pW1 : RWB (f1 :: leFormW 12 x (.add z (binTerm 3)) :: h0 :: ringCtx) :=
    bAllNum 11 (.neq (.add y (.var 11)) (.add z (binTerm 2))) 11 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | ht
        · exact not_mem_fv_leW_loc (by decide) (by decide) (by simp [maxVarTerm, z, maxVarTerm_binTerm])
        · rcases List.mem_cons.mp ht with rfl | hring
          · exact not_mem_fv_neq_loc (by decide) (by simp [maxVarTerm, y, maxVarTerm_binTerm])
          · exact ringCtx_freeVars_nil q hring 11)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pLe))
  let pOr1 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pW1
  let pW0 : RWB (f0 :: .or f1 (leFormW 12 x (.add z (binTerm 3))) :: ringCtx) :=
    bAllNum 10 (.neq (.add x (.var 10)) (.add y (binTerm 1))) 10 rfl
      (fun q hq => by
        rcases List.mem_cons.mp hq with rfl | hring
        · simp only [freeVarsNNF, List.mem_append, not_or]
          exact ⟨not_mem_fv_notLeW_loc (by decide) (by decide) (by simp [maxVarTerm, z, maxVarTerm_binTerm]),
                 not_mem_fv_leW_loc (by decide) (by decide) (by simp [maxVarTerm, z, maxVarTerm_binTerm])⟩
        · exact ringCtx_freeVars_nil q hring 10)
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr1))
  let pUniv := bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bPackOr2 rfl rfl noShadowSeq_ringCtx pW0)))
  bAndIntro rfl rfl hR (bCap 2000000 bOrd26Ground1 bOrd26Ground1_bound_lt)
    (bAndIntro rfl rfl hR
      (bAndIntro rfl rfl hR (bCap 2150000 bOrd26Lt1 bOrd26Lt1_bound_lt)
        (bAndIntro rfl rfl hR (bCap 3150000 bOrd26Lt2 bOrd26Lt2_bound_lt)
          (bCap 3750000 bOrd26Lt3 bOrd26Lt3_bound_lt)))
      pUniv)

theorem bOrdinal26RootsAccountingInRing_bound_lt :
    bOrdinal26RootsAccountingInRing.bound < 11500000 := by decide

/-! ### Theorem 10: `E11D4FourDestinations.split` Pure-FO 5-Pigment Exclusion (`25076442`) -/

/-- Dual of `c0 ∈ {X, i0, i1, i2, i3}` in NNF. -/
abbrev notInFive (c0 X i0 i1 i2 i3 : Term) : NNFForm :=
  .and (.neq c0 X) (.and (.neq c0 i0) (.and (.neq c0 i1) (.and (.neq c0 i2) (.neq c0 i3))))

/-- All 4 destination readings equal `X`: `c0 = X ∧ c1 = X ∧ c2 = X ∧ c3 = X`. -/
abbrev allFourEq (c0 c1 c2 c3 X : Term) : NNFForm :=
  .and (.eq c0 X) (.and (.eq c1 X) (.and (.eq c2 X) (.eq c3 X)))

def e11FivePigmentLiterals : List NNFForm :=
  let c0 := Term.var 0; let c1 := Term.var 1; let c2 := Term.var 2; let c3 := Term.var 3
  let X  := Term.var 4
  let i0 := Term.var 5; let i1 := Term.var 6; let i2 := Term.var 7; let i3 := Term.var 8
  [ .neq c0 c1, .neq c0 c2, .neq c0 c3,
    notInFive c0 X i0 i1 i2 i3,
    .eq c0 i0, .eq c1 i1, .eq c2 i2, .eq c3 i3,
    allFourEq c0 c1 c2 c3 X ]

/-- **Pure-FO `E11D4FourDestinations.split` Pointwise 5-Pigment Exclusion:**
    If the 4 destinations agree (`c0 = c1 = c2 = c3`), `c0` lies in `{X, i0, i1, i2, i3}`,
    and none of the 4 exact-unit E3 collisions occur (`c_j ≠ i_j`), then all 4 destinations
    equal the unique missing 5th pigment `X`! -/
def e11FivePigmentSplitExclusionForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4, 5, 6, 7, 8] (orList e11FivePigmentLiterals)

private theorem e11FivePigmentLiterals_noShadow :
    ∀ f ∈ e11FivePigmentLiterals, noShadowingNNF [] [] f = true := fun f hf => by
  simp only [e11FivePigmentLiterals, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Zero-`ringCtx` pure-FO core for Theorem 10 (lifted into `ringCtx` ONCE at the end!). -/
private def bE11FivePigmentCore : RWB e11FivePigmentLiterals :=
  let c0 := Term.var 0; let c1 := Term.var 1; let c2 := Term.var 2; let c3 := Term.var 3
  let X  := Term.var 4
  let i0 := Term.var 5; let i1 := Term.var 6; let i2 := Term.var 7; let i3 := Term.var 8
  let sTail : List NNFForm := [.neq c0 c1, .neq c0 c2, .neq c0 c3, .eq c0 i0, .eq c1 i1, .eq c2 i2, .eq c3 i3, allFourEq c0 c1 c2 c3 X]
  have hsTail : noShadowSeq sTail :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_nil)))))))
  -- Branch `c0 = X`: prove `allFourEq c0 c1 c2 c3 X`!
  let sX := .neq c0 X :: sTail
  have hsX : noShadowSeq sX := noShadowSeq_cons_of rfl hsTail
  let pc0X : RWB (.eq c0 X :: sX) := bLitHypMem hsX List.mem_cons_self
  let pc01 : RWB (.eq c0 c1 :: sX) := bLitHypMem hsX (List.mem_cons_of_mem _ List.mem_cons_self)
  let pc02 : RWB (.eq c0 c2 :: sX) := bLitHypMem hsX (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  let pc03 : RWB (.eq c0 c3 :: sX) := bLitHypMem hsX (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  let pc1X : RWB (.eq c1 X :: sX) := bTrans hsX (bSymm hsX pc01) pc0X
  let pc2X : RWB (.eq c2 X :: sX) := bTrans hsX (bSymm hsX pc02) pc0X
  let pc3X : RWB (.eq c3 X :: sX) := bTrans hsX (bSymm hsX pc03) pc0X
  let pAllX : RWB (allFourEq c0 c1 c2 c3 X :: sX) :=
    bAndIntro rfl rfl hsX pc0X (bAndIntro rfl rfl hsX pc1X (bAndIntro rfl rfl hsX pc2X pc3X))
  let brX : RWB (.neq c0 X :: sTail) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
      · exact ht) hsX pAllX
  -- Branch `c0 = i0`: immediate tautology against `.eq c0 i0 ∈ sTail`!
  let br0 : RWB (.neq c0 i0 :: sTail) :=
    bWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
      (noShadowSeq_cons_of rfl hsTail) (bLitTaut (.eq c0 i0) rfl)
  -- Branch `c0 = i1`: `c1 = c0` & `c0 = i1` ⇒ `c1 = i1 ∈ sTail`!
  let sI1 := .neq c0 i1 :: sTail
  have hsI1 : noShadowSeq sI1 := noShadowSeq_cons_of rfl hsTail
  let br1 : RWB (.neq c0 i1 :: sTail) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      · exact ht) hsI1
      (bTrans hsI1 (bSymm hsI1 (bLitHypMem hsI1 (List.mem_cons_of_mem _ List.mem_cons_self)))
        (bLitHypMem hsI1 List.mem_cons_self))
  -- Branch `c0 = i2`: `c2 = c0` & `c0 = i2` ⇒ `c2 = i2 ∈ sTail`!
  let sI2 := .neq c0 i2 :: sTail
  have hsI2 : noShadowSeq sI2 := noShadowSeq_cons_of rfl hsTail
  let br2 : RWB (.neq c0 i2 :: sTail) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      · exact ht) hsI2
      (bTrans hsI2 (bSymm hsI2 (bLitHypMem hsI2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        (bLitHypMem hsI2 List.mem_cons_self))
  -- Branch `c0 = i3`: `c3 = c0` & `c0 = i3` ⇒ `c3 = i3 ∈ sTail`!
  let sI3 := .neq c0 i3 :: sTail
  have hsI3 : noShadowSeq sI3 := noShadowSeq_cons_of rfl hsTail
  let br3 : RWB (.neq c0 i3 :: sTail) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
      · exact ht) hsI3
      (bTrans hsI3 (bSymm hsI3 (bLitHypMem hsI3 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
        (bLitHypMem hsI3 List.mem_cons_self))
  let pAll5 : RWB (notInFive c0 X i0 i1 i2 i3 :: sTail) :=
    bAndIntro rfl rfl hsTail brX
      (bAndIntro rfl rfl hsTail br0
        (bAndIntro rfl rfl hsTail br1
          (bAndIntro rfl rfl hsTail br2 br3)))
  bWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | h1
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp h3 with rfl | h4
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4))))
    e11FivePigmentLiterals_noShadow pAll5

def bE11FivePigmentSplitExclusionInRing : RWB (e11FivePigmentSplitExclusionForm :: ringCtx) :=
  let pOr : RWB (orList e11FivePigmentLiterals :: []) :=
    bPackOrList noShadowSeq_nil e11FivePigmentLiterals e11FivePigmentLiterals_noShadow bE11FivePigmentCore
  let pInRing : RWB (orList e11FivePigmentLiterals :: ringCtx) :=
    bWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | hnil
      · exact List.mem_cons_self
      · cases hnil)
      (noShadowSeq_cons_of (noShadow_orList e11FivePigmentLiterals e11FivePigmentLiterals_noShadow) noShadowSeq_ringCtx) pOr
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl
    (bAllRing 5 rfl (bAllRing 6 rfl (bAllRing 7 rfl (bAllRing 8 rfl pInRing))))))))

theorem bE11FivePigmentSplitExclusionInRing_bound_lt :
    bE11FivePigmentSplitExclusionInRing.bound < 60000 := by decide

/-! ## Part 4: Master Combined `CertRW` / `RWProof`, Concrete `rwLen < 2^26 < tower 5`, & `Nat` Extraction -/

/-- Single closed NNF sentence conjoining ALL 10 `aaf8c0fc` + `25076442` theorems. -/
def r2C5C9AndE11DestAltFullForm : NNFForm :=
  .and towerMonotoneTwoStepForm
    (.and c8PriceGapContradictionForm
      (.and c8FejerAndHarmonicBillForm
        (.and twoListCorrelationLowerUpperForm
          (.and e11DestAreaAndAlternativeForm
            (.and e11FixedMoveAndDiameterForm
              (.and e11TwoBinJacobianMarginForm
                (.and d4C6FactorCouplingGateForm
                  (.and ordinal26RootsAccountingForm
                    e11FivePigmentSplitExclusionForm))))))))

/-- Exact zero-shadowing certificate: `noShadowingNNF [] [] = true` by `rfl`. -/
theorem r2C5C9AndE11DestAltFull_noShadowing :
    noShadowingNNF [] [] r2C5C9AndE11DestAltFullForm = true := rfl

/-- All 10 theorems conjoined inside the shared `ringCtx` (discharged ONCE at the top!). -/
def bR2C5C9AndE11DestAltInRing : RWB (r2C5C9AndE11DestAltFullForm :: ringCtx) :=
  bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 400000 bTowerMonotoneTwoStepInRing bTowerMonotoneTwoStepInRing_bound_lt)
    (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 2150000 bC8PriceGapContradictionInRing bC8PriceGapContradictionInRing_bound_lt)
      (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 850000 bC8FejerAndHarmonicBillInRing bC8FejerAndHarmonicBillInRing_bound_lt)
        (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 1950000 bTwoListCorrelationLowerUpperInRing bTwoListCorrelationLowerUpperInRing_bound_lt)
          (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 8000000 bE11DestAreaAndAlternativeInRing bE11DestAreaAndAlternativeInRing_bound_lt)
            (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 2800000 bE11FixedMoveAndDiameterInRing bE11FixedMoveAndDiameterInRing_bound_lt)
              (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 2500000 bE11TwoBinJacobianMarginInRing bE11TwoBinJacobianMarginInRing_bound_lt)
                (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 6750000 bD4C6FactorCouplingGateInRing bD4C6FactorCouplingGateInRing_bound_lt)
                  (bAndIntro rfl rfl noShadowSeq_ringCtx (bCap 11500000 bOrdinal26RootsAccountingInRing bOrdinal26RootsAccountingInRing_bound_lt)
                    (bCap 60000 bE11FivePigmentSplitExclusionInRing bE11FivePigmentSplitExclusionInRing_bound_lt)))))))))

/-- Explicit concrete `rwLen` bound inside `ringCtx`: `< 37,500,000`. -/
theorem bR2C5C9AndE11DestAltInRing_bound_lt :
    bR2C5C9AndE11DestAltInRing.bound < 37500000 := by decide

/-- **Master Literal `checkDomain`-Certified `TargetCalculus.RWProof` Term** discharging `ringCtx`
    ONCE and proving ALL 10 `aaf8c0fc` + `25076442` theorems! -/
def certR2C5C9AndE11DestAltFull : CertRW [r2C5C9AndE11DestAltFullForm] :=
  certDischargeRingCtx r2C5C9AndE11DestAltFull_noShadowing bR2C5C9AndE11DestAltInRing.cert

/-- Exact `checkDomain` witness for `certR2C5C9AndE11DestAltFull`. -/
theorem certR2C5C9AndE11DestAltFull_checkDomain :
    checkDomain certR2C5C9AndE11DestAltFull.1 :=
  certR2C5C9AndE11DestAltFull.2

/-- **Proved Explicit Concrete `rwLen` Upper Bound:** `< 2 ^ 26` (`67,108,864`)! -/
theorem certR2C5C9AndE11DestAltFull_rwLen_lt_2pow26 :
    rwLen certR2C5C9AndE11DestAltFull.1 < 2 ^ 26 := by
  have hDis := certDischargeRingCtx_rwLen_le r2C5C9AndE11DestAltFull_noShadowing
    bR2C5C9AndE11DestAltInRing.cert
  have hIn := Nat.lt_of_le_of_lt bR2C5C9AndE11DestAltInRing.hle
    bR2C5C9AndE11DestAltInRing_bound_lt
  have hLen : nnfLen r2C5C9AndE11DestAltFullForm < 6000 := by decide
  change rwLen (certDischargeRingCtx r2C5C9AndE11DestAltFull_noShadowing
    bR2C5C9AndE11DestAltInRing.cert).1 < 2 ^ 26
  omega

private theorem tower_succ_loc (n : Nat) : tower (n + 1) = 2 ^ tower n := rfl

/-- Corollary: `rwLen < 2 ^ 26 < tower 5` (`tower 5 = 2 ^ 65536`). -/
theorem certR2C5C9AndE11DestAltFull_rwLen_lt_tower5 :
    rwLen certR2C5C9AndE11DestAltFull.1 < tower 5 := by
  have h26 := certR2C5C9AndE11DestAltFull_rwLen_lt_2pow26
  have h4 : 26 < tower 4 := by decide
  rw [tower_succ_loc 4]
  exact Nat.lt_trans h26 (Nat.pow_lt_pow_right (by decide : 1 < 2) h4)

/-- Corollary: `rwLen < tower 1000`. -/
theorem certR2C5C9AndE11DestAltFull_rwLen_lt_tower1000 :
    rwLen certR2C5C9AndE11DestAltFull.1 < tower 1000 :=
  Nat.lt_trans certR2C5C9AndE11DestAltFull_rwLen_lt_tower5 (tower_strictMono (by decide : 5 < 1000))

/-- Standard-model soundness of `certR2C5C9AndE11DestAltFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certR2C5C9AndE11DestAltFull_sound (env : Env) :
    holdsNNF env r2C5C9AndE11DestAltFullForm := by
  have h := rwProof_sound_sequent certR2C5C9AndE11DestAltFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

private theorem updateNum_beq_loc (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

private theorem eq_of_eval_bin {env : Env} {t1 t2 : Term} {n1 n2 : Nat}
    (h1 : evalTerm env.1 t1 = n1) (h2 : evalTerm env.1 t2 = n2)
    (heq : holdsNNF env (.eq t1 t2)) : n1 = n2 := by
  rw [← h1, ← h2]; exact heq

private theorem extract_T1_T3 (env : Env)
    (h1 : holdsNNF env towerMonotoneTwoStepForm)
    (h2 : holdsNNF env c8PriceGapContradictionForm)
    (h3 : holdsNNF env c8FejerAndHarmonicBillForm) :
    ((∀ a b c : Nat, a ≤ b → b ≤ c → a ≤ c) ∧ (∀ i t : Nat, i + 2 ≤ t → i < t ∧ i + 1 < t)) ∧
    (∀ d L M E dX : Nat, 1 ≤ d → 1 ≤ L → M = 8 * (L * d) → 16 * E ≤ M →
      M ≤ dX + (L + (2 * E + d * L)) → 8 * dX + 1 ≤ 2 * M → False) ∧
    ((∀ N S : Nat, N ≤ 2 * S → N * N ≤ 4 * (S * S)) ∧
     (∀ D w : Nat, 4 * ((32 * D) * w) = 128 * (D * w)) ∧
     (∀ M : Nat, 1 ≤ M → 4 * M ≤ 4 * (M * M))) := by
  rcases h1 with ⟨h1a, h1b⟩
  rcases h3 with ⟨h3a, h3b, h3c⟩
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩⟩
  · intro a b c hab hbc
    have h' := h1a a b c
    simp only [holdsNNF, evalTerm, envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with h1 | h2 | ⟨w, hw⟩
    · exact False.elim (h1 (b - a) (by omega))
    · exact False.elim (h2 (c - b) (by omega))
    · omega
  · intro i t hit
    have h' := h1b i t
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno | ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    · exact False.elim (hno (t - (i + 2)) (by omega))
    · omega
  · intro d L M E dX hd hL hM hE hLow hHi
    have h' := h2 d L M E dX
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hn0 | hn1 | hn2 | hn3 | hn4 | hn5
    · exact hn0 (d - 1) (by omega)
    · exact hn1 (L - 1) (by omega)
    · exact hn2 hM
    · exact hn3 (M - 16 * E) (by omega)
    · exact hn4 (dX + (L + (2 * E + d * L)) - M) (by omega)
    · exact hn5 (2 * M - (8 * dX + 1)) (by omega)
  · intro N S hNS
    have h' := h3a N S
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno | ⟨w, hw⟩
    · exact False.elim (hno (2 * S - N) (by omega))
    · omega
  · intro D w
    have h' := h3b D w
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    exact h'
  · intro M hM
    have h' := h3c M
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno | ⟨w, hw⟩
    · exact False.elim (hno (M - 1) (by omega))
    · omega

private theorem extract_T4_T5 (env : Env)
    (h4 : holdsNNF env twoListCorrelationLowerUpperForm)
    (h5 : holdsNNF env e11DestAreaAndAlternativeForm) :
    ((∀ pq err A B C : Nat, pq ≤ C + err → B ≤ pq + err → 2 * C ≤ A + B → pq ≤ A + 3 * err) ∧
     (∀ m b r : Nat, b ≤ 1 → b * b ≤ m → (b + r) * (b + r) ≤ m + (2 * r + r * r)) ∧
     ((2 * 1 + 1 * 1) + 3 * (1 * 1) = 6)) ∧
    (((7 * (512 * 512) + 253960 = 8 * (511 * 511)) ∧ (4 * 8 = 32 ∧ 32 < 64)) ∧
     (∀ w A D fee : Nat, 7 * w ≤ 8 * (A + (D + fee)) → 8 * fee ≤ w → 2 * A < w → w < 4 * D)) := by
  rcases h4 with ⟨h4a, h4b, h4c⟩
  rcases h5 with ⟨⟨h5g1, ⟨h5g2a, h5g2b⟩⟩, h5u⟩
  refine ⟨⟨?_, ?_, ?_⟩, ⟨⟨?_, ⟨?_, ?_⟩⟩, ?_⟩⟩
  · intro pq err A B C h0 h1 h2
    have h' := h4a pq err A B C
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hn0 | hn1 | hn2 | ⟨w, hw⟩
    · exact False.elim (hn0 (C + err - pq) (by omega))
    · exact False.elim (hn1 (pq + err - B) (by omega))
    · exact False.elim (hn2 (A + B - 2 * C) (by omega))
    · omega
  · intro m b r hb hbm
    have h' := h4b m b r
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hn0 | hn1 | ⟨w, hw⟩
    · exact False.elim (hn0 (1 - b) (by omega))
    · exact False.elim (hn1 (m - b * b) (by omega))
    · omega
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h4c
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm])
      (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) h5g1
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h5g2a
  · simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h5g2b
    rcases h5g2b with ⟨w, hw⟩; omega
  · intro w A D fee h0 h1 h2
    apply Nat.lt_of_not_le
    intro hle
    have h' := h5u w A D fee
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hn0 | hn1 | hn2 | hn3
    · exact hn0 (8 * (A + (D + fee)) - 7 * w) (by omega)
    · exact hn1 (w - 8 * fee) (by omega)
    · exact hn2 (w - 2 * A - 1) (by omega)
    · exact hn3 (w - 4 * D) (by omega)

private theorem extract_T6_T7 (env : Env)
    (h6 : holdsNNF env e11FixedMoveAndDiameterForm)
    (h7 : holdsNNF env e11TwoBinJacobianMarginForm) :
    (((4 * (5 * 5) = 100 ∧ 4 * 100 < 512) ∧ (1 + 2 * 2 = 5)) ∧
     ((∀ w M : Nat, 1 ≤ w → 512 * M ≤ 100 * w → 4 * M < w) ∧ (∀ d : Nat, d + 4 * d = 5 * d))) ∧
    (((8 * 2048 = 16384 ∧ 4 * 4096 = 16384) ∧ (∀ n : Nat, (n + 5) + 14 = n + 19)) ∧
     (∀ d u v a b : Nat, d < 2048 * u → 16384 * a ≤ d → 16384 * b ≤ d → u ≤ a + (v + b) → d < 4096 * v)) := by
  rcases h6 with ⟨⟨⟨h6g1, h6g2⟩, h6g3⟩, ⟨h6u1, h6u2⟩⟩
  rcases h7 with ⟨⟨⟨h7g1, h7g2⟩, h7g3⟩, h7u⟩
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h6g1
  · simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h6g2
    rcases h6g2 with ⟨w, hw⟩; omega
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h6g3
  · intro w M hw hM
    apply Nat.lt_of_not_le
    intro hle
    have h' := h6u1 w M
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hn0 | hn1 | hn2
    · exact hn0 (w - 1) (by omega)
    · exact hn1 (100 * w - 512 * M) (by omega)
    · exact hn2 (4 * M - w) (by omega)
  · intro d
    have h' := h6u2 d
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, ↓reduceIte] at h'
    exact h'
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h7g1
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h7g2
  · intro n
    have h' := h7g3 n
    dsimp only [holdsNNF, evalTerm, envUpdateNum, updateNum_beq_loc] at h'
    rewrite [evalTerm_binTerm, evalTerm_binTerm, evalTerm_binTerm] at h'
    exact h'
  · intro d u v a b h0 h1 h2 h3
    apply Nat.lt_of_not_le
    intro hle
    have h' := h7u d u v a b
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hn0 | hn1 | hn2 | hn3 | hn4
    · exact hn0 (2048 * u - d - 1) (by omega)
    · exact hn1 (d - 16384 * a) (by omega)
    · exact hn2 (d - 16384 * b) (by omega)
    · exact hn3 (a + (v + b) - u) (by omega)
    · exact hn4 (d - 4096 * v) (by omega)

private theorem extract_T8_T10 (env : Env)
    (h8 : holdsNNF env d4C6FactorCouplingGateForm)
    (h9 : holdsNNF env ordinal26RootsAccountingForm)
    (h10 : holdsNNF env e11FivePigmentSplitExclusionForm) :
    ((2 + 5 = 7 ∧ 2 * 16384 = 32768) ∧ (19 * 2 < 13 * 4 ∧ 13 * 64 < 431 * 2) ∧
     (6 * 64 + 63 = 447 ∧ 431 + 16 = 447) ∧ (6 * 16384 + 1 < 13 * 8192 + 4096)) ∧
    (((((((((1 + 2) + 5) + 3) + 4) + 5) + 5) + 1 = 26) ∧ (9 * 63 = 567)) ∧
     ((34287 < 65536 ∧ 1256253 < 2097152 ∧ 13895898 < 16777216) ∧
      (∀ x y z : Nat, x ≤ y + 1 → y ≤ z + 2 → x ≤ z + 3))) ∧
    (∀ c0 c1 c2 c3 X i0 i1 i2 i3 : Nat, c0 = c1 → c0 = c2 → c0 = c3 →
      (c0 = X ∨ c0 = i0 ∨ c0 = i1 ∨ c0 = i2 ∨ c0 = i3) →
      c0 ≠ i0 → c1 ≠ i1 → c2 ≠ i2 → c3 ≠ i3 →
      c0 = X ∧ c1 = X ∧ c2 = X ∧ c3 = X) := by
  rcases h8 with ⟨⟨h8a, h8b⟩, ⟨h8c, h8d⟩, ⟨h8e, h8f⟩, h8g⟩
  rcases h9 with ⟨⟨h9a, h9b⟩, ⟨⟨h9c, h9d, h9e⟩, h9u⟩⟩
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ⟨⟨?_, ?_⟩, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩, ?_⟩
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h8a
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h8b
  · simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h8c
    rcases h8c with ⟨w, hw⟩; omega
  · simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h8d
    rcases h8d with ⟨w, hw⟩; omega
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h8e
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h8f
  · simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h8g
    rcases h8g with ⟨w, hw⟩; omega
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h9a
  · exact eq_of_eval_bin (by dsimp only [evalTerm]; repeat rw [evalTerm_binTerm]) (evalTerm_binTerm env.1 _) h9b
  · simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h9c
    rcases h9c with ⟨w, hw⟩; omega
  · simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h9d
    rcases h9d with ⟨w, hw⟩; omega
  · simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, ↓reduceIte] at h9e
    rcases h9e with ⟨w, hw⟩; omega
  · intro x y z hxy hyz
    have h' := h9u x y z
    simp only [holdsNNF, evalTerm, evalTerm_binTerm, envUpdateNum, updateNum_beq_loc,
      Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hn0 | hn1 | ⟨w, hw⟩
    · exact False.elim (hn0 (y + 1 - x) (by omega))
    · exact False.elim (hn1 (z + 2 - y) (by omega))
    · omega
  · intro c0 c1 c2 c3 X i0 i1 i2 i3 h01 h02 h03 hcov n0 n1 n2 n3
    have h' := h10 c0 c1 c2 c3 X i0 i1 i2 i3
    simp only [wrapAllVars, orList, e11FivePigmentLiterals, notInFive, allFourEq, holdsNNF, evalTerm,
      envUpdateNum, updateNum_beq_loc, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hne1 | hne2 | hne3 | ⟨nx, ni0, ni1, ni2, ni3⟩ | he0 | he1 | he2 | he3 | hAll
    · exact False.elim (hne1 h01)
    · exact False.elim (hne2 h02)
    · exact False.elim (hne3 h03)
    · rcases hcov with h | h | h | h | h
      · exact False.elim (nx h)
      · exact False.elim (ni0 h)
      · exact False.elim (ni1 h)
      · exact False.elim (ni2 h)
      · exact False.elim (ni3 h)
    · exact False.elim (n0 he0)
    · exact False.elim (n1 he1)
    · exact False.elim (n2 he2)
    · exact False.elim (n3 he3)
    · exact hAll

/-- **Direct `Nat` Theorem Extraction** from the single kernel-verified `TargetCalculus.RWProof`
    term `certR2C5C9AndE11DestAltFull` (all 10 `aaf8c0fc` + `25076442` theorems)! -/
theorem certR2C5C9AndE11DestAltFull_extract_nat (env : Env) :
    -- T1: Tower monotonicity & two-step horizon
    ((∀ a b c : Nat, a ≤ b → b ≤ c → a ≤ c) ∧ (∀ i t : Nat, i + 2 ≤ t → i < t ∧ i + 1 < t)) ∧
    -- T2: `Tree3GramC8PriceGap.impossible` cleared-denominator PA refutation
    (∀ d L M E dX : Nat, 1 ≤ d → 1 ≤ L → M = 8 * (L * d) → 16 * E ≤ M →
      M ≤ dX + (L + (2 * E + d * L)) → 8 * dX + 1 ≤ 2 * M → False) ∧
    -- T3: Fejér domination & harmonic bill algebra
    ((∀ N S : Nat, N ≤ 2 * S → N * N ≤ 4 * (S * S)) ∧
     (∀ D w : Nat, 4 * ((32 * D) * w) = 128 * (D * w)) ∧
     (∀ M : Nat, 1 ≤ M → 4 * M ≤ 4 * (M * M))) ∧
    -- T4: Two-list correlation lower, upper, & squeeze
    ((∀ pq err A B C : Nat, pq ≤ C + err → B ≤ pq + err → 2 * C ≤ A + B → pq ≤ A + 3 * err) ∧
     (∀ m b r : Nat, b ≤ 1 → b * b ≤ m → (b + r) * (b + r) ≤ m + (2 * r + r * r)) ∧
     ((2 * 1 + 1 * 1) + 3 * (1 * 1) = 6)) ∧
    -- T5: E11 destination area `(511/512)^2 > 7/8`, fee `4/64 < 1/8`, & alternative (`w < 4*D`)
    (((7 * (512 * 512) + 253960 = 8 * (511 * 511)) ∧ (4 * 8 = 32 ∧ 32 < 64)) ∧
     (∀ w A D fee : Nat, 7 * w ≤ 8 * (A + (D + fee)) → 8 * fee ≤ w → 2 * A < w → w < 4 * D)) ∧
    -- T6: E11 `fixedMove` (`100/512 < 1/4`) & `diameter` (`5/8`)
    (((4 * (5 * 5) = 100 ∧ 4 * 100 < 512) ∧ (1 + 2 * 2 = 5)) ∧
     ((∀ w M : Nat, 1 ≤ w → 512 * M ≤ 100 * w → 4 * M < w) ∧ (∀ d : Nat, d + 4 * d = 5 * d))) ∧
    -- T7: E11 two-bin Jacobian margin (`1/2048 - 2/16384 > 1/4096`) & depth shift
    (((8 * 2048 = 16384 ∧ 4 * 4096 = 16384) ∧ (∀ n : Nat, (n + 5) + 14 = n + 19)) ∧
     (∀ d u v a b : Nat, d < 2048 * u → 16384 * a ≤ d → 16384 * b ≤ d → u ≤ a + (v + b) → d < 4096 * v)) ∧
    -- T8: D4 C6 factor-coupling gate (`k = 2, q = 7`: `19/4 < 13/2 < 431/64`)
    ((2 + 5 = 7 ∧ 2 * 16384 = 32768) ∧ (19 * 2 < 13 * 4 ∧ 13 * 64 < 431 * 2) ∧
     (6 * 64 + 63 = 447 ∧ 431 + 16 = 447) ∧ (6 * 16384 + 1 < 13 * 8192 + 4096)) ∧
    -- T9: 26-root ordinal cut accounting (`1+2+5+3+4+5+5+1 = 26`, `9*63 = 567`, node budgets, `within_three`)
    (((((((((1 + 2) + 5) + 3) + 4) + 5) + 5) + 1 = 26) ∧ (9 * 63 = 567)) ∧
     ((34287 < 65536 ∧ 1256253 < 2097152 ∧ 13895898 < 16777216) ∧
      (∀ x y z : Nat, x ≤ y + 1 → y ≤ z + 2 → x ≤ z + 3))) ∧
    -- T10: E11 5-pigment split exclusion
    (∀ c0 c1 c2 c3 X i0 i1 i2 i3 : Nat, c0 = c1 → c0 = c2 → c0 = c3 →
      (c0 = X ∨ c0 = i0 ∨ c0 = i1 ∨ c0 = i2 ∨ c0 = i3) →
      c0 ≠ i0 → c1 ≠ i1 → c2 ≠ i2 → c3 ≠ i3 →
      c0 = X ∧ c1 = X ∧ c2 = X ∧ c3 = X) := by
  have ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := certR2C5C9AndE11DestAltFull_sound env
  have ⟨e1, e2, e3⟩ := extract_T1_T3 env h1 h2 h3
  have ⟨e4, e5⟩ := extract_T4_T5 env h4 h5
  have ⟨e6, e7⟩ := extract_T6_T7 env h6 h7
  have ⟨e8, e9, e10⟩ := extract_T8_T10 env h8 h9 h10
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩

end ProtocolC.CompiledR2C5C9AndE11DestAltRW
