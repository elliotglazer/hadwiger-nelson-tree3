/-
  Protocol C — Compiled R2 / C6 Exact Winning Addresses & C9 Terminal Interval Contradiction
  Literal `TargetCalculus.RWProof` (`CertRW`) Module (`a889fab7`, `96463d6e`, `5f96bb0c`)
  ==========================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.E11DisplacedCentreGlobalE1E3RW` ONLY —
  ZERO Mathlib, ZERO `open Lean`/`import Lean`, ZERO `elab`/`macro`/`syntax`,
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Compiles the subtraction-free Peano Arithmetic and dyadic laws backing Astra's
  `a889fab7`, `96463d6e`, and `5f96bb0c` C6/C9 formalizations into ONE closed,
  `checkDomain`-certified, zero-shadowing (`noShadowingNNF [] [] = true`)
  `TargetCalculus.RWProof` (`CertRW`) certificate discharging `ringCtx` ONCE:

  0. **Part 0 — Pinned Read-Only SHA-256 Digests (`a889fab7`, `96463d6e`, `5f96bb0c`):**
     - `tree3-d4-c6-selected-finite-tests.json` (`974bf5ee...`),
     - `tree3-d4-c6-exact-winning-addresses.json` (`b2a27a65...`),
     - `tree3-d4-r2-terminal-floor-and-fiber.json` (`ad90da84...`),
     - All core C6/C9 Lean modules from `a889fab7`, `96463d6e`, `5f96bb0c`.

  1. **Part 1 — `96463d6e` C6 Complete & `±2`-Sound Addressed-Issuer Equivalence Laws (`ringCtx`):**
     - `certC6ImpliesSoundnessInRing` (`Tree3D4C6TrialSmall.implies`):
       `∀ U S V, V ≤ S + 2 * U → S < 4 * U → V < 8 * U` (exact cleared `±2`-soundness).
     - `certC6SufficientCompleteInRing` (`Tree3D4C6TrialSmall.sufficient`):
       `∀ U S V, S ≤ V + 2 * U → V < 2 * U → S < 4 * U` (exact cleared `±2`-completeness).
     - `certC6ScaleClearAcceptanceInRing` (`Tree3D4C6TrialSmall.accepted`):
       `∀ K S U, 0 < K → S < 4 * U → (2 * K) * S < (8 * K) * U` (exact `2^(k+1)` vs `2^(k+3)` clearing).

  2. **Part 2 — `5f96bb0c` Two-Original-Column Bounded-Prefix PR Source Laws (`ringCtx`):**
     - `certC6TwoColSizeSqInRing` (`Tree3D4C6WinnerReplyRead.size_value` / `cap p = p + 5`):
       `∀ P, (32 * P) * (32 * P) = 1024 * (P * P)`.
     - `certC6TwoColDeadlineMonoInRing` (`Tree3D4C6WinnerLineTable.prefix_exact`):
       `∀ k p0 p1 H, (k + 1) + p0 ≤ H → (k + 1) + p1 ≤ H → k ≤ H ∧ p0 < H ∧ p1 < H`.
     - `certC6SignedQuotBracketInRing` (`Tree3D4C6WinnerLineTable.finiteOutput` / `finite_reply`):
       `∀ N D Q R, N = D * Q + R → R < D → D * Q ≤ N ∧ N < D * (Q + 1)`.
     - `certC6TwoColTolSplitInRing` (`±1` quotient + `±1` Gram rounding -> `±2` tolerance):
       `∀ A B C D, A ≤ B + D → B ≤ C + D → A ≤ C + 2 * D`.

  3. **Part 3 — `a889fab7` C9 Terminal Interval Contradiction & Factor Boundary Laws (`ringCtx`):**
     - `certC9TerminalFloorContraInRing` (`Tree3D4C9TerminalObstruction.no_floor`):
       `∀ D e B M, D < e * B → (4 * e) * M < D → ¬(B ≤ M)`.
     - `certC9ReciprocalRadiusInRing` (`Tree3D4C9TerminalObstruction.no_floor` radius clear):
       `∀ D M R X, D < M * R → M * X < D → X < R`.
     - `certR2CountableVsIdentitySepInRing` (`Tree3D4R2CountableOldFactor.wild` vs `FullFactorCollision.full`):
       `∀ D m, 0 < D → m = 0 → ¬(D ≤ m)`.

  4. **Part 4 — Master Conjoined Certificate `certR2C6ExactWinningAddressesFull`:**
     - Single shared-`ringCtx` `CertRW` conjoining all 10 laws (`rwLen < 2^26 < tower 5`).
     - Proved `checkDomain`, `noShadowingNNF [] [] = true`, `certR2C6ExactWinningAddressesFull_rwLen_decomp`,
       `pow2_26_lt_tower5`, `rwProof_sound_sequent` soundness, and direct `Nat` extraction.

  5. **Part 5 — Explicit `19:46Z` Honesty Boundary (`C6TwoColumnVsHistoricalBoundary`):**
     - Explicitly preserves the strict separation between the constructed two-column PR section
       `source W h e stage` and an already prescribed historical unary `h` truth set (plus the
       compact successor special fiber obligation), keeping both strictly conditional.
-/
import ProtocolC.E11DisplacedCentreGlobalE1E3RW

namespace ProtocolC.CompiledR2C6ExactWinningAddressesRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.E11DisplacedCentreGlobalE1E3RW

/-! ## Part 0: Pinned Read-Only SHA-256 Digests (`a889fab7`, `96463d6e`, `5f96bb0c`) -/

def commitA889fab7 : String := "a889fab7720fbd718aa311fd61590c11441909a3"
def commit96463d6e : String := "96463d6eff7b8bf3cbad74f025e7f514314b5612"
def commit5f96bb0c : String := "5f96bb0c46a31cd99e1166e95c1bf6453d7fa1c1"

def sha256C6SelectedFiniteTestsJson : String :=
  "974bf5ee5c7fb39197a3a1989a63e32efba78d0faa4fef71e2f1b1a37caca31f"
def sha256C6ExactWinningAddressesJson : String :=
  "b2a27a6530ea64058471de837753322369fb72267188b83c636ae720d1bd8d46"
def sha256R2TerminalFloorAndFiberJson : String :=
  "ad90da8473e01139820fad1b3aa730ca0917c754de84895d4591337d626ddde0"

def sha256Tree3D4C9TerminalObstructionLean : String :=
  "b28bae9495260f2b28bf7ace2b4a9a30eaab104d1933a3c5f43a38dc5ea9901c"
def sha256Tree3D4R2CountableOldFactorLean : String :=
  "a72d5b3602caed425c28e540b391a3b40ab3a7f828bc4bfca51b45265ed797a7"
def sha256Tree3D4R2FullFactorCollisionLean : String :=
  "20d7345258fb2f814908b62ffea4c77dd63ac6e30b9160367a6b26991b5749d0"
def sha256Tree3D4C6TrialSmallLean : String :=
  "21ab90e499e1a5bc92c695b77b1289c916456190000459bf7522a32c41bf366a"
def sha256Tree3D4C6TrialEquivalenceLean : String :=
  "ff7b5cd7001d927ed5e005d3f8e5a623b82440245b7d4232650f6ede3c466b09"
def sha256Tree3D4C6TrialAddressedLean : String :=
  "6fea56be0a24d00eeebb31f1b969179266946b4792ecea7825c8fef95253227e"
def sha256Tree3D4C6AddressedImplicationLean : String :=
  "fb84600a9dd29e6ec8251573e534b7a638c34ad9ce1415caada16d3b07edcf71"
def sha256Tree3D4C6SelectedSeedTrialLean : String :=
  "5e93dcbbd1b92f06107ebb70bd2b48aaa51bbf3352b64db618a1d6bbe14741ff"
def sha256Tree3D4C6WinnerLineTableLean : String :=
  "e7652767fb0d38430772530e32c4415791c52e431de5b7e8a4d67ff58f6c33cb"
def sha256Tree3D4C6WinnerReplyReadLean : String :=
  "7bac646000c3e442bfccfab617ed1a047f8cb79f502871d5e82af4a77fd8e301"
def sha256Tree3D4C6WinnerAddressedWildLean : String :=
  "fef8f3385238df7d5f248fc2fef3e52fc8fe0eb54eb9f0b7a620fa20c5062cc7"
def sha256Tree3D4C6OriginalAddressedWildLean : String :=
  "50ccc37498e4db7d38755ed6c67ea94105290b9cb1128cb43dab3639c9ea0b28"

/-! ## Section 0: Compact Local `CertRW` Helpers -/

private def packOr2W {a b : NNFForm} {side : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hside : noShadowSeq side) (p : CertRW (a :: b :: side)) :
    CertRW (.or a b :: side) :=
  let hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let p1 : CertRW (.or a b :: b :: side) :=
    certOrIntroLeft a b ha hb (noShadowSeq_cons_of hb hside) p
  let p2 : CertRW (b :: .or a b :: side) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of hb (noShadowSeq_cons_of hOr hside)) p1
  let p3 : CertRW (.or a b :: .or a b :: side) :=
    certOrIntroRight a b ha hb (noShadowSeq_cons_of hOr hside) p2
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_self
    · exact ht) (noShadowSeq_cons_of hOr hside) p3

private def lit0 {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

private def lit1 {φ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ (noShadowSeq_cons_of rfl hside)))
    (certLitTaut (.eq s t) rfl)

private def lit2 {φ ψ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ :: ψ :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ (noShadowSeq_cons_of hψ (noShadowSeq_cons_of rfl hside))))
    (certLitTaut (.eq s t) rfl)

/-- Helper: given `a + S(w) = a` inside `ringCtx`, derive `CertRW side` via `rAddCancelL` + `certSuccNonZero`. -/
private def rContraAddSuccSelf {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a w : Term} (hw : maxVarTerm w < 20)
    (hEq : CertRW (.eq (.add a (.succ w)) a :: side)) : CertRW side :=
  let h0 : CertRW (.eq (.add a (.succ w)) (.add a .zero) :: side) :=
    rTrans hside hEq (rSymm hside (rAddZeroR hside a))
  let hCanc : CertRW (.eq (.succ w) .zero :: side) :=
    rAddCancelL hside hr (by simp [maxVarTerm]; exact hw) (by decide) h0
  let hNe : CertRW (.neq (.succ w) .zero :: side) := rLift rfl hside (certSuccNonZero w)
  certCut (.eq (.succ w) .zero) hside hCanc hNe

/-- Helper: close a 2-premise implication `∀ vs, notEq1(v13) ∨ notEq2(v14) ∨ concl` in `ringCtx`. -/
private def pack2AllImplies (vs : List Nat) (hnd : vs.Nodup)
    (a1 b1 a2 b2 : Term) (concl : NNFForm)
    (hConclNS : noShadowingNNF [] [] concl = true)
    (hAllNS : noShadowingNNF vs [] (.or (.all 13 (.neq a1 b1)) (.or (.all 14 (.neq a2 b2)) concl)) = true)
    (h14_1 : 14 ∉ freeVarsNNF (.neq a1 b1)) (h14_c : 14 ∉ freeVarsNNF concl)
    (h13_2 : 13 ∉ freeVarsNNF (.all 14 (.neq a2 b2))) (h13_c : 13 ∉ freeVarsNNF concl)
    (pBody : CertRW (.neq a2 b2 :: .neq a1 b1 :: concl :: ringCtx)) :
    CertRW (wrapAllVars vs (.or (.all 13 (.neq a1 b1)) (.or (.all 14 (.neq a2 b2)) concl)) :: ringCtx) :=
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of hConclNS noShadowSeq_ringCtx
  let s1 := .neq a1 b1 :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have h14_s1 : ∀ q ∈ s1, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · exact h14_1
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · exact h14_c
      · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (.all 14 (.neq a2 b2) :: s1) :=
    mkAllNum 14 (.neq a2 b2) 14 (freeForTermNNF_self 14 _) h14_s1
      (by simp [freeVarsNNF]) rfl hs1 (certCast (by rw [substNNF_self]) pBody)
  let pPack1 : CertRW (.or (.all 14 (.neq a2 b2)) concl :: .neq a1 b1 :: ringCtx) :=
    packOr2W rfl hConclNS (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3)))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hConclNS (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll14)
  let sMid := .or (.all 14 (.neq a2 b2)) concl :: ringCtx
  have hsMid : noShadowSeq sMid := noShadowSeq_cons_of (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx
  have h13_sMid : ∀ q ∈ sMid, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact h13_2 h1
      · exact h13_c h2
    · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (.all 13 (.neq a1 b1) :: sMid) :=
    mkAllNum 13 (.neq a1 b1) 13 (freeForTermNNF_self 13 _) h13_sMid
      (by simp [freeVarsNNF]) rfl hsMid
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid) pPack1))
  rWrapAllVars vs _ hnd hAllNS (packOr2W rfl (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx pAll13)

/-! ## Part 1: `96463d6e` C6 Complete & `±2`-Sound Addressed-Issuer Equivalence Laws -/

/-! ### 1A. `Tree3D4C6TrialSmall.implies` (`±2`-Soundness: `V ≤ S + 2*U → S < 4*U → V < 8*U`) -/

/-- Formula 1 (`Tree3D4C6TrialSmall.implies`, commit `96463d6e`):
    `∀ U S V, V ≤ S + 2 * U → S < 4 * U → V < 8 * U` (exact `8 * 2^k * 8^(m*d)`-cleared soundness). -/
def c6ImpliesSoundForm : NNFForm :=
  let U := Term.var 0; let S := Term.var 1; let V := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (notLeFormW 13 V (.add S (.mul (binTerm 2) U)))
      (.or (notLtFormW 14 S (.mul (binTerm 4) U))
        (ltFormW 15 V (.mul (binTerm 8) U))))

def certC6ImpliesSoundnessInRing : CertRW (c6ImpliesSoundForm :: ringCtx) :=
  let U := Term.var 0; let S := Term.var 1; let V := Term.var 2
  let concl := ltFormW 15 V (.mul (binTerm 8) U)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add V (.var 13)) (.add S (.mul (binTerm 2) U)) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add S (.succ (.var 14))) (.mul (binTerm 4) U) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add V (.var 13)) (.add S (.mul (binTerm 2) U)) :: s2) := lit1 rfl hs0
  let h2 : CertRW (.eq (.add S (.succ (.var 14))) (.mul (binTerm 4) U) :: s2) := lit0 hs1
  -- `(V + v13) + S(v14 + 2*U) = (S + 2*U) + (S(v14) + 2*U) = (S + S(v14)) + (2*U + 2*U) = 4*U + 4*U = 8*U`
  let w := Term.add (.var 13) (.add (.var 14) (.mul (binTerm 2) U))
  let hStep1 : CertRW (.eq (.add (.add S (.mul (binTerm 2) U)) (.add (.succ (.var 14)) (.mul (binTerm 2) U)))
                           (.mul (binTerm 8) U) :: s2) :=
    rTrans hs2
      (rAddFourMid hs2 hr2 S (.mul (binTerm 2) U) (.succ (.var 14)) (.mul (binTerm 2) U)
        (by decide) (by simp [U, maxVarTerm, maxVarTerm_binTerm]) (by decide))
      (rTrans hs2
        (rAddCong hs2 h2
          (rTrans hs2 (rSymm hs2 (rMulRDist hs2 hr2 (binTerm 2) (binTerm 2) U
              (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by decide)))
            (rMulCongL hs2 U (certBinAdd hs2 hr2 2 2))))
        (rTrans hs2 (rSymm hs2 (rMulRDist hs2 hr2 (binTerm 4) (binTerm 4) U
            (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by decide)))
          (rMulCongL hs2 U (certBinAdd hs2 hr2 4 4))))
  let hFinal : CertRW (.eq (.add V (.succ w)) (.mul (binTerm 8) U) :: s2) :=
    rTrans hs2
      (rAddCongR hs2 V
        (rTrans hs2 (rSymm hs2 (rAddSuccR hs2 (.var 13) (.add (.var 14) (.mul (binTerm 2) U))))
          (rAddCongR hs2 (.var 13) (rSymm hs2 (rAddSuccL hs2 hr2 (.var 14) (.mul (binTerm 2) U) (by decide))))))
      (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 V (.var 13) (.add (.succ (.var 14)) (.mul (binTerm 2) U))
          (by decide) (by decide)))
        (rTrans hs2 (rAddCongL hs2 (.add (.succ (.var 14)) (.mul (binTerm 2) U)) h1) hStep1))
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add V (.succ (.var 15))) (.mul (binTerm 8) U)) w rfl rfl hs2
      (certCast (by
        simp [V, U, substNNF, substTerm, w,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 8) by rw [termVars_binTerm]; simp)]) hFinal)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImplies [0, 1, 2] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, V, U, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, V, U, freeVarsNNF, termVars, termVars_binTerm])
    pBody

/-! ### 1B. `Tree3D4C6TrialSmall.sufficient` (`±2`-Completeness: `S ≤ V + 2*U → V < 2*U → S < 4*U`) -/

/-- Formula 2 (`Tree3D4C6TrialSmall.sufficient`, commit `96463d6e`):
    `∀ U S V, S ≤ V + 2 * U → V < 2 * U → S < 4 * U` (exact cleared `±2`-completeness). -/
def c6SufficientCompleteForm : NNFForm :=
  let U := Term.var 0; let S := Term.var 1; let V := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (notLeFormW 13 S (.add V (.mul (binTerm 2) U)))
      (.or (notLtFormW 14 V (.mul (binTerm 2) U))
        (ltFormW 15 S (.mul (binTerm 4) U))))

def certC6SufficientCompleteInRing : CertRW (c6SufficientCompleteForm :: ringCtx) :=
  let U := Term.var 0; let S := Term.var 1; let V := Term.var 2
  let concl := ltFormW 15 S (.mul (binTerm 4) U)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add S (.var 13)) (.add V (.mul (binTerm 2) U)) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add V (.succ (.var 14))) (.mul (binTerm 2) U) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add S (.var 13)) (.add V (.mul (binTerm 2) U)) :: s2) := lit1 rfl hs0
  let h2 : CertRW (.eq (.add V (.succ (.var 14))) (.mul (binTerm 2) U) :: s2) := lit0 hs1
  -- `S + S(v13 + v14) = (S + v13) + S(v14) = (V + 2*U) + S(v14) = (V + S(v14)) + 2*U = 2*U + 2*U = 4*U`
  let w := Term.add (.var 13) (.var 14)
  let hMid : CertRW (.eq (.add (.add V (.mul (binTerm 2) U)) (.succ (.var 14))) (.mul (binTerm 4) U) :: s2) :=
    rTrans hs2 (rAddAssoc hs2 hr2 V (.mul (binTerm 2) U) (.succ (.var 14))
        (by decide) (by simp [U, maxVarTerm, maxVarTerm_binTerm]))
      (rTrans hs2 (rAddCongR hs2 V (rAddComm hs2 hr2 (.mul (binTerm 2) U) (.succ (.var 14))
          (by simp [U, maxVarTerm, maxVarTerm_binTerm])))
        (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 V (.succ (.var 14)) (.mul (binTerm 2) U) (by decide) (by decide)))
          (rTrans hs2 (rAddCongL hs2 (.mul (binTerm 2) U) h2)
            (rTrans hs2 (rSymm hs2 (rMulRDist hs2 hr2 (binTerm 2) (binTerm 2) U
                (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by decide)))
              (rMulCongL hs2 U (certBinAdd hs2 hr2 2 2))))))
  let hFinal : CertRW (.eq (.add S (.succ w)) (.mul (binTerm 4) U) :: s2) :=
    rTrans hs2 (rAddCongR hs2 S (rSymm hs2 (rAddSuccR hs2 (.var 13) (.var 14))))
      (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 S (.var 13) (.succ (.var 14)) (by decide) (by decide)))
        (rTrans hs2 (rAddCongL hs2 (.succ (.var 14)) h1) hMid))
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add S (.succ (.var 15))) (.mul (binTerm 4) U)) w rfl rfl hs2
      (certCast (by
        simp [S, U, substNNF, substTerm, w,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 4) by rw [termVars_binTerm]; simp)]) hFinal)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImplies [0, 1, 2] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, S, U, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, S, U, freeVarsNNF, termVars, termVars_binTerm])
    pBody

/-! ### 1C. `Tree3D4C6TrialSmall.accepted` Scale Clearing (`0 < K → S < 4*U → (2*K)*S < (8*K)*U`) -/

/-- Formula 3 (`Tree3D4C6TrialSmall.accepted`, commit `96463d6e`):
    `∀ K S U, 0 < K → S < 4 * U → (2 * K) * S < (8 * K) * U`. -/
def c6ScaleClearAccForm : NNFForm :=
  let K := Term.var 0; let S := Term.var 1; let U := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (notLtFormW 13 .zero K)
      (.or (notLtFormW 14 S (.mul (binTerm 4) U))
        (ltFormW 15 (.mul (.mul (binTerm 2) K) S) (.mul (.mul (binTerm 8) K) U))))

def certC6ScaleClearAcceptanceInRing : CertRW (c6ScaleClearAccForm :: ringCtx) :=
  let K := Term.var 0; let S := Term.var 1; let U := Term.var 2
  let k2 := Term.mul (binTerm 2) K
  let concl := ltFormW 15 (.mul k2 S) (.mul (.mul (binTerm 8) K) U)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add .zero (.succ (.var 13))) K :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add S (.succ (.var 14))) (.mul (binTerm 4) U) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let hKpos : CertRW (.eq (.succ (.var 13)) K :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddZeroL hs2 hr2 (.succ (.var 13)))) (lit1 rfl hs0)
  let hSlt : CertRW (.eq (.add S (.succ (.var 14))) (.mul (binTerm 4) U) :: s2) := lit0 hs1
  -- `2 * K = 2 * S(v13) = 2 * v13 + 2 = S(2 * v13 + 1)`
  let k2Pred := Term.add (.mul (binTerm 2) (.var 13)) (binTerm 1)
  let hK2Succ : CertRW (.eq (.succ k2Pred) k2 :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddSuccR hs2 (.mul (binTerm 2) (.var 13)) (binTerm 1)))
      (rTrans hs2 (rAddCongR hs2 (.mul (binTerm 2) (.var 13)) (certBinSucc hs2 hr2 1))
        (rTrans hs2 (rSymm hs2 (rMulSuccR hs2 (binTerm 2) (.var 13))) (rMulCongR hs2 (binTerm 2) hKpos)))
  -- `k2 * S(v14) = k2 * v14 + k2 = S(k2 * v14 + k2Pred)`
  let w := Term.add (.mul k2 (.var 14)) k2Pred
  let hSuccW : CertRW (.eq (.succ w) (.mul k2 (.succ (.var 14))) :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddSuccR hs2 (.mul k2 (.var 14)) k2Pred))
      (rTrans hs2 (rAddCongR hs2 (.mul k2 (.var 14)) hK2Succ)
        (rSymm hs2 (rMulSuccR hs2 k2 (.var 14))))
  -- `(2*K) * (4*U) = (8*K) * U`
  let hRhs : CertRW (.eq (.mul k2 (.mul (binTerm 4) U)) (.mul (.mul (binTerm 8) K) U) :: s2) :=
    rTrans hs2 (rSymm hs2 (rMulAssoc hs2 hr2 k2 (binTerm 4) U
        (by simp [k2, K, maxVarTerm, maxVarTerm_binTerm]) (by rw [maxVarTerm_binTerm]; decide)))
      (rMulCongL hs2 U
        (rTrans hs2 (rMulComm hs2 hr2 k2 (binTerm 4) (by simp [k2, K, maxVarTerm, maxVarTerm_binTerm]))
          (rTrans hs2 (rSymm hs2 (rMulAssoc hs2 hr2 (binTerm 4) (binTerm 2) K
              (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide)))
            (rMulCongL hs2 K (certBinMul hs2 hr2 4 2)))))
  let hFinal : CertRW (.eq (.add (.mul k2 S) (.succ w)) (.mul (.mul (binTerm 8) K) U) :: s2) :=
    rTrans hs2 (rAddCongR hs2 (.mul k2 S) hSuccW)
      (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 k2 S (.succ (.var 14))
          (by simp [k2, K, maxVarTerm, maxVarTerm_binTerm]) (by decide)))
        (rTrans hs2 (rMulCongR hs2 k2 hSlt) hRhs))
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add (.mul k2 S) (.succ (.var 15))) (.mul (.mul (binTerm 8) K) U)) w rfl rfl hs2
      (certCast (by
        simp [k2, K, S, U, substNNF, substTerm, w,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 2) by rw [termVars_binTerm]; simp),
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 8) by rw [termVars_binTerm]; simp)]) hFinal)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImplies [0, 1, 2] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, k2, K, S, U, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, k2, K, S, U, freeVarsNNF, termVars, termVars_binTerm])
    pBody

/-! ## Part 2: `5f96bb0c` Two-Original-Column Bounded-Prefix PR Source Laws -/

/-! ### 2A. Two-Column Precision Scaling (`size p = 32 * 2^p → size^2 = 1024 * (2^p)^2`) -/

/-- Formula 4 (`Tree3D4C6WinnerReplyRead.size_value`, commit `5f96bb0c`):
    `∀ P, (32 * P) * (32 * P) = 1024 * (P * P)`. -/
def c6TwoColSizeSqForm : NNFForm :=
  let P := Term.var 0
  wrapAllVars [0] (.eq (.mul (.mul (binTerm 32) P) (.mul (binTerm 32) P)) (.mul (binTerm 1024) (.mul P P)))

def certC6TwoColSizeSqInRing : CertRW (c6TwoColSizeSqForm :: ringCtx) :=
  let P := Term.var 0; let c32 := binTerm 32
  let hRing := noShadowSeq_ringCtx; let hr := hasRing_self
  have h32 : maxVarTerm c32 < 20 := by rw [maxVarTerm_binTerm]; decide
  -- `(32 * P) * (32 * P) = 32 * (P * (32 * P)) = 32 * ((32 * P) * P) = 32 * (32 * (P * P)) = (32 * 32) * (P * P) = 1024 * (P * P)`
  let hEq : CertRW (.eq (.mul (.mul c32 P) (.mul c32 P)) (.mul (binTerm 1024) (.mul P P)) :: ringCtx) :=
    rTrans hRing (rMulAssoc hRing hr c32 P (.mul c32 P) h32 (by decide))
      (rTrans hRing (rMulCongR hRing c32
          (rTrans hRing (rMulComm hRing hr P (.mul c32 P) (by decide))
            (rMulAssoc hRing hr c32 P P h32 (by decide))))
        (rTrans hRing (rSymm hRing (rMulAssoc hRing hr c32 c32 (.mul P P) h32 h32))
          (rMulCongL hRing (.mul P P) (certBinMul hRing hr 32 32))))
  rWrapAllVars [0] _ (by decide) rfl hEq

/-! ### 2B. Two-Column Bounded-Prefix Deadline Monotonicity (`Tree3D4C6WinnerLineTable.prefix_exact`) -/

/-- Formula 5 (`Tree3D4C6WinnerLineTable.prefix_exact`, lines 14 & 26–32, commit `5f96bb0c`):
    `∀ k p0 p1 H, (k + 1) + p0 ≤ H → (k + 1) + p1 ≤ H → k ≤ H ∧ p0 < H ∧ p1 < H`. -/
def c6TwoColDeadlineMonoForm : NNFForm :=
  let k := Term.var 0; let p0 := Term.var 1; let p1 := Term.var 2; let H := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 13 (.add (.succ k) p0) H)
      (.or (notLeFormW 14 (.add (.succ k) p1) H)
        (.and (leFormW 15 k H) (.and (ltFormW 16 p0 H) (ltFormW 17 p1 H)))))

def certC6TwoColDeadlineMonoInRing : CertRW (c6TwoColDeadlineMonoForm :: ringCtx) :=
  let k := Term.var 0; let p0 := Term.var 1; let p1 := Term.var 2; let H := Term.var 3
  let cK := leFormW 15 k H
  let c0 := ltFormW 16 p0 H
  let c1 := ltFormW 17 p1 H
  let concl := NNFForm.and cK (.and c0 c1)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.add (.succ k) p0) (.var 13)) H :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.add (.succ k) p1) (.var 14)) H :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add (.add (.succ k) p0) (.var 13)) H :: s2) := lit1 rfl hs0
  let h2 : CertRW (.eq (.add (.add (.succ k) p1) (.var 14)) H :: s2) := lit0 hs1
  -- (1) `k + S(p0 + v13) = S(k + (p0 + v13)) = S(k) + (p0 + v13) = (S(k) + p0) + v13 = H`
  let wK := Term.succ (.add p0 (.var 13))
  let hK : CertRW (.eq (.add k wK) H :: s2) :=
    rTrans hs2 (rAddSuccR hs2 k (.add p0 (.var 13)))
      (rTrans hs2 (rSymm hs2 (rAddSuccL hs2 hr2 k (.add p0 (.var 13)) (by decide)))
        (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 (.succ k) p0 (.var 13) (by decide) (by decide))) h1))
  let pK : CertRW (cK :: s2) :=
    certExNumIntro 15 (.eq (.add k (.var 15)) H) wK rfl rfl hs2
      (certCast (by simp [k, H, substNNF, substTerm, wK]) hK)
  -- (2) `p0 + S(k + v13) = p0 + (S(k) + v13) = (p0 + S(k)) + v13 = (S(k) + p0) + v13 = H`
  let w0 := Term.add k (.var 13)
  let hP0 : CertRW (.eq (.add p0 (.succ w0)) H :: s2) :=
    rTrans hs2 (rAddCongR hs2 p0 (rSymm hs2 (rAddSuccL hs2 hr2 k (.var 13) (by decide))))
      (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 p0 (.succ k) (.var 13) (by decide) (by decide)))
        (rTrans hs2 (rAddCongL hs2 (.var 13) (rAddComm hs2 hr2 p0 (.succ k) (by decide))) h1))
  let pP0 : CertRW (c0 :: s2) :=
    certExNumIntro 16 (.eq (.add p0 (.succ (.var 16))) H) w0 rfl rfl hs2
      (certCast (by simp [p0, H, substNNF, substTerm, w0]) hP0)
  -- (3) `p1 + S(k + v14) = H` symmetrically
  let w1 := Term.add k (.var 14)
  let hP1 : CertRW (.eq (.add p1 (.succ w1)) H :: s2) :=
    rTrans hs2 (rAddCongR hs2 p1 (rSymm hs2 (rAddSuccL hs2 hr2 k (.var 14) (by decide))))
      (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 p1 (.succ k) (.var 14) (by decide) (by decide)))
        (rTrans hs2 (rAddCongL hs2 (.var 14) (rAddComm hs2 hr2 p1 (.succ k) (by decide))) h2))
  let pP1 : CertRW (c1 :: s2) :=
    certExNumIntro 17 (.eq (.add p1 (.succ (.var 17))) H) w1 rfl rfl hs2
      (certCast (by simp [p1, H, substNNF, substTerm, w1]) hP1)
  let pAll3 : CertRW (concl :: s2) := certAndIntro rfl rfl hs2 pK (certAndIntro rfl rfl hs2 pP0 pP1)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pAll3
  pack2AllImplies [0, 1, 2, 3] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, cK, c0, c1, k, p0, p1, H, freeVarsNNF, termVars])
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, cK, c0, c1, k, p0, p1, H, freeVarsNNF, termVars])
    pBody

/-! ### 2C. Two-Column Signed Quotient Bracket (`N = D*Q + R ∧ R < D → D*Q ≤ N ∧ N < D*(Q+1)`) -/

/-- Formula 6 (`Tree3D4C6WinnerLineTable.finiteOutput` / `Tree3D4C6WinnerReplyRead.finite_reply`):
    `∀ N D Q R, D * Q + R = N → R < D → D * Q ≤ N ∧ N < D * S(Q)`. -/
def c6SignedQuotBracketForm : NNFForm :=
  let N := Term.var 0; let D := Term.var 1; let Q := Term.var 2; let R := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.or (.neq (.add (.mul D Q) R) N)
      (.or (notLtFormW 14 R D)
        (.and (leFormW 15 (.mul D Q) N) (ltFormW 16 N (.mul D (.succ Q))))))

def certC6SignedQuotBracketInRing : CertRW (c6SignedQuotBracketForm :: ringCtx) :=
  let N := Term.var 0; let D := Term.var 1; let Q := Term.var 2; let R := Term.var 3
  let cL := leFormW 15 (.mul D Q) N
  let cR := ltFormW 16 N (.mul D (.succ Q))
  let concl := NNFForm.and cL cR
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.mul D Q) R) N :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add R (.succ (.var 14))) D :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let hEq : CertRW (.eq (.add (.mul D Q) R) N :: s2) := lit1 rfl hs0
  let hRem : CertRW (.eq (.add R (.succ (.var 14))) D :: s2) := lit0 hs1
  -- (1) `D * Q + R = N` witnesses `D * Q ≤ N`
  let pL : CertRW (cL :: s2) :=
    certExNumIntro 15 (.eq (.add (.mul D Q) (.var 15)) N) R rfl rfl hs2
      (certCast (by simp [D, Q, N, R, substNNF, substTerm]) hEq)
  -- (2) `N + S(v14) = (D * Q + R) + S(v14) = D * Q + (R + S(v14)) = D * Q + D = D * S(Q)`
  let hLt : CertRW (.eq (.add N (.succ (.var 14))) (.mul D (.succ Q)) :: s2) :=
    rTrans hs2 (rAddCongL hs2 (.succ (.var 14)) (rSymm hs2 hEq))
      (rTrans hs2 (rAddAssoc hs2 hr2 (.mul D Q) R (.succ (.var 14)) (by decide) (by decide))
        (rTrans hs2 (rAddCongR hs2 (.mul D Q) hRem) (rSymm hs2 (rMulSuccR hs2 D Q))))
  let pR : CertRW (cR :: s2) :=
    certExNumIntro 16 (.eq (.add N (.succ (.var 16))) (.mul D (.succ Q))) (.var 14) rfl rfl hs2
      (certCast (by simp [N, D, Q, substNNF, substTerm]) hLt)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 (certAndIntro rfl rfl hs2 pL pR)
  have h14_s1 : ∀ q ∈ s1, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [D, Q, R, N, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · simp [concl, cL, cR, D, Q, N, freeVarsNNF, termVars]
      · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (notLtFormW 14 R D :: s1) :=
    mkAllNum 14 (.neq (.add R (.succ (.var 14))) D) 14 (freeForTermNNF_self 14 _) h14_s1
      (by simp [freeVarsNNF]) rfl hs1 (certCast (by rw [substNNF_self]) pBody)
  let pPack1 : CertRW (.or (notLtFormW 14 R D) concl :: .neq (.add (.mul D Q) R) N :: ringCtx) :=
    packOr2W rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3)))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll14)
  rWrapAllVars [0, 1, 2, 3] _ (by decide) rfl
    (packOr2W rfl rfl noShadowSeq_ringCtx
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pPack1))

/-! ### 2D. `±1` + `±1` -> `±2` Tolerance Composition (`A ≤ B + D → B ≤ C + D → A ≤ C + 2 * D`) -/

/-- Formula 7 (exact `±1 + ±1 ≤ ±2` tolerance split backing `output_close` / `Tree3D4C6TrialAddressed.sound`):
    `∀ A B C D, A ≤ B + D → B ≤ C + D → A ≤ C + 2 * D`. -/
def c6TwoColTolSplitForm : NNFForm :=
  let A := Term.var 0; let B := Term.var 1; let C := Term.var 2; let D := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 13 A (.add B D))
      (.or (notLeFormW 14 B (.add C D))
        (leFormW 15 A (.add C (.mul (binTerm 2) D)))))

def certC6TwoColTolSplitInRing : CertRW (c6TwoColTolSplitForm :: ringCtx) :=
  let A := Term.var 0; let B := Term.var 1; let C := Term.var 2; let D := Term.var 3
  let concl := leFormW 15 A (.add C (.mul (binTerm 2) D))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add A (.var 13)) (.add B D) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add B (.var 14)) (.add C D) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add A (.var 13)) (.add B D) :: s2) := lit1 rfl hs0
  let h2 : CertRW (.eq (.add B (.var 14)) (.add C D) :: s2) := lit0 hs1
  -- `A + (v13 + v14) = (A + v13) + v14 = (B + D) + v14 = (B + v14) + D = (C + D) + D = C + (D + D) = C + 2*D`
  let w := Term.add (.var 13) (.var 14)
  let h2D : CertRW (.eq (.add D D) (.mul (binTerm 2) D) :: s2) :=
    rTrans hs2 (rAddCong hs2 (rSymm hs2 (rMulOneL hs2 hr2 D)) (rSymm hs2 (rMulOneL hs2 hr2 D)))
      (rTrans hs2 (rSymm hs2 (rMulRDist hs2 hr2 (binTerm 1) (binTerm 1) D
          (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by decide)))
        (rMulCongL hs2 D (certBinAdd hs2 hr2 1 1)))
  let hEq : CertRW (.eq (.add A w) (.add C (.mul (binTerm 2) D)) :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 A (.var 13) (.var 14) (by decide) (by decide)))
      (rTrans hs2 (rAddCongL hs2 (.var 14) h1)
        (rTrans hs2 (rAddAssoc hs2 hr2 B D (.var 14) (by decide) (by decide))
          (rTrans hs2 (rAddCongR hs2 B (rAddComm hs2 hr2 D (.var 14) (by decide)))
            (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 B (.var 14) D (by decide) (by decide)))
              (rTrans hs2 (rAddCongL hs2 D h2)
                (rTrans hs2 (rAddAssoc hs2 hr2 C D D (by decide) (by decide))
                  (rAddCongR hs2 C h2D)))))))
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add A (.var 15)) (.add C (.mul (binTerm 2) D))) w rfl rfl hs2
      (certCast (by
        simp [A, C, D, substNNF, substTerm, w,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 2) by rw [termVars_binTerm]; simp)]) hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImplies [0, 1, 2, 3] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, A, C, D, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, A, C, D, freeVarsNNF, termVars, termVars_binTerm])
    pBody

/-! ## Part 3: `a889fab7` C9 Terminal Interval Contradiction & Factor Boundary Laws -/

/-! ### 3A. `Tree3D4C9TerminalObstruction.no_floor` (`D < e*B → (4*e)*M < D → ¬(B ≤ M)`) -/

/-- Formula 8 (`Tree3D4C9TerminalObstruction.no_floor`, lines 21–35, commit `a889fab7`):
    `∀ D e B M, D < e * B → (4 * e) * M < D → ¬(B ≤ M)`.
    In NNF: `notLt D (e * B) ∨ notLt ((4 * e) * M) D ∨ notLe B M`. -/
def c9TerminalFloorContraForm : NNFForm :=
  let D := Term.var 0; let e := Term.var 1; let B := Term.var 2; let M := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.or (notLtFormW 13 D (.mul e B))
      (.or (notLtFormW 14 (.mul (.mul (binTerm 4) e) M) D)
        (notLeFormW 15 B M)))

def certC9TerminalFloorContraInRing : CertRW (c9TerminalFloorContraForm :: ringCtx) :=
  let D := Term.var 0; let e := Term.var 1; let B := Term.var 2; let M := Term.var 3
  let e4 := Term.mul (binTerm 4) e
  let concl := notLeFormW 15 B M
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add D (.succ (.var 13))) (.mul e B) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.mul e4 M) (.succ (.var 14))) D :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := .neq (.add B (.var 15)) M :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let h1 : CertRW (.eq (.add D (.succ (.var 13))) (.mul e B) :: s3) := lit2 rfl rfl hs0
  let h2 : CertRW (.eq (.add (.mul e4 M) (.succ (.var 14))) D :: s3) := lit1 rfl hs1
  let h3 : CertRW (.eq (.add B (.var 15)) M :: s3) := lit0 hs2
  -- `e*B + (3*e)*B = (4*e)*B`
  let h4e : CertRW (.eq (.add e (.mul (binTerm 3) e)) e4 :: s3) :=
    rTrans hs3 (rAddCongL hs3 (.mul (binTerm 3) e) (rSymm hs3 (rMulOneL hs3 hr3 e)))
      (rTrans hs3 (rSymm hs3 (rMulRDist hs3 hr3 (binTerm 1) (binTerm 3) e
          (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by decide)))
        (rMulCongL hs3 e (certBinAdd hs3 hr3 1 3)))
  let h4eB : CertRW (.eq (.add (.mul e B) (.mul (.mul (binTerm 3) e) B)) (.mul e4 B) :: s3) :=
    rTrans hs3 (rSymm hs3 (rMulRDist hs3 hr3 e (.mul (binTerm 3) e) B
        (by decide) (by simp [e, maxVarTerm, maxVarTerm_binTerm]) (by decide)))
      (rMulCongL hs3 B h4e)
  -- `D + (S(v13) + ((3*e)*B + e4*v15)) = e4 * M`
  let wMid := Term.add (.mul (.mul (binTerm 3) e) B) (.mul e4 (.var 15))
  let hDtoM : CertRW (.eq (.add D (.add (.succ (.var 13)) wMid)) (.mul e4 M) :: s3) :=
    rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 D (.succ (.var 13)) wMid (by decide) (by decide)))
      (rTrans hs3 (rAddCongL hs3 wMid h1)
        (rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 (.mul e B) (.mul (.mul (binTerm 3) e) B) (.mul e4 (.var 15))
            (by decide) (by simp [e, B, maxVarTerm, maxVarTerm_binTerm])))
          (rTrans hs3 (rAddCongL hs3 (.mul e4 (.var 15)) h4eB)
            (rTrans hs3 (rSymm hs3 (rMulLDist hs3 hr3 e4 B (.var 15)
                (by simp [e4, e, maxVarTerm, maxVarTerm_binTerm]) (by decide)))
              (rMulCongR hs3 e4 h3)))))
  -- `D + S((S(v13) + wMid) + v14) = (D + (S(v13) + wMid)) + S(v14) = e4 * M + S(v14) = D`!
  let wTot := Term.add (.add (.succ (.var 13)) wMid) (.var 14)
  let hLoop : CertRW (.eq (.add D (.succ wTot)) D :: s3) :=
    rTrans hs3 (rAddCongR hs3 D (rSymm hs3 (rAddSuccR hs3 (.add (.succ (.var 13)) wMid) (.var 14))))
      (rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 D (.add (.succ (.var 13)) wMid) (.succ (.var 14))
          (by decide) (by simp [wMid, e4, e, B, maxVarTerm, maxVarTerm_binTerm])))
        (rTrans hs3 (rAddCongL hs3 (.succ (.var 14)) hDtoM) h2))
  let pContra : CertRW s3 :=
    rContraAddSuccSelf hs3 hr3 (by simp [wTot, wMid, e4, e, B, maxVarTerm, maxVarTerm_binTerm]) hLoop
  have h15_s2 : ∀ q ∈ s2, 15 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [e4, e, M, D, freeVarsNNF, termVars, termVars_binTerm]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [D, e, B, freeVarsNNF, termVars]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · simp [concl, B, M, freeVarsNNF, termVars]
        · exact ringCtx_freeVars_nil q ht 15
  let pAll15 : CertRW (concl :: s2) :=
    mkAllNum 15 (.neq (.add B (.var 15)) M) 15 (freeForTermNNF_self 15 _) h15_s2
      (by simp [freeVarsNNF]) rfl hs2 (certCast (by rw [substNNF_self]) pContra)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pAll15
  pack2AllImplies [0, 1, 2, 3] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, B, M, freeVarsNNF, termVars])
    (by simp [freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, B, M, freeVarsNNF, termVars])
    pBody

/-! ### 3B. `Tree3D4C9TerminalObstruction.no_floor` Radius Clear (`D < M*R → M*X < D → ¬(R ≤ X)`) -/

/-- Formula 9 (`Tree3D4C9TerminalObstruction.no_floor`, lines 16–20 & 35, commit `a889fab7`):
    `∀ D M R X, D < M * R → M * X < D → ¬(R ≤ X)` (exact cleared `1/r < M ∧ x < 1/M → x < r` obstruction). -/
def c9ReciprocalRadiusForm : NNFForm :=
  let D := Term.var 0; let M := Term.var 1; let R := Term.var 2; let X := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.or (notLtFormW 13 D (.mul M R))
      (.or (notLtFormW 14 (.mul M X) D)
        (notLeFormW 15 R X)))

def certC9ReciprocalRadiusInRing : CertRW (c9ReciprocalRadiusForm :: ringCtx) :=
  let D := Term.var 0; let M := Term.var 1; let R := Term.var 2; let X := Term.var 3
  let concl := notLeFormW 15 R X
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add D (.succ (.var 13))) (.mul M R) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.mul M X) (.succ (.var 14))) D :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := .neq (.add R (.var 15)) X :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let h1 : CertRW (.eq (.add D (.succ (.var 13))) (.mul M R) :: s3) := lit2 rfl rfl hs0
  let h2 : CertRW (.eq (.add (.mul M X) (.succ (.var 14))) D :: s3) := lit1 rfl hs1
  let h3 : CertRW (.eq (.add R (.var 15)) X :: s3) := lit0 hs2
  -- `D + (S(v13) + M*v15) = M * R + M * v15 = M * (R + v15) = M * X`
  let wMid := Term.add (.succ (.var 13)) (.mul M (.var 15))
  let hDtoX : CertRW (.eq (.add D wMid) (.mul M X) :: s3) :=
    rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 D (.succ (.var 13)) (.mul M (.var 15)) (by decide) (by decide)))
      (rTrans hs3 (rAddCongL hs3 (.mul M (.var 15)) h1)
        (rTrans hs3 (rSymm hs3 (rMulLDist hs3 hr3 M R (.var 15) (by decide) (by decide)))
          (rMulCongR hs3 M h3)))
  let wTot := Term.add wMid (.var 14)
  let hLoop : CertRW (.eq (.add D (.succ wTot)) D :: s3) :=
    rTrans hs3 (rAddCongR hs3 D (rSymm hs3 (rAddSuccR hs3 wMid (.var 14))))
      (rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 D wMid (.succ (.var 14)) (by decide) (by decide)))
        (rTrans hs3 (rAddCongL hs3 (.succ (.var 14)) hDtoX) h2))
  let pContra : CertRW s3 := rContraAddSuccSelf hs3 hr3 (by simp [wTot, wMid, M, maxVarTerm]) hLoop
  have h15_s2 : ∀ q ∈ s2, 15 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [M, X, D, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [D, M, R, freeVarsNNF, termVars]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · simp [concl, R, X, freeVarsNNF, termVars]
        · exact ringCtx_freeVars_nil q ht 15
  let pAll15 : CertRW (concl :: s2) :=
    mkAllNum 15 (.neq (.add R (.var 15)) X) 15 (freeForTermNNF_self 15 _) h15_s2
      (by simp [freeVarsNNF]) rfl hs2 (certCast (by rw [substNNF_self]) pContra)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pAll15
  pack2AllImplies [0, 1, 2, 3] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, R, X, freeVarsNNF, termVars])
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, R, X, freeVarsNNF, termVars])
    pBody

/-! ### 3C. Countable-vs-Identity Factor Boundary Separation (`0 < D → m = 0 → ¬(D ≤ m)`) -/

/-- Formula 10 (`Tree3D4R2CountableOldFactor.wild` mass `0` vs `Tree3D4R2FullFactorCollision.full` mass `1`):
    `∀ D m, 0 < D → m = 0 → ¬(D ≤ m)` (exact separation between countable-factor ordinary-free law
    and identity-factor full collision at any positive normalization `D > 0`). -/
def r2CountableVsIdentitySepForm : NNFForm :=
  let D := Term.var 0; let m := Term.var 1
  wrapAllVars [0, 1]
    (.or (notLtFormW 13 .zero D)
      (.or (.neq m .zero)
        (notLeFormW 15 D m)))

def certR2CountableVsIdentitySepInRing : CertRW (r2CountableVsIdentitySepForm :: ringCtx) :=
  let D := Term.var 0; let m := Term.var 1
  let concl := notLeFormW 15 D m
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add .zero (.succ (.var 13))) D :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq m .zero :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := .neq (.add D (.var 15)) m :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let hDpos : CertRW (.eq (.succ (.var 13)) D :: s3) :=
    rTrans hs3 (rSymm hs3 (rAddZeroL hs3 hr3 (.succ (.var 13)))) (lit2 rfl rfl hs0)
  let hM0 : CertRW (.eq m .zero :: s3) := lit1 rfl hs1
  let hLe : CertRW (.eq (.add D (.var 15)) m :: s3) := lit0 hs2
  -- `S(v13 + v15) = S(v13) + v15 = D + v15 = m = 0`, contradicting `certSuccNonZero`!
  let hZero : CertRW (.eq (.succ (.add (.var 13) (.var 15))) .zero :: s3) :=
    rTrans hs3 (rSymm hs3 (rAddSuccL hs3 hr3 (.var 13) (.var 15) (by decide)))
      (rTrans hs3 (rAddCongL hs3 (.var 15) hDpos) (rTrans hs3 hLe hM0))
  let pContra : CertRW s3 :=
    certCut (.eq (.succ (.add (.var 13) (.var 15))) .zero) hs3 hZero
      (rLift rfl hs3 (certSuccNonZero (.add (.var 13) (.var 15))))
  have h15_s2 : ∀ q ∈ s2, 15 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [m, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [D, freeVarsNNF, termVars]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · simp [concl, D, m, freeVarsNNF, termVars]
        · exact ringCtx_freeVars_nil q ht 15
  let pAll15 : CertRW (concl :: s2) :=
    mkAllNum 15 (.neq (.add D (.var 15)) m) 15 (freeForTermNNF_self 15 _) h15_s2
      (by simp [freeVarsNNF]) rfl hs2 (certCast (by rw [substNNF_self]) pContra)
  let pPack1 : CertRW (.or (.neq m .zero) concl :: .neq (.add .zero (.succ (.var 13))) D :: ringCtx) :=
    packOr2W rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht4)))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll15)
  let sMid := .or (.neq m .zero) concl :: ringCtx
  have hsMid : noShadowSeq sMid := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have h13_sMid : ∀ q ∈ sMid, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [m, concl, D, freeVarsNNF, termVars]
    · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (notLtFormW 13 .zero D :: sMid) :=
    mkAllNum 13 (.neq (.add .zero (.succ (.var 13))) D) 13 (freeForTermNNF_self 13 _) h13_sMid
      (by simp [freeVarsNNF]) rfl hsMid
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid) pPack1))
  rWrapAllVars [0, 1] _ (by decide) rfl (packOr2W rfl rfl noShadowSeq_ringCtx pAll13)

/-! ## Part 4: Master Conjoined Certificate `certR2C6ExactWinningAddressesFull`,
    Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction -/

def r2C6ExactWinningAddressesFullForm : NNFForm :=
  .and c6ImpliesSoundForm
    (.and c6SufficientCompleteForm
      (.and c6ScaleClearAccForm
        (.and c6TwoColSizeSqForm
          (.and c6TwoColDeadlineMonoForm
            (.and c6SignedQuotBracketForm
              (.and c6TwoColTolSplitForm
                (.and c9TerminalFloorContraForm
                  (.and c9ReciprocalRadiusForm
                    r2CountableVsIdentitySepForm))))))))

private theorem noShadow_and_w {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true) :
    noShadowingNNF [] [] (.and a b) = true := by
  simp [noShadowingNNF, ha, hb]

theorem r2C6ExactWinningAddressesFullForm_noShadowing :
    noShadowingNNF [] [] r2C6ExactWinningAddressesFullForm = true :=
  noShadow_and_w rfl (noShadow_and_w rfl (noShadow_and_w rfl (noShadow_and_w rfl
    (noShadow_and_w rfl (noShadow_and_w rfl (noShadow_and_w rfl (noShadow_and_w rfl
      (noShadow_and_w rfl rfl))))))))

/-- Conjoined 10-law C6/C9 certificate inside `ringCtx`. -/
def certR2C6ExactWinningAddressesFullInRing : CertRW (r2C6ExactWinningAddressesFullForm :: ringCtx) :=
  have h9 : noShadowingNNF [] [] (.and c9ReciprocalRadiusForm r2CountableVsIdentitySepForm) = true :=
    noShadow_and_w rfl rfl
  have h8 := noShadow_and_w (a := c9TerminalFloorContraForm) rfl h9
  have h7 := noShadow_and_w (a := c6TwoColTolSplitForm) rfl h8
  have h6 := noShadow_and_w (a := c6SignedQuotBracketForm) rfl h7
  have h5 := noShadow_and_w (a := c6TwoColDeadlineMonoForm) rfl h6
  have h4 := noShadow_and_w (a := c6TwoColSizeSqForm) rfl h5
  have h3 := noShadow_and_w (a := c6ScaleClearAccForm) rfl h4
  have h2 := noShadow_and_w (a := c6SufficientCompleteForm) rfl h3
  let hRing := noShadowSeq_ringCtx
  certAndIntro rfl h2 hRing certC6ImpliesSoundnessInRing
    (certAndIntro rfl h3 hRing certC6SufficientCompleteInRing
      (certAndIntro rfl h4 hRing certC6ScaleClearAcceptanceInRing
        (certAndIntro rfl h5 hRing certC6TwoColSizeSqInRing
          (certAndIntro rfl h6 hRing certC6TwoColDeadlineMonoInRing
            (certAndIntro rfl h7 hRing certC6SignedQuotBracketInRing
              (certAndIntro rfl h8 hRing certC6TwoColTolSplitInRing
                (certAndIntro rfl h9 hRing certC9TerminalFloorContraInRing
                  (certAndIntro rfl rfl hRing certC9ReciprocalRadiusInRing
                    certR2CountableVsIdentitySepInRing))))))))

/-- Master closed `CertRW` discharging `ringCtx` ONCE for all 10 C6/C9 laws! -/
def certR2C6ExactWinningAddressesFull : CertRW [r2C6ExactWinningAddressesFullForm] :=
  certDischargeRingCtx r2C6ExactWinningAddressesFullForm_noShadowing certR2C6ExactWinningAddressesFullInRing

theorem certR2C6ExactWinningAddressesFull_checkDomain :
    checkDomain certR2C6ExactWinningAddressesFull.1 :=
  certR2C6ExactWinningAddressesFull.2

private theorem foldl_add_shift_w : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_w xs (acc + x), foldl_add_shift_w xs x]; omega

private theorem seqWidth_cons_le_w (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_w]; omega

private theorem nnfLen_and_w (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl
private theorem nnfLen_and_right_w (a b : NNFForm) : nnfLen b ≤ nnfLen (.and a b) := by
  rw [nnfLen_and_w]; omega

private theorem certAndIntro_ring_step_w {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hpb : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 14000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 40000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le_w (.and a b) ringCtx
  omega

private theorem combine10_rwLen {dis full a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 fLen : Nat}
    (hDis : dis < full + 22 * fLen + 2 ^ 23)
    (hIn : full ≤ a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + (a9 + a10 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000)
    (hF : fLen < 14000) :
    dis < a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + 2 ^ 24 := by omega

theorem certR2C6ExactWinningAddressesFull_rwLen_decomp :
    rwLen certR2C6ExactWinningAddressesFull.1 <
      rwLen certC6ImpliesSoundnessInRing.1 +
      rwLen certC6SufficientCompleteInRing.1 +
      rwLen certC6ScaleClearAcceptanceInRing.1 +
      rwLen certC6TwoColSizeSqInRing.1 +
      rwLen certC6TwoColDeadlineMonoInRing.1 +
      rwLen certC6SignedQuotBracketInRing.1 +
      rwLen certC6TwoColTolSplitInRing.1 +
      rwLen certC9TerminalFloorContraInRing.1 +
      rwLen certC9ReciprocalRadiusInRing.1 +
      rwLen certR2CountableVsIdentitySepInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen c6ImpliesSoundForm < 500 := by decide
  have hf2 : nnfLen c6SufficientCompleteForm < 500 := by decide
  have hf3 : nnfLen c6ScaleClearAccForm < 500 := by decide
  have hf4 : nnfLen c6TwoColSizeSqForm < 500 := by decide
  have hf5 : nnfLen c6TwoColDeadlineMonoForm < 1000 := by decide
  have hf6 : nnfLen c6SignedQuotBracketForm < 1000 := by decide
  have hf7 : nnfLen c6TwoColTolSplitForm < 500 := by decide
  have hf8 : nnfLen c9TerminalFloorContraForm < 500 := by decide
  have hf9 : nnfLen c9ReciprocalRadiusForm < 500 := by decide
  have hf10 : nnfLen r2CountableVsIdentitySepForm < 500 := by decide
  have hF0 : nnfLen r2C6ExactWinningAddressesFullForm < 14000 := by
    simp only [r2C6ExactWinningAddressesFullForm, nnfLen_and_w]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right_w _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right_w _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right_w _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right_w _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right_w _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right_w _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right_w _ _) hF6
  have hF8 := Nat.lt_of_le_of_lt (nnfLen_and_right_w _ _) hF7
  have hIn : rwLen certR2C6ExactWinningAddressesFullInRing.1 ≤
      rwLen certC6ImpliesSoundnessInRing.1 +
      (rwLen certC6SufficientCompleteInRing.1 +
       (rwLen certC6ScaleClearAcceptanceInRing.1 +
        (rwLen certC6TwoColSizeSqInRing.1 +
         (rwLen certC6TwoColDeadlineMonoInRing.1 +
          (rwLen certC6SignedQuotBracketInRing.1 +
           (rwLen certC6TwoColTolSplitInRing.1 +
            (rwLen certC9TerminalFloorContraInRing.1 +
             (rwLen certC9ReciprocalRadiusInRing.1 +
              rwLen certR2CountableVsIdentitySepInRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certR2C6ExactWinningAddressesFullInRing; dsimp only
    exact certAndIntro_ring_step_w _ _ certC6ImpliesSoundnessInRing _
      (certAndIntro_ring_step_w _ _ certC6SufficientCompleteInRing _
        (certAndIntro_ring_step_w _ _ certC6ScaleClearAcceptanceInRing _
          (certAndIntro_ring_step_w _ _ certC6TwoColSizeSqInRing _
            (certAndIntro_ring_step_w _ _ certC6TwoColDeadlineMonoInRing _
              (certAndIntro_ring_step_w _ _ certC6SignedQuotBracketInRing _
                (certAndIntro_ring_step_w _ _ certC6TwoColTolSplitInRing _
                  (certAndIntro_ring_step_w _ _ certC9TerminalFloorContraInRing _
                    (certAndIntro_ring_step_w _ _ certC9ReciprocalRadiusInRing certR2CountableVsIdentitySepInRing
                      (Nat.le_refl _) hF8 hW)
                    hF7 hW) hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine10_rwLen
    (certDischargeRingCtx_rwLen_le r2C6ExactWinningAddressesFullForm_noShadowing certR2C6ExactWinningAddressesFullInRing)
    hIn hF0

theorem pow2_26_lt_tower5 : 2 ^ 26 < ProtocolC.ReceiptComposition.tower 5 :=
  pow2_lt_tower5 (by decide)

theorem certR2C6ExactWinningAddressesFull_sound (env : Env) :
    holdsNNF env r2C6ExactWinningAddressesFullForm := by
  have h := rwProof_sound_sequent certR2C6ExactWinningAddressesFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_ite_w (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct extraction of all 10 standard `Nat` C6/C9 theorems from `certR2C6ExactWinningAddressesFull`. -/
theorem certR2C6ExactWinningAddressesFull_extract_nat (env : Env) :
    (∀ U S V : Nat, V ≤ S + 2 * U → S < 4 * U → V < 8 * U) ∧
    (∀ U S V : Nat, S ≤ V + 2 * U → V < 2 * U → S < 4 * U) ∧
    (∀ K S U : Nat, 0 < K → S < 4 * U → (2 * K) * S < (8 * K) * U) ∧
    (∀ P : Nat, (32 * P) * (32 * P) = 1024 * (P * P)) ∧
    (∀ k p0 p1 H : Nat, (k + 1) + p0 ≤ H → (k + 1) + p1 ≤ H → k ≤ H ∧ p0 < H ∧ p1 < H) ∧
    (∀ N D Q R : Nat, D * Q + R = N → R < D → D * Q ≤ N ∧ N < D * (Q + 1)) ∧
    (∀ A B C D : Nat, A ≤ B + D → B ≤ C + D → A ≤ C + 2 * D) ∧
    (∀ D e B M : Nat, D < e * B → (4 * e) * M < D → ¬(B ≤ M)) ∧
    (∀ D M R X : Nat, D < M * R → M * X < D → ¬(R ≤ X)) ∧
    (∀ D m : Nat, 0 < D → m = 0 → ¬(D ≤ m)) := by
  have h := certR2C6ExactWinningAddressesFull_sound env
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U S V hle hlt
    have h1' := h1 U S V
    simp only [wrapAllVars, notLeFormW, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_w, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h1'
    rcases h1' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (S + 2 * U - V) (Nat.add_sub_of_le hle))
    · exact False.elim (hno2 (4 * U - S - 1) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro U S V hle hlt
    have h2' := h2 U S V
    simp only [wrapAllVars, notLeFormW, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_w, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    rcases h2' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (V + 2 * U - S) (Nat.add_sub_of_le hle))
    · exact False.elim (hno2 (2 * U - V - 1) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro K S U hpos hlt
    have h3' := h3 K S U
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_w, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h3'
    rcases h3' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (K - 1) (by omega))
    · exact False.elim (hno2 (4 * U - S - 1) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro P
    have h4' := h4 P
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_w, Nat.reduceBEq, ↓reduceIte] at h4'
    exact h4'
  · intro k p0 p1 H hle0 hle1
    have h5' := h5 k p0 p1 H
    simp only [wrapAllVars, notLeFormW, leFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_w, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hno0 | hno1 | ⟨⟨wK, hwK⟩, ⟨w0, hw0⟩, ⟨w1, hw1⟩⟩
    · exact False.elim (hno0 (H - (k + 1 + p0)) (by omega))
    · exact False.elim (hno1 (H - (k + 1 + p1)) (by omega))
    · exact ⟨hwK ▸ Nat.le_add_right _ wK,
             hw0 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w0),
             hw1 ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w1)⟩
  · intro N D Q R heq hlt
    have h6' := h6 N D Q R
    simp only [wrapAllVars, notLtFormW, leFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_w, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h6'
    rcases h6' with hne | hno | ⟨⟨wL, hwL⟩, ⟨wR, hwR⟩⟩
    · exact False.elim (hne heq)
    · exact False.elim (hno (D - R - 1) (by omega))
    · exact ⟨hwL ▸ Nat.le_add_right _ wL, hwR ▸ Nat.lt_add_of_pos_right (Nat.succ_pos wR)⟩
  · intro A B C D hle1 hle2
    have h7' := h7 A B C D
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_w, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (B + D - A) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (C + D - B) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.le_add_right _ w
  · intro D e B M hlt1 hlt2 hle
    have h8' := h8 D e B M
    simp only [wrapAllVars, notLtFormW, notLeFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_w, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h8'
    rcases h8' with hno1 | hno2 | hno3
    · exact False.elim (hno1 (e * B - D - 1) (by omega))
    · exact False.elim (hno2 (D - 4 * e * M - 1) (by omega))
    · exact False.elim (hno3 (M - B) (Nat.add_sub_of_le hle))
  · intro D M R X hlt1 hlt2 hle
    have h9' := h9 D M R X
    simp only [wrapAllVars, notLtFormW, notLeFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_w, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hno1 | hno2 | hno3
    · exact False.elim (hno1 (M * R - D - 1) (by omega))
    · exact False.elim (hno2 (D - M * X - 1) (by omega))
    · exact False.elim (hno3 (X - R) (Nat.add_sub_of_le hle))
  · intro D m hpos hm0 hle
    have h10' := h10 D m
    simp only [wrapAllVars, notLtFormW, notLeFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_w, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h10'
    rcases h10' with hno1 | hne | hno2
    · exact False.elim (hno1 (D - 1) (by omega))
    · exact False.elim (hne hm0)
    · exact False.elim (hno2 (m - D) (Nat.add_sub_of_le hle))

/-! ## Part 5: Explicit `19:46Z` Honesty Boundary — Constructed Two-Column Section ≠ Historical Unary `h` Truth Set -/

/-- Explicit honesty boundary preserving Astra's `19:46Z` separation
    (`tree3-d4-c6-exact-winning-addresses.json:20`, `tree3-d4-c6-winning-replies.md:7`,
    `tree3-d4-r2-terminal-floor-and-fiber.json:27`):
    `source W h e stage` is constructed from two dyadic columns `(2*z, 2*z+1)` of the
    winning bit stream `W` at address coordinates `(h, e, stage)`. Identifying that
    constructed two-column section with an already prescribed historical unary `h` truth
    register remains an explicit separate obligation (`registerIdentificationLink`), and
    the original compact successor's special fiber argument across all stages remains
    explicitly open (`compactSuccessorSpecialFiber`). -/
structure C6TwoColumnVsHistoricalBoundary : Type where
  /-- Constructed two-column PR section `source W h e stage` (`Tree3D4C6WinnerReplyRead.source`). -/
  constructedTwoColumnSection : Prop
  /-- Already prescribed historical unary `h` truth register at `(h, e, stage)`. -/
  historicalUnaryTruthSet : Prop
  /-- **OPEN SEPARATE OBLIGATION (`19:46Z` honesty boundary):**
      identification `constructedTwoColumnSection ↔ historicalUnaryTruthSet`. -/
  registerIdentificationLink : constructedTwoColumnSection → historicalUnaryTruthSet
  /-- **OPEN ANALYTIC OBLIGATION (`a889fab7`):**
      original compact successor special-fiber argument across all stages. -/
  compactSuccessorSpecialFiber : Prop

/-- Conditional consumer summary combining the unconditionally kernel-verified 10-law C6/C9
    `CertRW` certificate `certR2C6ExactWinningAddressesFull` with the explicit `19:46Z`
    constructed-section vs. historical-unary-truth-set honesty boundary. -/
theorem c6_c9_exact_winning_addresses_conditional (env : Env)
    (B : C6TwoColumnVsHistoricalBoundary) :
    holdsNNF env r2C6ExactWinningAddressesFullForm ∧
    checkDomain certR2C6ExactWinningAddressesFull.1 ∧
    noShadowingNNF [] [] r2C6ExactWinningAddressesFullForm = true ∧
    (∀ D e bFloor mVal : Nat, D < e * bFloor → (4 * e) * mVal < D → bFloor ≤ mVal → False) ∧
    (B.constructedTwoColumnSection → B.compactSuccessorSpecialFiber →
      B.historicalUnaryTruthSet ∧ B.compactSuccessorSpecialFiber) := by
  have hExt := certR2C6ExactWinningAddressesFull_extract_nat env
  exact ⟨certR2C6ExactWinningAddressesFull_sound env,
         certR2C6ExactWinningAddressesFull_checkDomain,
         r2C6ExactWinningAddressesFullForm_noShadowing,
         hExt.2.2.2.2.2.2.2.1,
         fun hSec hFib => ⟨B.registerIdentificationLink hSec, hFib⟩⟩

end ProtocolC.CompiledR2C6ExactWinningAddressesRW
