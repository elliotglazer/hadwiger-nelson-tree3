/-
  Protocol C — R2 Seed-Frame-Group Budget, Multi-Frame Cut Composition & 64-Port Sub-Tower-5 Ledger:
  Literal, `checkDomain`-Certified `TargetCalculus.RWProof` Constructions with
  Proved Explicit Concrete `rwLen` Upper Bounds (Zero Proxy Gap, Pure `Init` + `ProtocolC.*`):

  Compiles the subtraction-free Peano Arithmetic 3-part cut-budget, sequential 2-cut bridge,
  binary power-doubling, and strict budget-exhaustion laws backing commit `b3d7ff44`'s newly
  kernel-checked literal Lean `RWProof` ports (`SeedFrameGroupPaid < 2^195` &
  `SeedThreeFrameBridge < 2^182`) AND the `64`-port certified registry (`55` sub-`2^164` ports
  `< 2^164`, all `57` non-overlapping numeric ports `< 2^195 < tower 5 < tower 1000`) into ONE
  single closed, zero-shadowing `CertRW` / `RWProof` term (`certR2SeedFrameGroupBudgetFull`)
  sharing `D4AndE11BudgetInequalitiesRW.ringCtx` (discharged ONCE at the top, `rwLen < 2^24 < tower 5`):

    1. `seedFrame3PartAddBudgetForm` (`SeedFrameGroupPaid.json`: `adapter + source + cut ≤ cap`):
         `∀ a s c cA cS cC cap, a ≤ cA → s ≤ cS → c ≤ cC → (cA + cS) + cC ≤ cap → (a + s) + c ≤ cap`
    2. `seedThreeFrameTwoCutChainForm` (`SeedThreeFrameBridge.json`: sequential `first_fee`/`second_fee` cut chain):
         `∀ b0 b1 b2 u1 u2 cap, b0 + u1 ≤ b1 → b1 + u2 ≤ b2 → b2 ≤ cap → (b0 + u1) + u2 ≤ cap`
    3. `registry64Sub195MergeForm` (`55` sub-`2^164` ports + `SeedFrameGroupPaid` + `SeedThreeFrameBridge` merge):
         `∀ S55 fg br C164 C195, S55 ≤ C164 → (C164 + fg) + br ≤ C195 → (S55 + fg) + br ≤ C195`
    4. `strictCapPreservationLeftForm` (monotonic strict upper cap `< 2^195`):
         `∀ x y B, x ≤ y → y < B → x < B`
    5. `strictAddMarginTransferForm` (adding a bounded module preserves strict `< 2^195` ceiling):
         `∀ total modLen rsv cap, total ≤ rsv → rsv + modLen < cap → total + modLen < cap`
    6. `budgetDoublingStepForm` (binary power-doubling step `a < B ∧ b ≤ B → a + b < 2 * B`):
         `∀ a b B, a < B → b ≤ B → a + b < 2 * B`
    7. `multiFrameCutOverheadScaleForm` (linear cut-overhead scaling across `k` frames):
         `∀ k c d, c ≤ d → k * c ≤ k * d`
    8. `budgetExhaustionContraForm` (strict cap vs lower-bound contradiction `L < B → ¬(B ≤ L)`):
         `∀ L B, L < B → ¬(B ≤ L)`

  Cost & Scope Honesty:
  - `SeedThreeFrameBridge.json`'s `projected_total_if_frames_are_paid`
    (`conditional_on_24682_line_kernel_replay = true`) is recorded separately as conditional and is
    NOT counted in the certified `64`-port ledger.
  - Pure Lean 4 (`Init` + `ProtocolC.*` ONLY — ZERO Mathlib, 100% kernel-checked, standard Lean
    axioms only, 100% computable).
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

namespace ProtocolC.CompiledR2SeedFrameGroupBudgetRW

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

/-! ## Part 1: Pinned `b3d7ff44` & `caac4acb` Receipt Digests and Exact Sub-`tower 5` Ledger -/

/-- Pinned SHA-256 of `SeedFrameGroupPaid.json` (`b3d7ff44`, `checked_domain = true`, `< 2^195`). -/
def sha256_seedFrameGroupPaidReceipt : String :=
  "3ee322efc23198fa2a1998af5a6081d724c3578bca4ed03fa0032f5375ff0033"

/-- Pinned SHA-256 of `SeedThreeFrameBridge.json` (`b3d7ff44`, `domain = true`, bridge `< 2^182`). -/
def sha256_seedThreeFrameBridgeReceipt : String :=
  "2fe5745c7d55e19dc38ed8acaf214d340ce66b135c3cacb241e51ec932546e4b"

/-- Pinned SHA-256 of `tree3-stage1-independent-retest-c406de11.json` (`caac4acb`, `54/54` tests = `6 + 29 + 19`). -/
def sha256_stage1RetestC406de11Receipt : String :=
  "b03dfcf24655c21ff44fa2b570758664b29d368c1068937a3cf0989bbef7532a"

/-- Exact `b3d7ff44` `SeedFrameGroupPaid` components (`checked_domain = true`). -/
def seedFrameGroup_adapter_upper : Nat :=
  33721901547955224866977224371581609178325084328485406113792
def seedFrameGroup_source_upper : Nat :=
  203535671251809425116388285005772151611902419363367716982
def seedFrameGroup_cut_cost : Nat :=
  28042318423150745159084832
def seedFrameGroup_rwLen_upper : Nat :=
  33925437219207034292093612656587409372255409898593932915606

/-- Exact `b3d7ff44` `SeedThreeFrameBridge` input-independent bridge bound (`domain = true`). -/
def seedThreeFrameBridge_rwLen_upper : Nat :=
  5622301203161988711330750426721697376311572211218972672
def seedThreeFrameBridge_first_fee : Nat :=
  112025802925488234043705472
def seedThreeFrameBridge_second_fee : Nat :=
  28006450731252311683100192

/-- Conditional projection in `SeedThreeFrameBridge.json` (`conditional_on_24682_line_kernel_replay = true`).
    Kept STRICTLY SEPARATE from the certified `64`-port ledger! -/
def conditional_threeFrameProjectedTotal : Nat :=
  33983101281955296634839774469081587515997387589962884498768
def conditional_threeFrameProjectedTotal_isConditional : Bool := true

/-- Exact `64`-port certified literal Lean `RWProof` non-overlapping numeric sums (Phase 31 ledger):
    - `55` sub-`2^164` non-overlapping ports sum `< 2^164`.
    - All `57` non-overlapping numeric ports (adding `SeedFrameGroupPaid` + `SeedThreeFrameBridge`)
      sum `< 2^195 < tower 5 < tower 1000`. -/
def nonOverlapping55Sub164Sum : Nat :=
  15803501320168455825211613642391571555104281191987
def nonOverlapping57AllNumericSum : Nat :=
  33931059536213697600973399232225744712023293025909433080265

/-- Exact kernel-checked `b3d7ff44` & `64`-port numeric ledger identities (all `< 2^195 < tower 5 < tower 1000`). -/
theorem seedFrameGroup_and_64port_ledger_exact :
    seedFrameGroup_adapter_upper + seedFrameGroup_source_upper + seedFrameGroup_cut_cost =
      seedFrameGroup_rwLen_upper ∧
    seedFrameGroup_rwLen_upper < 2 ^ 195 ∧
    seedThreeFrameBridge_rwLen_upper < 2 ^ 182 ∧
    nonOverlapping55Sub164Sum < 2 ^ 164 ∧
    nonOverlapping55Sub164Sum + seedFrameGroup_rwLen_upper + seedThreeFrameBridge_rwLen_upper =
      nonOverlapping57AllNumericSum ∧
    nonOverlapping57AllNumericSum + 2 ^ 24 < 2 ^ 195 := by
  decide

theorem nonOverlapping57_plus_module_lt_tower_5 :
    nonOverlapping57AllNumericSum + 2 ^ 24 < tower 5 :=
  lt_tower_5_of_lt_pow2 seedFrameGroup_and_64port_ledger_exact.2.2.2.2.2 (by decide)

theorem nonOverlapping57_plus_module_lt_tower_1000 :
    nonOverlapping57AllNumericSum + 2 ^ 24 < tower 1000 :=
  Nat.lt_trans nonOverlapping57_plus_module_lt_tower_5
    (tower_strictMono (by decide : 5 < 1000))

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

private abbrev t2 : Term := .succ (.succ .zero)

private def bTwoMulEqAdd {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (x : Term) (hx : maxVarTerm x < 20) :
    RWB (.eq (.mul t2 x) (.add x x) :: side) :=
  bTrans hside (bMulComm hside hr t2 x (by decide))
    (bTrans hside (bMulSuccR hside x (.succ .zero))
      (bAddCongL hside x (bMulOneR hside hr x hx)))

/-! ## Part 3: Pillar 1 — `SeedFrameGroupPaid` 3-Part Budget & `SeedThreeFrameBridge` 2-Cut Chain -/

/-! ### Theorem 1: 3-Part Cut-Budget Monotonicity (`(a + s) + c ≤ cap`) -/

/-- `∀ a s c cA cS cC cap, a ≤ cA → s ≤ cS → c ≤ cC → (cA + cS) + cC ≤ cap → (a + s) + c ≤ cap`. -/
def seedFrame3PartAddBudgetForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6
    (.or (notLeFormW 10 (.var 0) (.var 3))
      (.or (notLeFormW 11 (.var 1) (.var 4))
        (.or (notLeFormW 12 (.var 2) (.var 5))
          (.or (notLeFormW 13 (.add (.add (.var 3) (.var 4)) (.var 5)) (.var 6))
               (leFormW 14 (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 6))))))))))))

def bSeedFrame3PartAddBudgetInRing : RWB (seedFrame3PartAddBudgetForm :: ringCtx) :=
  let a : Term := .var 0; let s : Term := .var 1; let c : Term := .var 2
  let cA : Term := .var 3; let cS : Term := .var 4; let cC : Term := .var 5; let cap : Term := .var 6
  let u0 : Term := .var 10; let u1 : Term := .var 11; let u2 : Term := .var 12; let u3 : Term := .var 13
  let h0 : NNFForm := .neq (.add a u0) cA
  let h1 : NNFForm := .neq (.add s u1) cS
  let h2 : NNFForm := .neq (.add c u2) cC
  let h3 : NNFForm := .neq (.add (.add (.add cA cS) cC) u3) cap
  let side : List NNFForm := h3 :: h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl
      (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let wit : Term := .add (.add (.add u0 u1) u2) u3
  let pH0 : RWB (.eq (.add a u0) cA :: side) := bLitHyp3 rfl rfl rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add s u1) cS :: side) :=
    bLitHyp2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pH2 : RWB (.eq (.add c u2) cC :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pH3 : RWB (.eq (.add (.add (.add cA cS) cC) u3) cap :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  let pS1 := bSymm hside (bAddAssoc hside hr (.add (.add a s) c) (.add (.add u0 u1) u2) u3 (by decide) (by decide))
  let pS2 := bAddCongL hside u3 (bAddFourMid hside hr (.add a s) c (.add u0 u1) u2 (by decide) (by decide) (by decide))
  let pS3 := bAddCongL hside u3 (bAddCongL hside (.add c u2) (bAddFourMid hside hr a s u0 u1 (by decide) (by decide) (by decide)))
  let pS4 := bAddCongL hside u3 (bAddCongL hside (.add c u2) (bAddCongL hside (.add s u1) pH0))
  let pS5 := bAddCongL hside u3 (bAddCongL hside (.add c u2) (bAddCongR hside cA pH1))
  let pS6 := bAddCongL hside u3 (bAddCongR hside (.add cA cS) pH2)
  let pEq := bTrans hside pS1 (bTrans hside pS2 (bTrans hside pS3
    (bTrans hside pS4 (bTrans hside pS5 (bTrans hside pS6 pH3)))))
  let pSub : RWB (substNNF 14 wit (.eq (.add (.add (.add a s) c) (.var 14)) cap) :: side) :=
    bCast (by simp [substNNF, substTerm, a, s, c, cap, wit, u0, u1, u2, u3]) pEq
  let gGoal := leFormW 14 (.add (.add a s) c) cap
  let pEx := bExNum 14 (.eq (.add (.add (.add a s) c) (.var 14)) cap) wit rfl rfl hside pSub
  let s13 := gGoal :: h2 :: h1 :: h0 :: ringCtx
  have hs13 : noShadowSeq s13 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  let pAll13 : RWB (notLeFormW 13 (.add (.add cA cS) cC) cap :: s13) :=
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
  let g13 := NNFForm.or (notLeFormW 13 (.add (.add cA cS) cC) cap) gGoal
  let pOr13 := bPackOr2 rfl rfl
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pAll13
  let s12 := g13 :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 c cC :: s12) :=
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
  let g12 := NNFForm.or (notLeFormW 12 c cC) g13
  let pOr12 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  let s11 := g12 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 s cS :: s11) :=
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
  let g11 := NNFForm.or (notLeFormW 11 s cS) g12
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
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

/-! ### Theorem 2: `SeedThreeFrameBridge` 2-Cut Sequential Chain (`(b0 + u1) + u2 ≤ cap`) -/

/-- `∀ b0 b1 b2 u1 u2 cap, b0 + u1 ≤ b1 → b1 + u2 ≤ b2 → b2 ≤ cap → (b0 + u1) + u2 ≤ cap`. -/
def seedThreeFrameTwoCutChainForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5
    (.or (notLeFormW 10 (.add (.var 0) (.var 3)) (.var 1))
      (.or (notLeFormW 11 (.add (.var 1) (.var 4)) (.var 2))
        (.or (notLeFormW 12 (.var 2) (.var 5))
             (leFormW 13 (.add (.add (.var 0) (.var 3)) (.var 4)) (.var 5))))))))))

def bSeedThreeFrameTwoCutChainInRing : RWB (seedThreeFrameTwoCutChainForm :: ringCtx) :=
  let b0 : Term := .var 0; let b1 : Term := .var 1; let b2 : Term := .var 2
  let u1 : Term := .var 3; let u2 : Term := .var 4; let cap : Term := .var 5
  let w0 : Term := .var 10; let w1 : Term := .var 11; let w2 : Term := .var 12
  let h0 : NNFForm := .neq (.add (.add b0 u1) w0) b1
  let h1 : NNFForm := .neq (.add (.add b1 u2) w1) b2
  let h2 : NNFForm := .neq (.add b2 w2) cap
  let side : List NNFForm := h2 :: h1 :: h0 :: ringCtx
  have hside : noShadowSeq side :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have hr : HasRing side := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let wit : Term := .add (.add w0 w1) w2
  let pH0 : RWB (.eq (.add (.add b0 u1) w0) b1 :: side) := bLitHyp2 rfl rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add (.add b1 u2) w1) b2 :: side) :=
    bLitHyp1 rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pH2 : RWB (.eq (.add b2 w2) cap :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pS1 := bSymm hside (bAddAssoc hside hr (.add (.add b0 u1) u2) (.add w0 w1) w2 (by decide) (by decide))
  let pS2 := bAddCongL hside w2 (bSymm hside (bAddAssoc hside hr (.add (.add b0 u1) u2) w0 w1 (by decide) (by decide)))
  let pS3 := bAddCongL hside w2 (bAddCongL hside w1
    (bTrans hside (bAddAssoc hside hr (.add b0 u1) u2 w0 (by decide) (by decide))
      (bTrans hside (bAddCongR hside (.add b0 u1) (bAddComm hside hr u2 w0 (by decide)))
        (bSymm hside (bAddAssoc hside hr (.add b0 u1) w0 u2 (by decide) (by decide))))))
  let pS4 := bAddCongL hside w2 (bAddCongL hside w1 (bAddCongL hside u2 pH0))
  let pS5 := bAddCongL hside w2 pH1
  let pEq := bTrans hside pS1 (bTrans hside pS2 (bTrans hside pS3 (bTrans hside pS4 (bTrans hside pS5 pH2))))
  let pSub : RWB (substNNF 13 wit (.eq (.add (.add (.add b0 u1) u2) (.var 13)) cap) :: side) :=
    bCast (by simp [substNNF, substTerm, b0, u1, u2, cap, wit, w0, w1, w2]) pEq
  let gGoal := leFormW 13 (.add (.add b0 u1) u2) cap
  let pEx := bExNum 13 (.eq (.add (.add (.add b0 u1) u2) (.var 13)) cap) wit rfl rfl hside pSub
  let s12 := gGoal :: h1 :: h0 :: ringCtx
  have hs12 : noShadowSeq s12 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  let pAll12 : RWB (notLeFormW 12 b2 cap :: s12) :=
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
  let g12 := NNFForm.or (notLeFormW 12 b2 cap) gGoal
  let pOr12 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll12
  let s11 := g12 :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 (.add b1 u2) b2 :: s11) :=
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
  let g11 := NNFForm.or (notLeFormW 11 (.add b1 u2) b2) g12
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 (.add b0 u1) b1 :: s10) :=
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
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl
    (bAllRing 4 rfl (bAllRing 5 rfl pBody)))))

/-! ## Part 4: Pillar 2 — 64-Port Sub-`2^195` Merge, Strict Cap Preservation & Margin Transfer -/

/-! ### Theorem 3: 64-Port Sub-`2^195` Ledger Merge (`(S55 + fg) + br ≤ C195`) -/

/-- `∀ S55 fg br C164 C195, S55 ≤ C164 → (C164 + fg) + br ≤ C195 → (S55 + fg) + br ≤ C195`. -/
def registry64Sub195MergeForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3 (.all 4
    (.or (notLeFormW 10 (.var 0) (.var 3))
      (.or (notLeFormW 11 (.add (.add (.var 3) (.var 1)) (.var 2)) (.var 4))
           (leFormW 12 (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 4))))))))

def bRegistry64Sub195MergeInRing : RWB (registry64Sub195MergeForm :: ringCtx) :=
  let s55 : Term := .var 0; let fg : Term := .var 1; let br : Term := .var 2
  let c164 : Term := .var 3; let c195 : Term := .var 4
  let u0 : Term := .var 10; let u1 : Term := .var 11
  let h0 : NNFForm := .neq (.add s55 u0) c164
  let h1 : NNFForm := .neq (.add (.add (.add c164 fg) br) u1) c195
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let wit : Term := .add u0 u1
  let pH0 : RWB (.eq (.add s55 u0) c164 :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add (.add (.add c164 fg) br) u1) c195 :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pS1 := bSymm hside (bAddAssoc hside hr (.add (.add s55 fg) br) u0 u1 (by decide) (by decide))
  let pS2 := bAddCongL hside u1
    (bTrans hside (bAddAssoc hside hr (.add s55 fg) br u0 (by decide) (by decide))
      (bTrans hside (bAddCongR hside (.add s55 fg) (bAddComm hside hr br u0 (by decide)))
        (bSymm hside (bAddAssoc hside hr (.add s55 fg) u0 br (by decide) (by decide)))))
  let pS3 := bAddCongL hside u1 (bAddCongL hside br
    (bTrans hside (bAddAssoc hside hr s55 fg u0 (by decide) (by decide))
      (bTrans hside (bAddCongR hside s55 (bAddComm hside hr fg u0 (by decide)))
        (bSymm hside (bAddAssoc hside hr s55 u0 fg (by decide) (by decide))))))
  let pS4 := bAddCongL hside u1 (bAddCongL hside br (bAddCongL hside fg pH0))
  let pEq := bTrans hside pS1 (bTrans hside pS2 (bTrans hside pS3 (bTrans hside pS4 pH1)))
  let pSub : RWB (substNNF 12 wit (.eq (.add (.add (.add s55 fg) br) (.var 12)) c195) :: side) :=
    bCast (by simp [substNNF, substTerm, s55, fg, br, c195, wit, u0, u1]) pEq
  let gGoal := leFormW 12 (.add (.add s55 fg) br) c195
  let pEx := bExNum 12 (.eq (.add (.add (.add s55 fg) br) (.var 12)) c195) wit rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 (.add (.add c164 fg) br) c195 :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let g11 := NNFForm.or (notLeFormW 11 (.add (.add c164 fg) br) c195) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 s55 c164 :: s10) :=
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
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl (bAllRing 3 rfl (bAllRing 4 rfl pBody))))

/-! ### Theorem 4: Strict Cap Preservation (`x ≤ y → y < B → x < B`) -/

/-- `∀ x y B, x ≤ y → y < B → x < B`. -/
def strictCapPreservationLeftForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.var 0) (.var 1))
      (.or (notLtFormW 11 (.var 1) (.var 2))
           (ltFormW 12 (.var 0) (.var 2))))))

def bStrictCapPreservationLeftInRing : RWB (strictCapPreservationLeftForm :: ringCtx) :=
  let x : Term := .var 0; let y : Term := .var 1; let B : Term := .var 2
  let u0 : Term := .var 10; let u1 : Term := .var 11
  let h0 : NNFForm := .neq (.add x u0) y
  let h1 : NNFForm := .neq (.add y (.succ u1)) B
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let wit : Term := .add u0 u1
  let pH0 : RWB (.eq (.add x u0) y :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add y (.succ u1)) B :: side) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  -- `x + S(u0 + u1) = x + (u0 + S(u1)) = (x + u0) + S(u1) = y + S(u1) = B`
  let pS1 := bAddCongR hside x (bSymm hside (bAddSuccR hside u0 u1))
  let pS2 := bSymm hside (bAddAssoc hside hr x u0 (.succ u1) (by decide) (by decide))
  let pS3 := bAddCongL hside (.succ u1) pH0
  let pEq := bTrans hside pS1 (bTrans hside pS2 (bTrans hside pS3 pH1))
  let pSub : RWB (substNNF 12 wit (.eq (.add x (.succ (.var 12))) B) :: side) :=
    bCast (by simp [substNNF, substTerm, x, B, wit, u0, u1]) pEq
  let gGoal := ltFormW 12 x B
  let pEx := bExNum 12 (.eq (.add x (.succ (.var 12))) B) wit rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLtFormW 11 y B :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let g11 := NNFForm.or (notLtFormW 11 y B) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 x y :: s10) :=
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
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

/-! ### Theorem 5: Strict Additive Margin Transfer (`total ≤ rsv → rsv + modLen < cap → total + modLen < cap`) -/

/-- `∀ total modLen rsv cap, total ≤ rsv → rsv + modLen < cap → total + modLen < cap`. -/
def strictAddMarginTransferForm : NNFForm :=
  .all 0 (.all 1 (.all 2 (.all 3
    (.or (notLeFormW 10 (.var 0) (.var 2))
      (.or (notLtFormW 11 (.add (.var 2) (.var 1)) (.var 3))
           (ltFormW 12 (.add (.var 0) (.var 1)) (.var 3)))))))

def bStrictAddMarginTransferInRing : RWB (strictAddMarginTransferForm :: ringCtx) :=
  let tot : Term := .var 0; let mL : Term := .var 1; let rsv : Term := .var 2; let cap : Term := .var 3
  let u0 : Term := .var 10; let u1 : Term := .var 11
  let h0 : NNFForm := .neq (.add tot u0) rsv
  let h1 : NNFForm := .neq (.add (.add rsv mL) (.succ u1)) cap
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let wit : Term := .add u0 u1
  let pH0 : RWB (.eq (.add tot u0) rsv :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add (.add rsv mL) (.succ u1)) cap :: side) :=
    bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  -- `(tot + mL) + S(u0 + u1) = (tot + mL) + (u0 + S(u1)) = ((tot + u0) + mL) + S(u1) = (rsv + mL) + S(u1) = cap`
  let pS1 := bAddCongR hside (.add tot mL) (bSymm hside (bAddSuccR hside u0 u1))
  let pS2 := bSymm hside (bAddAssoc hside hr (.add tot mL) u0 (.succ u1) (by decide) (by decide))
  let pS3 := bAddCongL hside (.succ u1)
    (bTrans hside (bAddAssoc hside hr tot mL u0 (by decide) (by decide))
      (bTrans hside (bAddCongR hside tot (bAddComm hside hr mL u0 (by decide)))
        (bSymm hside (bAddAssoc hside hr tot u0 mL (by decide) (by decide)))))
  let pS4 := bAddCongL hside (.succ u1) (bAddCongL hside mL pH0)
  let pEq := bTrans hside pS1 (bTrans hside pS2 (bTrans hside pS3 (bTrans hside pS4 pH1)))
  let pSub : RWB (substNNF 12 wit (.eq (.add (.add tot mL) (.succ (.var 12))) cap) :: side) :=
    bCast (by simp [substNNF, substTerm, tot, mL, cap, wit, u0, u1]) pEq
  let gGoal := ltFormW 12 (.add tot mL) cap
  let pEx := bExNum 12 (.eq (.add (.add tot mL) (.succ (.var 12))) cap) wit rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLtFormW 11 (.add rsv mL) cap :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let g11 := NNFForm.or (notLtFormW 11 (.add rsv mL) cap) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 tot rsv :: s10) :=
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

/-! ## Part 5: Pillar 3 — Binary Power Doubling, Multi-Frame Scaling & Budget Contradiction -/

/-! ### Theorem 6: Binary Power-Doubling Step (`a < B → b ≤ B → a + b < 2 * B`) -/

/-- `∀ a b B, a < B → b ≤ B → a + b < 2 * B`. -/
def budgetDoublingStepForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLtFormW 10 (.var 0) (.var 2))
      (.or (notLeFormW 11 (.var 1) (.var 2))
           (ltFormW 12 (.add (.var 0) (.var 1)) (.mul t2 (.var 2)))))))

def bBudgetDoublingStepInRing : RWB (budgetDoublingStepForm :: ringCtx) :=
  let a : Term := .var 0; let b : Term := .var 1; let B : Term := .var 2
  let u0 : Term := .var 10; let u1 : Term := .var 11
  let h0 : NNFForm := .neq (.add a (.succ u0)) B
  let h1 : NNFForm := .neq (.add b u1) B
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let wit : Term := .add u1 u0
  let pH0 : RWB (.eq (.add a (.succ u0)) B :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add b u1) B :: side) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  -- `(a + b) + S(u1 + u0) = (a + b) + (u1 + S(u0)) = (a + b) + (S(u0) + u1)`
  -- `= (a + S(u0)) + (b + u1) = B + B = 2 * B`
  let pS1 := bAddCongR hside (.add a b)
    (bTrans hside (bSymm hside (bAddSuccR hside u1 u0)) (bAddComm hside hr u1 (.succ u0) (by decide)))
  let pS2 := bAddFourMid hside hr a b (.succ u0) u1 (by decide) (by decide) (by decide)
  let pS3 := bAddCongL hside (.add b u1) pH0
  let pS4 := bAddCongR hside B pH1
  let pS5 := bSymm hside (bTwoMulEqAdd hside hr B (by decide))
  let pEq := bTrans hside pS1 (bTrans hside pS2 (bTrans hside pS3 (bTrans hside pS4 pS5)))
  let pSub : RWB (substNNF 12 wit (.eq (.add (.add a b) (.succ (.var 12))) (.mul t2 B)) :: side) :=
    bCast (by simp [substNNF, substTerm, a, b, B, wit, u0, u1]) pEq
  let gGoal := ltFormW 12 (.add a b) (.mul t2 B)
  let pEx := bExNum 12 (.eq (.add (.add a b) (.succ (.var 12))) (.mul t2 B)) wit rfl rfl hside pSub
  let s11 := gGoal :: h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let pAll11 : RWB (notLeFormW 11 b B :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | rfl | hrc
        · exact not_mem_fv_ltW (by decide) (by decide) (by decide)
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pEx))
  let g11 := NNFForm.or (notLeFormW 11 b B) gGoal
  let pOr11 := bPackOr2 rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll11
  let s10 := g11 :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLtFormW 10 a B :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · simp only [g11, freeVarsNNF, List.mem_append]
          rintro (ha | hb)
          · exact not_mem_fv_notLeW (by decide) (by decide) (by decide) ha
          · exact not_mem_fv_ltW (by decide) (by decide) (by decide) hb
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pOr11))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

/-! ### Theorem 7: Linear Multi-Frame Cut-Overhead Scaling (`c ≤ d → k * c ≤ k * d`) -/

/-- `∀ k c d, c ≤ d → k * c ≤ k * d`. -/
def multiFrameCutOverheadScaleForm : NNFForm :=
  .all 0 (.all 1 (.all 2
    (.or (notLeFormW 10 (.var 1) (.var 2))
         (leFormW 11 (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))))

def bMultiFrameCutOverheadScaleInRing : RWB (multiFrameCutOverheadScaleForm :: ringCtx) :=
  let k : Term := .var 0; let c : Term := .var 1; let d : Term := .var 2; let u : Term := .var 10
  let h0 : NNFForm := .neq (.add c u) d
  let side : List NNFForm := h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr : HasRing side := hasRing_cons hasRing_self
  let wit : Term := .mul k u
  let pH0 : RWB (.eq (.add c u) d :: side) := bLitHyp0 noShadowSeq_ringCtx
  let pEq := bTrans hside (bSymm hside (bMulLDist hside hr k c u (by decide) (by decide)))
    (bMulCongR hside k pH0)
  let pSub : RWB (substNNF 11 wit (.eq (.add (.mul k c) (.var 11)) (.mul k d)) :: side) :=
    bCast (by simp [substNNF, substTerm, k, c, d, wit, u]) pEq
  let gGoal := leFormW 11 (.mul k c) (.mul k d)
  let pEx := bExNum 11 (.eq (.add (.mul k c) (.var 11)) (.mul k d)) wit rfl rfl hside pSub
  let s10 := gGoal :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLeFormW 10 c d :: s10) :=
    bAllNum 10 h0 10 (freeForTermNNF_self 10 h0)
      (fun q hq => by
        simp only [s10, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_fv_leW (by decide) (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 10)
      (by simp [h0, freeVarsNNF]) rfl hs10
      (bCast (by rw [substNNF_self]) (bSwap2 rfl rfl noShadowSeq_ringCtx pEx))
  let pBody := bPackOr2 rfl rfl noShadowSeq_ringCtx pAll10
  bAllRing 0 rfl (bAllRing 1 rfl (bAllRing 2 rfl pBody))

/-! ### Theorem 8: Budget Exhaustion Contradiction (`L < B → ¬(B ≤ L)`) -/

/-- `∀ L B, L < B → ¬(B ≤ L)`. -/
def budgetExhaustionContraForm : NNFForm :=
  .all 0 (.all 1
    (.or (notLtFormW 10 (.var 0) (.var 1))
         (notLeFormW 11 (.var 1) (.var 0))))

def bBudgetExhaustionContraInRing : RWB (budgetExhaustionContraForm :: ringCtx) :=
  let L : Term := .var 0; let B : Term := .var 1; let u0 : Term := .var 10; let u1 : Term := .var 11
  let h0 : NNFForm := .neq (.add L (.succ u0)) B
  let h1 : NNFForm := .neq (.add B u1) L
  let side : List NNFForm := h1 :: h0 :: ringCtx
  have hside : noShadowSeq side := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have hr : HasRing side := hasRing_cons (hasRing_cons hasRing_self)
  let pH0 : RWB (.eq (.add L (.succ u0)) B :: side) := bLitHyp1 rfl noShadowSeq_ringCtx
  let pH1 : RWB (.eq (.add B u1) L :: side) := bLitHyp0 (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  -- `L + S(u1 + u0) = L + (u1 + S(u0)) = L + (S(u0) + u1) = (L + S(u0)) + u1 = B + u1 = L = L + 0`
  let pEq := bTrans hside
    (bAddCongR hside L (bTrans hside (bSymm hside (bAddSuccR hside u1 u0)) (bAddComm hside hr u1 (.succ u0) (by decide))))
    (bTrans hside (bSymm hside (bAddAssoc hside hr L (.succ u0) u1 (by decide) (by decide)))
      (bTrans hside (bAddCongL hside u1 pH0)
        (bTrans hside pH1 (bSymm hside (bAddZeroR hside L)))))
  let pContr : RWB (h1 :: h0 :: ringCtx) :=
    bSuccEqZeroElim hside (bAddCancelL hside hr (by decide) (by decide) pEq)
  let s11 := h0 :: ringCtx
  have hs11 : noShadowSeq s11 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll11 : RWB (notLeFormW 11 B L :: s11) :=
    bAllNum 11 h1 11 (freeForTermNNF_self 11 h1)
      (fun q hq => by
        simp only [s11, List.mem_cons] at hq
        rcases hq with rfl | hrc
        · exact not_mem_fv_neq (by decide) (by decide)
        · exact ringCtx_freeVars_nil q hrc 11)
      (by simp [h1, freeVarsNNF]) rfl hs11 (bCast (by rw [substNNF_self]) pContr)
  let s10 := notLeFormW 11 B L :: ringCtx
  have hs10 : noShadowSeq s10 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pAll10 : RWB (notLtFormW 10 L B :: s10) :=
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

/-! ## Part 6: Master Conjoined Closed `CertRW` Certificate (`rwLen < 2^24 < tower 5 < tower 1000`) -/

/-- Master conjoined formula of all 8 `b3d7ff44` Seed-Frame-Group Budget, Multi-Frame Cut-Chain,
    & 64-Port Sub-`2^195` Ledger laws. -/
def r2SeedFrameGroupBudgetFullForm : NNFForm :=
  .and seedFrame3PartAddBudgetForm
    (.and seedThreeFrameTwoCutChainForm
      (.and registry64Sub195MergeForm
        (.and strictCapPreservationLeftForm
          (.and strictAddMarginTransferForm
            (.and budgetDoublingStepForm
              (.and multiFrameCutOverheadScaleForm
                    budgetExhaustionContraForm))))))

theorem r2SeedFrameGroupBudgetFull_noShadowing :
    noShadowingNNF [] [] r2SeedFrameGroupBudgetFullForm = true := rfl

private theorem bSeedFrame3PartAddBudgetInRing_bound_lt :
    bSeedFrame3PartAddBudgetInRing.bound < 2 ^ 19 := by decide

private theorem bSeedThreeFrameTwoCutChainInRing_bound_lt :
    bSeedThreeFrameTwoCutChainInRing.bound < 2 ^ 19 := by decide

private theorem bRegistry64Sub195MergeInRing_bound_lt :
    bRegistry64Sub195MergeInRing.bound < 2 ^ 19 := by decide

private theorem bStrictCapPreservationLeftInRing_bound_lt :
    bStrictCapPreservationLeftInRing.bound < 2 ^ 19 := by decide

private theorem bStrictAddMarginTransferInRing_bound_lt :
    bStrictAddMarginTransferInRing.bound < 2 ^ 19 := by decide

private theorem bBudgetDoublingStepInRing_bound_lt :
    bBudgetDoublingStepInRing.bound < 2 ^ 19 := by decide

private theorem bMultiFrameCutOverheadScaleInRing_bound_lt :
    bMultiFrameCutOverheadScaleInRing.bound < 2 ^ 19 := by decide

private theorem bBudgetExhaustionContraInRing_bound_lt :
    bBudgetExhaustionContraInRing.bound < 2 ^ 19 := by decide

/-- Single shared-context `RWB` proof of all 8 `b3d7ff44` & `64`-port budget laws inside `ringCtx`. -/
def bR2SeedFrameGroupBudgetInRing : RWB (r2SeedFrameGroupBudgetFullForm :: ringCtx) :=
  bAndIntro rfl rfl noShadowSeq_ringCtx bSeedFrame3PartAddBudgetInRing
    (bAndIntro rfl rfl noShadowSeq_ringCtx bSeedThreeFrameTwoCutChainInRing
      (bAndIntro rfl rfl noShadowSeq_ringCtx bRegistry64Sub195MergeInRing
        (bAndIntro rfl rfl noShadowSeq_ringCtx bStrictCapPreservationLeftInRing
          (bAndIntro rfl rfl noShadowSeq_ringCtx bStrictAddMarginTransferInRing
            (bAndIntro rfl rfl noShadowSeq_ringCtx bBudgetDoublingStepInRing
              (bAndIntro rfl rfl noShadowSeq_ringCtx bMultiFrameCutOverheadScaleInRing
                bBudgetExhaustionContraInRing))))))

theorem bR2SeedFrameGroupBudgetInRing_bound_lt :
    bR2SeedFrameGroupBudgetInRing.bound < 5000000 := by
  have h1 := bSeedFrame3PartAddBudgetInRing_bound_lt
  have h2 := bSeedThreeFrameTwoCutChainInRing_bound_lt
  have h3 := bRegistry64Sub195MergeInRing_bound_lt
  have h4 := bStrictCapPreservationLeftInRing_bound_lt
  have h5 := bStrictAddMarginTransferInRing_bound_lt
  have h6 := bBudgetDoublingStepInRing_bound_lt
  have h7 := bMultiFrameCutOverheadScaleInRing_bound_lt
  have h8 := bBudgetExhaustionContraInRing_bound_lt
  dsimp only [bR2SeedFrameGroupBudgetInRing, bAndIntro]
  have hsw : seqWidth ringCtx < 3000 := by decide
  have hs1 : seqWidth (r2SeedFrameGroupBudgetFullForm :: ringCtx) < 6000 := by decide
  dsimp only [r2SeedFrameGroupBudgetFullForm] at hs1
  have hs2 : seqWidth (
      .and seedThreeFrameTwoCutChainForm
        (.and registry64Sub195MergeForm
          (.and strictCapPreservationLeftForm
            (.and strictAddMarginTransferForm
              (.and budgetDoublingStepForm
                (.and multiFrameCutOverheadScaleForm budgetExhaustionContraForm))))) :: ringCtx) < 6000 := by decide
  have hs3 : seqWidth (
      .and registry64Sub195MergeForm
        (.and strictCapPreservationLeftForm
          (.and strictAddMarginTransferForm
            (.and budgetDoublingStepForm
              (.and multiFrameCutOverheadScaleForm budgetExhaustionContraForm)))) :: ringCtx) < 6000 := by decide
  have hs4 : seqWidth (
      .and strictCapPreservationLeftForm
        (.and strictAddMarginTransferForm
          (.and budgetDoublingStepForm
            (.and multiFrameCutOverheadScaleForm budgetExhaustionContraForm))) :: ringCtx) < 6000 := by decide
  have hs5 : seqWidth (
      .and strictAddMarginTransferForm
        (.and budgetDoublingStepForm
          (.and multiFrameCutOverheadScaleForm budgetExhaustionContraForm)) :: ringCtx) < 6000 := by decide
  have hs6 : seqWidth (
      .and budgetDoublingStepForm
        (.and multiFrameCutOverheadScaleForm budgetExhaustionContraForm) :: ringCtx) < 6000 := by decide
  have hs7 : seqWidth (
      .and multiFrameCutOverheadScaleForm budgetExhaustionContraForm :: ringCtx) < 6000 := by decide
  have hn1 : nnfLen r2SeedFrameGroupBudgetFullForm < 3000 := by decide
  dsimp only [r2SeedFrameGroupBudgetFullForm] at hn1
  have hn2 : nnfLen (
      .and seedThreeFrameTwoCutChainForm
        (.and registry64Sub195MergeForm
          (.and strictCapPreservationLeftForm
            (.and strictAddMarginTransferForm
              (.and budgetDoublingStepForm
                (.and multiFrameCutOverheadScaleForm budgetExhaustionContraForm)))))) < 3000 := by decide
  have hn3 : nnfLen (
      .and registry64Sub195MergeForm
        (.and strictCapPreservationLeftForm
          (.and strictAddMarginTransferForm
            (.and budgetDoublingStepForm
              (.and multiFrameCutOverheadScaleForm budgetExhaustionContraForm))))) < 3000 := by decide
  have hn4 : nnfLen (
      .and strictCapPreservationLeftForm
        (.and strictAddMarginTransferForm
          (.and budgetDoublingStepForm
            (.and multiFrameCutOverheadScaleForm budgetExhaustionContraForm)))) < 3000 := by decide
  have hn5 : nnfLen (
      .and strictAddMarginTransferForm
        (.and budgetDoublingStepForm
          (.and multiFrameCutOverheadScaleForm budgetExhaustionContraForm))) < 3000 := by decide
  have hn6 : nnfLen (
      .and budgetDoublingStepForm
        (.and multiFrameCutOverheadScaleForm budgetExhaustionContraForm)) < 3000 := by decide
  have hn7 : nnfLen (.and multiFrameCutOverheadScaleForm budgetExhaustionContraForm) < 3000 := by decide
  omega

/-- ONE single closed, zero-shadowing, `checkDomain`-certified literal `TargetCalculus.RWProof`
    discharging `ringCtx` ONCE at the top! -/
def certR2SeedFrameGroupBudgetFull : CertRW [r2SeedFrameGroupBudgetFullForm] :=
  certDischargeRingCtx r2SeedFrameGroupBudgetFull_noShadowing bR2SeedFrameGroupBudgetInRing.cert

theorem certR2SeedFrameGroupBudgetFull_checkDomain :
    checkDomain certR2SeedFrameGroupBudgetFull.1 :=
  certR2SeedFrameGroupBudgetFull.2

/-- Concrete, kernel-verified `rwLen < 2^24` bound (`16,777,216`). -/
theorem certR2SeedFrameGroupBudgetFull_rwLen_lt_2pow24 :
    rwLen certR2SeedFrameGroupBudgetFull.1 < 2 ^ 24 := by
  have hDis := certDischargeRingCtx_rwLen_le r2SeedFrameGroupBudgetFull_noShadowing
    bR2SeedFrameGroupBudgetInRing.cert
  have hIn := Nat.lt_of_le_of_lt bR2SeedFrameGroupBudgetInRing.hle
    bR2SeedFrameGroupBudgetInRing_bound_lt
  have hLen : nnfLen r2SeedFrameGroupBudgetFullForm < 3000 := by decide
  change rwLen (certDischargeRingCtx r2SeedFrameGroupBudgetFull_noShadowing
    bR2SeedFrameGroupBudgetInRing.cert).1 < 2 ^ 24
  omega

/-- Explicit `< tower 5` corollary via `R2C6SpectralWildTestReaderRW.lt_tower_5_of_lt_pow2`. -/
theorem certR2SeedFrameGroupBudgetFull_rwLen_lt_tower_5 :
    rwLen certR2SeedFrameGroupBudgetFull.1 < tower 5 :=
  lt_tower_5_of_lt_pow2 certR2SeedFrameGroupBudgetFull_rwLen_lt_2pow24 (by decide)

/-- Explicit `< tower 1000` corollary. -/
theorem certR2SeedFrameGroupBudgetFull_rwLen_lt_tower_1000 :
    rwLen certR2SeedFrameGroupBudgetFull.1 < tower 1000 :=
  Nat.lt_trans certR2SeedFrameGroupBudgetFull_rwLen_lt_tower_5
    (tower_strictMono (by decide : 5 < 1000))

/-- Adding this 65th literal Lean `RWProof` to the 57 non-overlapping numeric ports stays `< 2^195 < tower 5`. -/
theorem certR2SeedFrameGroupBudgetFull_plus_64port_ledger_lt_tower_5 :
    nonOverlapping57AllNumericSum + rwLen certR2SeedFrameGroupBudgetFull.1 < tower 5 :=
  Nat.lt_trans (Nat.add_lt_add_left certR2SeedFrameGroupBudgetFull_rwLen_lt_2pow24 _)
    nonOverlapping57_plus_module_lt_tower_5

/-- Standard-model soundness of `certR2SeedFrameGroupBudgetFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certR2SeedFrameGroupBudgetFull_sound (env : Env) :
    holdsNNF env r2SeedFrameGroupBudgetFullForm := by
  have h := rwProof_sound_sequent certR2SeedFrameGroupBudgetFull.1 env
  rcases h with ⟨φ, hmem, hev⟩
  simp only [List.mem_singleton] at hmem
  subst hmem
  exact hev

/-- Extract ALL 8 standard `Nat` Seed-Frame-Group Budget, Multi-Frame Cut-Chain, & Sub-`tower 5` Ledger
    theorems directly from the single kernel-verified `TargetCalculus.RWProof` `certR2SeedFrameGroupBudgetFull`! -/
theorem certR2SeedFrameGroupBudgetFull_extract_nat (env : Env) :
    (∀ a s c cA cS cC cap : Nat, a ≤ cA → s ≤ cS → c ≤ cC → (cA + cS) + cC ≤ cap → (a + s) + c ≤ cap) ∧
    (∀ b0 b1 b2 u1 u2 cap : Nat, b0 + u1 ≤ b1 → b1 + u2 ≤ b2 → b2 ≤ cap → (b0 + u1) + u2 ≤ cap) ∧
    (∀ S55 fg br C164 C195 : Nat, S55 ≤ C164 → (C164 + fg) + br ≤ C195 → (S55 + fg) + br ≤ C195) ∧
    (∀ x y B : Nat, x ≤ y → y < B → x < B) ∧
    (∀ total modLen rsv cap : Nat, total ≤ rsv → rsv + modLen < cap → total + modLen < cap) ∧
    (∀ a b B : Nat, a < B → b ≤ B → a + b < 2 * B) ∧
    (∀ k c d : Nat, c ≤ d → k * c ≤ k * d) ∧
    (∀ L B : Nat, L < B → ¬(B ≤ L)) := by
  have h := certR2SeedFrameGroupBudgetFull_sound env
  simp only [r2SeedFrameGroupBudgetFullForm,
    seedFrame3PartAddBudgetForm, seedThreeFrameTwoCutChainForm, registry64Sub195MergeForm,
    strictCapPreservationLeftForm, strictAddMarginTransferForm, budgetDoublingStepForm,
    multiFrameCutOverheadScaleForm, budgetExhaustionContraForm,
    holdsNNF, evalTerm, envUpdateNum, updateNum, ↓reduceIte,
    show (0 : Nat) + 1 = 1 from rfl, show (1 : Nat) + 1 = 2 from rfl,
    show (0 : Nat) ≠ 1 by decide, show (0 : Nat) ≠ 2 by decide, show (0 : Nat) ≠ 3 by decide,
    show (0 : Nat) ≠ 4 by decide, show (0 : Nat) ≠ 5 by decide, show (0 : Nat) ≠ 6 by decide,
    show (0 : Nat) ≠ 10 by decide, show (0 : Nat) ≠ 11 by decide, show (0 : Nat) ≠ 12 by decide,
    show (0 : Nat) ≠ 13 by decide, show (0 : Nat) ≠ 14 by decide,
    show (1 : Nat) ≠ 2 by decide, show (1 : Nat) ≠ 3 by decide, show (1 : Nat) ≠ 4 by decide,
    show (1 : Nat) ≠ 5 by decide, show (1 : Nat) ≠ 6 by decide,
    show (1 : Nat) ≠ 10 by decide, show (1 : Nat) ≠ 11 by decide, show (1 : Nat) ≠ 12 by decide,
    show (1 : Nat) ≠ 14 by decide,
    show (2 : Nat) ≠ 3 by decide, show (2 : Nat) ≠ 4 by decide, show (2 : Nat) ≠ 5 by decide,
    show (2 : Nat) ≠ 6 by decide,
    show (2 : Nat) ≠ 10 by decide, show (2 : Nat) ≠ 11 by decide, show (2 : Nat) ≠ 12 by decide,
    show (2 : Nat) ≠ 14 by decide,
    show (3 : Nat) ≠ 4 by decide, show (3 : Nat) ≠ 5 by decide, show (3 : Nat) ≠ 6 by decide,
    show (3 : Nat) ≠ 10 by decide, show (3 : Nat) ≠ 11 by decide, show (3 : Nat) ≠ 12 by decide,
    show (3 : Nat) ≠ 13 by decide,
    show (4 : Nat) ≠ 5 by decide, show (4 : Nat) ≠ 6 by decide,
    show (4 : Nat) ≠ 11 by decide, show (4 : Nat) ≠ 12 by decide, show (4 : Nat) ≠ 13 by decide,
    show (5 : Nat) ≠ 6 by decide, show (5 : Nat) ≠ 12 by decide, show (5 : Nat) ≠ 13 by decide,
    show (6 : Nat) ≠ 13 by decide, show (6 : Nat) ≠ 14 by decide] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. 3-part cut-budget monotonicity
    intro a s c cA cS cC cap ha hs hc hcap
    rcases h1 a s c cA cS cC cap with hno1 | hno2 | hno3 | hno4 | ⟨w, hw⟩
    · exact False.elim (hno1 (cA - a) (by omega))
    · exact False.elim (hno2 (cS - s) (by omega))
    · exact False.elim (hno3 (cC - c) (by omega))
    · exact False.elim (hno4 (cap - ((cA + cS) + cC)) (by omega))
    · omega
  · -- 2. Sequential 2-cut bridge chain
    intro b0 b1 b2 u1 u2 cap h01 h12 h2c
    rcases h2 b0 b1 b2 u1 u2 cap with hno1 | hno2 | hno3 | ⟨w, hw⟩
    · exact False.elim (hno1 (b1 - (b0 + u1)) (by omega))
    · exact False.elim (hno2 (b2 - (b1 + u2)) (by omega))
    · exact False.elim (hno3 (cap - b2) (by omega))
    · omega
  · -- 3. 64-port sub-2^195 ledger merge
    intro S55 fg br C164 C195 hS hM
    rcases h3 S55 fg br C164 C195 with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (C164 - S55) (by omega))
    · exact False.elim (hno2 (C195 - ((C164 + fg) + br)) (by omega))
    · omega
  · -- 4. Strict cap preservation
    intro x y B hxy hyB
    rcases h4 x y B with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (y - x) (by omega))
    · exact False.elim (hno2 (B - y - 1) (by omega))
    · omega
  · -- 5. Strict additive margin transfer
    intro total modLen rsv cap htr hrc
    rcases h5 total modLen rsv cap with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (rsv - total) (by omega))
    · exact False.elim (hno2 (cap - (rsv + modLen) - 1) (by omega))
    · omega
  · -- 6. Binary power-doubling step
    intro a b B ha hb
    rcases h6 a b B with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (B - a - 1) (by omega))
    · exact False.elim (hno2 (B - b) (by omega))
    · omega
  · -- 7. Multi-frame cut-overhead scaling
    intro k c d hcd
    rcases h7 k c d with hno1 | ⟨w, hw⟩
    · exact False.elim (hno1 (d - c) (by omega))
    · omega
  · -- 8. Budget exhaustion contradiction
    intro L B hlt hle
    rcases h8 L B with hno1 | hno2
    · exact hno1 (B - L - 1) (by omega)
    · exact hno2 (L - B) (by omega)

end ProtocolC.CompiledR2SeedFrameGroupBudgetRW
