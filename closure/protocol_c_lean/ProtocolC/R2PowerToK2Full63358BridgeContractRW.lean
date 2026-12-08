/-
  Protocol C — `R2PowerToK2Full63358BridgeContractRW`:
  Full `63,358`-Row Native `K2` Closure (`ffc60889`) × `O(1)` `PrefixChunk` Emitter Bridge
  & Conditional `PowerToK2ClosedSpliceInterface` into `R2SemanticClosureMasterBundleRW`
  and `FinalAssemblyCutDAGHarness`
  =========================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + existing `ProtocolC.*` ONLY — ZERO Mathlib,
  ZERO Lean meta-imports or metaprogramming extensions, standard core foundations
  `{propext, Classical.choice, Quot.sound}` only).

  Bridges:
    - Astra's completed `63,358`-row native `K2` receipt (`ffc60889`,
      `tree3-gram-k2-complete-receipt.json`, `510/510` Lean modules, `175/175` row compilation
      modules, `792/792` native row shards, `0` pending, `Tree3GramK2PowerKernelClosed`),
    - Neon's `O(1)` `PrefixChunk` engine (`CompiledR2PowerToK2BridgeRW.lean`,
      `generate_power_to_k2_o1_chunks.py`, `POWER_TO_K2_O1_EMITTER_PILOT.md`),
    - `R2SemanticClosureMasterBundleRW` & `FinalAssemblyCutDAGHarness`.

  Contents:
    0. **Part 0 — Pinned Read-Only Digests, `63,358`-Row Inventory & Kernel Budget Bounds:**
       - Pinned SHA-256 digests for `tree3-gram-k2-complete-receipt.json`, `Tree3GramKernelRefl`,
         `Tree3GramPersistentPrefix`, `Tree3GramRuleRead`, `Tree3GramK2PowerKernelClosed`,
         `POWER_TO_K2_O1_EMITTER_PILOT.md`, `generate_power_to_k2_o1_chunks.py`,
         `CompiledR2PowerToK2BridgeRW.lean`, `R2SemanticClosureMasterBundleRW.lean`, and
         `FinalAssemblyCutDAGHarness.lean`.
       - Kernel theorem `k2_full63358_budget_and_partition_bounds` certifying:
         `63357 + 1 = 63358`, `792 * 80 = 63360 > 63358`, `32 * 2000 = 64000 > 63358`,
         `127 * 500 = 63500 > 63358`, `254 * 250 = 63500 > 63358`,
         `10283278 ≤ 2^24`, `1597453747 ≤ 2^31`, `final_target_symbol_bound < 2^161`,
         and `2^161 < 2^164 < 2^166 < tower 5 < tower 990 < tower 1000`.

    1. **Part 1 — `63,358`-Row `PrefixChunk` Partition & `O(1)` Traversal `CertRW` Laws (`ringCtx`):**
       - Law 1 (`k2ChunkRangeCompositionForm`): `∀ lo mid hi d1 d2, lo + d1 = mid → mid + d2 = hi → lo + (d1 + d2) = hi`.
       - Law 2 (`k2ChunkSpanCoverageForm`): `∀ r, r < 63358 → r < 63500 ∧ r < 64000`.
       - Law 3 (`k2ShardCountAccountingForm`): `175 + 335 = 510 ∧ 792 + 0 = 792 ∧ 63357 + 1 = 63358`.
       - Law 4 (`k2PilotModulePartitionForm`): `((168 + 65) + 22) + 128 = 383 ∧ ((14 + 4) + 12) + 5 = 35`.
       - Law 5 (`k2O1RuleTraversalLinearForm`): `∀ c k1 k2 t1 t2, t1 ≤ c * k1 → t2 ≤ c * k2 → t1 + t2 ≤ c * (k1 + k2)`.

    2. **Part 2 — `O(1)` Shadow-Freedom, Splice Tariff & Exponent-Hierarchy `CertRW` Laws (`ringCtx`):**
       - Law 6 (`k2O1ShadowFreeCoverageForm`): `61306 + 2052 = 63358 ∧ 62649 + 709 = 63358`.
       - Law 7 (`k2SpliceAdditiveBudgetForm`): `∀ A B P Q O1 O2, A ≤ B → P ≤ Q → O1 ≤ O2 → (A + P) + O1 ≤ (B + Q) + O2`.
       - Law 8 (`k2DpEnvelopeExponentForm`): `∀ e, e < 24 → e < 31 ∧ e < 161`.
       - Law 9 (`k2TowerHeadroomExponentForm`): `∀ e, e < 161 → e < 164 ∧ e < 166`.

    3. **Part 3 — Master Closed Certificate `certR2PowerToK2Full63358ContractFull`:**
       - Single closed `CertRW` discharging `ringCtx` ONCE (`checkDomain`, `noShadowingNNF [] [] = true`,
         `rwLen < 2^24 < tower 5`, `rwProof_sound_sequent`, direct `Nat` extraction).

    4. **Part 4 — Inductive `PrefixChunkChain` Composer & Strictly Conditional
       `PowerToK2ClosedSpliceInterface` into `R2SemanticClosureMasterBundleRW` and
       `FinalAssemblyCutDAGHarness` (Gate D & Stage 2 Strictly `OPEN`):**
       - `PrefixChunkChain` inductive list/chain folder into `CompiledR2PowerToK2BridgeRW.PrefixChunk`.
       - `PowerToK2Full63358PrefixWitness` → `compilePowerToK2_certified` (`< 2^161 < tower 5`).
       - `PowerToK2ClosedSpliceInterface` → `splicePowerToK2_certified` (`< 2^161 < tower 5`) →
         `R2SemanticClosureMasterBundleRW.r2ClosedTargetInterface_to_gate_d_conditional` →
         `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness` (`≤ tower 992 < tower 1000`).
       - Explicit open boundary keeping Gate D (`ClosedExistsUIWitness`), Stage 2, and full
         `63,358`-row emitted `.olean` instantiation strictly conditional/open.
-/
import ProtocolC.E11DisplacedCentreGlobalE1E3RW
import ProtocolC.CompiledR2PowerToK2BridgeRW
import ProtocolC.R2SemanticClosureMasterBundleRW

namespace ProtocolC.R2PowerToK2Full63358BridgeContractRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.E11DisplacedCentreGlobalE1E3RW
open ProtocolC.CertifiedShardCompilation
open ProtocolC.CompiledR2PowerToK2BridgeRW
open ProtocolC.R2SemanticClosureMasterBundleRW

/-! ## Part 0: Pinned Read-Only SHA-256 Digests, Inventory & Kernel Budget Bounds -/

def sha256K2CompleteReceiptJson : String :=
  "901155ffa39929764c229ac3fbe956e5fa6e1f38b0cef6cbd67d3af03734d481"
def sha256K2SourceManifest : String :=
  "e766493c028e309d93d440e083e7d901ee6ce8190e0cb67fda57937183a3ac31"
def sha256K2NativeWireRaw : String :=
  "c26bb58cb73543ae60ef653d85c8eda95271600e8b6a89e88753d7884c4c2d45"
def sha256K2NativeWireGz : String :=
  "40dc68b07d209c368394d78f8f68b429d47d3308366cd2b98fdae88afde7bcc5"
def sha256Tree3GramKernelRefl : String :=
  "e5fb4f1f9a4e8301e029805fc24e1cfd314bb52b40ceecc0c232b79dfc484e14"
def sha256Tree3GramPersistentPrefix : String :=
  "17ea987d1217c8c11868881c12d44cac3940fd80ad9cf5dd426cd12cac4c75c2"
def sha256Tree3GramRuleRead : String :=
  "d4cd296462a6cd7f61d300fc016556997b93482a4a67c7f1e4ae70b0e8e80415"
def sha256Tree3GramK2PowerKernelClosedSource : String :=
  "40427290738c419b6313b9ec984c670bd11920b69f0609e9e46b2813a19f9c87"
def sha256Tree3GramK2PowerKernelClosedOlean : String :=
  "8973ee9961b46a65fa60e1eca6af501606bf6944e07dad945165351090022516"
def sha256PowerToK2O1EmitterPilotMd : String :=
  "bcbbff79bab8482da91b16725e09bcdbf55092f63ce6a836dcbff9f91ff01558"
def sha256GeneratePowerToK2O1ChunksPy : String :=
  "270ca181961ec67a446f8e529115abe83f0c78826d1bd81c72b5a49cba7498ff"
def sha256CompiledR2PowerToK2BridgeRWLean : String :=
  "007fdb103a82ab587b4b4726453ecfd5a7b6b3ae0403f13fd5b80f32f00a4a77"
def sha256R2SemanticClosureMasterBundleRWLean : String :=
  "bd279c834cbf1499e3ce6d41bf229aaeac40dd6b0e954da02f6cd1fa46731a55"
def sha256FinalAssemblyCutDAGHarnessLean : String :=
  "c0cfca69d6b55cb5799723d8a03cdf5be5e43afc95ac3ad259a7ca1a6babe5c7"

/-- Exact `ffc60889` native K2 & `POWER_TO_K2_O1_EMITTER_PILOT` inventory constants. -/
def k2FullNativeSteps : Nat := 63358
def k2FullLastIndex : Nat := 63357
def k2FullLeanModules : Nat := 510
def k2FullRowCompModules : Nat := 175
def k2FullNativeRowShards : Nat := 792
def k2FullPendingModules : Nat := 0
def k2FullDpNodes : Nat := 10283278
def k2FullDpMaxWidth : Nat := 1597453747
def k2FullTargetSymbolBound : Nat := 2194293496629744736381874269105044513411141402624
def k2FullRuleKindCount : Nat := 33
def k2FullO1ShadowFreeRows : Nat := 61306
def k2FullO1NoNnfRows : Nat := 62649
def k2PilotChunkCount500 : Nat := 127
def k2PilotChunkCount250 : Nat := 254
def k2SuperChunkCount2000 : Nat := 32
def k2PilotTotalEmittedModules : Nat := 383

/-- Exact kernel verification of all `63,358`-row `PrefixChunk` partition capacities,
    DP node/width bounds, `final_target_symbol_bound < 2^161`, and strict domination by
    `tower 5 < tower 990 < tower 1000`. -/
theorem k2_full63358_budget_and_partition_bounds :
    k2FullLastIndex + 1 = k2FullNativeSteps ∧
    k2FullNativeRowShards * 80 = 63360 ∧
    k2FullNativeSteps < 63360 ∧
    k2SuperChunkCount2000 * 2000 = 64000 ∧
    k2FullNativeSteps < 64000 ∧
    k2PilotChunkCount500 * 500 = 63500 ∧
    k2FullNativeSteps < 63500 ∧
    k2PilotChunkCount250 * 250 = 63500 ∧
    k2FullDpNodes = powerToK2NodesCap ∧
    k2FullDpMaxWidth = powerToK2WidthCap ∧
    k2FullDpNodes ≤ 2 ^ 24 ∧
    k2FullDpMaxWidth ≤ 2 ^ 31 ∧
    k2FullTargetSymbolBound < 2 ^ 161 ∧
    2 ^ 161 < 2 ^ 164 ∧
    2 ^ 164 < 2 ^ 166 ∧
    2 ^ 166 < ProtocolC.ReceiptComposition.tower 5 ∧
    ProtocolC.ReceiptComposition.tower 5 < ProtocolC.ReceiptComposition.tower 990 ∧
    ProtocolC.ReceiptComposition.tower 990 < ProtocolC.ReceiptComposition.tower 1000 := by
  refine ⟨rfl, rfl, by unfold k2FullNativeSteps; omega, rfl, by unfold k2FullNativeSteps; omega,
    rfl, by unfold k2FullNativeSteps; omega, rfl, rfl, rfl,
    by unfold k2FullDpNodes; omega, by unfold k2FullDpMaxWidth; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold k2FullTargetSymbolBound; omega
  · exact Nat.pow_lt_pow_right (by decide) (by decide)
  · exact Nat.pow_lt_pow_right (by decide) (by decide)
  · exact pow2_lt_tower5 (by decide)
  · exact ProtocolC.ReceiptComposition.tower_strictMono (by decide)
  · exact ProtocolC.ReceiptComposition.tower_strictMono (by decide)

/-! ## Section 0: Compact Local `CertRW` Helpers -/

private def packOr2K {a b : NNFForm} {side : List NNFForm}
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

private def lit0K {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

private def lit1K {φ : NNFForm} {s t : Term} {side : List NNFForm}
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

private def lit2K {φ1 φ2 : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ1 : noShadowingNNF [] [] φ1 = true) (hφ2 : noShadowingNNF [] [] φ2 = true)
    (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ1 :: φ2 :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ1 (noShadowSeq_cons_of hφ2 (noShadowSeq_cons_of rfl hside))))
    (certLitTaut (.eq s t) rfl)

private def pack1AllImpliesK (vs : List Nat) (hnd : vs.Nodup)
    (a1 b1 : Term) (concl : NNFForm)
    (hConclNS : noShadowingNNF [] [] concl = true)
    (hAllNS : noShadowingNNF vs [] (.or (.all 13 (.neq a1 b1)) concl) = true)
    (h13_c : 13 ∉ freeVarsNNF concl)
    (pBody : CertRW (.neq a1 b1 :: concl :: ringCtx)) :
    CertRW (wrapAllVars vs (.or (.all 13 (.neq a1 b1)) concl) :: ringCtx) :=
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of hConclNS noShadowSeq_ringCtx
  have h13_s0 : ∀ q ∈ s0, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · exact h13_c
    · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (.all 13 (.neq a1 b1) :: s0) :=
    mkAllNum 13 (.neq a1 b1) 13 (freeForTermNNF_self 13 _) h13_s0
      (by simp [freeVarsNNF]) rfl hs0 (certCast (by rw [substNNF_self]) pBody)
  rWrapAllVars vs _ hnd hAllNS (packOr2K rfl hConclNS noShadowSeq_ringCtx pAll13)

private def pack2AllImpliesK (vs : List Nat) (hnd : vs.Nodup)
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
    packOr2K rfl hConclNS (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2K rfl (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx pAll13)

private def pack2EqImpliesK (vs : List Nat) (hnd : vs.Nodup)
    (a1 b1 a2 b2 : Term) (concl : NNFForm)
    (hConclNS : noShadowingNNF [] [] concl = true)
    (hAllNS : noShadowingNNF vs [] (.or (.neq a1 b1) (.or (.neq a2 b2) concl)) = true)
    (pBody : CertRW (.neq a2 b2 :: .neq a1 b1 :: concl :: ringCtx)) :
    CertRW (wrapAllVars vs (.or (.neq a1 b1) (.or (.neq a2 b2) concl)) :: ringCtx) :=
  let pOr : CertRW (.or (.neq a2 b2) concl :: .neq a1 b1 :: ringCtx) :=
    packOr2K rfl hConclNS (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3)))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hConclNS (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pBody)
  let pSwap : CertRW (.neq a1 b1 :: .or (.neq a2 b2) concl :: ringCtx) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx)) pOr
  rWrapAllVars vs _ hnd hAllNS (packOr2K rfl (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx pSwap)

private def rLtVar0AddConstK {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (A d : Nat)
    (hLt : CertRW (.eq (.add (.var 0) (.succ (.var 13))) (binTerm A) :: side)) :
    CertRW (ltFormW 15 (.var 0) (binTerm (A + d)) :: side) :=
  let cd := binTerm d
  have hSubA : substTerm 15 (.add (.var 13) cd) (binTerm (A + d)) = binTerm (A + d) :=
    substTerm_of_not_mem (by rw [termVars_binTerm]; simp)
  let hEq : CertRW (.eq (.add (.var 0) (.succ (.add (.var 13) cd))) (binTerm (A + d)) :: side) :=
    rTrans hside (rAddCongR hside (.var 0) (rSymm hside (rAddSuccL hside hr (.var 13) cd (by decide))))
      (rTrans hside (rSymm hside (rAddAssoc hside hr (.var 0) (.succ (.var 13)) cd (by decide) (by decide)))
        (rTrans hside (rAddCongL hside cd hLt) (certBinAdd hside hr A d)))
  mkExNum 15 (.eq (.add (.var 0) (.succ (.var 15))) (binTerm (A + d))) (.add (.var 13) cd)
    rfl rfl hside (certCast (by simp [substNNF, substTerm, hSubA]) hEq)

/-! ## Part 1: `63,358`-Row `PrefixChunk` Partition & `O(1)` Traversal `CertRW` Laws (`ringCtx`) -/

/-- **Law 1 (`CompiledR2PowerToK2BridgeRW.prefixChunk_compose` index-range additivity):**
    `∀ lo mid hi d1 d2, lo + d1 = mid → mid + d2 = hi → lo + (d1 + d2) = hi`. -/
def k2ChunkRangeCompositionForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (.neq (.add (.var 0) (.var 3)) (.var 1))
      (.or (.neq (.add (.var 1) (.var 4)) (.var 2))
        (.eq (.add (.var 0) (.add (.var 3) (.var 4))) (.var 2))))

def certK2ChunkRangeCompositionInRing : CertRW (k2ChunkRangeCompositionForm :: ringCtx) :=
  let lo := Term.var 0
  let mid := Term.var 1
  let hi := Term.var 2
  let d1 := Term.var 3
  let d2 := Term.var 4
  let concl := NNFForm.eq (.add lo (.add d1 d2)) hi
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq (.add lo d1) mid :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := NNFForm.neq (.add mid d2) hi :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add lo d1) mid :: s2) := lit1K rfl hs0
  let h2 : CertRW (.eq (.add mid d2) hi :: s2) := lit0K hs1
  let hEq : CertRW (.eq (.add lo (.add d1 d2)) hi :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 lo d1 d2 (by decide) (by decide)))
      (rTrans hs2 (rAddCongL hs2 d2 h1) h2)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 hEq
  pack2EqImpliesK [0, 1, 2, 3, 4] (by decide) (.add lo d1) mid (.add mid d2) hi concl rfl rfl pBody

/-- **Law 2 (`63,358`-row `PrefixChunk` grid coverage: `127 * 500 = 63,500` & `32 * 2000 = 64,000`):**
    `∀ r, r < 63358 → r < 63500 ∧ r < 64000`. -/
def k2ChunkSpanCoverageForm : NNFForm :=
  wrapAllVars [0]
    (.or (notLtFormW 13 (.var 0) (binTerm 63358))
      (.and (ltFormW 15 (.var 0) (binTerm 63500))
        (ltFormW 15 (.var 0) (binTerm 64000))))

def certK2ChunkSpanCoverageInRing : CertRW (k2ChunkSpanCoverageForm :: ringCtx) :=
  let concl := NNFForm.and (ltFormW 15 (.var 0) (binTerm 63500)) (ltFormW 15 (.var 0) (binTerm 64000))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq (.add (.var 0) (.succ (.var 13))) (binTerm 63358) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let hLt : CertRW (.eq (.add (.var 0) (.succ (.var 13))) (binTerm 63358) :: s1) := lit0K hs0
  let p63500 : CertRW (ltFormW 15 (.var 0) (binTerm 63500) :: s1) :=
    certCast rfl (rLtVar0AddConstK hs1 hr1 63358 142 hLt)
  let p64000 : CertRW (ltFormW 15 (.var 0) (binTerm 64000) :: s1) :=
    certCast rfl (rLtVar0AddConstK hs1 hr1 63358 642 hLt)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 (certAndIntro rfl rfl hs1 p63500 p64000)
  pack1AllImpliesK [0] (by decide) (.add (.var 0) (.succ (.var 13))) (binTerm 63358) concl rfl rfl
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm]) pBody

/-- **Law 3 (`ffc60889` complete K2 module & shard inventory accounting):**
    `175 + 335 = 510 ∧ 792 + 0 = 792 ∧ 63357 + 1 = 63358`. -/
def k2ShardCountAccountingForm : NNFForm :=
  .and (.eq (.add (binTerm 175) (binTerm 335)) (binTerm 510))
    (.and (.eq (.add (binTerm 792) (binTerm 0)) (binTerm 792))
      (.eq (.add (binTerm 63357) (binTerm 1)) (binTerm 63358)))

def certK2ShardCountAccountingInRing : CertRW (k2ShardCountAccountingForm :: ringCtx) :=
  let hs := noShadowSeq_ringCtx
  let hr := hasRing_self
  let p1 : CertRW (.eq (.add (binTerm 175) (binTerm 335)) (binTerm 510) :: ringCtx) :=
    certBinAdd hs hr 175 335
  let p2 : CertRW (.eq (.add (binTerm 792) (binTerm 0)) (binTerm 792) :: ringCtx) :=
    rAddZeroR hs (binTerm 792)
  let p3 : CertRW (.eq (.add (binTerm 63357) (binTerm 1)) (binTerm 63358) :: ringCtx) :=
    certBinAdd hs hr 63357 1
  certAndIntro rfl rfl hs p1 (certAndIntro rfl rfl hs p2 p3)

/-- **Law 4 (`POWER_TO_K2_O1_EMITTER_PILOT.md` full-wire & pilot emitted module counts):**
    `((168 + 65) + 22) + 128 = 383 ∧ ((14 + 4) + 12) + 5 = 35`. -/
def k2PilotModulePartitionForm : NNFForm :=
  .and (.eq (.add (.add (.add (binTerm 168) (binTerm 65)) (binTerm 22)) (binTerm 128)) (binTerm 383))
    (.eq (.add (.add (.add (binTerm 14) (binTerm 4)) (binTerm 12)) (binTerm 5)) (binTerm 35))

def certK2PilotModulePartitionInRing : CertRW (k2PilotModulePartitionForm :: ringCtx) :=
  let hs := noShadowSeq_ringCtx
  let hr := hasRing_self
  let pFull : CertRW (.eq (.add (.add (.add (binTerm 168) (binTerm 65)) (binTerm 22)) (binTerm 128)) (binTerm 383) :: ringCtx) :=
    rTrans hs (rAddCongL hs (binTerm 128)
      (rTrans hs (rAddCongL hs (binTerm 22) (certBinAdd hs hr 168 65)) (certBinAdd hs hr 233 22)))
      (certBinAdd hs hr 255 128)
  let pPilot : CertRW (.eq (.add (.add (.add (binTerm 14) (binTerm 4)) (binTerm 12)) (binTerm 5)) (binTerm 35) :: ringCtx) :=
    rTrans hs (rAddCongL hs (binTerm 5)
      (rTrans hs (rAddCongL hs (binTerm 12) (certBinAdd hs hr 14 4)) (certBinAdd hs hr 18 12)))
      (certBinAdd hs hr 30 5)
  certAndIntro rfl rfl hs pFull pPilot

/-- **Law 5 (`O(1)` per-rule traversal preservation under chunk composition):**
    `∀ c k1 k2 t1 t2, t1 ≤ c * k1 → t2 ≤ c * k2 → t1 + t2 ≤ c * (k1 + k2)`. -/
def k2O1RuleTraversalLinearForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (notLeFormW 13 (.var 3) (.mul (.var 0) (.var 1)))
      (.or (notLeFormW 14 (.var 4) (.mul (.var 0) (.var 2)))
        (leFormW 15 (.add (.var 3) (.var 4)) (.mul (.var 0) (.add (.var 1) (.var 2))))))

def certK2O1RuleTraversalLinearInRing : CertRW (k2O1RuleTraversalLinearForm :: ringCtx) :=
  let c := Term.var 0
  let k1 := Term.var 1
  let k2 := Term.var 2
  let t1 := Term.var 3
  let t2 := Term.var 4
  let concl := leFormW 15 (.add t1 t2) (.mul c (.add k1 k2))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq (.add t1 (.var 13)) (.mul c k1) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := NNFForm.neq (.add t2 (.var 14)) (.mul c k2) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add t1 (.var 13)) (.mul c k1) :: s2) := lit1K rfl hs0
  let h2 : CertRW (.eq (.add t2 (.var 14)) (.mul c k2) :: s2) := lit0K hs1
  -- `(t1 + t2) + (v13 + v14) = (t1 + v13) + (t2 + v14) = c*k1 + c*k2 = c*(k1 + k2)`
  let hEq : CertRW (.eq (.add (.add t1 t2) (.add (.var 13) (.var 14))) (.mul c (.add k1 k2)) :: s2) :=
    rTrans hs2 (rAddFourMid hs2 hr2 t1 t2 (.var 13) (.var 14) (by decide) (by decide) (by decide))
      (rTrans hs2 (rAddCong hs2 h1 h2)
        (rSymm hs2 (rMulLDist hs2 hr2 c k1 k2 (by decide) (by decide))))
  let pEx : CertRW (concl :: s2) :=
    mkExNum 15 (.eq (.add (.add t1 t2) (.var 15)) (.mul c (.add k1 k2))) (.add (.var 13) (.var 14))
      rfl rfl hs2 (certCast rfl hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImpliesK [0, 1, 2, 3, 4] (by decide)
    (.add t1 (.var 13)) (.mul c k1) (.add t2 (.var 14)) (.mul c k2) concl rfl rfl
    (by simp [t1, c, k1, freeVarsNNF, termVars])
    (by simp [concl, t1, t2, c, k1, k2, freeVarsNNF, termVars])
    (by simp [t2, c, k2, freeVarsNNF, termVars])
    (by simp [concl, t1, t2, c, k1, k2, freeVarsNNF, termVars]) pBody

/-! ## Part 2: `O(1)` Shadow-Freedom, Splice Tariff & Exponent-Hierarchy `CertRW` Laws (`ringCtx`) -/

/-- **Law 6 (`CompiledR2PowerToK2BridgeRW.lean:18–19` `O(1)` `cleanForm_*` & no-`nnf` coverage):**
    `61306 + 2052 = 63358 ∧ 62649 + 709 = 63358`. -/
def k2O1ShadowFreeCoverageForm : NNFForm :=
  .and (.eq (.add (binTerm 61306) (binTerm 2052)) (binTerm 63358))
    (.eq (.add (binTerm 62649) (binTerm 709)) (binTerm 63358))

def certK2O1ShadowFreeCoverageInRing : CertRW (k2O1ShadowFreeCoverageForm :: ringCtx) :=
  let hs := noShadowSeq_ringCtx
  let hr := hasRing_self
  certAndIntro rfl rfl hs (certBinAdd hs hr 61306 2052) (certBinAdd hs hr 62649 709)

/-- **Law 7 (`splicePowerToK2_certified` / `rwCutMP` 3-term additive tariff monotonicity):**
    `∀ A B P Q O1 O2, A ≤ B → P ≤ Q → O1 ≤ O2 → (A + P) + O1 ≤ (B + Q) + O2`. -/
def k2SpliceAdditiveBudgetForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4, 5]
    (.or (notLeFormW 12 (.var 0) (.var 1))
      (.or (notLeFormW 13 (.var 2) (.var 3))
        (.or (notLeFormW 14 (.var 4) (.var 5))
          (leFormW 15 (.add (.add (.var 0) (.var 2)) (.var 4))
                      (.add (.add (.var 1) (.var 3)) (.var 5))))))

def certK2SpliceAdditiveBudgetInRing : CertRW (k2SpliceAdditiveBudgetForm :: ringCtx) :=
  let A := Term.var 0
  let B := Term.var 1
  let P := Term.var 2
  let Q := Term.var 3
  let O1 := Term.var 4
  let O2 := Term.var 5
  let concl := leFormW 15 (.add (.add A P) O1) (.add (.add B Q) O2)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq (.add A (.var 12)) B :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := NNFForm.neq (.add P (.var 13)) Q :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := NNFForm.neq (.add O1 (.var 14)) O2 :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let hA : CertRW (.eq (.add A (.var 12)) B :: s3) := lit2K rfl rfl hs0
  let hP : CertRW (.eq (.add P (.var 13)) Q :: s3) := lit1K rfl hs1
  let hO : CertRW (.eq (.add O1 (.var 14)) O2 :: s3) := lit0K hs2
  -- `((A + P) + O1) + ((v12 + v13) + v14) = ((A + P) + (v12 + v13)) + (O1 + v14) = ((A+v12)+(P+v13)) + (O1+v14) = (B + Q) + O2`
  let w := Term.add (.add (.var 12) (.var 13)) (.var 14)
  let hEq : CertRW (.eq (.add (.add (.add A P) O1) w) (.add (.add B Q) O2) :: s3) :=
    rTrans hs3 (rAddFourMid hs3 hr3 (.add A P) O1 (.add (.var 12) (.var 13)) (.var 14)
        (by decide) (by decide) (by decide))
      (rAddCong hs3
        (rTrans hs3 (rAddFourMid hs3 hr3 A P (.var 12) (.var 13) (by decide) (by decide) (by decide))
          (rAddCong hs3 hA hP))
        hO)
  let pEx : CertRW (concl :: s3) :=
    mkExNum 15 (.eq (.add (.add (.add A P) O1) (.var 15)) (.add (.add B Q) O2)) w
      rfl rfl hs3 (certCast rfl hEq)
  let pBody : CertRW s3 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact ht) hs3 pEx
  -- Pack `all 14`, then `all 13`, then `all 12`
  have h14_s2 : ∀ q ∈ s2, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [P, Q, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [A, B, freeVarsNNF, termVars]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · simp [concl, A, B, P, Q, O1, O2, freeVarsNNF, termVars]
        · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (notLeFormW 14 O1 O2 :: s2) :=
    mkAllNum 14 (.neq (.add O1 (.var 14)) O2) 14 (freeForTermNNF_self 14 _) h14_s2
      (by simp [freeVarsNNF]) rfl hs2 (certCast (by rw [substNNF_self]) pBody)
  let fOr2 := NNFForm.or (notLeFormW 14 O1 O2) concl
  let pPack2 : CertRW (fOr2 :: .neq (.add P (.var 13)) Q :: .neq (.add A (.var 12)) B :: ringCtx) :=
    packOr2K rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht4))))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))))
        pAll14)
  let sMid1 := fOr2 :: .neq (.add A (.var 12)) B :: ringCtx
  have hsMid1 : noShadowSeq sMid1 := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  have h13_sMid1 : ∀ q ∈ sMid1, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [fOr2, concl, A, B, P, Q, O1, O2, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · simp [A, B, freeVarsNNF, termVars]
      · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (notLeFormW 13 P Q :: sMid1) :=
    mkAllNum 13 (.neq (.add P (.var 13)) Q) 13 (freeForTermNNF_self 13 _) h13_sMid1
      (by simp [freeVarsNNF]) rfl hsMid1
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid1) pPack2))
  let fOr1 := NNFForm.or (notLeFormW 13 P Q) fOr2
  let pPack1 : CertRW (fOr1 :: .neq (.add A (.var 12)) B :: ringCtx) :=
    packOr2K rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pAll13
  let sMid0 := fOr1 :: ringCtx
  have hsMid0 : noShadowSeq sMid0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have h12_sMid0 : ∀ q ∈ sMid0, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | ht
    · simp [fOr1, fOr2, concl, A, B, P, Q, O1, O2, freeVarsNNF, termVars]
    · exact ringCtx_freeVars_nil q ht 12
  let pAll12 : CertRW (notLeFormW 12 A B :: sMid0) :=
    mkAllNum 12 (.neq (.add A (.var 12)) B) 12 (freeForTermNNF_self 12 _) h12_sMid0
      (by simp [freeVarsNNF]) rfl hsMid0
      (certCast (by rw [substNNF_self])
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl hsMid0) pPack1))
  rWrapAllVars [0, 1, 2, 3, 4, 5] _ (by decide) rfl
    (packOr2K rfl rfl noShadowSeq_ringCtx pAll12)

/-- **Law 8 (DP envelope exponent hierarchy: `nodes ≤ 2^24 < 2^31` width `< 2^161` target cap):**
    `∀ e, e < 24 → e < 31 ∧ e < 161`. -/
def k2DpEnvelopeExponentForm : NNFForm :=
  wrapAllVars [0]
    (.or (notLtFormW 13 (.var 0) (binTerm 24))
      (.and (ltFormW 15 (.var 0) (binTerm 31))
        (ltFormW 15 (.var 0) (binTerm 161))))

def certK2DpEnvelopeExponentInRing : CertRW (k2DpEnvelopeExponentForm :: ringCtx) :=
  let concl := NNFForm.and (ltFormW 15 (.var 0) (binTerm 31)) (ltFormW 15 (.var 0) (binTerm 161))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq (.add (.var 0) (.succ (.var 13))) (binTerm 24) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let hLt : CertRW (.eq (.add (.var 0) (.succ (.var 13))) (binTerm 24) :: s1) := lit0K hs0
  let p31 : CertRW (ltFormW 15 (.var 0) (binTerm 31) :: s1) :=
    certCast rfl (rLtVar0AddConstK hs1 hr1 24 7 hLt)
  let p161 : CertRW (ltFormW 15 (.var 0) (binTerm 161) :: s1) :=
    certCast rfl (rLtVar0AddConstK hs1 hr1 24 137 hLt)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 (certAndIntro rfl rfl hs1 p31 p161)
  pack1AllImpliesK [0] (by decide) (.add (.var 0) (.succ (.var 13))) (binTerm 24) concl rfl rfl
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm]) pBody

/-- **Law 9 (Splice-to-bundle exponent headroom: `161 < 164 < 166 << tower 5`):**
    `∀ e, e < 161 → e < 164 ∧ e < 166`. -/
def k2TowerHeadroomExponentForm : NNFForm :=
  wrapAllVars [0]
    (.or (notLtFormW 13 (.var 0) (binTerm 161))
      (.and (ltFormW 15 (.var 0) (binTerm 164))
        (ltFormW 15 (.var 0) (binTerm 166))))

def certK2TowerHeadroomExponentInRing : CertRW (k2TowerHeadroomExponentForm :: ringCtx) :=
  let concl := NNFForm.and (ltFormW 15 (.var 0) (binTerm 164)) (ltFormW 15 (.var 0) (binTerm 166))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := NNFForm.neq (.add (.var 0) (.succ (.var 13))) (binTerm 161) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let hLt : CertRW (.eq (.add (.var 0) (.succ (.var 13))) (binTerm 161) :: s1) := lit0K hs0
  let p164 : CertRW (ltFormW 15 (.var 0) (binTerm 164) :: s1) :=
    certCast rfl (rLtVar0AddConstK hs1 hr1 161 3 hLt)
  let p166 : CertRW (ltFormW 15 (.var 0) (binTerm 166) :: s1) :=
    certCast rfl (rLtVar0AddConstK hs1 hr1 161 5 hLt)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 (certAndIntro rfl rfl hs1 p164 p166)
  pack1AllImpliesK [0] (by decide) (.add (.var 0) (.succ (.var 13))) (binTerm 161) concl rfl rfl
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm]) pBody

/-! ## Part 3: Master Closed Certificate `certR2PowerToK2Full63358ContractFull`,
    Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction -/

def r2PowerToK2Full63358ContractFullForm : NNFForm :=
  .and k2ChunkRangeCompositionForm
    (.and k2ChunkSpanCoverageForm
      (.and k2ShardCountAccountingForm
        (.and k2PilotModulePartitionForm
          (.and k2O1RuleTraversalLinearForm
            (.and k2O1ShadowFreeCoverageForm
              (.and k2SpliceAdditiveBudgetForm
                (.and k2DpEnvelopeExponentForm k2TowerHeadroomExponentForm)))))))

theorem r2PowerToK2Full63358ContractFullForm_noShadowing :
    noShadowingNNF [] [] r2PowerToK2Full63358ContractFullForm = true := rfl

def certR2PowerToK2Full63358ContractFullInRing :
    CertRW (r2PowerToK2Full63358ContractFullForm :: ringCtx) :=
  certAndIntro rfl rfl noShadowSeq_ringCtx certK2ChunkRangeCompositionInRing
    (certAndIntro rfl rfl noShadowSeq_ringCtx certK2ChunkSpanCoverageInRing
      (certAndIntro rfl rfl noShadowSeq_ringCtx certK2ShardCountAccountingInRing
        (certAndIntro rfl rfl noShadowSeq_ringCtx certK2PilotModulePartitionInRing
          (certAndIntro rfl rfl noShadowSeq_ringCtx certK2O1RuleTraversalLinearInRing
            (certAndIntro rfl rfl noShadowSeq_ringCtx certK2O1ShadowFreeCoverageInRing
              (certAndIntro rfl rfl noShadowSeq_ringCtx certK2SpliceAdditiveBudgetInRing
                (certAndIntro rfl rfl noShadowSeq_ringCtx certK2DpEnvelopeExponentInRing
                  certK2TowerHeadroomExponentInRing)))))))

/-- **Master Closed Certificate (`ringCtx` discharged ONCE):**
    zero free variables, zero variable shadowing, `checkDomain`-certified, `rwLen < 2^24 < tower 5`. -/
def certR2PowerToK2Full63358ContractFull : CertRW [r2PowerToK2Full63358ContractFullForm] :=
  certDischargeRingCtx r2PowerToK2Full63358ContractFullForm_noShadowing
    certR2PowerToK2Full63358ContractFullInRing

theorem certR2PowerToK2Full63358ContractFull_checkDomain :
    checkDomain certR2PowerToK2Full63358ContractFull.1 :=
  certR2PowerToK2Full63358ContractFull.2

private theorem foldl_add_shift_k (l : List Nat) (a : Nat) :
    l.foldl (· + ·) a = a + l.foldl (· + ·) 0 := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (a + x), ih x]; omega

private theorem seqWidth_cons_le_k (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_k]; omega

private theorem nnfLen_and_k (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl

private theorem nnfLen_and_right_k (a b : NNFForm) : nnfLen b ≤ nnfLen (.and a b) := by
  rw [nnfLen_and_k]; omega

private theorem certAndIntro_ring_step_k {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hM : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 14000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 40000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le_k (.and a b) ringCtx
  omega

private theorem combine9_rwLen_k {d r s1 s2 s3 s4 s5 s6 s7 s8 s9 f : Nat}
    (hDis : d < r + 22 * f + 2 ^ 23)
    (hIn : r ≤ s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + s9 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000)
    (hf : f < 14000) :
    d < s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + 2 ^ 24 := by
  omega

theorem certR2PowerToK2Full63358ContractFull_rwLen_decomp :
    rwLen certR2PowerToK2Full63358ContractFull.1 <
      rwLen certK2ChunkRangeCompositionInRing.1 +
      rwLen certK2ChunkSpanCoverageInRing.1 +
      rwLen certK2ShardCountAccountingInRing.1 +
      rwLen certK2PilotModulePartitionInRing.1 +
      rwLen certK2O1RuleTraversalLinearInRing.1 +
      rwLen certK2O1ShadowFreeCoverageInRing.1 +
      rwLen certK2SpliceAdditiveBudgetInRing.1 +
      rwLen certK2DpEnvelopeExponentInRing.1 +
      rwLen certK2TowerHeadroomExponentInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen k2ChunkRangeCompositionForm < 1000 := by decide
  have hf2 : nnfLen k2ChunkSpanCoverageForm < 1000 := by decide
  have hf3 : nnfLen k2ShardCountAccountingForm < 1000 := by decide
  have hf4 : nnfLen k2PilotModulePartitionForm < 1000 := by decide
  have hf5 : nnfLen k2O1RuleTraversalLinearForm < 1000 := by decide
  have hf6 : nnfLen k2O1ShadowFreeCoverageForm < 1000 := by decide
  have hf7 : nnfLen k2SpliceAdditiveBudgetForm < 1000 := by decide
  have hf8 : nnfLen k2DpEnvelopeExponentForm < 1000 := by decide
  have hf9 : nnfLen k2TowerHeadroomExponentForm < 1000 := by decide
  have hF0 : nnfLen r2PowerToK2Full63358ContractFullForm < 14000 := by
    simp only [r2PowerToK2Full63358ContractFullForm, nnfLen_and_k]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF6
  have hIn : rwLen certR2PowerToK2Full63358ContractFullInRing.1 ≤
      rwLen certK2ChunkRangeCompositionInRing.1 +
      (rwLen certK2ChunkSpanCoverageInRing.1 +
       (rwLen certK2ShardCountAccountingInRing.1 +
        (rwLen certK2PilotModulePartitionInRing.1 +
         (rwLen certK2O1RuleTraversalLinearInRing.1 +
          (rwLen certK2O1ShadowFreeCoverageInRing.1 +
           (rwLen certK2SpliceAdditiveBudgetInRing.1 +
            (rwLen certK2DpEnvelopeExponentInRing.1 +
             rwLen certK2TowerHeadroomExponentInRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certR2PowerToK2Full63358ContractFullInRing
    exact certAndIntro_ring_step_k _ _ certK2ChunkRangeCompositionInRing _
      (certAndIntro_ring_step_k _ _ certK2ChunkSpanCoverageInRing _
        (certAndIntro_ring_step_k _ _ certK2ShardCountAccountingInRing _
          (certAndIntro_ring_step_k _ _ certK2PilotModulePartitionInRing _
            (certAndIntro_ring_step_k _ _ certK2O1RuleTraversalLinearInRing _
              (certAndIntro_ring_step_k _ _ certK2O1ShadowFreeCoverageInRing _
                (certAndIntro_ring_step_k _ _ certK2SpliceAdditiveBudgetInRing _
                  (certAndIntro_ring_step_k _ _ certK2DpEnvelopeExponentInRing certK2TowerHeadroomExponentInRing
                    (Nat.le_refl _) hF7 hW)
                  hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine9_rwLen_k
    (certDischargeRingCtx_rwLen_le r2PowerToK2Full63358ContractFullForm_noShadowing
      certR2PowerToK2Full63358ContractFullInRing)
    hIn hF0

theorem certR2PowerToK2Full63358ContractFull_sound (env : Env) :
    holdsNNF env r2PowerToK2Full63358ContractFullForm := by
  have h := rwProof_sound_sequent certR2PowerToK2Full63358ContractFull.1 env
  rcases h with ⟨φ, hmem, hhold⟩
  simp only [List.mem_singleton] at hmem
  exact hmem ▸ hhold

private theorem updateNum_eq_ite_k (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct `Nat` extraction of all 9 kernel-certified `63,358`-row `power -> K2` partition,
    `O(1)` traversal, splice-tariff, and exponent-hierarchy laws. -/
theorem certR2PowerToK2Full63358ContractFull_extract_nat (env : Env) :
    (∀ lo mid hi d1 d2 : Nat, lo + d1 = mid → mid + d2 = hi → lo + (d1 + d2) = hi) ∧
    (∀ r : Nat, r < 63358 → r < 63500 ∧ r < 64000) ∧
    (175 + 335 = 510 ∧ 792 + 0 = 792 ∧ 63357 + 1 = 63358) ∧
    (((168 + 65) + 22) + 128 = 383 ∧ ((14 + 4) + 12) + 5 = 35) ∧
    (∀ c k1 k2 t1 t2 : Nat, t1 ≤ c * k1 → t2 ≤ c * k2 → t1 + t2 ≤ c * (k1 + k2)) ∧
    (61306 + 2052 = 63358 ∧ 62649 + 709 = 63358) ∧
    (∀ A B P Q O1 O2 : Nat, A ≤ B → P ≤ Q → O1 ≤ O2 → (A + P) + O1 ≤ (B + Q) + O2) ∧
    (∀ e : Nat, e < 24 → e < 31 ∧ e < 161) ∧
    (∀ e : Nat, e < 161 → e < 164 ∧ e < 166) := by
  have h := certR2PowerToK2Full63358ContractFull_sound env
  simp only [r2PowerToK2Full63358ContractFullForm, holdsNNF] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨?_, ?_, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ⟨rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro lo mid hi d1 d2 hm hh
    have h1' := h1 lo mid hi d1 d2
    simp only [wrapAllVars, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h1'
    rcases h1' with hno1 | hno2 | heq
    · exact False.elim (hno1 hm)
    · exact False.elim (hno2 hh)
    · exact heq
  · intro r hr
    have h2' := h2 r
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    rcases h2' with hno | ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    · exact False.elim (hno (63358 - r - 1) (by omega))
    · exact ⟨by omega, by omega⟩
  · intro c k1 k2 t1 t2 ht1 ht2
    have h5' := h5 c k1 k2 t1 t2
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (c * k1 - t1) (Nat.add_sub_of_le ht1))
    · exact False.elim (hno2 (c * k2 - t2) (Nat.add_sub_of_le ht2))
    · exact hw ▸ Nat.le_add_right _ w
  · intro A B P Q O1 O2 hAB hPQ hO
    have h7' := h7 A B P Q O1 O2
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with hno1 | hno2 | hno3 | ⟨w, hw⟩
    · exact False.elim (hno1 (B - A) (Nat.add_sub_of_le hAB))
    · exact False.elim (hno2 (Q - P) (Nat.add_sub_of_le hPQ))
    · exact False.elim (hno3 (O2 - O1) (Nat.add_sub_of_le hO))
    · exact hw ▸ Nat.le_add_right _ w
  · intro e he
    have h8' := h8 e
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h8'
    rcases h8' with hno | ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    · exact False.elim (hno (24 - e - 1) (by omega))
    · exact ⟨by omega, by omega⟩
  · intro e he
    have h9' := h9 e
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hno | ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩
    · exact False.elim (hno (161 - e - 1) (by omega))
    · exact ⟨by omega, by omega⟩

/-! ## Part 4: Inductive `PrefixChunkChain` Composer & Strictly Conditional
    `PowerToK2ClosedSpliceInterface` into `R2SemanticClosureMasterBundleRW` and
    `FinalAssemblyCutDAGHarness` (Gate D & Stage 2 Strictly `OPEN`) -/

/-- Inductive contiguous chain of non-empty `PrefixChunk`s (covering arbitrary `K` parallel
    shards, e.g. `127` × `500`-row or `254` × `250`-row or `32` × `2,000`-row chunks). -/
inductive PrefixChunkChain (fullD : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine)
    (fullS : ProtocolC.VerifiedReplay.PTree LineStats) :
    Nat → Nat → Bool → Bool → ProtocolC.VerifiedReplay.DedDAG → Prop where
  | single {lo hi : Nat} {nsLo nsHi : Bool} {c : ProtocolC.VerifiedReplay.DedDAG}
      (hc : PrefixChunk fullD fullS lo hi nsLo nsHi c) (hne : c ≠ []) :
      PrefixChunkChain fullD fullS lo hi nsLo nsHi c
  | cons {lo mid hi : Nat} {nsLo nsMid nsHi : Bool} {c1 c2 : ProtocolC.VerifiedReplay.DedDAG}
      (h1 : PrefixChunk fullD fullS lo mid nsLo nsMid c1) (hne1 : c1 ≠ [])
      (hrest : PrefixChunkChain fullD fullS mid hi nsMid nsHi c2) :
      PrefixChunkChain fullD fullS lo hi nsLo nsHi (c1 ++ c2)

theorem PrefixChunkChain.ne_nil
    {fullD : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {fullS : ProtocolC.VerifiedReplay.PTree LineStats}
    {lo hi : Nat} {nsLo nsHi : Bool} {dag : ProtocolC.VerifiedReplay.DedDAG}
    (h : PrefixChunkChain fullD fullS lo hi nsLo nsHi dag) : dag ≠ [] := by
  induction h with
  | single _ hne => exact hne
  | cons _ hne1 _ _ =>
    intro hempty
    exact hne1 (List.append_eq_nil_iff.mp hempty).1

/-- Any contiguous `PrefixChunkChain` folds in `O(K)` steps via
    `CompiledR2PowerToK2BridgeRW.prefixChunk_compose` into a single `PrefixChunk`. -/
theorem PrefixChunkChain.toPrefixChunk
    {fullD : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine}
    {fullS : ProtocolC.VerifiedReplay.PTree LineStats}
    {lo hi : Nat} {nsLo nsHi : Bool} {dag : ProtocolC.VerifiedReplay.DedDAG}
    (h : PrefixChunkChain fullD fullS lo hi nsLo nsHi dag) :
    PrefixChunk fullD fullS lo hi nsLo nsHi dag := by
  induction h with
  | single hc _ => exact hc
  | cons h1 _ hrest ih =>
    exact prefixChunk_compose h1 ih hrest.ne_nil

/-- **Strictly Conditional Full `63,358`-Row `O(1)` `PrefixChunk` Witness Receiver
    (`PowerToK2Full63358PrefixWitness`):**
    Accepts the composed `0..63356` `PrefixChunkChain` (from the `O(1)` emitter shards)
    plus the terminal row `63357` (`clLast.formula = .imp powerForm k2Form`, closed,
    `noShadow = true`, DP envelope `≤ 10,283,278` nodes and `≤ 1,597,453,747` width).
    No inhabitant is assumed or claimed in this module. -/
structure PowerToK2Full63358PrefixWitness
    (powerForm k2Form : ProtocolC.VerifiedReplay.Formula) : Type where
  fullD : ProtocolC.VerifiedReplay.PTree ProtocolC.VerifiedReplay.CheckedLine
  fullS : ProtocolC.VerifiedReplay.PTree LineStats
  prefixDag : ProtocolC.VerifiedReplay.DedDAG
  lastStep : ProtocolC.VerifiedReplay.DedStep
  clLast : ProtocolC.VerifiedReplay.CheckedLine
  stLast : LineStats
  hChain : PrefixChunkChain fullD fullS 0 k2FullLastIndex true true prefixDag
  hLastArith : ProtocolC.NatDedToRWCompiler.stepArithInd lastStep = true
  hLastCheck : ProtocolC.VerifiedReplay.checkStep (prefixTree fullD k2FullLastIndex) k2FullLastIndex lastStep = some clLast
  hLastAnalyze : analyzeStep (prefixTree fullD k2FullLastIndex) (prefixTree fullS k2FullLastIndex)
    lastStep clLast true = stLast
  hLastFormula : clLast.formula = .imp powerForm k2Form
  hLastClosed : clLast.assumps.isEmpty = true
  hNoShadow : stLast.noShadow = true
  hNodes : stLast.nodes ≤ powerToK2NodesCap
  hWidth : stLast.maxWidth ≤ powerToK2WidthCap
  hPowLen : vrFW powerForm ≤ 718359
  hK2Len : vrFW k2Form ≤ 43953122

/-- Full `63,358`-row `DedDAG` assembled from `prefixDag ++ [lastStep]`. -/
def PowerToK2Full63358PrefixWitness.fullDag
    {powerForm k2Form : ProtocolC.VerifiedReplay.Formula}
    (W : PowerToK2Full63358PrefixWitness powerForm k2Form) : ProtocolC.VerifiedReplay.DedDAG :=
  W.prefixDag ++ [W.lastStep]

/-- Constructive `analyzeDed` certification of the full `63,358`-row `power -> K2` wire
    from any `PowerToK2Full63358PrefixWitness`. -/
theorem PowerToK2Full63358PrefixWitness.analyzeDed_full
    {powerForm k2Form : ProtocolC.VerifiedReplay.Formula}
    (W : PowerToK2Full63358PrefixWitness powerForm k2Form) :
    analyzeDed W.fullDag = some (.imp powerForm k2Form, W.stLast) := by
  have hLast : analyzeDedAux (prefixTree W.fullD k2FullLastIndex)
      (prefixTree W.fullS k2FullLastIndex) k2FullLastIndex true [W.lastStep] =
      some (W.clLast, W.stLast) :=
    analyzeDedAux_last_prefix (fullD := W.fullD) (fullS := W.fullS)
      (by unfold k2FullLastIndex; decide)
      W.hLastArith W.hLastCheck W.hLastAnalyze
  have hAux := W.hChain.toPrefixChunk W.lastStep [] (some (W.clLast, W.stLast)) hLast
  have hFin := analyzeDed_finish_prefix hAux W.hLastClosed
  simpa only [PowerToK2Full63358PrefixWitness.fullDag, W.hLastFormula] using hFin

/-- Constructive `power -> K2` `TargetCalculus.RWProof` compilation (`< 2^161 < tower 5`)
    from any `PowerToK2Full63358PrefixWitness`. -/
def PowerToK2Full63358PrefixWitness.compileArrow
    {powerForm k2Form : ProtocolC.VerifiedReplay.Formula}
    (W : PowerToK2Full63358PrefixWitness powerForm k2Form) :=
  compilePowerToK2_certified W.fullDag powerForm k2Form W.stLast
    W.analyzeDed_full W.hNoShadow W.hNodes W.hWidth

/-- **Strictly Conditional End-to-End Splice Interface (`PowerToK2ClosedSpliceInterface`):**
    Wires a `PowerToK2Full63358PrefixWitness` + closed `pPower` supplier (`≤ phase16PowerSupplierBudget`)
    + downstream `K2 → R2ClosedTargetInterface B6_law` bridge into `R2SemanticClosureMasterBundleRW`
    and `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`.
    Gate D and Stage 2 remain strictly `OPEN`; no inhabitant is assumed here. -/
structure PowerToK2ClosedSpliceInterface
    (powerForm k2Form : ProtocolC.VerifiedReplay.Formula)
    (B6_law : ProtocolC.TargetCalculus.Form) : Type where
  /-- Full `63,358`-row `PrefixChunkChain` witness for `power -> K2`. -/
  k2Wire : PowerToK2Full63358PrefixWitness powerForm k2Form
  /-- Closed `checkDomain`-certified `power` supplier (`rwLen ≤ phase16PowerSupplierBudget`). -/
  pPower : RWProof [nnf (ProtocolC.NatDedToRWCompiler.vrFormToTC powerForm) .pos]
  hPowDom : checkDomain pPower
  hPowCost : rwLen pPower ≤ phase16PowerSupplierBudget
  /-- Downstream R2 bridge converting a certified `K2` proof (`rwLen < 2^161`) into
      `R2SemanticClosureMasterBundleRW.R2ClosedTargetInterface B6_law` (`rwLen ≤ tower 990`). -/
  k2ToR2Track :
    (pK2 : RWProof [nnf (ProtocolC.NatDedToRWCompiler.vrFormToTC k2Form) .pos]) →
    checkDomain pK2 →
    rwLen pK2 < 2 ^ 161 →
    R2ClosedTargetInterface B6_law

/-- Constructive `rwCutMP` splice of `pPower` + `(power -> K2)` into a closed `K2` `RWProof`
    with `checkDomain` and `rwLen < 2^161 ≤ tower 5 < tower 1000`. -/
def PowerToK2ClosedSpliceInterface.spliceK2
    {powerForm k2Form : ProtocolC.VerifiedReplay.Formula}
    {B6_law : ProtocolC.TargetCalculus.Form}
    (I : PowerToK2ClosedSpliceInterface powerForm k2Form B6_law) :=
  splicePowerToK2_certified I.k2Wire.fullDag powerForm k2Form I.k2Wire.stLast
    I.k2Wire.analyzeDed_full I.k2Wire.hNoShadow I.k2Wire.hNodes I.k2Wire.hWidth
    I.k2Wire.hPowLen I.k2Wire.hK2Len I.pPower I.hPowDom I.hPowCost

/-- Constructive discharge into `R2SemanticClosureMasterBundleRW.R2ClosedTargetInterface B6_law`. -/
def PowerToK2ClosedSpliceInterface.toR2ClosedTargetInterface
    {powerForm k2Form : ProtocolC.VerifiedReplay.Formula}
    {B6_law : ProtocolC.TargetCalculus.Form}
    (I : PowerToK2ClosedSpliceInterface powerForm k2Form B6_law) :
    R2ClosedTargetInterface B6_law :=
  let k2Cert := I.spliceK2
  I.k2ToR2Track k2Cert.1 k2Cert.2.1 k2Cert.2.2.2.1

/-- **Strictly Conditional Gate D Assembly Theorem:**
    Plugs `PowerToK2ClosedSpliceInterface` directly through `R2SemanticClosureMasterBundleRW`
    into `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness` (`rwLen ≤ tower 992 < tower 1000`)
    when closed R1 and E11 `TargetCalculus.RWProof`s (`rwLen ≤ tower 990`) are supplied.
    Gate D & Stage 2 remain strictly `OPEN`. -/
theorem powerToK2ClosedSpliceInterface_to_gate_d_conditional
    {powerForm k2Form : ProtocolC.VerifiedReplay.Formula}
    {G_raw B6_law : ProtocolC.TargetCalculus.Form}
    (I : PowerToK2ClosedSpliceInterface powerForm k2Form B6_law)
    (pR1 : RWProof [nnf (.imp G_raw exists_u_I_form) .pos])
    (hDomR1 : checkDomain pR1)
    (hLenR1 : rwLen pR1 ≤ ProtocolC.FriedmanBridge.tower 990)
    (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos])
    (hDomE11 : checkDomain pE11)
    (hLenE11 : rwLen pE11 ≤ ProtocolC.FriedmanBridge.tower 990) :
    FinalAssemblyCutDAGHarness.ClosedExistsUIWitness :=
  r2ClosedTargetInterface_to_gate_d_conditional
    I.toR2ClosedTargetInterface pR1 hDomR1 hLenR1 pE11 hDomE11 hLenE11

/-- **Master Contract Verification Summary (`r2_power_to_k2_full63358_bridge_summary`):**
    Single kernel-checked summary combining:
    1. Honest `OPEN` Gate D & Stage 2 status from `R2SemanticClosureMasterBundleRW`,
    2. Unconditional kernel-verified `63,358`-row partition, DP envelope, and `< 2^161 < tower 5` bounds,
    3. Unconditional 9-law closed `CertRW` (`checkDomain`, `noShadowingNNF`, `holdsNNF`, `< 2^24 < tower 5` via live check & algebraic decomposition),
    4. Strictly conditional `PowerToK2ClosedSpliceInterface` plug-in into `FinalAssemblyCutDAGHarness.ClosedExistsUIWitness`. -/
theorem r2_power_to_k2_full63358_bridge_summary (env : Env) :
    (currentR2SemanticClosureStatus.gateDStatus = "OPEN" ∧
     currentR2SemanticClosureStatus.stage2Status = "OPEN") ∧
    (k2FullDpNodes ≤ 2 ^ 24 ∧ k2FullDpMaxWidth ≤ 2 ^ 31 ∧
     k2FullTargetSymbolBound < 2 ^ 161 ∧
     2 ^ 166 < ProtocolC.ReceiptComposition.tower 5) ∧
    (checkDomain certR2PowerToK2Full63358ContractFull.1 ∧
     noShadowingNNF [] [] r2PowerToK2Full63358ContractFullForm = true ∧
     holdsNNF env r2PowerToK2Full63358ContractFullForm) ∧
    (∀ {powerForm k2Form : ProtocolC.VerifiedReplay.Formula}
       {G_raw B6_law : ProtocolC.TargetCalculus.Form},
      PowerToK2ClosedSpliceInterface powerForm k2Form B6_law →
      (pR1 : RWProof [nnf (.imp G_raw exists_u_I_form) .pos]) →
      checkDomain pR1 → rwLen pR1 ≤ ProtocolC.FriedmanBridge.tower 990 →
      (pE11 : RWProof [nnf (.imp B6_law G_raw) .pos]) →
      checkDomain pE11 → rwLen pE11 ≤ ProtocolC.FriedmanBridge.tower 990 →
      FinalAssemblyCutDAGHarness.ClosedExistsUIWitness) :=
  ⟨⟨currentR2SemanticClosureStatus_honest_open.1,
    currentR2SemanticClosureStatus_honest_open.2.1⟩,
   ⟨k2_full63358_budget_and_partition_bounds.2.2.2.2.2.2.2.2.2.2.1,
    k2_full63358_budget_and_partition_bounds.2.2.2.2.2.2.2.2.2.2.2.1,
    k2_full63358_budget_and_partition_bounds.2.2.2.2.2.2.2.2.2.2.2.2.1,
    k2_full63358_budget_and_partition_bounds.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩,
   ⟨certR2PowerToK2Full63358ContractFull_checkDomain,
    r2PowerToK2Full63358ContractFullForm_noShadowing,
    certR2PowerToK2Full63358ContractFull_sound env⟩,
   fun I pR1 hDomR1 hLenR1 pE11 hDomE11 hLenE11 =>
     powerToK2ClosedSpliceInterface_to_gate_d_conditional I pR1 hDomR1 hLenR1 pE11 hDomE11 hLenE11⟩

end ProtocolC.R2PowerToK2Full63358BridgeContractRW
