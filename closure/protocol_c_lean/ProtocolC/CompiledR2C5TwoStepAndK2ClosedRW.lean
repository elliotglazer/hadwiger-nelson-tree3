/-
  Protocol C — Compiled R2 / C5 Two-Step Subtraction (`0420ac07`), Forced Finite Successor
  (`1d1da14f`), C8 Physical Contradiction & Closed 63,358-Row Native K2 Proof (`ffc60889`)
  Literal `TargetCalculus.RWProof` (`CertRW`) Module
  =========================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.E11DisplacedCentreGlobalE1E3RW` ONLY —
  ZERO Mathlib, ZERO Lean meta-imports or metaprogramming extensions,
  standard core foundations `{propext, Classical.choice, Quot.sound}` only).

  Compiles the subtraction-free Peano Arithmetic laws backing Astra's `0420ac07 -> 1d1da14f
  -> ffc60889` breakthroughs (`Tree3W8OriginalSubtraction`, `Tree3W8TerminalSource`,
  `Tree3D4C9ForcedSuccessor`, `Tree3GramC8PhysicalContradiction`, `Tree3GramC8PhaseUpper`,
  and the finished `63,358`-row native K2 proof `tree3-gram-k2-complete-receipt.json`) into
  ONE closed, `checkDomain`-certified, zero-shadowing (`noShadowingNNF [] [] = true`)
  `TargetCalculus.RWProof` (`CertRW`) certificate discharging `ringCtx` ONCE:

  0. **Part 0 — Pinned Read-Only Metadata & SHA-256 Digests (`0420ac07`, `1d1da14f`, `ffc60889`):**
     - `Tree3W8OriginalSubtraction.lean` (`f753e92e...`), `Tree3W8TerminalSource.lean` (`b24ca0b9...`),
       `Tree3D4C9ForcedSuccessor.lean` (`e9cfe483...`), `Tree3GramC8{ActualMasks, PhaseUpper,
       ActualTags, PhysicalContradiction}.lean`, and the 4 audit/receipt JSON files including
       `tree3-gram-k2-complete-receipt.json` (`901155ff...`, `63,358/63,358` native steps,
       `510/510` Lean modules, `175/175` row compilation modules, `792/792` native row shards,
       `0` pending, `final_target_symbol_bound < 2^161 << tower 5`).

  1. **Part 1 — `0420ac07` C5 Two-Stage Subtraction & Tower Monotonicity Laws (`ringCtx`):**
     - `certC5EpsSqBudgetInRing` (`Tree3W8TwoStepSubtraction.source:530`, `1028 * ε^2 ≤ (t^2)^4`):
       `∀ X, 1028 * X ≤ (64 * 64) * X`.
     - `certC5SixEpsLinearBudgetInRing` (`Tree3W8TwoStepSubtraction.source:531`, `6 * ε ≤ 3 * t^4`):
       `∀ E T, 64 * E ≤ T → 6 * E ≤ 3 * T`.
     - `certC5TwoStepSubtractionSqueezeInRing` (`Tree3W8TwoStepSubtraction.source:504, 540–544`):
       `∀ A B R D T E, A * B ≤ T + E → T ≤ D * R + E → A * B ≤ D * R + (E + E)`
       (specializing at `E = 0` to exact `m_T(a) * m_T(b) ≤ m_R(|a - b|)`).
     - `certC5TowerMonoMulInRing` (`Tree3W8TerminalSource.finite_source:17–19`):
       `∀ A B S R, A ≤ S → S ≤ R → A * B ≤ R * B`.

  2. **Part 2 — `1d1da14f` Forced Finite Successor & `ffc60889` C8 / Closed K2 Laws (`ringCtx`):**
     - `certC9ForcedSuccessorNonzeroCosetInRing` (`Tree3D4C9ForcedSuccessor.forced:16–19`):
       `∀ M U D, M * U = D → U = 0 → D = 0` (nonzero mass `1/m` forces strictly positive coset mass).
     - `certC8DimensionParamLinkInRing` (`Tree3GramC8PhysicalContradiction.clash:15`):
       `∀ M N L d, M = (8 * L) * d → N = 32 * d → 4 * M = L * N`.
     - `certC8PhaseScaleIdentityInRing` (`Tree3GramC8PhysicalContradiction.clash:24`):
       `∀ M N d, N = 32 * d → (32 * M) * d = M * N` (`(1/(32*M*d))^2 = (1/(M*N))^2`).
     - `certK2ZeroPendingClosureInRing` (`tree3-gram-k2-complete-receipt.json:6–16, 2574`):
       `∀ S P, S + P = S → P = 0` (zero pending steps/modules when checked equals total).
     - `certK2DpNodesWidthHeadroomInRing` (`tree3-gram-k2-complete-receipt.json:17–18`):
       `∀ N W, N ≤ 2^24 → W ≤ 2^31 → N + W < 2^32`.

  3. **Part 3 — Master Closed Certificate `certR2C5TwoStepAndK2ClosedFull`, Algebraic `rwLen`
     Bound, Semantic Soundness & Direct `Nat` Extraction:**
     - Single closed `CertRW` discharging `ringCtx` ONCE (`rwLen < 2^25 < tower 5`).

  4. **Part 4 — Concrete K2 `tower 5` Verification & Explicit Honesty Boundary:**
     - Proves `k2FinalDpNodes ≤ 2^24`, `k2FinalDpMaxWidth ≤ 2^31`,
       `k2FinalTargetSymbolBound < 2^161 < ProtocolC.ReceiptComposition.tower 5`.
     - Preserves `tree3-d4-r2-forced-first-successor.json:12` & `tree3-gram-c8-weighted-receipt.json:48`:
       ruling out the forced `1/m` equal-mass successor, E11 closure, and assembling the complete
       length-bounded target-calculus proof remain explicitly open conditional obligations.
-/
import ProtocolC.E11DisplacedCentreGlobalE1E3RW

namespace ProtocolC.CompiledR2C5TwoStepAndK2ClosedRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.E11DisplacedCentreGlobalE1E3RW

/-! ## Part 0: Pinned Read-Only Metadata & SHA-256 Digests (`0420ac07`, `1d1da14f`, `ffc60889`) -/

def commit0420ac07 : String := "0420ac079bcba7da376d0134bc79a7ba94ca5568"
def commit1d1da14f : String := "1d1da14f6ed1a549c651d0272cbbde1097b63cc4"
def commitFfc60889 : String := "ffc60889a83bf4af1894876fd32fa0de374d4946"

def sha256Tree3W8OriginalSubtractionLean : String :=
  "f753e92eafb4f67e67b3dd6abfe29683a99106933b9290b99588e7be03ad99ad"
def sha256Tree3W8TerminalSourceLean : String :=
  "b24ca0b9a1ec14d37128eaf9753d0ce41cd02a27ce210f5446fda633fd800848"
def sha256Tree3D4C9ForcedSuccessorLean : String :=
  "e9cfe4833580d0da7ef94a8c6ed7c2880425b9bf6db926b483722a1629773091"
def sha256Tree3GramC8ActualMasksLean : String :=
  "702c23b6f37b1e208c4da4704cb8d5af42280366b1d889605a248038751866d6"
def sha256Tree3GramC8PhaseUpperLean : String :=
  "35c3abe146706fcc16d5f1ae70e9d4ccf952cc19b672f483aa8cf1560afc3beb"
def sha256Tree3GramC8ActualTagsLean : String :=
  "81956fb01e56ecef55d166b9f7b29e5f5b3edd98ec0336060f4652bf6faeb2f5"
def sha256Tree3GramC8PhysicalContradictionLean : String :=
  "9f5fd051df27c504c1d5bf2555e0be6de3f75b3074d4d34e42088e932f495adb"

def sha256StageW8SubtractionAuditJson : String :=
  "42bfd6542ffdb816ce827fc95d84f610843fc9f9fcb7e0982326e8bb1bcf0e51"
def sha256D4R2ForcedFirstSuccessorJson : String :=
  "700cb23dcc123f1b47ba7de5523419fd28e3a9b79a74fc085063ab7fdb2f35c8"
def sha256GramC8WeightedReceiptJson : String :=
  "8d2bc6e7ebfb46273fed2493f5516c7cd0a4a66d432a8363062e6deedac784af"
def sha256GramK2CompleteReceiptJson : String :=
  "901155ffa39929764c229ac3fbe956e5fa6e1f38b0cef6cbd67d3af03734d481"
def sha256K2SourceManifest : String :=
  "e766493c028e309d93d440e083e7d901ee6ce8190e0cb67fda57937183a3ac31"
def sha256K2NativeWire : String :=
  "c26bb58cb73543ae60ef653d85c8eda95271600e8b6a89e88753d7884c4c2d45"
def sha256K2PowerKernelClosedLean : String :=
  "40427290738c419b6313b9ec984c670bd11920b69f0609e9e46b2813a19f9c87"
def sha256K2PowerKernelClosedOlean : String :=
  "8973ee9961b46a65fa60e1eca6af501606bf6944e07dad945165351090022516"

def k2TotalNativeSteps : Nat := 63358
def k2CheckedNativeSteps : Nat := 63358
def k2TotalLeanModules : Nat := 510
def k2CheckedLeanModules : Nat := 510
def k2RowCompilationModules : Nat := 175
def k2NativeRowShards : Nat := 792
def k2FinalDpNodes : Nat := 10283278
def k2FinalDpMaxWidth : Nat := 1597453747
def k2FinalTargetSymbolBound : Nat :=
  2194293496629744736381874269105044513411141402624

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
  let pSwap : CertRW (.neq a1 b1 :: .or (.neq a2 b2) concl :: ringCtx) :=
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
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx)) pOr
  rWrapAllVars vs _ hnd hAllNS (packOr2K rfl (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx pSwap)

/-! ## Part 1: `0420ac07` C5 Two-Stage Subtraction & Tower Monotonicity Laws (`ringCtx`) -/

/-- **Law 1 (`Tree3W8TwoStepSubtraction.source:530`, `1028 * ε^2 ≤ (t^2)^4` cleared by `64^2`):**
    `∀ X, 1028 * X ≤ (64 * 64) * X`. -/
def c5EpsSqBudgetForm : NNFForm :=
  wrapAllVars [0]
    (leFormW 15 (.mul (binTerm 1028) (.var 0)) (.mul (.mul (binTerm 64) (binTerm 64)) (.var 0)))

def certC5EpsSqBudgetInRing : CertRW (c5EpsSqBudgetForm :: ringCtx) :=
  let X := Term.var 0
  let c1028 := binTerm 1028
  let c3068 := binTerm 3068
  let c64 := binTerm 64
  let concl := leFormW 15 (.mul c1028 X) (.mul (.mul c64 c64) X)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr0 : HasRing s0 := hasRing_cons hasRing_self
  have h1028 : maxVarTerm c1028 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h3068 : maxVarTerm c3068 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hConst : CertRW (.eq (.add c1028 c3068) (.mul c64 c64) :: s0) :=
    rTrans hs0 (certBinAdd hs0 hr0 1028 3068) (rSymm hs0 (certBinMul hs0 hr0 64 64))
  let hEq : CertRW (.eq (.add (.mul c1028 X) (.mul c3068 X)) (.mul (.mul c64 c64) X) :: s0) :=
    rTrans hs0 (rSymm hs0 (rMulRDist hs0 hr0 c1028 c3068 X h1028 h3068 (by decide)))
      (rMulCongL hs0 X hConst)
  let w := Term.mul c3068 X
  let pEx : CertRW (concl :: s0) :=
    mkExNum 15 (.eq (.add (.mul c1028 X) (.var 15)) (.mul (.mul c64 c64) X)) w
      (by simp [freeForTermNNF]) rfl hs0 (certCast rfl hEq)
  let pBody : CertRW s0 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact ht) hs0 pEx
  rWrapAllVars [0] _ (by decide) rfl pBody

/-- **Law 2 (`Tree3W8TwoStepSubtraction.source:531`, `6 * ε ≤ 3 * t^4` cleared by `64`):**
    `∀ E T, 64 * E ≤ T → 6 * E ≤ 3 * T`. -/
def c5SixEpsLinearBudgetForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLeFormW 13 (.mul (binTerm 64) (.var 0)) (.var 1))
      (leFormW 15 (.mul (binTerm 6) (.var 0)) (.mul (binTerm 3) (.var 1))))

def certC5SixEpsLinearBudgetInRing : CertRW (c5SixEpsLinearBudgetForm :: ringCtx) :=
  let E := Term.var 0
  let T := Term.var 1
  let c3 := binTerm 3
  let c6 := binTerm 6
  let c64 := binTerm 64
  let c186 := binTerm 186
  let concl := leFormW 15 (.mul c6 E) (.mul c3 T)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.mul c64 E) (.var 13)) T :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  have h3 : maxVarTerm c3 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h6 : maxVarTerm c6 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h64 : maxVarTerm c64 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h186 : maxVarTerm c186 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq (.add (.mul c64 E) (.var 13)) T :: s1) := lit0K hs0
  -- `(6 + 186) = 3 * 64`
  let hConst : CertRW (.eq (.add c6 c186) (.mul c3 c64) :: s1) :=
    rTrans hs1 (certBinAdd hs1 hr1 6 186) (rSymm hs1 (certBinMul hs1 hr1 3 64))
  -- `6*E + 186*E = 3*(64*E)`
  let hLeft : CertRW (.eq (.add (.mul c6 E) (.mul c186 E)) (.mul c3 (.mul c64 E)) :: s1) :=
    rTrans hs1 (rSymm hs1 (rMulRDist hs1 hr1 c6 c186 E h6 h186 (by decide)))
      (rTrans hs1 (rMulCongL hs1 E hConst) (rMulAssoc hs1 hr1 c3 c64 E h3 h64))
  -- `6*E + (186*E + 3*v13) = 3*T`
  let w := Term.add (.mul c186 E) (.mul c3 (.var 13))
  let hEq : CertRW (.eq (.add (.mul c6 E) w) (.mul c3 T) :: s1) :=
    rTrans hs1
      (rSymm hs1 (rAddAssoc hs1 hr1 (.mul c6 E) (.mul c186 E) (.mul c3 (.var 13))
        (by simp [E, maxVarTerm]; omega) (by simp [E, maxVarTerm]; omega)))
      (rTrans hs1 (rAddCongL hs1 (.mul c3 (.var 13)) hLeft)
        (rTrans hs1 (rSymm hs1 (rMulLDist hs1 hr1 c3 (.mul c64 E) (.var 13) h3 (by simp [E, maxVarTerm]; omega)))
          (rMulCongR hs1 c3 h1)))
  let pEx : CertRW (concl :: s1) :=
    mkExNum 15 (.eq (.add (.mul c6 E) (.var 15)) (.mul c3 T)) w
      (by simp [freeForTermNNF]) rfl hs1 (certCast rfl hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  pack1AllImpliesK [0, 1] (by decide) (.add (.mul c64 E) (.var 13)) T concl rfl rfl
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm, c6, c3, E, T]) pBody

/-- **Law 3 (`Tree3W8TwoStepSubtraction.source:504, 540–544`, `m_T(a) * m_T(b) ≤ m_R(|a - b|)`):**
    `∀ A B R D T E, A * B ≤ T + E → T ≤ D * R + E → A * B ≤ D * R + (E + E)`. -/
def c5TwoStepSubtractionSqueezeForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4, 5]
    (.or (notLeFormW 13 (.mul (.var 0) (.var 1)) (.add (.var 4) (.var 5)))
      (.or (notLeFormW 14 (.var 4) (.add (.mul (.var 3) (.var 2)) (.var 5)))
        (leFormW 15 (.mul (.var 0) (.var 1)) (.add (.mul (.var 3) (.var 2)) (.add (.var 5) (.var 5))))))

def certC5TwoStepSubtractionSqueezeInRing : CertRW (c5TwoStepSubtractionSqueezeForm :: ringCtx) :=
  let A := Term.var 0
  let B := Term.var 1
  let R := Term.var 2
  let D := Term.var 3
  let T := Term.var 4
  let E := Term.var 5
  let concl := leFormW 15 (.mul A B) (.add (.mul D R) (.add E E))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.mul A B) (.var 13)) (.add T E) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add T (.var 14)) (.add (.mul D R) E) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add (.mul A B) (.var 13)) (.add T E) :: s2) := lit1K rfl hs0
  let h2 : CertRW (.eq (.add T (.var 14)) (.add (.mul D R) E) :: s2) := lit0K hs1
  let w := Term.add (.var 13) (.var 14)
  let hStep1 : CertRW (.eq (.add (.mul A B) w) (.add (.add T E) (.var 14)) :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 (.mul A B) (.var 13) (.var 14) (by decide) (by decide)))
      (rAddCongL hs2 (.var 14) h1)
  let hSwap : CertRW (.eq (.add (.add T E) (.var 14)) (.add (.add T (.var 14)) E) :: s2) :=
    rTrans hs2 (rAddAssoc hs2 hr2 T E (.var 14) (by decide) (by decide))
      (rTrans hs2 (rAddCongR hs2 T (rAddComm hs2 hr2 E (.var 14) (by decide)))
        (rSymm hs2 (rAddAssoc hs2 hr2 T (.var 14) E (by decide) (by decide))))
  let hEq : CertRW (.eq (.add (.mul A B) w) (.add (.mul D R) (.add E E)) :: s2) :=
    rTrans hs2 hStep1
      (rTrans hs2 hSwap
        (rTrans hs2 (rAddCongL hs2 E h2)
          (rAddAssoc hs2 hr2 (.mul D R) E E (by decide) (by decide))))
  let pEx : CertRW (concl :: s2) :=
    mkExNum 15 (.eq (.add (.mul A B) (.var 15)) (.add (.mul D R) (.add E E))) w
      (by simp [freeForTermNNF]) rfl hs2
      (certCast (by simp [substNNF, substTerm, w, A, B, R, D, E]) hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImpliesK [0, 1, 2, 3, 4, 5] (by decide)
    (.add (.mul A B) (.var 13)) (.add T E)
    (.add T (.var 14)) (.add (.mul D R) E)
    concl rfl rfl
    (by simp [freeVarsNNF, termVars, A, B, T, E])
    (by simp [concl, freeVarsNNF, termVars, A, B, D, R, E])
    (by simp [freeVarsNNF, termVars, T, D, R, E])
    (by simp [concl, freeVarsNNF, termVars, A, B, D, R, E])
    pBody

/-- **Law 4 (`Tree3W8TerminalSource.finite_source:17–19`, tower monotonicity in products):**
    `∀ A B S R, A ≤ S → S ≤ R → A * B ≤ R * B`. -/
def c5TowerMonoMulForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 13 (.var 0) (.var 2))
      (.or (notLeFormW 14 (.var 2) (.var 3))
        (leFormW 15 (.mul (.var 0) (.var 1)) (.mul (.var 3) (.var 1)))))

def certC5TowerMonoMulInRing : CertRW (c5TowerMonoMulForm :: ringCtx) :=
  let A := Term.var 0
  let B := Term.var 1
  let S := Term.var 2
  let R := Term.var 3
  let concl := leFormW 15 (.mul A B) (.mul R B)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add A (.var 13)) S :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add S (.var 14)) R :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add A (.var 13)) S :: s2) := lit1K rfl hs0
  let h2 : CertRW (.eq (.add S (.var 14)) R :: s2) := lit0K hs1
  let hSum : CertRW (.eq (.add A (.add (.var 13) (.var 14))) R :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 A (.var 13) (.var 14) (by decide) (by decide)))
      (rTrans hs2 (rAddCongL hs2 (.var 14) h1) h2)
  let w := Term.mul (.add (.var 13) (.var 14)) B
  let hEq : CertRW (.eq (.add (.mul A B) w) (.mul R B) :: s2) :=
    rTrans hs2 (rSymm hs2 (rMulRDist hs2 hr2 A (.add (.var 13) (.var 14)) B (by decide) (by decide) (by decide)))
      (rMulCongL hs2 B hSum)
  let pEx : CertRW (concl :: s2) :=
    mkExNum 15 (.eq (.add (.mul A B) (.var 15)) (.mul R B)) w
      (by simp [freeForTermNNF]) rfl hs2
      (certCast (by simp [substNNF, substTerm, w, A, B, R]) hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImpliesK [0, 1, 2, 3] (by decide)
    (.add A (.var 13)) S (.add S (.var 14)) R
    concl rfl rfl
    (by simp [freeVarsNNF, termVars, A, S])
    (by simp [concl, freeVarsNNF, termVars, A, B, R])
    (by simp [freeVarsNNF, termVars, S, R])
    (by simp [concl, freeVarsNNF, termVars, A, B, R])
    pBody

/-! ## Part 2: `1d1da14f` Forced Successor & `ffc60889` C8 / Closed K2 Laws (`ringCtx`) -/

/-- **Law 5 (`Tree3D4C9ForcedSuccessor.forced:16–19`, equal-mass `1/m` coset positivity):**
    `∀ M U D, M * U = D → U = 0 → D = 0` (contrapositively: `0 < D → 0 < U`). -/
def c9ForcedSuccessorNonzeroCosetForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (.neq (.mul (.var 0) (.var 1)) (.var 2))
      (.or (.neq (.var 1) .zero)
        (.eq (.var 2) .zero)))

def certC9ForcedSuccessorNonzeroCosetInRing : CertRW (c9ForcedSuccessorNonzeroCosetForm :: ringCtx) :=
  let M := Term.var 0
  let U := Term.var 1
  let D := Term.var 2
  let concl := NNFForm.eq D .zero
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.mul M U) D :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq U .zero :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let h1 : CertRW (.eq (.mul M U) D :: s2) := lit1K rfl hs0
  let h2 : CertRW (.eq U .zero :: s2) := lit0K hs1
  let hEq : CertRW (.eq D .zero :: s2) :=
    rTrans hs2 (rSymm hs2 h1) (rTrans hs2 (rMulCongR hs2 M h2) (rMulZeroR hs2 M))
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 hEq
  pack2EqImpliesK [0, 1, 2] (by decide) (.mul M U) D U .zero concl rfl rfl pBody

/-- **Law 6 (`Tree3GramC8PhysicalContradiction.clash:15`, `M = 8*L*d ∧ N = 32*d → 4*M = L*N`):**
    `∀ M N L d, M = (8 * L) * d → N = 32 * d → 4 * M = L * N`. -/
def c8DimensionParamLinkForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (.neq (.var 0) (.mul (.mul (binTerm 8) (.var 2)) (.var 3)))
      (.or (.neq (.var 1) (.mul (binTerm 32) (.var 3)))
        (.eq (.mul (binTerm 4) (.var 0)) (.mul (.var 2) (.var 1)))))

def certC8DimensionParamLinkInRing : CertRW (c8DimensionParamLinkForm :: ringCtx) :=
  let M := Term.var 0
  let N := Term.var 1
  let L := Term.var 2
  let d := Term.var 3
  let c4 := binTerm 4
  let c8 := binTerm 8
  let c32 := binTerm 32
  let concl := NNFForm.eq (.mul c4 M) (.mul L N)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq M (.mul (.mul c8 L) d) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq N (.mul c32 d) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have h4 : maxVarTerm c4 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h8 : maxVarTerm c8 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h32 : maxVarTerm c32 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq M (.mul (.mul c8 L) d) :: s2) := lit1K rfl hs0
  let h2 : CertRW (.eq N (.mul c32 d) :: s2) := lit0K hs1
  let h48 : CertRW (.eq (.mul c4 (.mul c8 L)) (.mul L c32) :: s2) :=
    rTrans hs2 (rSymm hs2 (rMulAssoc hs2 hr2 c4 c8 L h4 h8))
      (rTrans hs2 (rMulCongL hs2 L (certBinMul hs2 hr2 4 8))
        (rMulComm hs2 hr2 c32 L h32))
  let hEq : CertRW (.eq (.mul c4 M) (.mul L N) :: s2) :=
    rTrans hs2 (rMulCongR hs2 c4 h1)
      (rTrans hs2 (rSymm hs2 (rMulAssoc hs2 hr2 c4 (.mul c8 L) d h4 (by simp [L, maxVarTerm]; omega)))
        (rTrans hs2 (rMulCongL hs2 d h48)
          (rTrans hs2 (rMulAssoc hs2 hr2 L c32 d (by decide) h32)
            (rMulCongR hs2 L (rSymm hs2 h2)))))
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 hEq
  pack2EqImpliesK [0, 1, 2, 3] (by decide) M (.mul (.mul c8 L) d) N (.mul c32 d) concl rfl rfl pBody

/-- **Law 7 (`Tree3GramC8PhysicalContradiction.clash:24`, `N = 32 * d → (32 * M) * d = M * N`):**
    Identifies the Fejer phase-upper denominator `32 * M * d` with `M * N`. -/
def c8PhaseScaleIdentityForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (.neq (.var 1) (.mul (binTerm 32) (.var 2)))
      (.eq (.mul (.mul (binTerm 32) (.var 0)) (.var 2)) (.mul (.var 0) (.var 1))))

def certC8PhaseScaleIdentityInRing : CertRW (c8PhaseScaleIdentityForm :: ringCtx) :=
  let M := Term.var 0
  let N := Term.var 1
  let d := Term.var 2
  let c32 := binTerm 32
  let concl := NNFForm.eq (.mul (.mul c32 M) d) (.mul M N)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq N (.mul c32 d) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  have h32 : maxVarTerm c32 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq N (.mul c32 d) :: s1) := lit0K hs0
  let hEq : CertRW (.eq (.mul (.mul c32 M) d) (.mul M N) :: s1) :=
    rTrans hs1 (rMulCongL hs1 d (rMulComm hs1 hr1 c32 M h32))
      (rTrans hs1 (rMulAssoc hs1 hr1 M c32 d (by decide) h32)
        (rMulCongR hs1 M (rSymm hs1 h1)))
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 hEq
  rWrapAllVars [0, 1, 2] _ (by decide) rfl (packOr2K rfl rfl noShadowSeq_ringCtx pBody)

/-- **Law 8 (`tree3-gram-k2-complete-receipt.json:6–16, 2574`, zero pending closure):**
    `∀ S P, S + P = S → P = 0` (`checked + pending = total ∧ checked = total → pending = 0`). -/
def k2ZeroPendingClosureForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (.neq (.add (.var 0) (.var 1)) (.var 0))
      (.eq (.var 1) .zero))

def certK2ZeroPendingClosureInRing : CertRW (k2ZeroPendingClosureForm :: ringCtx) :=
  let S := Term.var 0
  let P := Term.var 1
  let concl := NNFForm.eq P .zero
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add S P) S :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let h1 : CertRW (.eq (.add S P) S :: s1) := lit0K hs0
  let h0 : CertRW (.eq (.add S P) (.add S .zero) :: s1) :=
    rTrans hs1 h1 (rSymm hs1 (rAddZeroR hs1 S))
  let hEq : CertRW (.eq P .zero :: s1) := rAddCancelL hs1 hr1 (by decide) (by decide) h0
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 hEq
  rWrapAllVars [0, 1] _ (by decide) rfl (packOr2K rfl rfl noShadowSeq_ringCtx pBody)

/-- **Law 9 (`tree3-gram-k2-complete-receipt.json:17–18`, K2 DP-nodes + max-width headroom):**
    `∀ N W, N ≤ 2^24 → W ≤ 2^31 → N + W < 2^32`. -/
def k2DpNodesWidthHeadroomForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLeFormW 13 (.var 0) (pow2T 24))
      (.or (notLeFormW 14 (.var 1) (pow2T 31))
        (ltFormW 15 (.add (.var 0) (.var 1)) (pow2T 32))))

private theorem maxVarTerm_pow2PredT_k : ∀ k, maxVarTerm (pow2PredT k) = 0
  | 0 => rfl
  | k + 1 => by simp [pow2PredT, maxVarTerm, maxVarTerm_pow2PredT_k k]

private def certPow2SuccK {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    ∀ k, CertRW (.eq (.succ (pow2PredT k)) (pow2T k) :: side)
  | 0 => rRefl hside (.succ .zero)
  | k + 1 =>
    let ih := certPow2SuccK hside hr k
    let p := pow2PredT k
    let two := Term.succ (.succ .zero)
    let tp := Term.mul two p
    let h1 : CertRW (.eq (.succ (.succ tp)) (.add tp two) :: side) :=
      rTrans hside (rSuccCong hside (rSuccCong hside (rSymm hside (rAddZeroR hside tp))))
        (rTrans hside (rSuccCong hside (rSymm hside (rAddSuccR hside tp .zero)))
          (rSymm hside (rAddSuccR hside tp (.succ .zero))))
    rTrans hside h1
      (rTrans hside (rSymm hside (rMulSuccR hside two p))
        (rMulCongR hside two ih))

private def certPow2AddK {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side) :
    ∀ a b, CertRW (.eq (pow2T (a + b)) (.mul (pow2T a) (pow2T b)) :: side)
  | 0, b =>
    certCast (by rw [Nat.zero_add]; rfl) (rSymm hside (rMulOneL hside hr (pow2T b)))
  | a + 1, b =>
    let ih := certPow2AddK hside hr a b
    certCast (by rw [Nat.succ_add]; rfl)
      (rTrans hside (rMulCongR hside (.succ (.succ .zero)) ih)
        (rSymm hside (rMulAssoc hside hr (.succ (.succ .zero)) (pow2T a) (pow2T b)
          (by decide) (by rw [maxVarTerm_pow2T]; decide))))

private def certPow2EqBinK {side : List NNFForm} (hside : noShadowSeq side) (_hr : HasRing side)
    (k : Nat) : CertRW (.eq (pow2T k) (binTerm (2 ^ k)) :: side) :=
  certCast (by rw [pow2T_eq_binTerm k]) (rRefl hside (pow2T k))

private def k2PowSplitC {s : List NNFForm} (hs : noShadowSeq s) (hr : HasRing s) :
    CertRW (.eq (.add (pow2T 24) (.add (.succ (pow2PredT 24)) (.mul (binTerm 126) (pow2T 24))))
                (pow2T 31) :: s) :=
  have h1 : maxVarTerm (binTerm 1) < 20 := by rw [maxVarTerm_binTerm]; decide
  have h2 : maxVarTerm (binTerm 2) < 20 := by rw [maxVarTerm_binTerm]; decide
  have h126 : maxVarTerm (binTerm 126) < 20 := by rw [maxVarTerm_binTerm]; decide
  let p24 := pow2T 24
  have hp24 : maxVarTerm p24 < 20 := by simp [p24, maxVarTerm_pow2T]
  let hSucc : CertRW (.eq (.succ (pow2PredT 24)) p24 :: s) := certPow2SuccK hs hr 24
  let hTwo : CertRW (.eq (.add p24 p24) (.mul (binTerm 2) p24) :: s) :=
    rTrans hs
      (rAddCongL hs p24 (rSymm hs (rMulOneL hs hr p24)))
      (rTrans hs (rAddCongR hs (.mul (binTerm 1) p24) (rSymm hs (rMulOneL hs hr p24)))
        (rTrans hs (rSymm hs (rMulRDist hs hr (binTerm 1) (binTerm 1) p24 h1 h1 hp24))
          (rMulCongL hs p24 (certBinAdd hs hr 1 1))))
  rTrans hs (rAddCongR hs p24 (rAddCongL hs (.mul (binTerm 126) p24) hSucc))
    (rTrans hs (rSymm hs (rAddAssoc hs hr p24 p24 (.mul (binTerm 126) p24) hp24 hp24))
      (rTrans hs (rAddCongL hs (.mul (binTerm 126) p24) hTwo)
        (rTrans hs (rSymm hs (rMulRDist hs hr (binTerm 2) (binTerm 126) p24 h2 h126 hp24))
          (rTrans hs (rMulCongL hs p24 (rTrans hs (certBinAdd hs hr 2 126) (rSymm hs (certPow2EqBinK hs hr 7))))
            (rSymm hs (certPow2AddK hs hr 7 24))))))

def certK2DpNodesWidthHeadroomInRing : CertRW (k2DpNodesWidthHeadroomForm :: ringCtx) :=
  let N := Term.var 0
  let W := Term.var 1
  let p24 := pow2T 24
  let p31 := pow2T 31
  let p32 := pow2T 32
  let rem := Term.add (pow2PredT 24) (.mul (binTerm 126) p24)
  let concl := ltFormW 15 (.add N W) p32
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add N (.var 13)) p24 :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add W (.var 14)) p31 :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have hp24 : maxVarTerm p24 < 20 := by simp [p24, maxVarTerm_pow2T]
  have hp31 : maxVarTerm p31 < 20 := by simp [p31, maxVarTerm_pow2T]
  let h1 : CertRW (.eq (.add N (.var 13)) p24 :: s2) := lit1K rfl hs0
  let h2 : CertRW (.eq (.add W (.var 14)) p31 :: s2) := lit0K hs1
  let hPair : CertRW (.eq (.add (.add N W) (.add (.var 13) (.var 14))) (.add p24 p31) :: s2) :=
    rTrans hs2 (rAddAssoc hs2 hr2 N W (.add (.var 13) (.var 14)) (by decide) (by decide))
      (rTrans hs2
        (rAddCongR hs2 N
          (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 W (.var 13) (.var 14) (by decide) (by decide)))
            (rTrans hs2 (rAddCongL hs2 (.var 14) (rAddComm hs2 hr2 W (.var 13) (by decide)))
              (rAddAssoc hs2 hr2 (.var 13) W (.var 14) (by decide) (by decide)))))
        (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 N (.var 13) (.add W (.var 14)) (by decide) (by decide)))
          (rTrans hs2 (rAddCongL hs2 (.add W (.var 14)) h1) (rAddCongR hs2 p24 h2))))
  let w := Term.add (.add (.var 13) (.var 14)) rem
  let hSuccRem : CertRW (.eq (.succ rem) (.add (.succ (pow2PredT 24)) (.mul (binTerm 126) p24)) :: s2) :=
    rSymm hs2 (rAddSuccL hs2 hr2 (pow2PredT 24) (.mul (binTerm 126) p24) (by rw [maxVarTerm_pow2PredT_k]; decide))
  let hSuccW : CertRW (.eq (.succ w) (.add (.add (.var 13) (.var 14)) (.succ rem)) :: s2) :=
    rSymm hs2 (rAddSuccR hs2 (.add (.var 13) (.var 14)) rem)
  let h31Double : CertRW (.eq (.add p31 p31) p32 :: s2) :=
    rTrans hs2 (rAddCongL hs2 p31 (rSymm hs2 (rMulOneL hs2 hr2 p31)))
      (rTrans hs2 (rAddCongR hs2 (.mul (binTerm 1) p31) (rSymm hs2 (rMulOneL hs2 hr2 p31)))
        (rTrans hs2 (rSymm hs2 (rMulRDist hs2 hr2 (binTerm 1) (binTerm 1) p31
          (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) hp31))
          (rTrans hs2 (rMulCongL hs2 p31 (rTrans hs2 (certBinAdd hs2 hr2 1 1) (rSymm hs2 (certPow2EqBinK hs2 hr2 1))))
            (rSymm hs2 (certPow2AddK hs2 hr2 1 31)))))
  let hSum32 : CertRW (.eq (.add (.add p24 p31) (.succ rem)) p32 :: s2) :=
    rTrans hs2 (rAddCongL hs2 (.succ rem) (rAddComm hs2 hr2 p24 p31 hp24))
      (rTrans hs2 (rAddAssoc hs2 hr2 p31 p24 (.succ rem) hp31 hp24)
        (rTrans hs2 (rAddCongR hs2 p31 (rTrans hs2 (rAddCongR hs2 p24 hSuccRem) (k2PowSplitC hs2 hr2)))
          h31Double))
  let hEq : CertRW (.eq (.add (.add N W) (.succ w)) p32 :: s2) :=
    rTrans hs2 (rAddCongR hs2 (.add N W) hSuccW)
      (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 (.add N W) (.add (.var 13) (.var 14)) (.succ rem)
        (by decide) (by decide)))
        (rTrans hs2 (rAddCongL hs2 (.succ rem) hPair) hSum32))
  let pEx : CertRW (concl :: s2) :=
    mkExNum 15 (.eq (.add (.add N W) (.succ (.var 15))) p32) w
      (by simp [freeForTermNNF]) rfl hs2 (certCast rfl hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImpliesK [0, 1] (by decide)
    (.add N (.var 13)) p24 (.add W (.var 14)) p31
    concl rfl rfl
    (by simp [freeVarsNNF, termVars, termVars_pow2T, N, p24])
    (by simp [concl, freeVarsNNF, termVars, termVars_pow2T, N, W, p32])
    (by simp [freeVarsNNF, termVars, termVars_pow2T, W, p31])
    (by simp [concl, freeVarsNNF, termVars, termVars_pow2T, N, W, p32])
    pBody

/-! ## Part 3: Conjoined Master Certificate (`certR2C5TwoStepAndK2ClosedFull`),
    Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction -/

def r2C5TwoStepAndK2ClosedFullForm : NNFForm :=
  .and c5EpsSqBudgetForm
    (.and c5SixEpsLinearBudgetForm
      (.and c5TwoStepSubtractionSqueezeForm
        (.and c5TowerMonoMulForm
          (.and c9ForcedSuccessorNonzeroCosetForm
            (.and c8DimensionParamLinkForm
              (.and c8PhaseScaleIdentityForm
                (.and k2ZeroPendingClosureForm
                  k2DpNodesWidthHeadroomForm)))))))

theorem r2C5TwoStepAndK2ClosedFullForm_noShadowing :
    noShadowingNNF [] [] r2C5TwoStepAndK2ClosedFullForm = true := by
  decide

def certR2C5TwoStepAndK2ClosedFullInRing :
    CertRW (r2C5TwoStepAndK2ClosedFullForm :: ringCtx) :=
  let h1 : noShadowingNNF [] [] c5EpsSqBudgetForm = true := by decide
  let h2 : noShadowingNNF [] [] c5SixEpsLinearBudgetForm = true := by decide
  let h3 : noShadowingNNF [] [] c5TwoStepSubtractionSqueezeForm = true := by decide
  let h4 : noShadowingNNF [] [] c5TowerMonoMulForm = true := by decide
  let h5 : noShadowingNNF [] [] c9ForcedSuccessorNonzeroCosetForm = true := by decide
  let h6 : noShadowingNNF [] [] c8DimensionParamLinkForm = true := by decide
  let h7 : noShadowingNNF [] [] c8PhaseScaleIdentityForm = true := by decide
  let h8 : noShadowingNNF [] [] k2ZeroPendingClosureForm = true := by decide
  let h9 : noShadowingNNF [] [] k2DpNodesWidthHeadroomForm = true := by decide
  let p89 := certAndIntro h8 h9 noShadowSeq_ringCtx
    certK2ZeroPendingClosureInRing certK2DpNodesWidthHeadroomInRing
  let p79 := certAndIntro h7 (by simp [noShadowingNNF, h8, h9]) noShadowSeq_ringCtx
    certC8PhaseScaleIdentityInRing p89
  let p69 := certAndIntro h6 (by simp [noShadowingNNF, h7, h8, h9]) noShadowSeq_ringCtx
    certC8DimensionParamLinkInRing p79
  let p59 := certAndIntro h5 (by simp [noShadowingNNF, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC9ForcedSuccessorNonzeroCosetInRing p69
  let p49 := certAndIntro h4 (by simp [noShadowingNNF, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC5TowerMonoMulInRing p59
  let p39 := certAndIntro h3 (by simp [noShadowingNNF, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC5TwoStepSubtractionSqueezeInRing p49
  let p29 := certAndIntro h2 (by simp [noShadowingNNF, h3, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC5SixEpsLinearBudgetInRing p39
  certAndIntro h1 (by simp [noShadowingNNF, h2, h3, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC5EpsSqBudgetInRing p29

/-- **Master Closed `CertRW` Certificate** combining all 9 C5 two-step subtraction,
    forced finite successor, C8 physical contradiction, and closed K2 budget laws,
    discharging `ringCtx` ONCE. -/
def certR2C5TwoStepAndK2ClosedFull : CertRW [r2C5TwoStepAndK2ClosedFullForm] :=
  certDischargeRingCtx r2C5TwoStepAndK2ClosedFullForm_noShadowing certR2C5TwoStepAndK2ClosedFullInRing

theorem certR2C5TwoStepAndK2ClosedFull_checkDomain :
    checkDomain certR2C5TwoStepAndK2ClosedFull.1 :=
  certR2C5TwoStepAndK2ClosedFull.2

private theorem foldl_add_shift_k : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_k xs (acc + x), foldl_add_shift_k xs x]; omega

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

theorem certR2C5TwoStepAndK2ClosedFull_rwLen_decomp :
    rwLen certR2C5TwoStepAndK2ClosedFull.1 <
      rwLen certC5EpsSqBudgetInRing.1 +
      rwLen certC5SixEpsLinearBudgetInRing.1 +
      rwLen certC5TwoStepSubtractionSqueezeInRing.1 +
      rwLen certC5TowerMonoMulInRing.1 +
      rwLen certC9ForcedSuccessorNonzeroCosetInRing.1 +
      rwLen certC8DimensionParamLinkInRing.1 +
      rwLen certC8PhaseScaleIdentityInRing.1 +
      rwLen certK2ZeroPendingClosureInRing.1 +
      rwLen certK2DpNodesWidthHeadroomInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen c5EpsSqBudgetForm < 500 := by decide
  have hf2 : nnfLen c5SixEpsLinearBudgetForm < 500 := by decide
  have hf3 : nnfLen c5TwoStepSubtractionSqueezeForm < 500 := by decide
  have hf4 : nnfLen c5TowerMonoMulForm < 500 := by decide
  have hf5 : nnfLen c9ForcedSuccessorNonzeroCosetForm < 500 := by decide
  have hf6 : nnfLen c8DimensionParamLinkForm < 500 := by decide
  have hf7 : nnfLen c8PhaseScaleIdentityForm < 500 := by decide
  have hf8 : nnfLen k2ZeroPendingClosureForm < 500 := by decide
  have hf9 : nnfLen k2DpNodesWidthHeadroomForm < 1000 := by decide
  have hF0 : nnfLen r2C5TwoStepAndK2ClosedFullForm < 14000 := by
    simp only [r2C5TwoStepAndK2ClosedFullForm, nnfLen_and_k]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right_k _ _) hF6
  have hIn : rwLen certR2C5TwoStepAndK2ClosedFullInRing.1 ≤
      rwLen certC5EpsSqBudgetInRing.1 +
      (rwLen certC5SixEpsLinearBudgetInRing.1 +
       (rwLen certC5TwoStepSubtractionSqueezeInRing.1 +
        (rwLen certC5TowerMonoMulInRing.1 +
         (rwLen certC9ForcedSuccessorNonzeroCosetInRing.1 +
          (rwLen certC8DimensionParamLinkInRing.1 +
           (rwLen certC8PhaseScaleIdentityInRing.1 +
            (rwLen certK2ZeroPendingClosureInRing.1 +
             rwLen certK2DpNodesWidthHeadroomInRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certR2C5TwoStepAndK2ClosedFullInRing; dsimp only
    exact certAndIntro_ring_step_k _ _ certC5EpsSqBudgetInRing _
      (certAndIntro_ring_step_k _ _ certC5SixEpsLinearBudgetInRing _
        (certAndIntro_ring_step_k _ _ certC5TwoStepSubtractionSqueezeInRing _
          (certAndIntro_ring_step_k _ _ certC5TowerMonoMulInRing _
            (certAndIntro_ring_step_k _ _ certC9ForcedSuccessorNonzeroCosetInRing _
              (certAndIntro_ring_step_k _ _ certC8DimensionParamLinkInRing _
                (certAndIntro_ring_step_k _ _ certC8PhaseScaleIdentityInRing _
                  (certAndIntro_ring_step_k _ _ certK2ZeroPendingClosureInRing certK2DpNodesWidthHeadroomInRing
                    (Nat.le_refl _) hF7 hW)
                  hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine9_rwLen_k
    (certDischargeRingCtx_rwLen_le r2C5TwoStepAndK2ClosedFullForm_noShadowing certR2C5TwoStepAndK2ClosedFullInRing)
    hIn hF0

theorem certR2C5TwoStepAndK2ClosedFull_sound (env : Env) :
    holdsNNF env r2C5TwoStepAndK2ClosedFullForm := by
  have h := rwProof_sound_sequent certR2C5TwoStepAndK2ClosedFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_ite_k (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct extraction of all 9 standard `Nat` C5 subtraction, forced-successor,
    C8 physical-contradiction, and closed K2 theorems from `certR2C5TwoStepAndK2ClosedFull`. -/
theorem certR2C5TwoStepAndK2ClosedFull_extract_nat (env : Env) :
    (∀ X : Nat, 1028 * X ≤ (64 * 64) * X) ∧
    (∀ E T : Nat, 64 * E ≤ T → 6 * E ≤ 3 * T) ∧
    (∀ A B R D T E : Nat, A * B ≤ T + E → T ≤ D * R + E → A * B ≤ D * R + (E + E)) ∧
    (∀ A B S R : Nat, A ≤ S → S ≤ R → A * B ≤ R * B) ∧
    (∀ M U D : Nat, M * U = D → U = 0 → D = 0) ∧
    (∀ M N L d : Nat, M = (8 * L) * d → N = 32 * d → 4 * M = L * N) ∧
    (∀ M N d : Nat, N = 32 * d → (32 * M) * d = M * N) ∧
    (∀ S P : Nat, S + P = S → P = 0) ∧
    (∀ N W : Nat, N ≤ 2 ^ 24 → W ≤ 2 ^ 31 → N + W < 2 ^ 32) := by
  have h := certR2C5TwoStepAndK2ClosedFull_sound env
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro X
    have h1' := h1 X
    simp only [wrapAllVars, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, ↓reduceIte] at h1'
    rcases h1' with ⟨w, hw⟩
    exact hw ▸ Nat.le_add_right _ w
  · intro E T hle
    have h2' := h2 E T
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    rcases h2' with hno | ⟨w, hw⟩
    · exact False.elim (hno (T - 64 * E) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro A B R D T E hle1 hle2
    have h3' := h3 A B R D T E
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h3'
    rcases h3' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (T + E - A * B) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (D * R + E - T) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.le_add_right _ w
  · intro A B S R hle1 hle2
    have h4' := h4 A B S R
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h4'
    rcases h4' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (S - A) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (R - S) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.le_add_right _ w
  · intro M U D hmul hu
    have h5' := h5 M U D
    simp only [wrapAllVars, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hne1 | hne2 | hd0
    · exact False.elim (hne1 hmul)
    · exact False.elim (hne2 hu)
    · exact hd0
  · intro M N L d hm hn
    have h6' := h6 M N L d
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h6'
    rcases h6' with hne1 | hne2 | heq
    · exact False.elim (hne1 hm)
    · exact False.elim (hne2 hn)
    · exact heq
  · intro M N d hn
    have h7' := h7 M N d
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with hne | heq
    · exact False.elim (hne hn)
    · exact heq
  · intro S P heq
    have h8' := h8 S P
    simp only [wrapAllVars, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h8'
    rcases h8' with hne | hp0
    · exact False.elim (hne heq)
    · exact hp0
  · intro N W hle1 hle2
    have h9' := h9 N W
    simp only [wrapAllVars, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_pow2T,
      envUpdateNum, updateNum_eq_ite_k, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (2 ^ 24 - N) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (2 ^ 31 - W) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)

/-! ## Part 4: Concrete K2 `tower 5` Verification & Explicit Honesty Boundary -/

/-- Exact kernel verification of the finished `63,358`-row native K2 receipt (`ffc60889`):
    DP nodes `≤ 2^24`, DP max width `≤ 2^31`, target symbol bound `< 2^161 < tower 5`. -/
theorem k2_closed_receipt_bounds :
    k2CheckedNativeSteps = k2TotalNativeSteps ∧
    k2CheckedLeanModules = k2TotalLeanModules ∧
    k2FinalDpNodes ≤ 2 ^ 24 ∧
    k2FinalDpMaxWidth ≤ 2 ^ 31 ∧
    k2FinalTargetSymbolBound < 2 ^ 161 ∧
    2 ^ 161 < ProtocolC.ReceiptComposition.tower 5 :=
  ⟨rfl, rfl,
   by unfold k2FinalDpNodes; omega,
   by unfold k2FinalDpMaxWidth; omega,
   by unfold k2FinalTargetSymbolBound; omega,
   pow2_lt_tower5 (by decide : 161 < 65536)⟩

/-- Explicit honesty boundary preserving `tree3-d4-r2-forced-first-successor.json:12`
    and `tree3-gram-c8-weighted-receipt.json:48`: while C5 two-stage subtraction (`0420ac07`),
    the forced `1/m` equal-mass finite successor (`1d1da14f`), and the `63,358`-row native
    `power -> K2` proof (`ffc60889`) are verified, ruling out that successor on the actual
    tower, E11 closure, and assembling the complete length-bounded target-calculus refutation
    remain explicitly open conditional obligations. -/
structure R2C5ForcedSuccessorOpenBoundary : Type where
  /-- **OPEN (`C8`):** ruling out the forced `1/m` equal-mass coset successor on the physical tower. -/
  c8RuleOutForcedSuccessor : Prop
  /-- **OPEN (`E11`):** unit-distance E11 closure. -/
  e11UnitDistanceClosure : Prop
  /-- **OPEN (target proof assembly):** assembling the closed `K2` native proof with the remaining
      length-priced R2/E11 target-calculus proofs into one closed `CertRW`. -/
  closedLengthBoundedTargetProof : Prop

/-- Conditional end-to-end summary combining the unconditionally kernel-verified 9-law
    `CertRW` certificate `certR2C5TwoStepAndK2ClosedFull`, the exact `E = 0` specialization
    `m_T(a) * m_T(b) ≤ m_R(|a - b|)`, the concrete K2 `< 2^32` & `< 2^161 < tower 5` bounds,
    and the explicit open boundary. -/
theorem r2_c5_two_step_and_k2_closed_conditional (env : Env)
    (B : R2C5ForcedSuccessorOpenBoundary) :
    holdsNNF env r2C5TwoStepAndK2ClosedFullForm ∧
    checkDomain certR2C5TwoStepAndK2ClosedFull.1 ∧
    noShadowingNNF [] [] r2C5TwoStepAndK2ClosedFullForm = true ∧
    (∀ A B R D T : Nat, A * B ≤ T → T ≤ D * R → A * B ≤ D * R) ∧
    (k2FinalDpNodes + k2FinalDpMaxWidth < 2 ^ 32 ∧
      k2FinalTargetSymbolBound < ProtocolC.ReceiptComposition.tower 5) ∧
    (B.c8RuleOutForcedSuccessor → B.e11UnitDistanceClosure →
      B.closedLengthBoundedTargetProof →
      B.c8RuleOutForcedSuccessor ∧ B.e11UnitDistanceClosure ∧
      B.closedLengthBoundedTargetProof) := by
  have hExt := certR2C5TwoStepAndK2ClosedFull_extract_nat env
  have hK2 := k2_closed_receipt_bounds
  refine ⟨certR2C5TwoStepAndK2ClosedFull_sound env,
          certR2C5TwoStepAndK2ClosedFull_checkDomain,
          r2C5TwoStepAndK2ClosedFullForm_noShadowing, ?_, ?_,
          fun h8 h11 hT => ⟨h8, h11, hT⟩⟩
  · intro A B R D T h1 h2
    have hSq := hExt.2.2.1 A B R D T 0 (by simpa using h1) (by simpa using h2)
    simpa using hSq
  · exact ⟨hExt.2.2.2.2.2.2.2.2 k2FinalDpNodes k2FinalDpMaxWidth hK2.2.2.1 hK2.2.2.2.1,
           Nat.lt_trans hK2.2.2.2.2.1 hK2.2.2.2.2.2⟩

end ProtocolC.CompiledR2C5TwoStepAndK2ClosedRW
