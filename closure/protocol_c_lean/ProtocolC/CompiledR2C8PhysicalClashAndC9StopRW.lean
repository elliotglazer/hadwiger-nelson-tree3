/-
  Protocol C — Compiled R2 / C8 Physical Contradiction (`Tree3GramC8{PhysicalContradiction,
  ActualMasks, ActualTags, PhaseUpper, IntegratedBill, PriceGap}`) & C9 Actual Cover Stop
  (`Tree3GramC9{ActualCoverStop, ActualFiniteStop, TerminalBand}`) Literal `CertRW` Module
  =========================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.E11DisplacedCentreGlobalE1E3RW` ONLY —
  ZERO Mathlib, ZERO Lean meta-imports or metaprogramming extensions,
  standard core foundations `{propext, Classical.choice, Quot.sound}` only).

  Compiles the subtraction-free Peano Arithmetic inequalities backing the semantic R2 closure
  chain (`ffc60889` & `5dbd6ad4`) into ONE closed, `checkDomain`-certified, zero-shadowing
  (`noShadowingNNF [] [] = true`) `TargetCalculus.RWProof` (`CertRW`) certificate discharging
  `ringCtx` ONCE:

  0. **Part 0 — Pinned Read-Only SHA-256 Digests:**
     - `Tree3GramC8{PhysicalContradiction, ActualMasks, ActualTags, PhaseUpper, IntegratedBill,
       PriceGap}.lean`,
     - `Tree3GramC9{ActualCoverStop, ActualFiniteStop, TerminalBand, OriginalCoverFloor}.lean`,
     - `tree3-gram-c9-receipt.json` (`b510acb9...`).

  1. **Part 1 — `Tree3GramC8PriceGap`, `ActualMasks`, `ActualTags`, `PhaseUpper` Laws (`ringCtx`):**
     - `certC8PriceGapLowerBoundInRing` (`Tree3GramC8PriceGap.lean:10–17`):
       `∀ d L M E DX, 1 ≤ d → M = (8 * L) * d → 16 * E ≤ M → M ≤ (L + (E + E)) + (d * L + DX) → 5 * M ≤ 8 * DX`
       (exact cleared-denominator `5 * M / 8 ≤ d * X` lower bound from `1/16` loss budget).
     - `certC8PriceGapUpperClashInRing` (`Tree3GramC8PriceGap.lean:20–23`):
       `∀ M DX, 0 < M → 5 * M ≤ 8 * DX → ¬(8 * DX ≤ 2 * M)` (Fejér upper vs lower clash).
     - `certC8BillIdentityInRing` (`Tree3GramC8PriceGap.lean:20`):
       `∀ M M1, M = M1 + 1 → 4 * M + 4 * M1 + 4 = 8 * M` (exact cleared harmonic-bill identity).
     - `certC8ActualMasksCardInRing` (`Tree3GramC8ActualMasks.lean:14–15`):
       `∀ K, (2 * K) * (2 * K) = 4 * (K * K)` (`card K = (2*K)^2 = 4*K^2`).
     - `certC8ActualTagsRatioInRing` (`Tree3GramC8ActualTags.lean:17, 50–53`):
       `∀ K N, K = 8 * N → 4 * N ≤ K` (`4 / K ≤ 1 / N` cleared of division).
     - `certC8PhaseUpperQuadInRing` (`Tree3GramC8PhaseUpper.lean:25`):
       `∀ N W E I, I ≤ 4 * (N * W + E) → W ≤ N → I ≤ 4 * (N * N + E)` (quadratic phase-upper scaling).

  2. **Part 2 — `Tree3GramC9ActualCoverStop` & `Tree3GramC9TerminalBand` Laws (`ringCtx`):**
     - `certC9CoverStopLevelStepInRing` (`Tree3GramC9TerminalBand.lean:9, 35`):
       `∀ d, (2 + 4 * d) + 4 = 2 + 4 * (d + 1)` (`level d = 2 + 4 * d` monotone step).
     - `certC9TerminalWeightExpInRing` (`Tree3GramC9TerminalBand.lean:10`, `c9-receipt.json:33`):
       `∀ M1, 2 * (3 * M1 + 2) + 2 = 6 * (M1 + 1)` (`2 * (3 * M - 1)` terminal floor exponent).
     - `certC9StopStageRoomInRing` (`Tree3GramC9ActualCoverStop.lean:22`):
       `∀ i c, i < 2 + 4 * c → i + 1 ≤ 2 + 4 * c` (successor stage stays inside `depth M`).

  3. **Part 3 — Master Closed Certificate `certR2C8PhysicalClashAndC9StopFull`,
     Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction:**
     - Single closed `CertRW` discharging `ringCtx` ONCE (`rwLen < 2^25 < tower 5`).

  4. **Part 4 — Direct `Tree3GramC8PriceGap.impossible` Corollary & Explicit Open Boundary:**
     - Chains Laws 1 & 2 into `c8_price_gap_impossible_nat` (`False` from the C8 lower + upper bounds).
     - Strictly preserves `tree3-gram-c9-receipt.json:36` & `tree3-gram-c8-weighted-receipt.json:49`:
       global closed length-bounded `exists_u_I_form` `CertRW` assembly and E11 closure remain open.
-/
import ProtocolC.E11DisplacedCentreGlobalE1E3RW

namespace ProtocolC.CompiledR2C8PhysicalClashAndC9StopRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.E11DisplacedCentreGlobalE1E3RW

/-! ## Part 0: Pinned Read-Only SHA-256 Digests (`C8` Physical Clash & `C9` Cover Stop) -/

def sha256Tree3GramC8PhysicalContradictionLean : String :=
  "9f5fd051df27c504c1d5bf2555e0be6de3f75b3074d4d34e42088e932f495adb"
def sha256Tree3GramC8ActualMasksLean : String :=
  "702c23b6f37b1e208c4da4704cb8d5af42280366b1d889605a248038751866d6"
def sha256Tree3GramC8ActualTagsLean : String :=
  "81956fb01e56ecef55d166b9f7b29e5f5b3edd98ec0336060f4652bf6faeb2f5"
def sha256Tree3GramC8PhaseUpperLean : String :=
  "35c3abe146706fcc16d5f1ae70e9d4ccf952cc19b672f483aa8cf1560afc3beb"
def sha256Tree3GramC8IntegratedBillLean : String :=
  "5260e5ca381079f22c13a4eb9b4fb57e173d9fe7933426f860d017e0ef25434e"
def sha256Tree3GramC8PriceGapLean : String :=
  "68888e974a6e6c79d668cd6068a6118c61091bbf0ee5654b79c8c7ddd0e0bd4e"

def sha256Tree3GramC9ActualCoverStopLean : String :=
  "c695b166dd92f2ab7b28ce0aa2e3d9b46f400af0d5a2373584a0edf4f5e0bf83"
def sha256Tree3GramC9ActualFiniteStopLean : String :=
  "2bc15c0d1280f436e7f9488a4c28530e98b207065ded9aa6c071dfc535fbd9e6"
def sha256Tree3GramC9TerminalBandLean : String :=
  "5ecddc09dc8ef7d9b4c44b0132c8085265e6a158e6558cb14df87c5e5d3bf427"
def sha256Tree3GramC9OriginalCoverFloorLean : String :=
  "d4335a22078287357abac4173c9a780e08a58de39368de758266183ecc781f94"
def sha256Tree3GramC9ReceiptJson : String :=
  "b510acb9492a6884fcaf953ce9ae381f4b82a449ed496a74d911dc562340fe47"

/-! ## Section 0: Compact Local `CertRW` Helpers -/

private def packOr2P {a b : NNFForm} {side : List NNFForm}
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

private def lit0P {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

private def lit1P {φ : NNFForm} {s t : Term} {side : List NNFForm}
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

private def lit2P {φ ψ : NNFForm} {s t : Term} {side : List NNFForm}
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

private def lit3P {φ ψ χ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (hχ : noShadowingNNF [] [] χ = true) (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ :: ψ :: χ :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ (noShadowSeq_cons_of hψ (noShadowSeq_cons_of hχ (noShadowSeq_cons_of rfl hside)))))
    (certLitTaut (.eq s t) rfl)

private def rContraAddSuccSelfP {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a w : Term} (hw : maxVarTerm w < 20)
    (hEq : CertRW (.eq (.add a (.succ w)) a :: side)) : CertRW side :=
  let h0 : CertRW (.eq (.add a (.succ w)) (.add a .zero) :: side) :=
    rTrans hside hEq (rSymm hside (rAddZeroR hside a))
  let hCanc : CertRW (.eq (.succ w) .zero :: side) :=
    rAddCancelL hside hr (by simp [maxVarTerm]; exact hw) (by decide) h0
  let hNe : CertRW (.neq (.succ w) .zero :: side) := rLift rfl hside (certSuccNonZero w)
  certCut (.eq (.succ w) .zero) hside hCanc hNe

private def pack1AllImpliesP (vs : List Nat) (hnd : vs.Nodup)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2P rfl hConclNS noShadowSeq_ringCtx pAll13)

private def pack2AllImpliesP (vs : List Nat) (hnd : vs.Nodup)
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
    packOr2P rfl hConclNS (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2P rfl (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx pAll13)

/-! ## Part 1: `Tree3GramC8PriceGap`, `ActualMasks`, `ActualTags`, `PhaseUpper` Laws (`ringCtx`) -/

/-- **Law 1 (`Tree3GramC8PriceGap.lean:10–17`, cleared `5 * M / 8 ≤ d * X` lower bound):**
    `∀ d L M E DX, 1 ≤ d → M = (8 * L) * d → 16 * E ≤ M → M ≤ (L + (E + E)) + (d * L + DX) → 5 * M ≤ 8 * DX`. -/
def c8PriceGapLowerBoundForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (notLeFormW 13 (binTerm 1) (.var 0))
      (.or (.neq (.var 2) (.mul (.mul (binTerm 8) (.var 1)) (.var 0)))
        (.or (notLeFormW 14 (.mul (binTerm 16) (.var 3)) (.var 2))
          (.or (notLeFormW 12 (.var 2) (.add (.add (.var 1) (.add (.var 3) (.var 3))) (.add (.mul (.var 0) (.var 1)) (.var 4))))
            (leFormW 15 (.mul (binTerm 5) (.var 2)) (.mul (binTerm 8) (.var 4)))))))

private def c8PriceGapBodyC :
    let d := Term.var 0
    let L := Term.var 1
    let M := Term.var 2
    let E := Term.var 3
    let DX := Term.var 4
    let f1 := NNFForm.neq (.add (binTerm 1) (.var 13)) d
    let f2 := NNFForm.neq M (.mul (.mul (binTerm 8) L) d)
    let f3 := NNFForm.neq (.add (.mul (binTerm 16) E) (.var 14)) M
    let f4 := NNFForm.neq (.add M (.var 12)) (.add (.add L (.add E E)) (.add (.mul d L) DX))
    let concl := leFormW 15 (.mul (binTerm 5) M) (.mul (binTerm 8) DX)
    CertRW (f4 :: f3 :: f2 :: f1 :: concl :: ringCtx) :=
  let d := Term.var 0
  let L := Term.var 1
  let M := Term.var 2
  let E := Term.var 3
  let DX := Term.var 4
  let c1 := binTerm 1
  let c3 := binTerm 3
  let c5 := binTerm 5
  let c8 := binTerm 8
  let c16 := binTerm 16
  let f1 := NNFForm.neq (.add c1 (.var 13)) d
  let f2 := NNFForm.neq M (.mul (.mul c8 L) d)
  let f3 := NNFForm.neq (.add (.mul c16 E) (.var 14)) M
  let f4 := NNFForm.neq (.add M (.var 12)) (.add (.add L (.add E E)) (.add (.mul d L) DX))
  let concl := leFormW 15 (.mul c5 M) (.mul c8 DX)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := f1 :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := f2 :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := f3 :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  let s4 := f4 :: s3
  have hs4 : noShadowSeq s4 := noShadowSeq_cons_of rfl hs3
  have hr4 : HasRing s4 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))))
  have h1 : maxVarTerm c1 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h3 : maxVarTerm c3 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h5 : maxVarTerm c5 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h8 : maxVarTerm c8 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hd1 : CertRW (.eq (.add c1 (.var 13)) d :: s4) := lit3P rfl rfl rfl hs0
  let hM : CertRW (.eq M (.mul (.mul c8 L) d) :: s4) := lit2P rfl rfl hs1
  let hE : CertRW (.eq (.add (.mul c16 E) (.var 14)) M :: s4) := lit1P rfl hs2
  let hLow : CertRW (.eq (.add M (.var 12)) (.add (.add L (.add E E)) (.add (.mul d L) DX)) :: s4) := lit0P hs3
  -- `8 * (d * L) = M`
  let h8dL : CertRW (.eq (.mul c8 (.mul d L)) M :: s4) :=
    rTrans hs4 (rMulCongR hs4 c8 (rMulComm hs4 hr4 d L (by decide)))
      (rTrans hs4 (rSymm hs4 (rMulAssoc hs4 hr4 c8 L d h8 (by decide))) (rSymm hs4 hM))
  -- `L + v13*L = d*L`, hence `8*L + 8*(v13*L) = 8*(d*L) = M`
  let hLdL : CertRW (.eq (.add L (.mul (.var 13) L)) (.mul d L) :: s4) :=
    rTrans hs4 (rAddCongL hs4 (.mul (.var 13) L) (rSymm hs4 (rMulOneL hs4 hr4 L)))
      (rTrans hs4 (rSymm hs4 (rMulRDist hs4 hr4 c1 (.var 13) L h1 (by decide) (by decide)))
        (rMulCongL hs4 L hd1))
  let h8L : CertRW (.eq (.add (.mul c8 L) (.mul c8 (.mul (.var 13) L))) M :: s4) :=
    rTrans hs4 (rSymm hs4 (rMulLDist hs4 hr4 c8 L (.mul (.var 13) L) h8 (by decide)))
      (rTrans hs4 (rMulCongR hs4 c8 hLdL) h8dL)
  -- `8 * (E + E) = 16 * E`
  let h8EE : CertRW (.eq (.mul c8 (.add E E)) (.mul c16 E) :: s4) :=
    rTrans hs4 (rMulLDist hs4 hr4 c8 E E h8 (by decide))
      (rTrans hs4 (rSymm hs4 (rMulRDist hs4 hr4 c8 c8 E h8 h8 (by decide)))
        (rMulCongL hs4 E (certBinAdd hs4 hr4 8 8)))
  -- `8*M + 8*v12 = (8*L + 16*E) + (M + 8*DX)`
  let h8Low : CertRW (.eq (.add (.mul c8 M) (.mul c8 (.var 12)))
                          (.add (.add (.mul c8 L) (.mul c16 E)) (.add M (.mul c8 DX))) :: s4) :=
    rTrans hs4 (rSymm hs4 (rMulLDist hs4 hr4 c8 M (.var 12) h8 (by decide)))
      (rTrans hs4 (rMulCongR hs4 c8 hLow)
        (rTrans hs4 (rMulLDist hs4 hr4 c8 (.add L (.add E E)) (.add (.mul d L) DX) h8 (by decide))
          (rAddCong hs4
            (rTrans hs4 (rMulLDist hs4 hr4 c8 L (.add E E) h8 (by decide)) (rAddCongR hs4 (.mul c8 L) h8EE))
            (rTrans hs4 (rMulLDist hs4 hr4 c8 (.mul d L) DX h8 (by decide)) (rAddCongL hs4 (.mul c8 DX) h8dL)))))
  -- Add `sExtra := 8*(v13*L) + v14`: `(8*L + 16*E) + sExtra = M + M`
  let sA := Term.mul c8 (.mul (.var 13) L)
  let sExtra := Term.add sA (.var 14)
  let hPairM : CertRW (.eq (.add (.add (.mul c8 L) (.mul c16 E)) sExtra) (.add M M) :: s4) :=
    rTrans hs4 (rAddAssoc hs4 hr4 (.mul c8 L) (.mul c16 E) sExtra (by simp [L, maxVarTerm]; omega) (by decide))
      (rTrans hs4
        (rAddCongR hs4 (.mul c8 L)
          (rTrans hs4 (rSymm hs4 (rAddAssoc hs4 hr4 (.mul c16 E) sA (.var 14) (by decide) (by simp [sA, L, maxVarTerm]; omega)))
            (rTrans hs4 (rAddCongL hs4 (.var 14) (rAddComm hs4 hr4 (.mul c16 E) sA (by decide)))
              (rAddAssoc hs4 hr4 sA (.mul c16 E) (.var 14) (by simp [sA, L, maxVarTerm]; omega) (by decide)))))
        (rTrans hs4 (rSymm hs4 (rAddAssoc hs4 hr4 (.mul c8 L) sA (.add (.mul c16 E) (.var 14))
          (by simp [L, maxVarTerm]; omega) (by simp [sA, L, maxVarTerm]; omega)))
          (rAddCong hs4 h8L hE)))
  -- `((8*L + 16*E) + (M + 8*DX)) + sExtra = (M + M) + (M + 8*DX) = 3*M + 8*DX`
  let h3M : CertRW (.eq (.add (.add M M) M) (.mul c3 M) :: s4) :=
    let h2M : CertRW (.eq (.add M M) (.mul (binTerm 2) M) :: s4) :=
      rTrans hs4 (rAddCong hs4 (rSymm hs4 (rMulOneL hs4 hr4 M)) (rSymm hs4 (rMulOneL hs4 hr4 M)))
        (rTrans hs4 (rSymm hs4 (rMulRDist hs4 hr4 c1 c1 M h1 h1 (by decide)))
          (rMulCongL hs4 M (certBinAdd hs4 hr4 1 1)))
    rTrans hs4 (rAddCong hs4 h2M (rSymm hs4 (rMulOneL hs4 hr4 M)))
      (rTrans hs4 (rSymm hs4 (rMulRDist hs4 hr4 (binTerm 2) c1 M (by rw [maxVarTerm_binTerm]; decide) h1 (by decide)))
        (rMulCongL hs4 M (certBinAdd hs4 hr4 2 1)))
  let hRhs : CertRW (.eq (.add (.add (.add (.mul c8 L) (.mul c16 E)) (.add M (.mul c8 DX))) sExtra)
                         (.add (.mul c3 M) (.mul c8 DX)) :: s4) :=
    let X := Term.add (.mul c8 L) (.mul c16 E)
    let Y := Term.add M (.mul c8 DX)
    have hX : maxVarTerm X < 20 := by simp [X, c8, c16, L, E, maxVarTerm, maxVarTerm_binTerm]
    have hY : maxVarTerm Y < 20 := by simp [Y, c8, M, DX, maxVarTerm, maxVarTerm_binTerm]
    rTrans hs4 (rAddAssoc hs4 hr4 X Y sExtra hX hY)
      (rTrans hs4 (rAddCongR hs4 X (rAddComm hs4 hr4 Y sExtra hY))
        (rTrans hs4 (rSymm hs4 (rAddAssoc hs4 hr4 X sExtra Y hX (by simp [sExtra, sA, c8, L, maxVarTerm, maxVarTerm_binTerm])))
          (rTrans hs4 (rAddCongL hs4 Y hPairM)
            (rTrans hs4 (rSymm hs4 (rAddAssoc hs4 hr4 (.add M M) M (.mul c8 DX) (by decide) (by decide)))
              (rAddCongL hs4 (.mul c8 DX) h3M)))))
  -- `8*M = 3*M + 5*M`, so `3*M + (5*M + (8*v12 + sExtra)) = 3*M + 8*DX`, cancel `3*M`!
  let w := Term.add (.mul c8 (.var 12)) sExtra
  let h8Split : CertRW (.eq (.add (.mul c3 M) (.mul c5 M)) (.mul c8 M) :: s4) :=
    rTrans hs4 (rSymm hs4 (rMulRDist hs4 hr4 c3 c5 M h3 h5 (by decide)))
      (rMulCongL hs4 M (certBinAdd hs4 hr4 3 5))
  let hCancelEq : CertRW (.eq (.add (.mul c3 M) (.add (.mul c5 M) w)) (.add (.mul c3 M) (.mul c8 DX)) :: s4) :=
    rTrans hs4
      (rSymm hs4 (rAddAssoc hs4 hr4 (.mul c3 M) (.mul c5 M) w (by simp [M, maxVarTerm]; omega) (by simp [M, maxVarTerm]; omega)))
      (rTrans hs4 (rAddCongL hs4 w h8Split)
        (rTrans hs4 (rSymm hs4 (rAddAssoc hs4 hr4 (.mul c8 M) (.mul c8 (.var 12)) sExtra
          (by simp [M, maxVarTerm]; omega) (by simp [maxVarTerm]; omega)))
          (rTrans hs4 (rAddCongL hs4 sExtra h8Low) hRhs)))
  let hEq : CertRW (.eq (.add (.mul c5 M) w) (.mul c8 DX) :: s4) :=
    rAddCancelL hs4 hr4
      (by simp [w, sExtra, sA, c5, c8, M, L, maxVarTerm, maxVarTerm_binTerm])
      (by simp [c8, DX, maxVarTerm, maxVarTerm_binTerm]) hCancelEq
  let pEx : CertRW (concl :: s4) :=
    mkExNum 15 (.eq (.add (.mul c5 M) (.var 15)) (.mul c8 DX)) w
      (by simp [freeForTermNNF]) rfl hs4 (certCast rfl hEq)
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    · exact ht) hs4 pEx

def certC8PriceGapLowerBoundInRing : CertRW (c8PriceGapLowerBoundForm :: ringCtx) :=
  let d := Term.var 0
  let L := Term.var 1
  let M := Term.var 2
  let E := Term.var 3
  let DX := Term.var 4
  let f1 := NNFForm.neq (.add (binTerm 1) (.var 13)) d
  let f2 := NNFForm.neq M (.mul (.mul (binTerm 8) L) d)
  let f3 := NNFForm.neq (.add (.mul (binTerm 16) E) (.var 14)) M
  let f4 := NNFForm.neq (.add M (.var 12)) (.add (.add L (.add E E)) (.add (.mul d L) DX))
  let concl := leFormW 15 (.mul (binTerm 5) M) (.mul (binTerm 8) DX)
  let sBase3 := f3 :: f2 :: f1 :: concl :: ringCtx
  have hsBase3 : noShadowSeq sBase3 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
  have h12_s3 : ∀ q ∈ sBase3, 12 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [f3, freeVarsNNF, termVars, termVars_binTerm, E, M]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [f2, freeVarsNNF, termVars, termVars_binTerm, M, L, d]
      · rcases List.mem_cons.mp hq2 with rfl | hq3
        · simp [f1, freeVarsNNF, termVars, termVars_binTerm, d]
        · rcases List.mem_cons.mp hq3 with rfl | ht
          · simp [concl, freeVarsNNF, termVars, termVars_binTerm, M, DX]
          · exact ringCtx_freeVars_nil q ht 12
  let pAll12 : CertRW (.all 12 f4 :: sBase3) :=
    mkAllNum 12 f4 12 (freeForTermNNF_self 12 _) h12_s3
      (by simp [freeVarsNNF]) rfl hsBase3 (certCast (by rw [substNNF_self]) c8PriceGapBodyC)
  let g4 := NNFForm.or (.all 12 f4) concl
  let pG4 : CertRW (f3 :: g4 :: f2 :: f1 :: ringCtx) :=
    let pOr : CertRW (g4 :: f3 :: f2 :: f1 :: ringCtx) :=
      packOr2P rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · rcases List.mem_cons.mp ht2 with rfl | ht3
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              · rcases List.mem_cons.mp ht3 with rfl | ht4
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                · rcases List.mem_cons.mp ht4 with rfl | ht5
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht5)))))
          (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))))) pAll12)
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))) pOr
  let sBase2 := g4 :: f2 :: f1 :: ringCtx
  have hsBase2 : noShadowSeq sBase2 :=
    noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
  have h14_s2 : ∀ q ∈ sBase2, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [g4, f4, concl, freeVarsNNF, termVars, termVars_binTerm, d, L, M, E, DX]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [f2, freeVarsNNF, termVars, termVars_binTerm, M, L, d]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · simp [f1, freeVarsNNF, termVars, termVars_binTerm, d]
        · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (.all 14 f3 :: sBase2) :=
    mkAllNum 14 f3 14 (freeForTermNNF_self 14 _) h14_s2
      (by simp [freeVarsNNF]) rfl hsBase2 (certCast (by rw [substNNF_self]) pG4)
  let g3 := NNFForm.or (.all 14 f3) g4
  let pG3 : CertRW (f2 :: g3 :: f1 :: ringCtx) :=
    let pOr : CertRW (g3 :: f2 :: f1 :: ringCtx) :=
      packOr2P rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pAll14
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) pOr
  let g2 := NNFForm.or f2 g3
  let pG2 : CertRW (f1 :: g2 :: ringCtx) :=
    let pOr : CertRW (g2 :: f1 :: ringCtx) :=
      packOr2P rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pG3
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pOr
  pack1AllImpliesP [0, 1, 2, 3, 4] (by decide) (.add (binTerm 1) (.var 13)) d g2 rfl rfl
    (by simp [g2, g3, g4, f2, f3, f4, concl, freeVarsNNF, termVars, termVars_binTerm, d, L, M, E, DX]) pG2

/-- **Law 2 (`Tree3GramC8PriceGap.lean:20–23`, Fejér upper vs lower clash):**
    `∀ M DX, 0 < M → 5 * M ≤ 8 * DX → ¬(8 * DX ≤ 2 * M)`. -/
def c8PriceGapUpperClashForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLtFormW 13 .zero (.var 0))
      (.or (notLeFormW 14 (.mul (binTerm 5) (.var 0)) (.mul (binTerm 8) (.var 1)))
        (notLeFormW 15 (.mul (binTerm 8) (.var 1)) (.mul (binTerm 2) (.var 0)))))

def certC8PriceGapUpperClashInRing : CertRW (c8PriceGapUpperClashForm :: ringCtx) :=
  let M := Term.var 0
  let DX := Term.var 1
  let c2 := binTerm 2
  let c3 := binTerm 3
  let c5 := binTerm 5
  let c8 := binTerm 8
  let concl := notLeFormW 15 (.mul c8 DX) (.mul c2 M)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add .zero (.succ (.var 13))) M :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.mul c5 M) (.var 14)) (.mul c8 DX) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := .neq (.add (.mul c8 DX) (.var 15)) (.mul c2 M) :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  have h2 : maxVarTerm c2 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h3 : maxVarTerm c3 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hPos : CertRW (.eq (.add .zero (.succ (.var 13))) M :: s3) := lit2P rfl rfl hs0
  let hLow : CertRW (.eq (.add (.mul c5 M) (.var 14)) (.mul c8 DX) :: s3) := lit1P rfl hs1
  let hUp : CertRW (.eq (.add (.mul c8 DX) (.var 15)) (.mul c2 M) :: s3) := lit0P hs2
  -- `M = S(v13)` -> `3*M = 3*S(v13) = 3*v13 + 3 = S(3*v13 + 2)`
  let hM : CertRW (.eq M (.succ (.var 13)) :: s3) :=
    rTrans hs3 (rSymm hs3 hPos) (rAddZeroL hs3 hr3 (.succ (.var 13)))
  let h3M : CertRW (.eq (.mul c3 M) (.succ (.add (.mul c3 (.var 13)) c2)) :: s3) :=
    rTrans hs3 (rMulCongR hs3 c3 hM)
      (rTrans hs3 (rMulSuccR hs3 c3 (.var 13))
        (rTrans hs3 (rAddCongR hs3 (.mul c3 (.var 13)) (rSymm hs3 (certBinSucc hs3 hr3 2)))
          (rAddSuccR hs3 (.mul c3 (.var 13)) c2)))
  -- `2*M + S((3*v13 + 2) + (v14 + v15)) = (2*M + 3*M) + (v14 + v15) = (5*M + v14) + v15 = 8*DX + v15 = 2*M`
  let w0 := Term.add (.mul c3 (.var 13)) c2
  let w := Term.add w0 (.add (.var 14) (.var 15))
  let h23 : CertRW (.eq (.add (.mul c2 M) (.mul c3 M)) (.mul c5 M) :: s3) :=
    rTrans hs3 (rSymm hs3 (rMulRDist hs3 hr3 c2 c3 M h2 h3 (by decide)))
      (rMulCongL hs3 M (certBinAdd hs3 hr3 2 3))
  let hSelf : CertRW (.eq (.add (.mul c2 M) (.succ w)) (.mul c2 M) :: s3) :=
    rTrans hs3 (rAddCongR hs3 (.mul c2 M) (rSymm hs3 (rAddSuccL hs3 hr3 w0 (.add (.var 14) (.var 15))
      (by simp [w0, c2, c3, maxVarTerm, maxVarTerm_binTerm]))))
      (rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 (.mul c2 M) (.succ w0) (.add (.var 14) (.var 15))
        (by simp [M, maxVarTerm]; omega) (by simp [w0, c2, c3, maxVarTerm, maxVarTerm_binTerm])))
        (rTrans hs3 (rAddCongL hs3 (.add (.var 14) (.var 15)) (rTrans hs3 (rAddCongR hs3 (.mul c2 M) (rSymm hs3 h3M)) h23))
          (rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 (.mul c5 M) (.var 14) (.var 15)
            (by simp [c5, M, maxVarTerm, maxVarTerm_binTerm]) (by decide)))
            (rTrans hs3 (rAddCongL hs3 (.var 15) hLow) hUp))))
  let pContra : CertRW s3 :=
    rContraAddSuccSelfP hs3 hr3 (by simp [w, w0, c2, c3, maxVarTerm, maxVarTerm_binTerm]) hSelf
  have h15_s2 : ∀ q ∈ s2, 15 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [freeVarsNNF, termVars, termVars_binTerm, c5, c8, M, DX]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [freeVarsNNF, termVars, M]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · simp [concl, freeVarsNNF, termVars, termVars_binTerm, c2, c8, M, DX]
        · exact ringCtx_freeVars_nil q ht 15
  let pAll15 : CertRW (concl :: s2) :=
    mkAllNum 15 (.neq (.add (.mul c8 DX) (.var 15)) (.mul c2 M)) 15 (freeForTermNNF_self 15 _) h15_s2
      (by simp [freeVarsNNF]) rfl hs2 (certCast (by rw [substNNF_self]) pContra)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pAll15
  pack2AllImpliesP [0, 1] (by decide)
    (.add .zero (.succ (.var 13))) M (.add (.mul c5 M) (.var 14)) (.mul c8 DX)
    concl rfl rfl
    (by simp [freeVarsNNF, termVars, M])
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm, c2, c8, M, DX])
    (by simp [freeVarsNNF, termVars, termVars_binTerm, c5, c8, M, DX])
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm, c2, c8, M, DX])
    pBody

/-- **Law 3 (`Tree3GramC8PriceGap.lean:20`, cleared Fejér harmonic-bill identity):**
    `∀ M M1, M = M1 + 1 → 4 * M + 4 * M1 + 4 = 8 * M`. -/
def c8BillIdentityForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (.neq (.var 0) (.add (.var 1) (binTerm 1)))
      (.eq (.add (.add (.mul (binTerm 4) (.var 0)) (.mul (binTerm 4) (.var 1))) (binTerm 4))
           (.mul (binTerm 8) (.var 0))))

def certC8BillIdentityInRing : CertRW (c8BillIdentityForm :: ringCtx) :=
  let M := Term.var 0
  let M1 := Term.var 1
  let c1 := binTerm 1
  let c4 := binTerm 4
  let c8 := binTerm 8
  let concl := NNFForm.eq (.add (.add (.mul c4 M) (.mul c4 M1)) c4) (.mul c8 M)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq M (.add M1 c1) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  have h4 : maxVarTerm c4 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq M (.add M1 c1) :: s1) := lit0P hs0
  -- `4*M1 + 4 = 4*M1 + 4*1 = 4*(M1 + 1) = 4*M`
  let h4M : CertRW (.eq (.add (.mul c4 M1) c4) (.mul c4 M) :: s1) :=
    rTrans hs1 (rAddCongR hs1 (.mul c4 M1) (rSymm hs1 (certBinMul hs1 hr1 4 1)))
      (rTrans hs1 (rSymm hs1 (rMulLDist hs1 hr1 c4 M1 c1 h4 (by decide)))
        (rMulCongR hs1 c4 (rSymm hs1 h1)))
  let hEq : CertRW (.eq (.add (.add (.mul c4 M) (.mul c4 M1)) c4) (.mul c8 M) :: s1) :=
    rTrans hs1 (rAddAssoc hs1 hr1 (.mul c4 M) (.mul c4 M1) c4 (by simp [M, maxVarTerm]; omega) (by simp [M1, maxVarTerm]; omega))
      (rTrans hs1 (rAddCongR hs1 (.mul c4 M) h4M)
        (rTrans hs1 (rSymm hs1 (rMulRDist hs1 hr1 c4 c4 M h4 h4 (by decide)))
          (rMulCongL hs1 M (certBinAdd hs1 hr1 4 4))))
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 hEq
  rWrapAllVars [0, 1] _ (by decide) rfl (packOr2P rfl rfl noShadowSeq_ringCtx pBody)

/-- **Law 4 (`Tree3GramC8ActualMasks.lean:14–15`, `card K = (2 * K)^2 = 4 * K^2`):**
    `∀ K, (2 * K) * (2 * K) = 4 * (K * K)`. -/
def c8ActualMasksCardForm : NNFForm :=
  wrapAllVars [0]
    (.eq (.mul (.mul (binTerm 2) (.var 0)) (.mul (binTerm 2) (.var 0)))
         (.mul (binTerm 4) (.mul (.var 0) (.var 0))))

def certC8ActualMasksCardInRing : CertRW (c8ActualMasksCardForm :: ringCtx) :=
  let K := Term.var 0
  let c2 := binTerm 2
  let c4 := binTerm 4
  let concl := NNFForm.eq (.mul (.mul c2 K) (.mul c2 K)) (.mul c4 (.mul K K))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr0 : HasRing s0 := hasRing_cons hasRing_self
  have h2 : maxVarTerm c2 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hMid : CertRW (.eq (.mul (.mul c2 K) (.mul c2 K)) (.mul (.mul c2 c2) (.mul K K)) :: s0) :=
    rTrans hs0 (rMulAssoc hs0 hr0 c2 K (.mul c2 K) h2 (by decide))
      (rTrans hs0
        (rMulCongR hs0 c2
          (rTrans hs0 (rSymm hs0 (rMulAssoc hs0 hr0 K c2 K (by decide) h2))
            (rTrans hs0 (rMulCongL hs0 K (rMulComm hs0 hr0 K c2 (by decide)))
              (rMulAssoc hs0 hr0 c2 K K h2 (by decide)))))
        (rSymm hs0 (rMulAssoc hs0 hr0 c2 c2 (.mul K K) h2 h2)))
  let hEq : CertRW (.eq (.mul (.mul c2 K) (.mul c2 K)) (.mul c4 (.mul K K)) :: s0) :=
    rTrans hs0 hMid (rMulCongL hs0 (.mul K K) (certBinMul hs0 hr0 2 2))
  let pBody : CertRW s0 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact ht) hs0 hEq
  rWrapAllVars [0] _ (by decide) rfl pBody

/-- **Law 5 (`Tree3GramC8ActualTags.lean:17, 50–53`, `K = 8 * N → 4 * N ≤ K`):**
    Cleared-denominator `4 / K ≤ 1 / N`. -/
def c8ActualTagsRatioForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (.neq (.var 0) (.mul (binTerm 8) (.var 1)))
      (leFormW 15 (.mul (binTerm 4) (.var 1)) (.var 0)))

def certC8ActualTagsRatioInRing : CertRW (c8ActualTagsRatioForm :: ringCtx) :=
  let K := Term.var 0
  let N := Term.var 1
  let c4 := binTerm 4
  let c8 := binTerm 8
  let concl := leFormW 15 (.mul c4 N) K
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq K (.mul c8 N) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  have h4 : maxVarTerm c4 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq K (.mul c8 N) :: s1) := lit0P hs0
  let w := Term.mul c4 N
  let hEq : CertRW (.eq (.add (.mul c4 N) w) K :: s1) :=
    rTrans hs1 (rSymm hs1 (rMulRDist hs1 hr1 c4 c4 N h4 h4 (by decide)))
      (rTrans hs1 (rMulCongL hs1 N (certBinAdd hs1 hr1 4 4)) (rSymm hs1 h1))
  let pEx : CertRW (concl :: s1) :=
    mkExNum 15 (.eq (.add (.mul c4 N) (.var 15)) K) w
      (by simp [freeForTermNNF]) rfl hs1 (certCast rfl hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  rWrapAllVars [0, 1] _ (by decide) rfl (packOr2P rfl rfl noShadowSeq_ringCtx pBody)

/-- **Law 6 (`Tree3GramC8PhaseUpper.lean:25`, quadratic phase-upper scaling):**
    `∀ N W E I, I ≤ 4 * (N * W + E) → W ≤ N → I ≤ 4 * (N * N + E)`. -/
def c8PhaseUpperQuadForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 13 (.var 3) (.mul (binTerm 4) (.add (.mul (.var 0) (.var 1)) (.var 2))))
      (.or (notLeFormW 14 (.var 1) (.var 0))
        (leFormW 15 (.var 3) (.mul (binTerm 4) (.add (.mul (.var 0) (.var 0)) (.var 2))))))

def certC8PhaseUpperQuadInRing : CertRW (c8PhaseUpperQuadForm :: ringCtx) :=
  let N := Term.var 0
  let W := Term.var 1
  let E := Term.var 2
  let I := Term.var 3
  let c4 := binTerm 4
  let concl := leFormW 15 I (.mul c4 (.add (.mul N N) E))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add I (.var 13)) (.mul c4 (.add (.mul N W) E)) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add W (.var 14)) N :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have h4 : maxVarTerm c4 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq (.add I (.var 13)) (.mul c4 (.add (.mul N W) E)) :: s2) := lit1P rfl hs0
  let h2 : CertRW (.eq (.add W (.var 14)) N :: s2) := lit0P hs1
  -- `(N*W + E) + N*v14 = (N*W + N*v14) + E = N*(W + v14) + E = N*N + E`
  let hIn : CertRW (.eq (.add (.add (.mul N W) E) (.mul N (.var 14))) (.add (.mul N N) E) :: s2) :=
    rTrans hs2 (rAddAssoc hs2 hr2 (.mul N W) E (.mul N (.var 14)) (by decide) (by decide))
      (rTrans hs2 (rAddCongR hs2 (.mul N W) (rAddComm hs2 hr2 E (.mul N (.var 14)) (by decide)))
        (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 (.mul N W) (.mul N (.var 14)) E (by decide) (by decide)))
          (rAddCongL hs2 E
            (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 N W (.var 14) (by decide) (by decide)))
              (rMulCongR hs2 N h2)))))
  let w := Term.add (.var 13) (.mul c4 (.mul N (.var 14)))
  let hEq : CertRW (.eq (.add I w) (.mul c4 (.add (.mul N N) E)) :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 I (.var 13) (.mul c4 (.mul N (.var 14))) (by decide) (by decide)))
      (rTrans hs2 (rAddCongL hs2 (.mul c4 (.mul N (.var 14))) h1)
        (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 c4 (.add (.mul N W) E) (.mul N (.var 14)) h4 (by decide)))
          (rMulCongR hs2 c4 hIn)))
  let pEx : CertRW (concl :: s2) :=
    mkExNum 15 (.eq (.add I (.var 15)) (.mul c4 (.add (.mul N N) E))) w
      (by simp [freeForTermNNF]) rfl hs2 (certCast rfl hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImpliesP [0, 1, 2, 3] (by decide)
    (.add I (.var 13)) (.mul c4 (.add (.mul N W) E)) (.add W (.var 14)) N
    concl rfl rfl
    (by simp [freeVarsNNF, termVars, termVars_binTerm, c4, N, W, E, I])
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm, c4, N, E, I])
    (by simp [freeVarsNNF, termVars, N, W])
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm, c4, N, E, I])
    pBody

/-! ## Part 2: `Tree3GramC9ActualCoverStop` & `Tree3GramC9TerminalBand` Laws (`ringCtx`) -/

/-- **Law 7 (`Tree3GramC9TerminalBand.lean:9, 35`, `level d = 2 + 4 * d` step):**
    `∀ d, (2 + 4 * d) + 4 = 2 + 4 * (d + 1)`. -/
def c9CoverStopLevelStepForm : NNFForm :=
  wrapAllVars [0]
    (.eq (.add (.add (binTerm 2) (.mul (binTerm 4) (.var 0))) (binTerm 4))
         (.add (binTerm 2) (.mul (binTerm 4) (.add (.var 0) (binTerm 1)))))

def certC9CoverStopLevelStepInRing : CertRW (c9CoverStopLevelStepForm :: ringCtx) :=
  let d := Term.var 0
  let c1 := binTerm 1
  let c2 := binTerm 2
  let c4 := binTerm 4
  let concl := NNFForm.eq (.add (.add c2 (.mul c4 d)) c4) (.add c2 (.mul c4 (.add d c1)))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr0 : HasRing s0 := hasRing_cons hasRing_self
  have h2 : maxVarTerm c2 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h4 : maxVarTerm c4 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hDist : CertRW (.eq (.add (.mul c4 d) c4) (.mul c4 (.add d c1)) :: s0) :=
    rTrans hs0 (rAddCongR hs0 (.mul c4 d) (rSymm hs0 (certBinMul hs0 hr0 4 1)))
      (rSymm hs0 (rMulLDist hs0 hr0 c4 d c1 h4 (by decide)))
  let hEq : CertRW (.eq (.add (.add c2 (.mul c4 d)) c4) (.add c2 (.mul c4 (.add d c1))) :: s0) :=
    rTrans hs0 (rAddAssoc hs0 hr0 c2 (.mul c4 d) c4 h2 (by simp [d, maxVarTerm]; omega))
      (rAddCongR hs0 c2 hDist)
  let pBody : CertRW s0 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact ht) hs0 hEq
  rWrapAllVars [0] _ (by decide) rfl pBody

/-- **Law 8 (`Tree3GramC9TerminalBand.lean:10`, `c9-receipt.json:33`, terminal exponent):**
    `∀ M1, 2 * (3 * M1 + 2) + 2 = 6 * (M1 + 1)` (`2 * (3 * M - 1) + 2 = 6 * M` for `M = M1 + 1`). -/
def c9TerminalWeightExpForm : NNFForm :=
  wrapAllVars [0]
    (.eq (.add (.mul (binTerm 2) (.add (.mul (binTerm 3) (.var 0)) (binTerm 2))) (binTerm 2))
         (.mul (binTerm 6) (.add (.var 0) (binTerm 1))))

def certC9TerminalWeightExpInRing : CertRW (c9TerminalWeightExpForm :: ringCtx) :=
  let M1 := Term.var 0
  let c1 := binTerm 1
  let c2 := binTerm 2
  let c3 := binTerm 3
  let c4 := binTerm 4
  let c6 := binTerm 6
  let concl := NNFForm.eq (.add (.mul c2 (.add (.mul c3 M1) c2)) c2) (.mul c6 (.add M1 c1))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr0 : HasRing s0 := hasRing_cons hasRing_self
  have h2 : maxVarTerm c2 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h3 : maxVarTerm c3 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h4 : maxVarTerm c4 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h6 : maxVarTerm c6 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hLhs : CertRW (.eq (.mul c2 (.add (.mul c3 M1) c2)) (.add (.mul c6 M1) c4) :: s0) :=
    rTrans hs0 (rMulLDist hs0 hr0 c2 (.mul c3 M1) c2 h2 (by simp [M1, maxVarTerm]; omega))
      (rAddCong hs0
        (rTrans hs0 (rSymm hs0 (rMulAssoc hs0 hr0 c2 c3 M1 h2 h3)) (rMulCongL hs0 M1 (certBinMul hs0 hr0 2 3)))
        (certBinMul hs0 hr0 2 2))
  let hRhs : CertRW (.eq (.add (.mul c6 M1) c6) (.mul c6 (.add M1 c1)) :: s0) :=
    rTrans hs0 (rAddCongR hs0 (.mul c6 M1) (rSymm hs0 (certBinMul hs0 hr0 6 1)))
      (rSymm hs0 (rMulLDist hs0 hr0 c6 M1 c1 h6 (by decide)))
  let hEq : CertRW (.eq (.add (.mul c2 (.add (.mul c3 M1) c2)) c2) (.mul c6 (.add M1 c1)) :: s0) :=
    rTrans hs0 (rAddCongL hs0 c2 hLhs)
      (rTrans hs0 (rAddAssoc hs0 hr0 (.mul c6 M1) c4 c2 (by simp [M1, maxVarTerm]; omega) h4)
        (rTrans hs0 (rAddCongR hs0 (.mul c6 M1) (certBinAdd hs0 hr0 4 2)) hRhs))
  let pBody : CertRW s0 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact ht) hs0 hEq
  rWrapAllVars [0] _ (by decide) rfl pBody

/-- **Law 9 (`Tree3GramC9ActualCoverStop.lean:22`, successor stage inside `depth M`):**
    `∀ i c, i < 2 + 4 * c → i + 1 ≤ 2 + 4 * c`. -/
def c9StopStageRoomForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLtFormW 13 (.var 0) (.add (binTerm 2) (.mul (binTerm 4) (.var 1))))
      (leFormW 15 (.add (.var 0) (binTerm 1)) (.add (binTerm 2) (.mul (binTerm 4) (.var 1)))))

def certC9StopStageRoomInRing : CertRW (c9StopStageRoomForm :: ringCtx) :=
  let i := Term.var 0
  let c := Term.var 1
  let c1 := binTerm 1
  let D := Term.add (binTerm 2) (.mul (binTerm 4) c)
  let concl := leFormW 15 (.add i c1) D
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add i (.succ (.var 13))) D :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let h1 : CertRW (.eq (.add i (.succ (.var 13))) D :: s1) := lit0P hs0
  -- `(i + 1) + v13 = i + (1 + v13) = i + S(v13) = D`
  let h1v : CertRW (.eq (.add c1 (.var 13)) (.succ (.var 13)) :: s1) :=
    rTrans hs1 (rAddSuccL hs1 hr1 .zero (.var 13) (by decide))
      (rSuccCong hs1 (rAddZeroL hs1 hr1 (.var 13)))
  let hEq : CertRW (.eq (.add (.add i c1) (.var 13)) D :: s1) :=
    rTrans hs1 (rAddAssoc hs1 hr1 i c1 (.var 13) (by decide) (by rw [maxVarTerm_binTerm]; decide))
      (rTrans hs1 (rAddCongR hs1 i h1v) h1)
  let pEx : CertRW (concl :: s1) :=
    mkExNum 15 (.eq (.add (.add i c1) (.var 15)) D) (.var 13)
      (by simp [freeForTermNNF]) rfl hs1 (certCast rfl hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  pack1AllImpliesP [0, 1] (by decide) (.add i (.succ (.var 13))) D concl rfl rfl
    (by simp [concl, D, c1, i, c, freeVarsNNF, termVars, termVars_binTerm]) pBody

/-! ## Part 3: Conjoined Master Certificate (`certR2C8PhysicalClashAndC9StopFull`),
    Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction -/

def r2C8PhysicalClashAndC9StopFullForm : NNFForm :=
  .and c8PriceGapLowerBoundForm
    (.and c8PriceGapUpperClashForm
      (.and c8BillIdentityForm
        (.and c8ActualMasksCardForm
          (.and c8ActualTagsRatioForm
            (.and c8PhaseUpperQuadForm
              (.and c9CoverStopLevelStepForm
                (.and c9TerminalWeightExpForm
                  c9StopStageRoomForm)))))))

theorem r2C8PhysicalClashAndC9StopFullForm_noShadowing :
    noShadowingNNF [] [] r2C8PhysicalClashAndC9StopFullForm = true := by
  decide

def certR2C8PhysicalClashAndC9StopFullInRing :
    CertRW (r2C8PhysicalClashAndC9StopFullForm :: ringCtx) :=
  let h1 : noShadowingNNF [] [] c8PriceGapLowerBoundForm = true := by decide
  let h2 : noShadowingNNF [] [] c8PriceGapUpperClashForm = true := by decide
  let h3 : noShadowingNNF [] [] c8BillIdentityForm = true := by decide
  let h4 : noShadowingNNF [] [] c8ActualMasksCardForm = true := by decide
  let h5 : noShadowingNNF [] [] c8ActualTagsRatioForm = true := by decide
  let h6 : noShadowingNNF [] [] c8PhaseUpperQuadForm = true := by decide
  let h7 : noShadowingNNF [] [] c9CoverStopLevelStepForm = true := by decide
  let h8 : noShadowingNNF [] [] c9TerminalWeightExpForm = true := by decide
  let h9 : noShadowingNNF [] [] c9StopStageRoomForm = true := by decide
  let p89 := certAndIntro h8 h9 noShadowSeq_ringCtx
    certC9TerminalWeightExpInRing certC9StopStageRoomInRing
  let p79 := certAndIntro h7 (by simp [noShadowingNNF, h8, h9]) noShadowSeq_ringCtx
    certC9CoverStopLevelStepInRing p89
  let p69 := certAndIntro h6 (by simp [noShadowingNNF, h7, h8, h9]) noShadowSeq_ringCtx
    certC8PhaseUpperQuadInRing p79
  let p59 := certAndIntro h5 (by simp [noShadowingNNF, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC8ActualTagsRatioInRing p69
  let p49 := certAndIntro h4 (by simp [noShadowingNNF, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC8ActualMasksCardInRing p59
  let p39 := certAndIntro h3 (by simp [noShadowingNNF, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC8BillIdentityInRing p49
  let p29 := certAndIntro h2 (by simp [noShadowingNNF, h3, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC8PriceGapUpperClashInRing p39
  certAndIntro h1 (by simp [noShadowingNNF, h2, h3, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC8PriceGapLowerBoundInRing p29

/-- **Master Closed `CertRW` Certificate** combining all 9 C8 physical-clash &
    C9 cover-stop arithmetic laws, discharging `ringCtx` ONCE. -/
def certR2C8PhysicalClashAndC9StopFull :
    CertRW [r2C8PhysicalClashAndC9StopFullForm] :=
  certDischargeRingCtx r2C8PhysicalClashAndC9StopFullForm_noShadowing
    certR2C8PhysicalClashAndC9StopFullInRing

theorem certR2C8PhysicalClashAndC9StopFull_checkDomain :
    checkDomain certR2C8PhysicalClashAndC9StopFull.1 :=
  certR2C8PhysicalClashAndC9StopFull.2

private theorem foldl_add_shift_p : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_p xs (acc + x), foldl_add_shift_p xs x]; omega

private theorem seqWidth_cons_le_p (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_p]; omega

private theorem nnfLen_and_p (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl

private theorem nnfLen_and_right_p (a b : NNFForm) : nnfLen b ≤ nnfLen (.and a b) := by
  rw [nnfLen_and_p]; omega

private theorem certAndIntro_ring_step_p {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hM : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 14000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 40000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le_p (.and a b) ringCtx
  omega

private theorem combine9_rwLen_p {d r s1 s2 s3 s4 s5 s6 s7 s8 s9 f : Nat}
    (hDis : d < r + 22 * f + 2 ^ 23)
    (hIn : r ≤ s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + s9 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000)
    (hf : f < 14000) :
    d < s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + 2 ^ 24 := by
  omega

theorem certR2C8PhysicalClashAndC9StopFull_rwLen_decomp :
    rwLen certR2C8PhysicalClashAndC9StopFull.1 <
      rwLen certC8PriceGapLowerBoundInRing.1 +
      rwLen certC8PriceGapUpperClashInRing.1 +
      rwLen certC8BillIdentityInRing.1 +
      rwLen certC8ActualMasksCardInRing.1 +
      rwLen certC8ActualTagsRatioInRing.1 +
      rwLen certC8PhaseUpperQuadInRing.1 +
      rwLen certC9CoverStopLevelStepInRing.1 +
      rwLen certC9TerminalWeightExpInRing.1 +
      rwLen certC9StopStageRoomInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen c8PriceGapLowerBoundForm < 500 := by decide
  have hf2 : nnfLen c8PriceGapUpperClashForm < 500 := by decide
  have hf3 : nnfLen c8BillIdentityForm < 500 := by decide
  have hf4 : nnfLen c8ActualMasksCardForm < 500 := by decide
  have hf5 : nnfLen c8ActualTagsRatioForm < 500 := by decide
  have hf6 : nnfLen c8PhaseUpperQuadForm < 500 := by decide
  have hf7 : nnfLen c9CoverStopLevelStepForm < 500 := by decide
  have hf8 : nnfLen c9TerminalWeightExpForm < 500 := by decide
  have hf9 : nnfLen c9StopStageRoomForm < 500 := by decide
  have hF0 : nnfLen r2C8PhysicalClashAndC9StopFullForm < 14000 := by
    simp only [r2C8PhysicalClashAndC9StopFullForm, nnfLen_and_p]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right_p _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right_p _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right_p _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right_p _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right_p _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right_p _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right_p _ _) hF6
  have hIn : rwLen certR2C8PhysicalClashAndC9StopFullInRing.1 ≤
      rwLen certC8PriceGapLowerBoundInRing.1 +
      (rwLen certC8PriceGapUpperClashInRing.1 +
       (rwLen certC8BillIdentityInRing.1 +
        (rwLen certC8ActualMasksCardInRing.1 +
         (rwLen certC8ActualTagsRatioInRing.1 +
          (rwLen certC8PhaseUpperQuadInRing.1 +
           (rwLen certC9CoverStopLevelStepInRing.1 +
            (rwLen certC9TerminalWeightExpInRing.1 +
             rwLen certC9StopStageRoomInRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certR2C8PhysicalClashAndC9StopFullInRing; dsimp only
    exact certAndIntro_ring_step_p _ _ certC8PriceGapLowerBoundInRing _
      (certAndIntro_ring_step_p _ _ certC8PriceGapUpperClashInRing _
        (certAndIntro_ring_step_p _ _ certC8BillIdentityInRing _
          (certAndIntro_ring_step_p _ _ certC8ActualMasksCardInRing _
            (certAndIntro_ring_step_p _ _ certC8ActualTagsRatioInRing _
              (certAndIntro_ring_step_p _ _ certC8PhaseUpperQuadInRing _
                (certAndIntro_ring_step_p _ _ certC9CoverStopLevelStepInRing _
                  (certAndIntro_ring_step_p _ _ certC9TerminalWeightExpInRing certC9StopStageRoomInRing
                    (Nat.le_refl _) hF7 hW)
                  hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine9_rwLen_p
    (certDischargeRingCtx_rwLen_le r2C8PhysicalClashAndC9StopFullForm_noShadowing
      certR2C8PhysicalClashAndC9StopFullInRing)
    hIn hF0

theorem certR2C8PhysicalClashAndC9StopFull_sound (env : Env) :
    holdsNNF env r2C8PhysicalClashAndC9StopFullForm := by
  have h := rwProof_sound_sequent certR2C8PhysicalClashAndC9StopFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_ite_p (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct extraction of all 9 standard `Nat` C8 physical-clash & C9 cover-stop theorems
    from `certR2C8PhysicalClashAndC9StopFull`. -/
theorem certR2C8PhysicalClashAndC9StopFull_extract_nat (env : Env) :
    (∀ d L M E DX : Nat, 1 ≤ d → M = (8 * L) * d → 16 * E ≤ M →
      M ≤ (L + (E + E)) + (d * L + DX) → 5 * M ≤ 8 * DX) ∧
    (∀ M DX : Nat, 0 < M → 5 * M ≤ 8 * DX → ¬(8 * DX ≤ 2 * M)) ∧
    (∀ M M1 : Nat, M = M1 + 1 → 4 * M + 4 * M1 + 4 = 8 * M) ∧
    (∀ K : Nat, (2 * K) * (2 * K) = 4 * (K * K)) ∧
    (∀ K N : Nat, K = 8 * N → 4 * N ≤ K) ∧
    (∀ N W E I : Nat, I ≤ 4 * (N * W + E) → W ≤ N → I ≤ 4 * (N * N + E)) ∧
    (∀ d : Nat, (2 + 4 * d) + 4 = 2 + 4 * (d + 1)) ∧
    (∀ M1 : Nat, 2 * (3 * M1 + 2) + 2 = 6 * (M1 + 1)) ∧
    (∀ i c : Nat, i < 2 + 4 * c → i + 1 ≤ 2 + 4 * c) := by
  have h := certR2C8PhysicalClashAndC9StopFull_sound env
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d L M E DX hd1 hM hE hLow
    have h1' := h1 d L M E DX
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_p, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h1'
    rcases h1' with hno1 | hneM | hnoE | hnoL | ⟨w, hw⟩
    · exact False.elim (hno1 (d - 1) (Nat.add_sub_of_le hd1))
    · exact False.elim (hneM hM)
    · exact False.elim (hnoE (M - 16 * E) (Nat.add_sub_of_le hE))
    · exact False.elim (hnoL (((L + (E + E)) + (d * L + DX)) - M) (Nat.add_sub_of_le hLow))
    · exact hw ▸ Nat.le_add_right _ w
  · intro M DX hPos hLow hUp
    have h2' := h2 M DX
    simp only [wrapAllVars, notLtFormW, notLeFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_p, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    rcases h2' with hno1 | hno2 | hno3
    · exact False.elim (hno1 (M - 1) (by omega))
    · exact False.elim (hno2 (8 * DX - 5 * M) (Nat.add_sub_of_le hLow))
    · exact False.elim (hno3 (2 * M - 8 * DX) (Nat.add_sub_of_le hUp))
  · intro M M1 hM
    have h3' := h3 M M1
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_p, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h3'
    rcases h3' with hne | heq
    · exact False.elim (hne hM)
    · exact heq
  · intro K
    have h4' := h4 K
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_p, Nat.reduceBEq, ↓reduceIte] at h4'
    exact h4'
  · intro K N hK
    have h5' := h5 K N
    simp only [wrapAllVars, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_p, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hne | ⟨w, hw⟩
    · exact False.elim (hne hK)
    · exact hw ▸ Nat.le_add_right _ w
  · intro N W E I hI hW
    have h6' := h6 N W E I
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_p, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h6'
    rcases h6' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (4 * (N * W + E) - I) (Nat.add_sub_of_le hI))
    · exact False.elim (hno2 (N - W) (Nat.add_sub_of_le hW))
    · exact hw ▸ Nat.le_add_right _ w
  · intro d
    have h7' := h7 d
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_p, Nat.reduceBEq, ↓reduceIte] at h7'
    exact h7'
  · intro M1
    have h8' := h8 M1
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_p, Nat.reduceBEq, ↓reduceIte] at h8'
    exact h8'
  · intro i c hlt
    have h9' := h9 i c
    simp only [wrapAllVars, notLtFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_p, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hno | ⟨w, hw⟩
    · exact False.elim (hno ((2 + 4 * c) - i - 1) (by omega))
    · exact hw ▸ Nat.le_add_right _ w

/-! ## Part 4: Direct `Tree3GramC8PriceGap.impossible` Corollary & Explicit Open Boundary -/

/-- Direct `Nat` extraction of `Tree3GramC8PriceGap.impossible` chaining Laws 1 & 2
    from `certR2C8PhysicalClashAndC9StopFull`: `1 ≤ d`, `0 < M`, `M = (8 * L) * d`,
    `16 * E ≤ M`, `M ≤ (L + 2*E) + (d*L + DX)`, and `8 * DX ≤ 2 * M` yield `False`! -/
theorem c8_price_gap_impossible_nat (env : Env) :
    ∀ d L M E DX : Nat, 1 ≤ d → 0 < M → M = (8 * L) * d → 16 * E ≤ M →
      M ≤ (L + (E + E)) + (d * L + DX) → 8 * DX ≤ 2 * M → False := by
  have hExt := certR2C8PhysicalClashAndC9StopFull_extract_nat env
  intro d L M E DX hd1 hMpos hM hE hLow hUp
  exact hExt.2.1 M DX hMpos (hExt.1 d L M E DX hd1 hM hE hLow) hUp

/-- Explicit Protocol B/C honesty boundary preserving `tree3-gram-c9-receipt.json:36`
    and `tree3-gram-c8-weighted-receipt.json:49`: while `certR2C8PhysicalClashAndC9StopFull`
    compiles the 9 core C8 clash & C9 cover-stop arithmetic laws into one closed `CertRW`,
    global closed length-bounded `exists_u_I_form` `CertRW` assembly and E11 closure remain
    explicitly open conditional obligations. -/
structure R2C8ClashC9StopOpenBoundary : Type where
  /-- **OPEN (global closed target proof):** length-bounded `exists_u_I_form` `CertRW` assembly. -/
  closedExistsUIFormProof : Prop
  /-- **OPEN (`E11`):** unit-distance E11 closure. -/
  e11UnitDistanceClosure : Prop

/-- Conditional end-to-end summary combining the unconditionally kernel-verified 9-law
    `CertRW` certificate `certR2C8PhysicalClashAndC9StopFull`, the direct
    `c8_price_gap_impossible_nat` refutation, and the explicit Protocol B/C open boundary. -/
theorem r2_c8_physical_clash_and_c9_stop_conditional (env : Env)
    (B : R2C8ClashC9StopOpenBoundary) :
    holdsNNF env r2C8PhysicalClashAndC9StopFullForm ∧
    checkDomain certR2C8PhysicalClashAndC9StopFull.1 ∧
    noShadowingNNF [] [] r2C8PhysicalClashAndC9StopFullForm = true ∧
    (∀ d L M E DX : Nat, 1 ≤ d → 0 < M → M = (8 * L) * d → 16 * E ≤ M →
      M ≤ (L + (E + E)) + (d * L + DX) → 8 * DX ≤ 2 * M → False) ∧
    (B.closedExistsUIFormProof → B.e11UnitDistanceClosure →
      B.closedExistsUIFormProof ∧ B.e11UnitDistanceClosure) :=
  ⟨certR2C8PhysicalClashAndC9StopFull_sound env,
   certR2C8PhysicalClashAndC9StopFull_checkDomain,
   r2C8PhysicalClashAndC9StopFullForm_noShadowing,
   c8_price_gap_impossible_nat env,
   fun hU hE => ⟨hU, hE⟩⟩

end ProtocolC.CompiledR2C8PhysicalClashAndC9StopRW
