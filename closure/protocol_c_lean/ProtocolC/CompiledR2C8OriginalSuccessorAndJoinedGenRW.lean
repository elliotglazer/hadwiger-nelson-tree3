/-
  Protocol C — Compiled R2 / C8 Original Successor (`5dbd6ad4`, `Tree3GramC8OriginalSuccessor.actual`)
  + C8/C9 Opposing-Conclusion Contradiction & Joined Generator First (`Tree3JoinedGeneratorFirst*`)
  Literal `TargetCalculus.RWProof` (`CertRW`) Module
  ==================================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.E11DisplacedCentreGlobalE1E3RW` ONLY —
  ZERO Mathlib, ZERO Lean meta-imports or metaprogramming extensions,
  standard core foundations `{propext, Classical.choice, Quot.sound}` only).

  Compiles the subtraction-free Peano Arithmetic laws backing Astra's `5dbd6ad4` breakthrough
  (`Tree3GramC8OriginalSuccessor.actual`, directly colliding with `Tree3D4C9ForcedSuccessor.forced`,
  together with `Tree3JoinedGeneratorFirst{Library, Machine, Model, Payload, Schedules, Trace}`)
  into ONE closed, `checkDomain`-certified, zero-shadowing (`noShadowingNNF [] [] = true`)
  `TargetCalculus.RWProof` (`CertRW`) certificate discharging `ringCtx` ONCE:

  0. **Part 0 — Pinned Read-Only Metadata & SHA-256 Digests (`5dbd6ad4`):**
     - `Tree3GramC8OriginalSuccessor.lean` (`c62c4afa...`),
     - Updated `tree3-gram-c8-weighted-receipt.json` (`cc9b1557...`),
     - `tree3-stage-joined-generator-first-rows.json` (`ad52282d...`) & all 8 data `.txt` digests,
     - All 6 `Tree3JoinedGeneratorFirst{Library, Machine, Model, Payload, Schedules, Trace}.lean`.

  1. **Part 1 — `Tree3GramC8OriginalSuccessor.actual` Wiring & C8/C9 Collision Laws (`ringCtx`):**
     - `certC8OrigSuccKFromDInRing` (`Tree3GramC8OriginalSuccessor.lean:25–26`):
       `∀ d N K, N = 32 * d → K = 8 * N → K = 256 * d`.
     - `certC8OrigSuccPositivityInRing` (`Tree3GramC8OriginalSuccessor.lean:24–29`):
       `∀ m d N K, 0 < m → d = m * m → N = 32 * d → K = 8 * N → 0 < K`.
     - `certC8OrigSuccMScaleKInRing` (`Tree3GramC8OriginalSuccessor.lean:25–26, 34`):
       `∀ d K L M, K = 256 * d → M = (8 * L) * d → 32 * M = L * K`.
     - `certC8OrigSuccBudgetMarginInRing` (`Tree3GramC8OriginalSuccessor.lean:47, 51`):
       `∀ E D, 256 * E ≤ D → 128 * (E + E) ≤ D` (`1/256` budget inside `1/128` weight margin).
     - `certC8C9OpposingMassContraInRing` (`Tree3GramC8OriginalSuccessor.actual:20` vs
       `Tree3D4C9ForcedSuccessor.forced:17`):
       `∀ m M D, M = 0 → m * M = D → ¬(0 < D)` (`m_S = 0` collides with `m_S = 1/m`).

  2. **Part 2 — `Tree3JoinedGeneratorFirst{Machine, Model, Payload, Trace}` Laws (`ringCtx`):**
     - `certJoinedGenPrepareEvenStrideInRing` (`Tree3JoinedGeneratorFirstPayload.lean:20`):
       `∀ k, 2 * (k + 5) = 2 * k + 10` (`g 253 = 2 * k + 10`).
     - `certJoinedGenLayoutBoundInRing` (`Tree3JoinedGeneratorFirstModel.lean:19`):
       `∀ r, r < 349 → r < 1254` (`Fin 349 ↪ Fin 1254` layout lift).
     - `certJoinedGenCallWordEncodeInRing` (`Tree3JoinedGeneratorFirstMachine.lean:117–118`):
       `∀ p w, w = 8 * (p + 1) → w = 8 * p + 8` (subroutine call-word encoding `w ≡ 0 (mod 8)`).
     - `certJoinedGenEnvDisjointInRing` (`Tree3JoinedGeneratorFirstTrace.lean:20, 28`):
       `∀ j i, j < 1000 → j ≠ 1000 + i` (argument namespace disjoint from register namespace).

  3. **Part 3 — Master Closed Certificate `certR2C8OriginalSuccessorAndJoinedGenFull`,
     Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction:**
     - Single closed `CertRW` discharging `ringCtx` ONCE (`rwLen < 2^25 < tower 5`).

  4. **Part 4 — Concrete Joined-Generator Row Checks, C8/C9 Contradiction Corollary &
     Explicit Protocol B/C Honesty Boundary:**
     - Verifies `5079 + 14383 = 19462` physical rows, `383 + 138 + 115 = 636` trace steps,
       and chains Law 5 into `∀ m mS : Nat, mS = 0 → m * mS = 1 → False`.
     - Keeps the global closed length-bounded `exists_u_I_form` proof and E11 unit-distance
       closure explicitly open/conditional.
-/
import ProtocolC.E11DisplacedCentreGlobalE1E3RW

namespace ProtocolC.CompiledR2C8OriginalSuccessorAndJoinedGenRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.E11DisplacedCentreGlobalE1E3RW

/-! ## Part 0: Pinned Read-Only Metadata & SHA-256 Digests (`5dbd6ad4`) -/

def commit5dbd6ad4 : String := "5dbd6ad4380e8524230c9e3e710e7994946bc5a3"

def sha256Tree3GramC8OriginalSuccessorLean : String :=
  "c62c4afaec01f5ca129660501a6b8f34993c4f96aeae371460586011eeecc8ee"
def sha256Tree3GramC8WeightedReceiptJson : String :=
  "cc9b1557f50b9e617c45f51aa991c7f3c102db4aedd1b6c5b342f2160c187b84"
def sha256JoinedGeneratorFirstRowsJson : String :=
  "ad52282d32645dee0c8cb147c843f266792eb564095069ce3967d3b170e5afd5"
def sha256JoinedGeneratorFirstCsv : String :=
  "f5d10464d20090244d9e1427f49e22a44f52b6528cf03e390f69856535df8df1"

def sha256JoinedGeneratorFirstLibraryLean : String :=
  "c16649f27f449ab19092abd8dcbc99d558585191c633708c7d6f41173ada473e"
def sha256JoinedGeneratorFirstMachineLean : String :=
  "71aa4db1af7216cac36ab6560c8b4835bb7479f2b39c39d2bc8419d1fb0db602"
def sha256JoinedGeneratorFirstModelLean : String :=
  "dab60cf032b063e7a8cb1303c88f2f02edd556de7a9e0e298d3f37ea5b51439c"
def sha256JoinedGeneratorFirstPayloadLean : String :=
  "f5ccc4aab62c24ac1fc0ec98662519a98aefa2caa13f3faa6d2ce8a0a121c424"
def sha256JoinedGeneratorFirstSchedulesLean : String :=
  "c383ede425d65767ce1b6d1d6c7a767e3041d6eeeba1e1a805e371242f2e9716"
def sha256JoinedGeneratorFirstTraceLean : String :=
  "cad90edc8bbd6741cf0571ea61a9cf7602da580c76a9c87b2e338eb636b8027a"

def sha256JoinedGenPermTxt : String :=
  "d3712f7a39fe77fcd64ab840f39a7f9bc09979661f17d85c9615647bdcea36e1"
def sha256JoinedGenInvTxt : String :=
  "36ad63d20f6697e771cd36d5508ebb75fb8b9f7409a8e8891d5a8e644f1605ab"
def sha256JoinedGenCounterTxt : String :=
  "133a7af8e6545d5f97b633779008729b178f3f4230f5601259db12fc21606e77"
def sha256JoinedGenAddressTxt : String :=
  "cb475b32437a462b575cae4e363126f0d560f18767925ba34e9e45bcde1f9121"
def sha256JoinedGenTapeTxt : String :=
  "14375d02faa4a54550acaf122cf09a37db99b258fc21c78a86bc5be06e3fc4c7"
def sha256JoinedGenPrepareTxt : String :=
  "c69a654740e91c3af9ac66c39b7f69482c84d81bbeb191c32718fa35820f4fd3"
def sha256JoinedGenHalfTxt : String :=
  "459974f3f1e6e64511f32f750992d49285a957d3f8c9b5f04aee10f4b054810d"
def sha256JoinedGenPayloadTxt : String :=
  "c80cca004b22a1d56e9232bf682fdfc71693b19d080c2fc6fa5a628cfdd8cb2e"

def jgSourceRows : Nat := 250731
def jgCounterRows : Nat := 943
def jgPhysicalRows : Nat := 19462
def jgArchivedPhysicalRows : Nat := 5079
def jgExtraPhysicalRows : Nat := 14383
def jgRegisters : Nat := 243
def jgPrepareSteps : Nat := 383
def jgHalfSteps : Nat := 138
def jgPayloadSteps : Nat := 115

/-! ## Section 0: Compact Local `CertRW` Helpers -/

private def packOr2J {a b : NNFForm} {side : List NNFForm}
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

private def lit0J {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

private def lit1J {φ : NNFForm} {s t : Term} {side : List NNFForm}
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

private def lit2J {φ ψ : NNFForm} {s t : Term} {side : List NNFForm}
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

private def lit3J {φ ψ χ : NNFForm} {s t : Term} {side : List NNFForm}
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

private def rContraAddSuccSelfJ {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a w : Term} (hw : maxVarTerm w < 20)
    (hEq : CertRW (.eq (.add a (.succ w)) a :: side)) : CertRW side :=
  let h0 : CertRW (.eq (.add a (.succ w)) (.add a .zero) :: side) :=
    rTrans hside hEq (rSymm hside (rAddZeroR hside a))
  let hCanc : CertRW (.eq (.succ w) .zero :: side) :=
    rAddCancelL hside hr (by simp [maxVarTerm]; exact hw) (by decide) h0
  let hNe : CertRW (.neq (.succ w) .zero :: side) := rLift rfl hside (certSuccNonZero w)
  certCut (.eq (.succ w) .zero) hside hCanc hNe

private def pack1AllImpliesJ (vs : List Nat) (hnd : vs.Nodup)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2J rfl hConclNS noShadowSeq_ringCtx pAll13)

private def pack2EqImpliesJ (vs : List Nat) (hnd : vs.Nodup)
    (a1 b1 a2 b2 : Term) (concl : NNFForm)
    (hConclNS : noShadowingNNF [] [] concl = true)
    (hAllNS : noShadowingNNF vs [] (.or (.neq a1 b1) (.or (.neq a2 b2) concl)) = true)
    (pBody : CertRW (.neq a2 b2 :: .neq a1 b1 :: concl :: ringCtx)) :
    CertRW (wrapAllVars vs (.or (.neq a1 b1) (.or (.neq a2 b2) concl)) :: ringCtx) :=
  let pOr : CertRW (.or (.neq a2 b2) concl :: .neq a1 b1 :: ringCtx) :=
    packOr2J rfl hConclNS (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2J rfl (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx pSwap)

/-! ## Part 1: `Tree3GramC8OriginalSuccessor.actual` Wiring & C8/C9 Collision Laws (`ringCtx`) -/

/-- **Law 1 (`Tree3GramC8OriginalSuccessor.lean:25–26`):**
    `∀ d N K, N = 32 * d → K = 8 * N → K = 256 * d`. -/
def c8OrigSuccKFromDForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (.neq (.var 1) (.mul (binTerm 32) (.var 0)))
      (.or (.neq (.var 2) (.mul (binTerm 8) (.var 1)))
        (.eq (.var 2) (.mul (binTerm 256) (.var 0)))))

def certC8OrigSuccKFromDInRing : CertRW (c8OrigSuccKFromDForm :: ringCtx) :=
  let d := Term.var 0
  let N := Term.var 1
  let K := Term.var 2
  let c8 := binTerm 8
  let c32 := binTerm 32
  let c256 := binTerm 256
  let concl := NNFForm.eq K (.mul c256 d)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq N (.mul c32 d) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq K (.mul c8 N) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have h8 : maxVarTerm c8 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h32 : maxVarTerm c32 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq N (.mul c32 d) :: s2) := lit1J rfl hs0
  let h2 : CertRW (.eq K (.mul c8 N) :: s2) := lit0J hs1
  let hEq : CertRW (.eq K (.mul c256 d) :: s2) :=
    rTrans hs2 h2
      (rTrans hs2 (rMulCongR hs2 c8 h1)
        (rTrans hs2 (rSymm hs2 (rMulAssoc hs2 hr2 c8 c32 d h8 h32))
          (rMulCongL hs2 d (certBinMul hs2 hr2 8 32))))
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 hEq
  pack2EqImpliesJ [0, 1, 2] (by decide) N (.mul c32 d) K (.mul c8 N) concl rfl rfl pBody

/-- **Law 2 (`Tree3GramC8OriginalSuccessor.lean:24–29`, `0 < m → 0 < K`):**
    `∀ m d N K, 0 < m → d = m * m → N = 32 * d → K = 8 * N → 0 < K`. -/
def c8OrigSuccPositivityForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (notLtFormW 13 .zero (.var 0))
      (.or (.neq (.var 1) (.mul (.var 0) (.var 0)))
        (.or (.neq (.var 2) (.mul (binTerm 32) (.var 1)))
          (.or (.neq (.var 3) (.mul (binTerm 8) (.var 2)))
            (ltFormW 15 .zero (.var 3))))))

def certC8OrigSuccPositivityInRing : CertRW (c8OrigSuccPositivityForm :: ringCtx) :=
  let m := Term.var 0
  let d := Term.var 1
  let N := Term.var 2
  let K := Term.var 3
  let c8 := binTerm 8
  let c32 := binTerm 32
  let c255 := binTerm 255
  let c256 := binTerm 256
  let concl := ltFormW 15 .zero K
  let f1 := NNFForm.neq (.add .zero (.succ (.var 13))) m
  let f2 := NNFForm.neq d (.mul m m)
  let f3 := NNFForm.neq N (.mul c32 d)
  let f4 := NNFForm.neq K (.mul c8 N)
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
  have h8 : maxVarTerm c8 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h32 : maxVarTerm c32 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h255 : maxVarTerm c255 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h256 : maxVarTerm c256 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hm0 : CertRW (.eq (.add .zero (.succ (.var 13))) m :: s4) := lit3J rfl rfl rfl hs0
  let hdEq : CertRW (.eq d (.mul m m) :: s4) := lit2J rfl rfl hs1
  let hNEq : CertRW (.eq N (.mul c32 d) :: s4) := lit1J rfl hs2
  let hKEq : CertRW (.eq K (.mul c8 N) :: s4) := lit0J hs3
  -- `m = S(v13)`
  let hm : CertRW (.eq m (.succ (.var 13)) :: s4) :=
    rTrans hs4 (rSymm hs4 hm0) (rAddZeroL hs4 hr4 (.succ (.var 13)))
  -- `d = S(v13) * S(v13) = S(v13) * v13 + S(v13) = S(S(v13) * v13 + v13)`
  let pD := Term.add (.mul (.succ (.var 13)) (.var 13)) (.var 13)
  let hdSucc : CertRW (.eq d (.succ pD) :: s4) :=
    rTrans hs4 hdEq
      (rTrans hs4 (rMulCongL hs4 m hm)
        (rTrans hs4 (rMulCongR hs4 (.succ (.var 13)) hm)
          (rTrans hs4 (rMulSuccR hs4 (.succ (.var 13)) (.var 13))
            (rAddSuccR hs4 (.mul (.succ (.var 13)) (.var 13)) (.var 13)))))
  -- `K = 256 * d = 256 * S(pD) = 256 * pD + 256 = 256 * pD + S(255) = S(256 * pD + 255)`
  let w := Term.add (.mul c256 pD) c255
  let h256Succ : CertRW (.eq c256 (.succ c255) :: s4) := rSymm hs4 (certBinSucc hs4 hr4 255)
  let hK256 : CertRW (.eq K (.mul c256 d) :: s4) :=
    rTrans hs4 hKEq
      (rTrans hs4 (rMulCongR hs4 c8 hNEq)
        (rTrans hs4 (rSymm hs4 (rMulAssoc hs4 hr4 c8 c32 d h8 h32))
          (rMulCongL hs4 d (certBinMul hs4 hr4 8 32))))
  let hEq : CertRW (.eq (.add .zero (.succ w)) K :: s4) :=
    rTrans hs4 (rAddZeroL hs4 hr4 (.succ w))
      (rSymm hs4
        (rTrans hs4 hK256
          (rTrans hs4 (rMulCongR hs4 c256 hdSucc)
            (rTrans hs4 (rMulSuccR hs4 c256 pD)
              (rTrans hs4 (rAddCongR hs4 (.mul c256 pD) h256Succ)
                (rAddSuccR hs4 (.mul c256 pD) c255))))))
  let pEx : CertRW (concl :: s4) :=
    mkExNum 15 (.eq (.add .zero (.succ (.var 15))) K) w
      (by simp [freeForTermNNF]) rfl hs4 (certCast rfl hEq)
  let pBody : CertRW s4 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      · exact ht) hs4 pEx
  -- Pack `f4`, `f3`, `f2`, then `all 13 f1`
  let p34 : CertRW (.or f4 concl :: f3 :: f2 :: f1 :: ringCtx) :=
    packOr2J rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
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
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))))) pBody)
  let p234 : CertRW (.or f3 (.or f4 concl) :: f2 :: f1 :: ringCtx) :=
    packOr2J rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))) p34)
  let tail1 := NNFForm.or f2 (.or f3 (.or f4 concl))
  let p1234 : CertRW (f1 :: tail1 :: ringCtx) :=
    let pOr2 : CertRW (tail1 :: f1 :: ringCtx) :=
      packOr2J rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
        (certWk (fun f hf => by
          rcases List.mem_cons.mp hf with rfl | ht
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rcases List.mem_cons.mp ht with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
          (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) p234)
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pOr2
  pack1AllImpliesJ [0, 1, 2, 3] (by decide) (.add .zero (.succ (.var 13))) m tail1 rfl rfl
    (by simp [tail1, f2, f3, f4, concl, freeVarsNNF, termVars, termVars_binTerm, m, d, N, K, c8, c32]) p1234

/-- **Law 3 (`Tree3GramC8OriginalSuccessor.lean:25–26, 34`):**
    `∀ d K L M, K = 256 * d → M = (8 * L) * d → 32 * M = L * K`. -/
def c8OrigSuccMScaleKForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (.neq (.var 1) (.mul (binTerm 256) (.var 0)))
      (.or (.neq (.var 3) (.mul (.mul (binTerm 8) (.var 2)) (.var 0)))
        (.eq (.mul (binTerm 32) (.var 3)) (.mul (.var 2) (.var 1)))))

def certC8OrigSuccMScaleKInRing : CertRW (c8OrigSuccMScaleKForm :: ringCtx) :=
  let d := Term.var 0
  let K := Term.var 1
  let L := Term.var 2
  let M := Term.var 3
  let c8 := binTerm 8
  let c32 := binTerm 32
  let c256 := binTerm 256
  let concl := NNFForm.eq (.mul c32 M) (.mul L K)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq K (.mul c256 d) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq M (.mul (.mul c8 L) d) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have h8 : maxVarTerm c8 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h32 : maxVarTerm c32 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h256 : maxVarTerm c256 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq K (.mul c256 d) :: s2) := lit1J rfl hs0
  let h2 : CertRW (.eq M (.mul (.mul c8 L) d) :: s2) := lit0J hs1
  let h328 : CertRW (.eq (.mul c32 (.mul c8 L)) (.mul L c256) :: s2) :=
    rTrans hs2 (rSymm hs2 (rMulAssoc hs2 hr2 c32 c8 L h32 h8))
      (rTrans hs2 (rMulCongL hs2 L (certBinMul hs2 hr2 32 8))
        (rMulComm hs2 hr2 c256 L h256))
  let hEq : CertRW (.eq (.mul c32 M) (.mul L K) :: s2) :=
    rTrans hs2 (rMulCongR hs2 c32 h2)
      (rTrans hs2 (rSymm hs2 (rMulAssoc hs2 hr2 c32 (.mul c8 L) d h32 (by simp [L, maxVarTerm]; omega)))
        (rTrans hs2 (rMulCongL hs2 d h328)
          (rTrans hs2 (rMulAssoc hs2 hr2 L c256 d (by decide) h256)
            (rMulCongR hs2 L (rSymm hs2 h1)))))
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 hEq
  pack2EqImpliesJ [0, 1, 2, 3] (by decide) K (.mul c256 d) M (.mul (.mul c8 L) d) concl rfl rfl pBody

/-- **Law 4 (`Tree3GramC8OriginalSuccessor.lean:47, 51`, `1/256` budget inside `1/128` margin):**
    `∀ E D, 256 * E ≤ D → 128 * (E + E) ≤ D`. -/
def c8OrigSuccBudgetMarginForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLeFormW 13 (.mul (binTerm 256) (.var 0)) (.var 1))
      (leFormW 15 (.mul (binTerm 128) (.add (.var 0) (.var 0))) (.var 1)))

def certC8OrigSuccBudgetMarginInRing : CertRW (c8OrigSuccBudgetMarginForm :: ringCtx) :=
  let E := Term.var 0
  let D := Term.var 1
  let c128 := binTerm 128
  let c256 := binTerm 256
  let concl := leFormW 15 (.mul c128 (.add E E)) D
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.mul c256 E) (.var 13)) D :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  have h128 : maxVarTerm c128 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq (.add (.mul c256 E) (.var 13)) D :: s1) := lit0J hs0
  -- `128 * (E + E) = 128 * E + 128 * E = (128 + 128) * E = 256 * E`
  let hDouble : CertRW (.eq (.mul c128 (.add E E)) (.mul c256 E) :: s1) :=
    rTrans hs1 (rMulLDist hs1 hr1 c128 E E h128 (by decide))
      (rTrans hs1 (rSymm hs1 (rMulRDist hs1 hr1 c128 c128 E h128 h128 (by decide)))
        (rMulCongL hs1 E (certBinAdd hs1 hr1 128 128)))
  let hEq : CertRW (.eq (.add (.mul c128 (.add E E)) (.var 13)) D :: s1) :=
    rTrans hs1 (rAddCongL hs1 (.var 13) hDouble) h1
  let pEx : CertRW (concl :: s1) :=
    mkExNum 15 (.eq (.add (.mul c128 (.add E E)) (.var 15)) D) (.var 13)
      (by simp [freeForTermNNF]) rfl hs1 (certCast rfl hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  pack1AllImpliesJ [0, 1] (by decide) (.add (.mul c256 E) (.var 13)) D concl rfl rfl
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm, c128, E, D]) pBody

/-- **Law 5 (`Tree3GramC8OriginalSuccessor.actual:20` vs `Tree3D4C9ForcedSuccessor.forced:17`):**
    Opposing-conclusion contradiction law: `∀ m M D, M = 0 → m * M = D → ¬(0 < D)`
    (specializes at `D = 1` to `m_S = 0 ∧ m * m_S = 1 → False`!). -/
def c8C9OpposingMassContraForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (.neq (.var 1) .zero)
      (.or (.neq (.mul (.var 0) (.var 1)) (.var 2))
        (notLtFormW 13 .zero (.var 2))))

def certC8C9OpposingMassContraInRing : CertRW (c8C9OpposingMassContraForm :: ringCtx) :=
  let m := Term.var 0
  let M := Term.var 1
  let D := Term.var 2
  let concl := notLtFormW 13 .zero D
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq M .zero :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.mul m M) D :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := .neq (.add .zero (.succ (.var 13))) D :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let hM0 : CertRW (.eq M .zero :: s3) := lit2J rfl rfl hs0
  let hMul : CertRW (.eq (.mul m M) D :: s3) := lit1J rfl hs1
  let hPos : CertRW (.eq (.add .zero (.succ (.var 13))) D :: s3) := lit0J hs2
  -- `S(v13) = 0 + S(v13) = D = m * M = m * 0 = 0`, contradicting `S(v13) ≠ 0`
  let hEq : CertRW (.eq (.succ (.var 13)) .zero :: s3) :=
    rTrans hs3 (rSymm hs3 (rAddZeroL hs3 hr3 (.succ (.var 13))))
      (rTrans hs3 hPos (rTrans hs3 (rSymm hs3 hMul) (rTrans hs3 (rMulCongR hs3 m hM0) (rMulZeroR hs3 m))))
  let hNe : CertRW (.neq (.succ (.var 13)) .zero :: s3) := rLift rfl hs3 (certSuccNonZero (.var 13))
  let pContra : CertRW s3 := certCut (.eq (.succ (.var 13)) .zero) hs3 hEq hNe
  have h13_s2 : ∀ q ∈ s2, 13 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [freeVarsNNF, termVars, m, M, D]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [freeVarsNNF, termVars, M]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · simp [concl, freeVarsNNF, termVars, D]
        · exact ringCtx_freeVars_nil q ht 13
  let pAll13 : CertRW (concl :: s2) :=
    mkAllNum 13 (.neq (.add .zero (.succ (.var 13))) D) 13 (freeForTermNNF_self 13 _) h13_s2
      (by simp [freeVarsNNF]) rfl hs2 (certCast (by rw [substNNF_self]) pContra)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pAll13
  pack2EqImpliesJ [0, 1, 2] (by decide) M .zero (.mul m M) D concl rfl rfl pBody

/-! ## Part 2: `Tree3JoinedGeneratorFirst{Machine, Model, Payload, Trace}` Laws (`ringCtx`) -/

/-- **Law 6 (`Tree3JoinedGeneratorFirstPayload.lean:20`, `g 253 = 2 * k + 10`):**
    `∀ k, 2 * (k + 5) = 2 * k + 10`. -/
def joinedGenPrepareEvenStrideForm : NNFForm :=
  wrapAllVars [0]
    (.eq (.mul (binTerm 2) (.add (.var 0) (binTerm 5)))
         (.add (.mul (binTerm 2) (.var 0)) (binTerm 10)))

def certJoinedGenPrepareEvenStrideInRing : CertRW (joinedGenPrepareEvenStrideForm :: ringCtx) :=
  let k := Term.var 0
  let c2 := binTerm 2
  let c5 := binTerm 5
  let c10 := binTerm 10
  let concl := NNFForm.eq (.mul c2 (.add k c5)) (.add (.mul c2 k) c10)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr0 : HasRing s0 := hasRing_cons hasRing_self
  have h2 : maxVarTerm c2 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hEq : CertRW (.eq (.mul c2 (.add k c5)) (.add (.mul c2 k) c10) :: s0) :=
    rTrans hs0 (rMulLDist hs0 hr0 c2 k c5 h2 (by decide))
      (rAddCongR hs0 (.mul c2 k) (certBinMul hs0 hr0 2 5))
  let pBody : CertRW s0 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact ht) hs0 hEq
  rWrapAllVars [0] _ (by decide) rfl pBody

/-- **Law 7 (`Tree3JoinedGeneratorFirstModel.lean:19`, `Fin 349 ↪ Fin 1254`):**
    `∀ r, r < 349 → r < 1254`. -/
def joinedGenLayoutBoundForm : NNFForm :=
  wrapAllVars [0]
    (.or (notLtFormW 13 (.var 0) (binTerm 349))
      (ltFormW 15 (.var 0) (binTerm 1254)))

def certJoinedGenLayoutBoundInRing : CertRW (joinedGenLayoutBoundForm :: ringCtx) :=
  let r := Term.var 0
  let c349 := binTerm 349
  let c905 := binTerm 905
  let c1254 := binTerm 1254
  let concl := ltFormW 15 r c1254
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add r (.succ (.var 13))) c349 :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let h1 : CertRW (.eq (.add r (.succ (.var 13))) c349 :: s1) := lit0J hs0
  -- `r + S(v13 + 905) = r + (S(v13) + 905) = (r + S(v13)) + 905 = 349 + 905 = 1254`
  let w := Term.add (.var 13) c905
  let hEq : CertRW (.eq (.add r (.succ w)) c1254 :: s1) :=
    rTrans hs1 (rAddCongR hs1 r (rSymm hs1 (rAddSuccL hs1 hr1 (.var 13) c905 (by decide))))
      (rTrans hs1 (rSymm hs1 (rAddAssoc hs1 hr1 r (.succ (.var 13)) c905 (by decide) (by decide)))
        (rTrans hs1 (rAddCongL hs1 c905 h1) (certBinAdd hs1 hr1 349 905)))
  let pEx : CertRW (concl :: s1) :=
    mkExNum 15 (.eq (.add r (.succ (.var 15))) c1254) w
      (by simp [freeForTermNNF]) rfl hs1 (certCast rfl hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  pack1AllImpliesJ [0] (by decide) (.add r (.succ (.var 13))) c349 concl rfl rfl
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm, r, c1254]) pBody

/-- **Law 8 (`Tree3JoinedGeneratorFirstMachine.lean:117–118`, call-word encoding `w = 8*(p+1)`):**
    `∀ p w, w = 8 * (p + 1) → w = 8 * p + 8`. -/
def joinedGenCallWordEncodeForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (.neq (.var 1) (.mul (binTerm 8) (.add (.var 0) (binTerm 1))))
      (.eq (.var 1) (.add (.mul (binTerm 8) (.var 0)) (binTerm 8))))

def certJoinedGenCallWordEncodeInRing : CertRW (joinedGenCallWordEncodeForm :: ringCtx) :=
  let p := Term.var 0
  let w := Term.var 1
  let c1 := binTerm 1
  let c8 := binTerm 8
  let concl := NNFForm.eq w (.add (.mul c8 p) c8)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq w (.mul c8 (.add p c1)) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  have h8 : maxVarTerm c8 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq w (.mul c8 (.add p c1)) :: s1) := lit0J hs0
  let hEq : CertRW (.eq w (.add (.mul c8 p) c8) :: s1) :=
    rTrans hs1 h1
      (rTrans hs1 (rMulLDist hs1 hr1 c8 p c1 h8 (by decide))
        (rAddCongR hs1 (.mul c8 p) (certBinMul hs1 hr1 8 1)))
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 hEq
  rWrapAllVars [0, 1] _ (by decide) rfl (packOr2J rfl rfl noShadowSeq_ringCtx pBody)

/-- **Law 9 (`Tree3JoinedGeneratorFirstTrace.lean:20, 28`, argument vs register disjointness):**
    `∀ j i, j < 1000 → j ≠ 1000 + i`. -/
def joinedGenEnvDisjointForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLtFormW 13 (.var 0) (binTerm 1000))
      (.neq (.var 0) (.add (binTerm 1000) (.var 1))))

def certJoinedGenEnvDisjointInRing : CertRW (joinedGenEnvDisjointForm :: ringCtx) :=
  let j := Term.var 0
  let i := Term.var 1
  let c1000 := binTerm 1000
  let concl := NNFForm.neq j (.add c1000 i)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add j (.succ (.var 13))) c1000 :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  have h1000 : maxVarTerm c1000 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq (.add j (.succ (.var 13))) c1000 :: s1) := lit0J hs0
  let h2 : CertRW (.eq j (.add c1000 i) :: s1) := lit1J rfl noShadowSeq_ringCtx
  -- `1000 + S(i + v13) = 1000 + (i + S(v13)) = (1000 + i) + S(v13) = j + S(v13) = 1000`
  let hSelf : CertRW (.eq (.add c1000 (.succ (.add i (.var 13)))) c1000 :: s1) :=
    rTrans hs1 (rAddCongR hs1 c1000 (rSymm hs1 (rAddSuccR hs1 i (.var 13))))
      (rTrans hs1 (rSymm hs1 (rAddAssoc hs1 hr1 c1000 i (.succ (.var 13)) h1000 (by decide)))
        (rTrans hs1 (rAddCongL hs1 (.succ (.var 13)) (rSymm hs1 h2)) h1))
  let pBody : CertRW s1 := rContraAddSuccSelfJ hs1 hr1 (by decide) hSelf
  pack1AllImpliesJ [0, 1] (by decide) (.add j (.succ (.var 13))) c1000 concl rfl rfl
    (by simp [concl, freeVarsNNF, termVars, termVars_binTerm, j, i, c1000]) pBody

/-! ## Part 3: Conjoined Master Certificate (`certR2C8OriginalSuccessorAndJoinedGenFull`),
    Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction -/

def r2C8OriginalSuccessorAndJoinedGenFullForm : NNFForm :=
  .and c8OrigSuccKFromDForm
    (.and c8OrigSuccPositivityForm
      (.and c8OrigSuccMScaleKForm
        (.and c8OrigSuccBudgetMarginForm
          (.and c8C9OpposingMassContraForm
            (.and joinedGenPrepareEvenStrideForm
              (.and joinedGenLayoutBoundForm
                (.and joinedGenCallWordEncodeForm
                  joinedGenEnvDisjointForm)))))))

theorem r2C8OriginalSuccessorAndJoinedGenFullForm_noShadowing :
    noShadowingNNF [] [] r2C8OriginalSuccessorAndJoinedGenFullForm = true := by
  decide

def certR2C8OriginalSuccessorAndJoinedGenFullInRing :
    CertRW (r2C8OriginalSuccessorAndJoinedGenFullForm :: ringCtx) :=
  let h1 : noShadowingNNF [] [] c8OrigSuccKFromDForm = true := by decide
  let h2 : noShadowingNNF [] [] c8OrigSuccPositivityForm = true := by decide
  let h3 : noShadowingNNF [] [] c8OrigSuccMScaleKForm = true := by decide
  let h4 : noShadowingNNF [] [] c8OrigSuccBudgetMarginForm = true := by decide
  let h5 : noShadowingNNF [] [] c8C9OpposingMassContraForm = true := by decide
  let h6 : noShadowingNNF [] [] joinedGenPrepareEvenStrideForm = true := by decide
  let h7 : noShadowingNNF [] [] joinedGenLayoutBoundForm = true := by decide
  let h8 : noShadowingNNF [] [] joinedGenCallWordEncodeForm = true := by decide
  let h9 : noShadowingNNF [] [] joinedGenEnvDisjointForm = true := by decide
  let p89 := certAndIntro h8 h9 noShadowSeq_ringCtx
    certJoinedGenCallWordEncodeInRing certJoinedGenEnvDisjointInRing
  let p79 := certAndIntro h7 (by simp [noShadowingNNF, h8, h9]) noShadowSeq_ringCtx
    certJoinedGenLayoutBoundInRing p89
  let p69 := certAndIntro h6 (by simp [noShadowingNNF, h7, h8, h9]) noShadowSeq_ringCtx
    certJoinedGenPrepareEvenStrideInRing p79
  let p59 := certAndIntro h5 (by simp [noShadowingNNF, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC8C9OpposingMassContraInRing p69
  let p49 := certAndIntro h4 (by simp [noShadowingNNF, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC8OrigSuccBudgetMarginInRing p59
  let p39 := certAndIntro h3 (by simp [noShadowingNNF, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC8OrigSuccMScaleKInRing p49
  let p29 := certAndIntro h2 (by simp [noShadowingNNF, h3, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC8OrigSuccPositivityInRing p39
  certAndIntro h1 (by simp [noShadowingNNF, h2, h3, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certC8OrigSuccKFromDInRing p29

/-- **Master Closed `CertRW` Certificate** combining all 9 C8 original-successor,
    C8/C9 opposing-conclusion contradiction, and `Tree3JoinedGeneratorFirst` laws,
    discharging `ringCtx` ONCE. -/
def certR2C8OriginalSuccessorAndJoinedGenFull :
    CertRW [r2C8OriginalSuccessorAndJoinedGenFullForm] :=
  certDischargeRingCtx r2C8OriginalSuccessorAndJoinedGenFullForm_noShadowing
    certR2C8OriginalSuccessorAndJoinedGenFullInRing

theorem certR2C8OriginalSuccessorAndJoinedGenFull_checkDomain :
    checkDomain certR2C8OriginalSuccessorAndJoinedGenFull.1 :=
  certR2C8OriginalSuccessorAndJoinedGenFull.2

private theorem foldl_add_shift_j : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_j xs (acc + x), foldl_add_shift_j xs x]; omega

private theorem seqWidth_cons_le_j (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_j]; omega

private theorem nnfLen_and_j (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl

private theorem nnfLen_and_right_j (a b : NNFForm) : nnfLen b ≤ nnfLen (.and a b) := by
  rw [nnfLen_and_j]; omega

private theorem certAndIntro_ring_step_j {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hM : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 14000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 40000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le_j (.and a b) ringCtx
  omega

private theorem combine9_rwLen_j {d r s1 s2 s3 s4 s5 s6 s7 s8 s9 f : Nat}
    (hDis : d < r + 22 * f + 2 ^ 23)
    (hIn : r ≤ s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + s9 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000)
    (hf : f < 14000) :
    d < s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + 2 ^ 24 := by
  omega

theorem certR2C8OriginalSuccessorAndJoinedGenFull_rwLen_decomp :
    rwLen certR2C8OriginalSuccessorAndJoinedGenFull.1 <
      rwLen certC8OrigSuccKFromDInRing.1 +
      rwLen certC8OrigSuccPositivityInRing.1 +
      rwLen certC8OrigSuccMScaleKInRing.1 +
      rwLen certC8OrigSuccBudgetMarginInRing.1 +
      rwLen certC8C9OpposingMassContraInRing.1 +
      rwLen certJoinedGenPrepareEvenStrideInRing.1 +
      rwLen certJoinedGenLayoutBoundInRing.1 +
      rwLen certJoinedGenCallWordEncodeInRing.1 +
      rwLen certJoinedGenEnvDisjointInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen c8OrigSuccKFromDForm < 500 := by decide
  have hf2 : nnfLen c8OrigSuccPositivityForm < 500 := by decide
  have hf3 : nnfLen c8OrigSuccMScaleKForm < 500 := by decide
  have hf4 : nnfLen c8OrigSuccBudgetMarginForm < 500 := by decide
  have hf5 : nnfLen c8C9OpposingMassContraForm < 500 := by decide
  have hf6 : nnfLen joinedGenPrepareEvenStrideForm < 500 := by decide
  have hf7 : nnfLen joinedGenLayoutBoundForm < 500 := by decide
  have hf8 : nnfLen joinedGenCallWordEncodeForm < 500 := by decide
  have hf9 : nnfLen joinedGenEnvDisjointForm < 500 := by decide
  have hF0 : nnfLen r2C8OriginalSuccessorAndJoinedGenFullForm < 14000 := by
    simp only [r2C8OriginalSuccessorAndJoinedGenFullForm, nnfLen_and_j]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right_j _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right_j _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right_j _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right_j _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right_j _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right_j _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right_j _ _) hF6
  have hIn : rwLen certR2C8OriginalSuccessorAndJoinedGenFullInRing.1 ≤
      rwLen certC8OrigSuccKFromDInRing.1 +
      (rwLen certC8OrigSuccPositivityInRing.1 +
       (rwLen certC8OrigSuccMScaleKInRing.1 +
        (rwLen certC8OrigSuccBudgetMarginInRing.1 +
         (rwLen certC8C9OpposingMassContraInRing.1 +
          (rwLen certJoinedGenPrepareEvenStrideInRing.1 +
           (rwLen certJoinedGenLayoutBoundInRing.1 +
            (rwLen certJoinedGenCallWordEncodeInRing.1 +
             rwLen certJoinedGenEnvDisjointInRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certR2C8OriginalSuccessorAndJoinedGenFullInRing; dsimp only
    exact certAndIntro_ring_step_j _ _ certC8OrigSuccKFromDInRing _
      (certAndIntro_ring_step_j _ _ certC8OrigSuccPositivityInRing _
        (certAndIntro_ring_step_j _ _ certC8OrigSuccMScaleKInRing _
          (certAndIntro_ring_step_j _ _ certC8OrigSuccBudgetMarginInRing _
            (certAndIntro_ring_step_j _ _ certC8C9OpposingMassContraInRing _
              (certAndIntro_ring_step_j _ _ certJoinedGenPrepareEvenStrideInRing _
                (certAndIntro_ring_step_j _ _ certJoinedGenLayoutBoundInRing _
                  (certAndIntro_ring_step_j _ _ certJoinedGenCallWordEncodeInRing certJoinedGenEnvDisjointInRing
                    (Nat.le_refl _) hF7 hW)
                  hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine9_rwLen_j
    (certDischargeRingCtx_rwLen_le r2C8OriginalSuccessorAndJoinedGenFullForm_noShadowing
      certR2C8OriginalSuccessorAndJoinedGenFullInRing)
    hIn hF0

theorem certR2C8OriginalSuccessorAndJoinedGenFull_sound (env : Env) :
    holdsNNF env r2C8OriginalSuccessorAndJoinedGenFullForm := by
  have h := rwProof_sound_sequent certR2C8OriginalSuccessorAndJoinedGenFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_ite_j (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct extraction of all 9 standard `Nat` C8 original-successor, C8/C9 collision,
    and `Tree3JoinedGeneratorFirst` theorems from `certR2C8OriginalSuccessorAndJoinedGenFull`. -/
theorem certR2C8OriginalSuccessorAndJoinedGenFull_extract_nat (env : Env) :
    (∀ d N K : Nat, N = 32 * d → K = 8 * N → K = 256 * d) ∧
    (∀ m d N K : Nat, 0 < m → d = m * m → N = 32 * d → K = 8 * N → 0 < K) ∧
    (∀ d K L M : Nat, K = 256 * d → M = (8 * L) * d → 32 * M = L * K) ∧
    (∀ E D : Nat, 256 * E ≤ D → 128 * (E + E) ≤ D) ∧
    (∀ m M D : Nat, M = 0 → m * M = D → ¬(0 < D)) ∧
    (∀ k : Nat, 2 * (k + 5) = 2 * k + 10) ∧
    (∀ r : Nat, r < 349 → r < 1254) ∧
    (∀ p w : Nat, w = 8 * (p + 1) → w = 8 * p + 8) ∧
    (∀ j i : Nat, j < 1000 → j ≠ 1000 + i) := by
  have h := certR2C8OriginalSuccessorAndJoinedGenFull_sound env
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d N K hN hK
    have h1' := h1 d N K
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_j, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h1'
    rcases h1' with hne1 | hne2 | heq
    · exact False.elim (hne1 hN)
    · exact False.elim (hne2 hK)
    · exact heq
  · intro m d N K hm hd hN hK
    have h2' := h2 m d N K
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_j, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    rcases h2' with hno | hne1 | hne2 | hne3 | ⟨w, hw⟩
    · exact False.elim (hno (m - 1) (by omega))
    · exact False.elim (hne1 hd)
    · exact False.elim (hne2 hN)
    · exact False.elim (hne3 hK)
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro d K L M hK hM
    have h3' := h3 d K L M
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_j, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h3'
    rcases h3' with hne1 | hne2 | heq
    · exact False.elim (hne1 hK)
    · exact False.elim (hne2 hM)
    · exact heq
  · intro E D hle
    have h4' := h4 E D
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_j, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h4'
    rcases h4' with hno | ⟨w, hw⟩
    · exact False.elim (hno (D - 256 * E) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro m M D hM0 hMul hPos
    have h5' := h5 m M D
    simp only [wrapAllVars, notLtFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_j, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hne1 | hne2 | hno
    · exact False.elim (hne1 hM0)
    · exact False.elim (hne2 hMul)
    · exact False.elim (hno (D - 1) (by omega))
  · intro k
    have h6' := h6 k
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_j, Nat.reduceBEq, ↓reduceIte] at h6'
    exact h6'
  · intro r hlt
    have h7' := h7 r
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_j, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with hno | ⟨w, hw⟩
    · exact False.elim (hno (349 - r - 1) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro p w hw
    have h8' := h8 p w
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_j, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h8'
    rcases h8' with hne | heq
    · exact False.elim (hne hw)
    · exact heq
  · intro j i hlt
    have h9' := h9 j i
    simp only [wrapAllVars, notLtFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_j, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hno | hne
    · exact False.elim (hno (1000 - j - 1) (by omega))
    · exact hne

/-! ## Part 4: Concrete Joined-Generator Counts, C8/C9 Contradiction & Explicit Honesty Boundary -/

/-- Exact kernel verification of `tree3-stage-joined-generator-first-rows.json` row and step counts. -/
theorem joined_gen_first_row_counts :
    jgArchivedPhysicalRows + jgExtraPhysicalRows = jgPhysicalRows ∧
    jgPrepareSteps + jgHalfSteps + jgPayloadSteps = 636 ∧
    jgRegisters < 349 :=
  ⟨by decide, by decide, by decide⟩

/-- Direct opposing-conclusion contradiction extracted from `certR2C8OriginalSuccessorAndJoinedGenFull`:
    `m_S = 0` (`Tree3GramC8OriginalSuccessor.actual`) + `m * m_S = 1`
    (`Tree3D4C9ForcedSuccessor.forced` `1/m` forced successor) → `False`! -/
theorem c8_c9_forced_successor_contradiction (env : Env) :
    ∀ m mS : Nat, mS = 0 → m * mS = 1 → False := by
  have h5 := (certR2C8OriginalSuccessorAndJoinedGenFull_extract_nat env).2.2.2.2.1
  intro m mS hZero hInv
  exact h5 m mS 1 hZero hInv (by decide)

/-- Explicit Protocol B/C honesty boundary: while `Tree3GramC8OriginalSuccessor.actual`
    (`5dbd6ad4`) closes the semantic Lean collision against `Tree3D4C9ForcedSuccessor.forced`
    and `certR2C8OriginalSuccessorAndJoinedGenFull` compiles the 9 backing arithmetic laws into
    a single closed `CertRW`, the global closed length-bounded `exists_u_I_form` target-calculus
    proof and E11 unit-distance closure remain explicitly open conditional obligations. -/
structure R2C8JoinedGenOpenBoundary : Type where
  /-- **OPEN (global closed target proof):** length-bounded `exists_u_I_form` `CertRW` assembly. -/
  closedExistsUIFormProof : Prop
  /-- **OPEN (`E11`):** unit-distance E11 closure. -/
  e11UnitDistanceClosure : Prop

/-- Conditional end-to-end summary combining the unconditionally kernel-verified 9-law
    `CertRW` certificate `certR2C8OriginalSuccessorAndJoinedGenFull`, the direct C8/C9
    opposing-conclusion contradiction (`m_S = 0 ∧ m * m_S = 1 → False`), the verified
    joined-generator counts (`243 < 349 < 1254`), and the explicit Protocol B/C open boundary. -/
theorem r2_c8_original_successor_and_joined_gen_conditional (env : Env)
    (B : R2C8JoinedGenOpenBoundary) :
    holdsNNF env r2C8OriginalSuccessorAndJoinedGenFullForm ∧
    checkDomain certR2C8OriginalSuccessorAndJoinedGenFull.1 ∧
    noShadowingNNF [] [] r2C8OriginalSuccessorAndJoinedGenFullForm = true ∧
    (∀ m mS : Nat, mS = 0 → m * mS = 1 → False) ∧
    (jgRegisters < 1254 ∧ jgArchivedPhysicalRows + jgExtraPhysicalRows = jgPhysicalRows) ∧
    (B.closedExistsUIFormProof → B.e11UnitDistanceClosure →
      B.closedExistsUIFormProof ∧ B.e11UnitDistanceClosure) := by
  have hExt := certR2C8OriginalSuccessorAndJoinedGenFull_extract_nat env
  have hCnt := joined_gen_first_row_counts
  exact ⟨certR2C8OriginalSuccessorAndJoinedGenFull_sound env,
         certR2C8OriginalSuccessorAndJoinedGenFull_checkDomain,
         r2C8OriginalSuccessorAndJoinedGenFullForm_noShadowing,
         c8_c9_forced_successor_contradiction env,
         ⟨hExt.2.2.2.2.2.2.1 jgRegisters hCnt.2.2, hCnt.1⟩,
         fun hU hE => ⟨hU, hE⟩⟩

end ProtocolC.CompiledR2C8OriginalSuccessorAndJoinedGenRW
