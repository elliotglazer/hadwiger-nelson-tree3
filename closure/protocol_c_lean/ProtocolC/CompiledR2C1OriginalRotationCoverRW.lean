/-
  Protocol C — Compiled R2 / C1 Original Rotation Cover (`b3d7ff44`,
  `Tree3D4C1OriginalRotationCover.sourced`) Literal `TargetCalculus.RWProof` (`CertRW`) Module
  ============================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.E11DisplacedCentreGlobalE1E3RW` ONLY —
  ZERO Mathlib, ZERO Lean meta-imports or metaprogramming extensions,
  standard core foundations `{propext, Classical.choice, Quot.sound}` only).

  Compiles the subtraction-free Peano Arithmetic, Hilbert Gram PSD, Cauchy-Schwarz,
  and `2 * B` rounded rotation-cover laws backing Astra's `b3d7ff44` C1 formalizations
  (`Tree3D4C1OriginalRotationCover`, `Tree3D4C1WinnerBound`, `Tree3D4C1PhysicalGramCover`,
  `Tree3D4C1SelectedRotationCover`, `Tree3D4C1RotationGeometry`, `Tree3D4C1ActualTowerCover`,
  `Tree3BoundedRotationCover`) into ONE closed, `checkDomain`-certified, zero-shadowing
  (`noShadowingNNF [] [] = true`) `TargetCalculus.RWProof` (`CertRW`) certificate
  discharging `ringCtx` ONCE:

  0. **Part 0 — Pinned Read-Only SHA-256 Digests (`b3d7ff44`):**
     - `tree3-d4-original-seed-rotation-cover.json` (`847de1c7...`),
     - All 8 C1/C9 Lean modules listed in `tree3-d4-original-seed-rotation-cover.json`.

  1. **Part 1 — `Tree3D4C1WinnerBound` Scale & Seed-Pair Squaring Laws (`ringCtx`):**
     - `certC1WinnerGapStepInRing` (`WinnerBound.size`, `27 / 2^(2k+11) ≤ |m|`):
       `∀ Q D M, 27 * D ≤ (16 * Q) * M → 16 * D ≤ 16 * (Q * M)`.
     - `certC1CapSquareLowerInRing` (`WinnerBound.size`, `B = (2^(2k+7))^2 = Q^2`):
       `∀ Q D M, D ≤ Q * M → D * D ≤ (Q * Q) * (M * M)`.
     - `certC1SeedMomentSquareBoundInRing` (`WinnerBound.{dominate, bounded}`, `1/(4B)^2 ≤ M_seed`):
       `∀ B D M S, D ≤ (4 * B) * M → M * M ≤ D * S → D * D ≤ D * ((16 * (B * B)) * S)`.
     - `certC1FourBSquare16InRing`: `∀ B, (4 * B) * (4 * B) = 16 * (B * B)`.

  2. **Part 2 — Finite Hilbert Gram PSD & `2 * B` Rotation-Cover Laws (`Tree3BoundedRotationCover`):**
     - `certC1GramCauchyLowerInRing` (`gram_cap` Cauchy-Schwarz lower bound `n^2 ≤ B * ‖S‖^2`):
       `∀ B N C D S2, D ≤ B * (C * C) → (N * C) * (N * C) ≤ D * S2 → D * (N * N) ≤ D * (B * S2)`.
     - `certC1GramCapContraInRing` (`gram_cap` `2*B` PSD pigeonhole contradiction):
       `∀ B S2, 0 < B → 8 * (B * B) ≤ S2 → ¬(S2 + 2 * B ≤ 8 * (B * B))`.
     - `certC1GramRowSumUpperInRing` (`gram_cap` diagonal `≤ 1` + off-diagonal `≤ 1/(2B)` row sum):
       `∀ B R, R + 1 ≤ 4 * B → (2 * B) * R + 2 * B ≤ 8 * (B * B)`.
     - `certC1RoundedCoverBadMarginInRing` (`rounded_cover` `3/(8B) + 1/(8B) = 1/(2B)`):
       `∀ R I U, R < 3 * U → I ≤ R + U → I ≤ 4 * U`.
     - `certC1RoundedCoverGoodMarginInRing` (`rounded_cover` `3/(8B) - 1/(8B) = 1/(4B)`):
       `∀ R I U, 3 * U ≤ R → R ≤ I + U → 2 * U ≤ I`.

  3. **Part 3 — Master Conjoined Certificate `certR2C1OriginalRotationCoverFull`:**
     - Single shared-`ringCtx` `CertRW` conjoining all 9 laws (`rwLen < 2^25 < tower 5`).
     - Proved `checkDomain`, `noShadowingNNF [] [] = true`, `certR2C1OriginalRotationCoverFull_rwLen_decomp`,
       `rwProof_sound_sequent` soundness, and direct `Nat` extraction.

  4. **Part 4 — Explicit `19:53Z` Honesty Boundary (`C1RotationCoverOpenUpstreamBoundary`):**
     - Keeps downstream C5 compact-successor no-collision, C2 general-position basis,
       C9 terminal interval floor, and length-priced target-proof translation strictly open
       as explicit conditional antecedent hypotheses.
-/
import ProtocolC.E11DisplacedCentreGlobalE1E3RW

namespace ProtocolC.CompiledR2C1OriginalRotationCoverRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.E11DisplacedCentreGlobalE1E3RW

/-! ## Part 0: Pinned Read-Only SHA-256 Digests (`b3d7ff44`) -/

def commitB3d7ff44 : String := "b3d7ff444dfab0eed3947d11a16ba5e9ad4f4fb2"

def sha256OriginalSeedRotationCoverJson : String :=
  "847de1c769650ed0e0bcb692e87a4a7073be1b687be6fd20a5a8ff4e53ac3714"

def sha256Tree3D4C1PhysicalGramCoverLean : String :=
  "656fcf13ca14f66fc1c9c759a890e9b3ba52a1ae12d2c5c57cce9e0747712252"
def sha256Tree3D4C1RotationGeometryLean : String :=
  "e6edaf904bf9d27987c6d8ce2d419af565e159f36102be8354fa38f07129a251"
def sha256Tree3D4C1SelectedRotationCoverLean : String :=
  "9ea91460ab6444f45fb3a20f41669c0e50e39e3f5792c08d6cb652b349f9621c"
def sha256Tree3D4C1WinnerBoundLean : String :=
  "31ff0b9e1d80c30bc7a14863d689863ab6eacdf10c9f9ab900fb929045b5d17e"
def sha256Tree3D4C1ActualTowerCoverLean : String :=
  "5089861b5a4c9cb365dd2a795b43a6c4765d86b5562e05f55baa7681d222b983"
def sha256Tree3D4C9ActualStageBoundaryLean : String :=
  "9c36f32a3c1124556bdf251d2af18774b33cb52d00c432858e64f3a15b2e21a2"
def sha256Tree3D4C9SeedTowerAlternativeLean : String :=
  "b06e9c8c2253ce760cad2002579596e4314300b02c1c59249ee036a2f435fbd0"
def sha256Tree3D4C1OriginalRotationCoverLean : String :=
  "764174ca3495d4c854a933685f4ec8951d835e4ad5ade6f3730e4dfacd0e8d91"

/-! ## Section 0: Compact Local `CertRW` Helpers -/

private def packOr2G {a b : NNFForm} {side : List NNFForm}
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

private def lit0G {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

private def lit1G {φ : NNFForm} {s t : Term} {side : List NNFForm}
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

private def lit2G {φ ψ : NNFForm} {s t : Term} {side : List NNFForm}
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

/-- Helper: given `a + S(w) = a` inside `ringCtx`, derive `CertRW side`. -/
private def rContraAddSuccSelfG {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a w : Term} (hw : maxVarTerm w < 20)
    (hEq : CertRW (.eq (.add a (.succ w)) a :: side)) : CertRW side :=
  let h0 : CertRW (.eq (.add a (.succ w)) (.add a .zero) :: side) :=
    rTrans hside hEq (rSymm hside (rAddZeroR hside a))
  let hCanc : CertRW (.eq (.succ w) .zero :: side) :=
    rAddCancelL hside hr (by simp [maxVarTerm]; exact hw) (by decide) h0
  let hNe : CertRW (.neq (.succ w) .zero :: side) := rLift rfl hside (certSuccNonZero w)
  certCut (.eq (.succ w) .zero) hside hCanc hNe

/-- Helper: close a 1-premise implication `∀ vs, notEq(v13) ∨ concl` in `ringCtx`. -/
private def pack1AllImpliesG (vs : List Nat) (hnd : vs.Nodup)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2G rfl hConclNS noShadowSeq_ringCtx pAll13)

/-- Helper: close a 2-premise implication `∀ vs, notEq1(v13) ∨ notEq2(v14) ∨ concl` in `ringCtx`. -/
private def pack2AllImpliesG (vs : List Nat) (hnd : vs.Nodup)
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
    packOr2G rfl hConclNS (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2G rfl (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx pAll13)

/-- Helper: `(a * b) * (c * d) = (a * c) * (b * d)` inside `ringCtx`. -/
private def rMulFourMid {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20) :
    CertRW (.eq (.mul (.mul a b) (.mul c d)) (.mul (.mul a c) (.mul b d)) :: side) :=
  rTrans hside (rMulAssoc hside hr a b (.mul c d) ha hb)
    (rTrans hside
      (rMulCongR hside a
        (rTrans hside (rSymm hside (rMulAssoc hside hr b c d hb hc))
          (rTrans hside (rMulCongL hside d (rMulComm hside hr b c hb))
            (rMulAssoc hside hr c b d hc hb))))
      (rSymm hside (rMulAssoc hside hr a c (.mul b d) ha hc)))

/-- Helper: from `a + w = b`, prove `a * a + (a * w + w * b) = b * b` inside `ringCtx`. -/
private def rSquareSlack {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a b w : Term} (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hw : maxVarTerm w < 20)
    (hEq : CertRW (.eq (.add a w) b :: side)) :
    CertRW (.eq (.add (.mul a a) (.add (.mul a w) (.mul w b))) (.mul b b) :: side) :=
  rTrans hside
    (rSymm hside (rAddAssoc hside hr (.mul a a) (.mul a w) (.mul w b)
      (by simp [maxVarTerm]; omega) (by simp [maxVarTerm]; omega)))
    (rTrans hside
      (rAddCongL hside (.mul w b)
        (rTrans hside (rSymm hside (rMulLDist hside hr a a w ha ha)) (rMulCongR hside a hEq)))
      (rTrans hside (rSymm hside (rMulRDist hside hr a w b ha hw hb)) (rMulCongL hside b hEq)))

/-! ## Part 1: `Tree3D4C1WinnerBound` Scale & Seed-Pair Squaring Laws (`b3d7ff44`) -/

/-! ### 1A. `Tree3D4C1WinnerBound.size` Gap Step (`27 * D ≤ (16 * Q) * M → 16 * D ≤ 16 * (Q * M)`) -/

/-- Formula 1 (`Tree3D4C1WinnerBound.size`, lines 19–26):
    `∀ Q D M, 27 * D ≤ (16 * Q) * M → 16 * D ≤ 16 * (Q * M)`. -/
def c1WinnerGapStepForm : NNFForm :=
  let Q := Term.var 0; let D := Term.var 1; let M := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (notLeFormW 13 (.mul (binTerm 27) D) (.mul (.mul (binTerm 16) Q) M))
      (leFormW 15 (.mul (binTerm 16) D) (.mul (binTerm 16) (.mul Q M))))

def certC1WinnerGapStepInRing : CertRW (c1WinnerGapStepForm :: ringCtx) :=
  let Q := Term.var 0; let D := Term.var 1; let M := Term.var 2
  let concl := leFormW 15 (.mul (binTerm 16) D) (.mul (binTerm 16) (.mul Q M))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.mul (binTerm 27) D) (.var 13)) (.mul (.mul (binTerm 16) Q) M) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let h1 : CertRW (.eq (.add (.mul (binTerm 27) D) (.var 13)) (.mul (.mul (binTerm 16) Q) M) :: s1) := lit0G hs0
  -- `16 * D + (11 * D + v13) = (16 + 11) * D + v13 = 27 * D + v13 = (16 * Q) * M = 16 * (Q * M)`
  let w := Term.add (.mul (binTerm 11) D) (.var 13)
  let hEq : CertRW (.eq (.add (.mul (binTerm 16) D) w) (.mul (binTerm 16) (.mul Q M)) :: s1) :=
    rTrans hs1 (rSymm hs1 (rAddAssoc hs1 hr1 (.mul (binTerm 16) D) (.mul (binTerm 11) D) (.var 13)
        (by simp [D, maxVarTerm, maxVarTerm_binTerm]) (by simp [D, maxVarTerm, maxVarTerm_binTerm])))
      (rTrans hs1
        (rAddCongL hs1 (.var 13)
          (rTrans hs1 (rSymm hs1 (rMulRDist hs1 hr1 (binTerm 16) (binTerm 11) D
              (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by decide)))
            (rMulCongL hs1 D (certBinAdd hs1 hr1 16 11))))
        (rTrans hs1 h1 (rMulAssoc hs1 hr1 (binTerm 16) Q M (by rw [maxVarTerm_binTerm]; decide) (by decide))))
  let pEx : CertRW (concl :: s1) :=
    certExNumIntro 15 (.eq (.add (.mul (binTerm 16) D) (.var 15)) (.mul (binTerm 16) (.mul Q M))) w rfl rfl hs1
      (certCast (by
        simp [Q, D, M, w, substNNF, substTerm,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 16) by rw [termVars_binTerm]; simp)]) hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  pack1AllImpliesG [0, 1, 2] (by decide) _ _ concl rfl rfl
    (by simp [concl, Q, D, M, freeVarsNNF, termVars, termVars_binTerm]) pBody

/-! ### 1B. `Tree3D4C1WinnerBound.size` Cap Squaring (`B = Q^2`: `D ≤ Q*M → D*D ≤ (Q*Q)*(M*M)`) -/

/-- Formula 2 (`Tree3D4C1WinnerBound.size`, lines 27–31, `B = (2^(2k+7))^2`):
    `∀ Q D M, D ≤ Q * M → D * D ≤ (Q * Q) * (M * M)`. -/
def c1CapSquareLowerForm : NNFForm :=
  let Q := Term.var 0; let D := Term.var 1; let M := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (notLeFormW 13 D (.mul Q M))
      (leFormW 15 (.mul D D) (.mul (.mul Q Q) (.mul M M))))

def certC1CapSquareLowerInRing : CertRW (c1CapSquareLowerForm :: ringCtx) :=
  let Q := Term.var 0; let D := Term.var 1; let M := Term.var 2
  let concl := leFormW 15 (.mul D D) (.mul (.mul Q Q) (.mul M M))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add D (.var 13)) (.mul Q M) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let h1 : CertRW (.eq (.add D (.var 13)) (.mul Q M) :: s1) := lit0G hs0
  let w := Term.add (.mul D (.var 13)) (.mul (.var 13) (.mul Q M))
  let hEq : CertRW (.eq (.add (.mul D D) w) (.mul (.mul Q Q) (.mul M M)) :: s1) :=
    rTrans hs1 (rSquareSlack hs1 hr1 (by decide) (by decide) (by decide) h1)
      (rMulFourMid hs1 hr1 Q M Q M (by decide) (by decide) (by decide))
  let pEx : CertRW (concl :: s1) :=
    certExNumIntro 15 (.eq (.add (.mul D D) (.var 15)) (.mul (.mul Q Q) (.mul M M))) w rfl rfl hs1
      (certCast (by simp [Q, D, M, w, substNNF, substTerm]) hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  pack1AllImpliesG [0, 1, 2] (by decide) _ _ concl rfl rfl
    (by simp [concl, Q, D, M, freeVarsNNF, termVars]) pBody

/-! ### 1C. `Tree3D4C1WinnerBound.{dominate, bounded}` (`1/(4B)^2 ≤ M_seed` Cleared Bound) -/

/-- Formula 3 (`Tree3D4C1WinnerBound.{dominate, bounded}`, lines 10–12 & 32–41):
    `∀ B D M S, D ≤ (4 * B) * M → M * M ≤ D * S → D * D ≤ D * ((16 * (B * B)) * S)`. -/
def c1SeedMomentSqBoundForm : NNFForm :=
  let B := Term.var 0; let D := Term.var 1; let M := Term.var 2; let S := Term.var 3
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 13 D (.mul (.mul (binTerm 4) B) M))
      (.or (notLeFormW 14 (.mul M M) (.mul D S))
        (leFormW 15 (.mul D D) (.mul D (.mul (.mul (binTerm 16) (.mul B B)) S)))))

private def seedMomentFinalEq {s : List NNFForm} (hs : noShadowSeq s) (hr : HasRing s)
    (h1 : CertRW (.eq (.add (.var 1) (.var 13)) (.mul (.mul (binTerm 4) (.var 0)) (.var 2)) :: s))
    (h2 : CertRW (.eq (.add (.mul (.var 2) (.var 2)) (.var 14)) (.mul (.var 1) (.var 3)) :: s)) :
    let B := Term.var 0; let D := Term.var 1; let M := Term.var 2; let S := Term.var 3
    let c16B2 := Term.mul (binTerm 16) (.mul B B)
    let wSq := Term.add (.mul D (.var 13)) (.mul (.var 13) (.mul (.mul (binTerm 4) B) M))
    let w := Term.add wSq (.mul c16B2 (.var 14))
    CertRW (.eq (.add (.mul D D) w) (.mul D (.mul c16B2 S)) :: s) :=
  let B := Term.var 0; let D := Term.var 1; let M := Term.var 2; let S := Term.var 3
  let b4 := Term.mul (binTerm 4) B
  let c16B2 := Term.mul (binTerm 16) (.mul B B)
  have hb4 : maxVarTerm b4 < 20 := by simp [b4, B, maxVarTerm, maxVarTerm_binTerm]
  have hc16 : maxVarTerm c16B2 < 20 := by simp [c16B2, B, maxVarTerm, maxVarTerm_binTerm]
  let h16 : CertRW (.eq (.mul b4 b4) c16B2 :: s) :=
    rTrans hs (rMulFourMid hs hr (binTerm 4) B (binTerm 4) B
        (by rw [maxVarTerm_binTerm]; decide) (by decide) (by rw [maxVarTerm_binTerm]; decide))
      (rMulCongL hs (.mul B B) (certBinMul hs hr 4 4))
  let wSq := Term.add (.mul D (.var 13)) (.mul (.var 13) (.mul b4 M))
  let hSq : CertRW (.eq (.add (.mul D D) wSq) (.mul c16B2 (.mul M M)) :: s) :=
    rTrans hs (rSquareSlack hs hr (by decide) (by simp [b4, B, M, maxVarTerm, maxVarTerm_binTerm]) (by decide) h1)
      (rTrans hs (rMulFourMid hs hr b4 M b4 M hb4 (by decide) hb4) (rMulCongL hs (.mul M M) h16))
  rTrans hs (rSymm hs (rAddAssoc hs hr (.mul D D) wSq (.mul c16B2 (.var 14))
      (by decide) (by simp [wSq, b4, B, D, M, maxVarTerm, maxVarTerm_binTerm])))
    (rTrans hs (rAddCongL hs (.mul c16B2 (.var 14)) hSq)
      (rTrans hs (rSymm hs (rMulLDist hs hr c16B2 (.mul M M) (.var 14) hc16 (by decide)))
        (rTrans hs (rMulCongR hs c16B2 h2)
          (rTrans hs (rSymm hs (rMulAssoc hs hr c16B2 D S hc16 (by decide)))
            (rTrans hs (rMulCongL hs S (rMulComm hs hr c16B2 D hc16))
              (rMulAssoc hs hr D c16B2 S (by decide) hc16))))))

def certC1SeedMomentSquareBoundInRing : CertRW (c1SeedMomentSqBoundForm :: ringCtx) :=
  let B := Term.var 0; let D := Term.var 1; let M := Term.var 2; let S := Term.var 3
  let c16B2 := Term.mul (binTerm 16) (.mul B B)
  let concl := leFormW 15 (.mul D D) (.mul D (.mul c16B2 S))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add D (.var 13)) (.mul (.mul (binTerm 4) B) M) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.mul M M) (.var 14)) (.mul D S) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let wSq := Term.add (.mul D (.var 13)) (.mul (.var 13) (.mul (.mul (binTerm 4) B) M))
  let w := Term.add wSq (.mul c16B2 (.var 14))
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add (.mul D D) (.var 15)) (.mul D (.mul c16B2 S))) w rfl rfl hs2
      (certCast (by
        simp [B, D, M, S, c16B2, w, wSq, substNNF, substTerm,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 16) by rw [termVars_binTerm]; simp)])
        (seedMomentFinalEq hs2 hr2 (lit1G rfl hs0) (lit0G hs1)))
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImpliesG [0, 1, 2, 3] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, c16B2, B, D, S, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, c16B2, B, D, S, freeVarsNNF, termVars, termVars_binTerm])
    pBody

/-! ### 1D. Exact `(4 * B) * (4 * B) = 16 * (B * B)` Scaling Identity -/

/-- Formula 4 (`(1/(4B))^2 = 1/(16 B^2)` denominator identity):
    `∀ B, (4 * B) * (4 * B) = 16 * (B * B)`. -/
def c1FourBSquare16Form : NNFForm :=
  let B := Term.var 0
  wrapAllVars [0] (.eq (.mul (.mul (binTerm 4) B) (.mul (binTerm 4) B)) (.mul (binTerm 16) (.mul B B)))

def certC1FourBSquare16InRing : CertRW (c1FourBSquare16Form :: ringCtx) :=
  let B := Term.var 0
  let hRing := noShadowSeq_ringCtx; let hr := hasRing_self
  rWrapAllVars [0] _ (by decide) rfl
    (rTrans hRing (rMulFourMid hRing hr (binTerm 4) B (binTerm 4) B
        (by rw [maxVarTerm_binTerm]; decide) (by decide) (by rw [maxVarTerm_binTerm]; decide))
      (rMulCongL hRing (.mul B B) (certBinMul hRing hr 4 4)))

/-! ## Part 2: Finite Hilbert Gram PSD & `2 * B` Rotation-Cover Laws (`Tree3BoundedRotationCover`) -/

/-! ### 2A. `Tree3RotationCover.gram_cap` Cauchy-Schwarz Lower Bound (`n^2 ≤ B * ‖S‖^2`) -/

/-- Formula 5 (`Tree3RotationCover.gram_cap`, lines 45–50):
    `∀ B N C D S2, D ≤ B * (C * C) → (N * C) * (N * C) ≤ D * S2 → D * (N * N) ≤ D * (B * S2)`. -/
def c1GramCauchyLowerForm : NNFForm :=
  let B := Term.var 0; let N := Term.var 1; let C := Term.var 2; let D := Term.var 3; let S2 := Term.var 4
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (notLeFormW 13 D (.mul B (.mul C C)))
      (.or (notLeFormW 14 (.mul (.mul N C) (.mul N C)) (.mul D S2))
        (leFormW 15 (.mul D (.mul N N)) (.mul D (.mul B S2)))))

private def gramCauchyFinalEq {s : List NNFForm} (hs : noShadowSeq s) (hr : HasRing s)
    (h1 : CertRW (.eq (.add (.var 3) (.var 13)) (.mul (.var 0) (.mul (.var 2) (.var 2))) :: s))
    (h2 : CertRW (.eq (.add (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))) (.var 14))
                      (.mul (.var 3) (.var 4)) :: s)) :
    let B := Term.var 0; let N := Term.var 1; let D := Term.var 3; let S2 := Term.var 4
    let w := Term.add (.mul (.var 13) (.mul N N)) (.mul B (.var 14))
    CertRW (.eq (.add (.mul D (.mul N N)) w) (.mul D (.mul B S2)) :: s) :=
  let B := Term.var 0; let N := Term.var 1; let C := Term.var 2; let D := Term.var 3; let S2 := Term.var 4
  -- `(D * N^2 + v13 * N^2) + B * v14 = (B * C^2) * N^2 + B * v14 = B * ((N*C)^2 + v14) = B * (D * S2) = D * (B * S2)`
  let hLeft : CertRW (.eq (.add (.mul D (.mul N N)) (.mul (.var 13) (.mul N N)))
                          (.mul B (.mul (.mul N C) (.mul N C))) :: s) :=
    rTrans hs (rSymm hs (rMulRDist hs hr D (.var 13) (.mul N N) (by decide) (by decide) (by decide)))
      (rTrans hs (rMulCongL hs (.mul N N) h1)
        (rTrans hs (rMulAssoc hs hr B (.mul C C) (.mul N N) (by decide) (by decide))
          (rMulCongR hs B
            (rTrans hs (rMulComm hs hr (.mul C C) (.mul N N) (by decide))
              (rSymm hs (rMulFourMid hs hr N C N C (by decide) (by decide) (by decide)))))))
  rTrans hs (rSymm hs (rAddAssoc hs hr (.mul D (.mul N N)) (.mul (.var 13) (.mul N N)) (.mul B (.var 14))
      (by decide) (by decide)))
    (rTrans hs (rAddCongL hs (.mul B (.var 14)) hLeft)
      (rTrans hs (rSymm hs (rMulLDist hs hr B (.mul (.mul N C) (.mul N C)) (.var 14) (by decide) (by decide)))
        (rTrans hs (rMulCongR hs B h2)
          (rTrans hs (rSymm hs (rMulAssoc hs hr B D S2 (by decide) (by decide)))
            (rTrans hs (rMulCongL hs S2 (rMulComm hs hr B D (by decide)))
              (rMulAssoc hs hr D B S2 (by decide) (by decide)))))))

def certC1GramCauchyLowerInRing : CertRW (c1GramCauchyLowerForm :: ringCtx) :=
  let B := Term.var 0; let N := Term.var 1; let C := Term.var 2; let D := Term.var 3; let S2 := Term.var 4
  let concl := leFormW 15 (.mul D (.mul N N)) (.mul D (.mul B S2))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add D (.var 13)) (.mul B (.mul C C)) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.mul (.mul N C) (.mul N C)) (.var 14)) (.mul D S2) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let w := Term.add (.mul (.var 13) (.mul N N)) (.mul B (.var 14))
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add (.mul D (.mul N N)) (.var 15)) (.mul D (.mul B S2))) w rfl rfl hs2
      (certCast (by simp [B, N, D, S2, w, substNNF, substTerm])
        (gramCauchyFinalEq hs2 hr2 (lit1G rfl hs0) (lit0G hs1)))
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImpliesG [0, 1, 2, 3, 4] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, B, N, D, S2, freeVarsNNF, termVars])
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, B, N, D, S2, freeVarsNNF, termVars])
    pBody

/-! ### 2B. `Tree3RotationCover.gram_cap` `2*B` PSD Pigeonhole Contradiction -/

/-- Formula 6 (`Tree3RotationCover.gram_cap`, lines 71–76, cleared by `2 * B`):
    `∀ B S2, 0 < B → 8 * (B * B) ≤ S2 → ¬(S2 + 2 * B ≤ 8 * (B * B))`. -/
def c1GramCapContraForm : NNFForm :=
  let B := Term.var 0; let S2 := Term.var 1
  wrapAllVars [0, 1]
    (.or (notLtFormW 13 .zero B)
      (.or (notLeFormW 14 (.mul (binTerm 8) (.mul B B)) S2)
        (notLeFormW 15 (.add S2 (.mul (binTerm 2) B)) (.mul (binTerm 8) (.mul B B)))))

def certC1GramCapContraInRing : CertRW (c1GramCapContraForm :: ringCtx) :=
  let B := Term.var 0; let S2 := Term.var 1
  let b8 := Term.mul (binTerm 8) (.mul B B)
  let concl := notLeFormW 15 (.add S2 (.mul (binTerm 2) B)) b8
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add .zero (.succ (.var 13))) B :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add b8 (.var 14)) S2 :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := .neq (.add (.add S2 (.mul (binTerm 2) B)) (.var 15)) b8 :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  let hBpos : CertRW (.eq (.succ (.var 13)) B :: s3) :=
    rTrans hs3 (rSymm hs3 (rAddZeroL hs3 hr3 (.succ (.var 13)))) (lit2G rfl rfl hs0)
  let hLow : CertRW (.eq (.add b8 (.var 14)) S2 :: s3) := lit1G rfl hs1
  let hUp : CertRW (.eq (.add (.add S2 (.mul (binTerm 2) B)) (.var 15)) b8 :: s3) := lit0G hs2
  -- `2 * B = S(2 * v13 + 1)`
  let p2B := Term.add (.mul (binTerm 2) (.var 13)) (binTerm 1)
  let h2BSucc : CertRW (.eq (.succ p2B) (.mul (binTerm 2) B) :: s3) :=
    rTrans hs3 (rSymm hs3 (rAddSuccR hs3 (.mul (binTerm 2) (.var 13)) (binTerm 1)))
      (rTrans hs3 (rAddCongR hs3 (.mul (binTerm 2) (.var 13)) (certBinSucc hs3 hr3 1))
        (rTrans hs3 (rSymm hs3 (rMulSuccR hs3 (binTerm 2) (.var 13))) (rMulCongR hs3 (binTerm 2) hBpos)))
  -- `b8 + S((v14 + p2B) + v15) = ((b8 + v14) + S(p2B)) + v15 = (S2 + 2*B) + v15 = b8`!
  let wTot := Term.add (.add (.var 14) p2B) (.var 15)
  let hLoop : CertRW (.eq (.add b8 (.succ wTot)) b8 :: s3) :=
    rTrans hs3
      (rAddCongR hs3 b8
        (rTrans hs3 (rSymm hs3 (rAddSuccL hs3 hr3 (.add (.var 14) p2B) (.var 15)
            (by simp [p2B, maxVarTerm, maxVarTerm_binTerm])))
          (rAddCongL hs3 (.var 15) (rSymm hs3 (rAddSuccR hs3 (.var 14) p2B)))))
      (rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 b8 (.add (.var 14) (.succ p2B)) (.var 15)
          (by simp [b8, B, maxVarTerm, maxVarTerm_binTerm]) (by simp [p2B, maxVarTerm, maxVarTerm_binTerm])))
        (rTrans hs3
          (rAddCongL hs3 (.var 15)
            (rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 b8 (.var 14) (.succ p2B)
                (by simp [b8, B, maxVarTerm, maxVarTerm_binTerm]) (by decide)))
              (rAddCong hs3 hLow h2BSucc)))
          hUp))
  let pContra : CertRW s3 := rContraAddSuccSelfG hs3 hr3 (by simp [wTot, p2B, maxVarTerm, maxVarTerm_binTerm]) hLoop
  have h15_s2 : ∀ q ∈ s2, 15 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [b8, B, S2, freeVarsNNF, termVars, termVars_binTerm]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [B, freeVarsNNF, termVars]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · simp [concl, b8, B, S2, freeVarsNNF, termVars, termVars_binTerm]
        · exact ringCtx_freeVars_nil q ht 15
  let pAll15 : CertRW (concl :: s2) :=
    mkAllNum 15 (.neq (.add (.add S2 (.mul (binTerm 2) B)) (.var 15)) b8) 15 (freeForTermNNF_self 15 _) h15_s2
      (by simp [freeVarsNNF]) rfl hs2 (certCast (by rw [substNNF_self]) pContra)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pAll15
  pack2AllImpliesG [0, 1] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, b8, B, S2, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, b8, B, S2, freeVarsNNF, termVars, termVars_binTerm])
    pBody

/-! ### 2C. `Tree3RotationCover.gram_cap` Row-Sum Aggregation (`R + 1 ≤ 4*B → (2*B)*R + 2*B ≤ 8*B^2`) -/

/-- Formula 7 (`Tree3RotationCover.gram_cap`, lines 52–70):
    `∀ B R, R + 1 ≤ 4 * B → (2 * B) * R + 2 * B ≤ 8 * (B * B)`. -/
def c1GramRowSumUpperForm : NNFForm :=
  let B := Term.var 0; let R := Term.var 1
  wrapAllVars [0, 1]
    (.or (notLeFormW 13 (.add R (binTerm 1)) (.mul (binTerm 4) B))
      (leFormW 15 (.add (.mul (.mul (binTerm 2) B) R) (.mul (binTerm 2) B)) (.mul (binTerm 8) (.mul B B))))

def certC1GramRowSumUpperInRing : CertRW (c1GramRowSumUpperForm :: ringCtx) :=
  let B := Term.var 0; let R := Term.var 1
  let b2 := Term.mul (binTerm 2) B
  let concl := leFormW 15 (.add (.mul b2 R) b2) (.mul (binTerm 8) (.mul B B))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.add R (binTerm 1)) (.var 13)) (.mul (binTerm 4) B) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let h1 : CertRW (.eq (.add (.add R (binTerm 1)) (.var 13)) (.mul (binTerm 4) B) :: s1) := lit0G hs0
  have hb2 : maxVarTerm b2 < 20 := by simp [b2, B, maxVarTerm, maxVarTerm_binTerm]
  -- `((2*B)*R + 2*B) + (2*B)*v13 = (2*B) * ((R + 1) + v13) = (2*B) * (4*B) = 8 * (B * B)`
  let w := Term.mul b2 (.var 13)
  let hEq : CertRW (.eq (.add (.add (.mul b2 R) b2) w) (.mul (binTerm 8) (.mul B B)) :: s1) :=
    rTrans hs1
      (rAddCongL hs1 w
        (rTrans hs1 (rAddCongR hs1 (.mul b2 R) (rSymm hs1 (rMulOneR hs1 hr1 b2 hb2)))
          (rSymm hs1 (rMulLDist hs1 hr1 b2 R (binTerm 1) hb2 (by decide)))))
      (rTrans hs1 (rSymm hs1 (rMulLDist hs1 hr1 b2 (.add R (binTerm 1)) (.var 13) hb2
          (by simp [R, maxVarTerm, maxVarTerm_binTerm])))
        (rTrans hs1 (rMulCongR hs1 b2 h1)
          (rTrans hs1 (rMulFourMid hs1 hr1 (binTerm 2) B (binTerm 4) B
              (by rw [maxVarTerm_binTerm]; decide) (by decide) (by rw [maxVarTerm_binTerm]; decide))
            (rMulCongL hs1 (.mul B B) (certBinMul hs1 hr1 2 4)))))
  let pEx : CertRW (concl :: s1) :=
    certExNumIntro 15 (.eq (.add (.add (.mul b2 R) b2) (.var 15)) (.mul (binTerm 8) (.mul B B))) w rfl rfl hs1
      (certCast (by
        simp [b2, B, R, w, substNNF, substTerm,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 2) by rw [termVars_binTerm]; simp),
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 8) by rw [termVars_binTerm]; simp)]) hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  pack1AllImpliesG [0, 1] (by decide) _ _ concl rfl rfl
    (by simp [concl, b2, B, R, freeVarsNNF, termVars, termVars_binTerm]) pBody

/-! ### 2D. `Tree3RotationCover.rounded_cover` Bad Margin (`3/(8B) + 1/(8B) = 1/(2B)`) -/

/-- Formula 8 (`Tree3RotationCover.rounded_cover`, lines 86–90):
    `∀ R I U, R < 3 * U → I ≤ R + U → I ≤ 4 * U`. -/
def c1RoundedCoverBadForm : NNFForm :=
  let R := Term.var 0; let I := Term.var 1; let U := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (notLtFormW 13 R (.mul (binTerm 3) U))
      (.or (notLeFormW 14 I (.add R U))
        (leFormW 15 I (.mul (binTerm 4) U))))

def certC1RoundedCoverBadMarginInRing : CertRW (c1RoundedCoverBadForm :: ringCtx) :=
  let R := Term.var 0; let I := Term.var 1; let U := Term.var 2
  let concl := leFormW 15 I (.mul (binTerm 4) U)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add R (.succ (.var 13))) (.mul (binTerm 3) U) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add I (.var 14)) (.add R U) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add R (.succ (.var 13))) (.mul (binTerm 3) U) :: s2) := lit1G rfl hs0
  let h2 : CertRW (.eq (.add I (.var 14)) (.add R U) :: s2) := lit0G hs1
  -- `I + (v14 + S(v13)) = (I + v14) + S(v13) = (R + U) + S(v13) = (R + S(v13)) + U = 3*U + 1*U = 4*U`
  let w := Term.add (.var 14) (.succ (.var 13))
  let hEq : CertRW (.eq (.add I w) (.mul (binTerm 4) U) :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 I (.var 14) (.succ (.var 13)) (by decide) (by decide)))
      (rTrans hs2 (rAddCongL hs2 (.succ (.var 13)) h2)
        (rTrans hs2 (rAddAssoc hs2 hr2 R U (.succ (.var 13)) (by decide) (by decide))
          (rTrans hs2 (rAddCongR hs2 R (rAddComm hs2 hr2 U (.succ (.var 13)) (by decide)))
            (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 R (.succ (.var 13)) U (by decide) (by decide)))
              (rTrans hs2 (rAddCong hs2 h1 (rSymm hs2 (rMulOneL hs2 hr2 U)))
                (rTrans hs2 (rSymm hs2 (rMulRDist hs2 hr2 (binTerm 3) (binTerm 1) U
                    (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by decide)))
                  (rMulCongL hs2 U (certBinAdd hs2 hr2 3 1))))))))
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add I (.var 15)) (.mul (binTerm 4) U)) w rfl rfl hs2
      (certCast (by
        simp [I, U, w, substNNF, substTerm,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 4) by rw [termVars_binTerm]; simp)]) hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImpliesG [0, 1, 2] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, I, U, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, I, U, freeVarsNNF, termVars, termVars_binTerm])
    pBody

/-! ### 2E. `Tree3RotationCover.rounded_cover` Good Margin (`3/(8B) - 1/(8B) = 1/(4B)`) -/

/-- Formula 9 (`Tree3RotationCover.rounded_cover`, lines 87 & 100–104):
    `∀ R I U, 3 * U ≤ R → R ≤ I + U → 2 * U ≤ I`. -/
def c1RoundedCoverGoodForm : NNFForm :=
  let R := Term.var 0; let I := Term.var 1; let U := Term.var 2
  wrapAllVars [0, 1, 2]
    (.or (notLeFormW 13 (.mul (binTerm 3) U) R)
      (.or (notLeFormW 14 R (.add I U))
        (leFormW 15 (.mul (binTerm 2) U) I)))

def certC1RoundedCoverGoodMarginInRing : CertRW (c1RoundedCoverGoodForm :: ringCtx) :=
  let R := Term.var 0; let I := Term.var 1; let U := Term.var 2
  let concl := leFormW 15 (.mul (binTerm 2) U) I
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.mul (binTerm 3) U) (.var 13)) R :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add R (.var 14)) (.add I U) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add (.mul (binTerm 3) U) (.var 13)) R :: s2) := lit1G rfl hs0
  let h2 : CertRW (.eq (.add R (.var 14)) (.add I U) :: s2) := lit0G hs1
  -- `U + (2*U + (v13 + v14)) = (1*U + 2*U) + (v13 + v14) = (3*U + v13) + v14 = R + v14 = I + U = U + I`
  let w := Term.add (.var 13) (.var 14)
  let hSplit3 : CertRW (.eq (.add U (.mul (binTerm 2) U)) (.mul (binTerm 3) U) :: s2) :=
    rTrans hs2 (rAddCongL hs2 (.mul (binTerm 2) U) (rSymm hs2 (rMulOneL hs2 hr2 U)))
      (rTrans hs2 (rSymm hs2 (rMulRDist hs2 hr2 (binTerm 1) (binTerm 2) U
          (by rw [maxVarTerm_binTerm]; decide) (by rw [maxVarTerm_binTerm]; decide) (by decide)))
        (rMulCongL hs2 U (certBinAdd hs2 hr2 1 2)))
  let hWithU : CertRW (.eq (.add U (.add (.mul (binTerm 2) U) w)) (.add U I) :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 U (.mul (binTerm 2) U) w
        (by decide) (by simp [U, maxVarTerm, maxVarTerm_binTerm])))
      (rTrans hs2 (rAddCongL hs2 w hSplit3)
        (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 (.mul (binTerm 3) U) (.var 13) (.var 14)
            (by simp [U, maxVarTerm, maxVarTerm_binTerm]) (by decide)))
          (rTrans hs2 (rAddCongL hs2 (.var 14) h1)
            (rTrans hs2 h2 (rAddComm hs2 hr2 I U (by decide))))))
  let hEq : CertRW (.eq (.add (.mul (binTerm 2) U) w) I :: s2) :=
    rAddCancelL hs2 hr2 (by simp [U, w, maxVarTerm, maxVarTerm_binTerm]) (by decide) hWithU
  let pEx : CertRW (concl :: s2) :=
    certExNumIntro 15 (.eq (.add (.mul (binTerm 2) U) (.var 15)) I) w rfl rfl hs2
      (certCast (by
        simp [U, I, w, substNNF, substTerm,
          substTerm_of_not_mem (show 15 ∉ termVars (binTerm 2) by rw [termVars_binTerm]; simp)]) hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImpliesG [0, 1, 2] (by decide) _ _ _ _ concl rfl rfl
    (by simp [freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, U, I, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [freeVarsNNF, termVars])
    (by simp [concl, U, I, freeVarsNNF, termVars, termVars_binTerm])
    pBody

/-! ## Part 3: Master Conjoined Certificate `certR2C1OriginalRotationCoverFull`,
    Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction -/

def r2C1OriginalRotationCoverFullForm : NNFForm :=
  .and c1WinnerGapStepForm
    (.and c1CapSquareLowerForm
      (.and c1SeedMomentSqBoundForm
        (.and c1FourBSquare16Form
          (.and c1GramCauchyLowerForm
            (.and c1GramCapContraForm
              (.and c1GramRowSumUpperForm
                (.and c1RoundedCoverBadForm
                  c1RoundedCoverGoodForm)))))))

private theorem noShadow_and_g {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true) :
    noShadowingNNF [] [] (.and a b) = true := by
  simp [noShadowingNNF, ha, hb]

theorem r2C1OriginalRotationCoverFullForm_noShadowing :
    noShadowingNNF [] [] r2C1OriginalRotationCoverFullForm = true :=
  noShadow_and_g rfl (noShadow_and_g rfl (noShadow_and_g rfl (noShadow_and_g rfl
    (noShadow_and_g rfl (noShadow_and_g rfl (noShadow_and_g rfl (noShadow_and_g rfl rfl)))))))

def certR2C1OriginalRotationCoverFullInRing : CertRW (r2C1OriginalRotationCoverFullForm :: ringCtx) :=
  have h8 : noShadowingNNF [] [] (.and c1RoundedCoverBadForm c1RoundedCoverGoodForm) = true :=
    noShadow_and_g rfl rfl
  have h7 := noShadow_and_g (a := c1GramRowSumUpperForm) rfl h8
  have h6 := noShadow_and_g (a := c1GramCapContraForm) rfl h7
  have h5 := noShadow_and_g (a := c1GramCauchyLowerForm) rfl h6
  have h4 := noShadow_and_g (a := c1FourBSquare16Form) rfl h5
  have h3 := noShadow_and_g (a := c1SeedMomentSqBoundForm) rfl h4
  have h2 := noShadow_and_g (a := c1CapSquareLowerForm) rfl h3
  let hRing := noShadowSeq_ringCtx
  certAndIntro rfl h2 hRing certC1WinnerGapStepInRing
    (certAndIntro rfl h3 hRing certC1CapSquareLowerInRing
      (certAndIntro rfl h4 hRing certC1SeedMomentSquareBoundInRing
        (certAndIntro rfl h5 hRing certC1FourBSquare16InRing
          (certAndIntro rfl h6 hRing certC1GramCauchyLowerInRing
            (certAndIntro rfl h7 hRing certC1GramCapContraInRing
              (certAndIntro rfl h8 hRing certC1GramRowSumUpperInRing
                (certAndIntro rfl rfl hRing certC1RoundedCoverBadMarginInRing
                  certC1RoundedCoverGoodMarginInRing)))))))

/-- Master closed `CertRW` discharging `ringCtx` ONCE across all 9 C1 rotation-cover laws! -/
def certR2C1OriginalRotationCoverFull : CertRW [r2C1OriginalRotationCoverFullForm] :=
  certDischargeRingCtx r2C1OriginalRotationCoverFullForm_noShadowing certR2C1OriginalRotationCoverFullInRing

theorem certR2C1OriginalRotationCoverFull_checkDomain :
    checkDomain certR2C1OriginalRotationCoverFull.1 :=
  certR2C1OriginalRotationCoverFull.2

private theorem foldl_add_shift_g : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_g xs (acc + x), foldl_add_shift_g xs x]; omega

private theorem seqWidth_cons_le_g (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_g]; omega

private theorem nnfLen_and_g (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl
private theorem nnfLen_and_right_g (a b : NNFForm) : nnfLen b ≤ nnfLen (.and a b) := by
  rw [nnfLen_and_g]; omega

private theorem certAndIntro_ring_step_g {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hpb : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 14000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 40000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le_g (.and a b) ringCtx
  omega

private theorem combine9_rwLen_g {dis full a1 a2 a3 a4 a5 a6 a7 a8 a9 fLen : Nat}
    (hDis : dis < full + 22 * fLen + 2 ^ 23)
    (hIn : full ≤ a1 + (a2 + (a3 + (a4 + (a5 + (a6 + (a7 + (a8 + a9 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000)
    (hF : fLen < 14000) :
    dis < a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + 2 ^ 24 := by omega

theorem certR2C1OriginalRotationCoverFull_rwLen_decomp :
    rwLen certR2C1OriginalRotationCoverFull.1 <
      rwLen certC1WinnerGapStepInRing.1 +
      rwLen certC1CapSquareLowerInRing.1 +
      rwLen certC1SeedMomentSquareBoundInRing.1 +
      rwLen certC1FourBSquare16InRing.1 +
      rwLen certC1GramCauchyLowerInRing.1 +
      rwLen certC1GramCapContraInRing.1 +
      rwLen certC1GramRowSumUpperInRing.1 +
      rwLen certC1RoundedCoverBadMarginInRing.1 +
      rwLen certC1RoundedCoverGoodMarginInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen c1WinnerGapStepForm < 500 := by decide
  have hf2 : nnfLen c1CapSquareLowerForm < 500 := by decide
  have hf3 : nnfLen c1SeedMomentSqBoundForm < 500 := by decide
  have hf4 : nnfLen c1FourBSquare16Form < 500 := by decide
  have hf5 : nnfLen c1GramCauchyLowerForm < 500 := by decide
  have hf6 : nnfLen c1GramCapContraForm < 500 := by decide
  have hf7 : nnfLen c1GramRowSumUpperForm < 500 := by decide
  have hf8 : nnfLen c1RoundedCoverBadForm < 500 := by decide
  have hf9 : nnfLen c1RoundedCoverGoodForm < 500 := by decide
  have hF0 : nnfLen r2C1OriginalRotationCoverFullForm < 14000 := by
    simp only [r2C1OriginalRotationCoverFullForm, nnfLen_and_g]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right_g _ _) hF6
  have hIn : rwLen certR2C1OriginalRotationCoverFullInRing.1 ≤
      rwLen certC1WinnerGapStepInRing.1 +
      (rwLen certC1CapSquareLowerInRing.1 +
       (rwLen certC1SeedMomentSquareBoundInRing.1 +
        (rwLen certC1FourBSquare16InRing.1 +
         (rwLen certC1GramCauchyLowerInRing.1 +
          (rwLen certC1GramCapContraInRing.1 +
           (rwLen certC1GramRowSumUpperInRing.1 +
            (rwLen certC1RoundedCoverBadMarginInRing.1 +
             rwLen certC1RoundedCoverGoodMarginInRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certR2C1OriginalRotationCoverFullInRing; dsimp only
    exact certAndIntro_ring_step_g _ _ certC1WinnerGapStepInRing _
      (certAndIntro_ring_step_g _ _ certC1CapSquareLowerInRing _
        (certAndIntro_ring_step_g _ _ certC1SeedMomentSquareBoundInRing _
          (certAndIntro_ring_step_g _ _ certC1FourBSquare16InRing _
            (certAndIntro_ring_step_g _ _ certC1GramCauchyLowerInRing _
              (certAndIntro_ring_step_g _ _ certC1GramCapContraInRing _
                (certAndIntro_ring_step_g _ _ certC1GramRowSumUpperInRing _
                  (certAndIntro_ring_step_g _ _ certC1RoundedCoverBadMarginInRing certC1RoundedCoverGoodMarginInRing
                    (Nat.le_refl _) hF7 hW)
                  hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine9_rwLen_g
    (certDischargeRingCtx_rwLen_le r2C1OriginalRotationCoverFullForm_noShadowing certR2C1OriginalRotationCoverFullInRing)
    hIn hF0

theorem certR2C1OriginalRotationCoverFull_sound (env : Env) :
    holdsNNF env r2C1OriginalRotationCoverFullForm := by
  have h := rwProof_sound_sequent certR2C1OriginalRotationCoverFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_ite_g (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct extraction of all 9 standard `Nat` C1 rotation-cover & Hilbert-Gram theorems
    from `certR2C1OriginalRotationCoverFull`. -/
theorem certR2C1OriginalRotationCoverFull_extract_nat (env : Env) :
    (∀ Q D M : Nat, 27 * D ≤ (16 * Q) * M → 16 * D ≤ 16 * (Q * M)) ∧
    (∀ Q D M : Nat, D ≤ Q * M → D * D ≤ (Q * Q) * (M * M)) ∧
    (∀ B D M S : Nat, D ≤ (4 * B) * M → M * M ≤ D * S → D * D ≤ D * ((16 * (B * B)) * S)) ∧
    (∀ B : Nat, (4 * B) * (4 * B) = 16 * (B * B)) ∧
    (∀ B N C D S2 : Nat, D ≤ B * (C * C) → (N * C) * (N * C) ≤ D * S2 → D * (N * N) ≤ D * (B * S2)) ∧
    (∀ B S2 : Nat, 0 < B → 8 * (B * B) ≤ S2 → ¬(S2 + 2 * B ≤ 8 * (B * B))) ∧
    (∀ B R : Nat, R + 1 ≤ 4 * B → (2 * B) * R + 2 * B ≤ 8 * (B * B)) ∧
    (∀ R I U : Nat, R < 3 * U → I ≤ R + U → I ≤ 4 * U) ∧
    (∀ R I U : Nat, 3 * U ≤ R → R ≤ I + U → 2 * U ≤ I) := by
  have h := certR2C1OriginalRotationCoverFull_sound env
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q D M hle
    have h1' := h1 Q D M
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h1'
    rcases h1' with hno | ⟨w, hw⟩
    · exact False.elim (hno (16 * Q * M - 27 * D) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro Q D M hle
    have h2' := h2 Q D M
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    rcases h2' with hno | ⟨w, hw⟩
    · exact False.elim (hno (Q * M - D) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro B D M S hle1 hle2
    have h3' := h3 B D M S
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h3'
    rcases h3' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (4 * B * M - D) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (D * S - M * M) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.le_add_right _ w
  · intro B
    have h4' := h4 B
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, ↓reduceIte] at h4'
    exact h4'
  · intro B N C D S2 hle1 hle2
    have h5' := h5 B N C D S2
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (B * (C * C) - D) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (D * S2 - (N * C) * (N * C)) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.le_add_right _ w
  · intro B S2 hpos hlow hup
    have h6' := h6 B S2
    simp only [wrapAllVars, notLtFormW, notLeFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h6'
    rcases h6' with hno1 | hno2 | hno3
    · exact False.elim (hno1 (B - 1) (by omega))
    · exact False.elim (hno2 (S2 - 8 * (B * B)) (Nat.add_sub_of_le hlow))
    · exact False.elim (hno3 (8 * (B * B) - (S2 + 2 * B)) (Nat.add_sub_of_le hup))
  · intro B R hle
    have h7' := h7 B R
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with hno | ⟨w, hw⟩
    · exact False.elim (hno (4 * B - (R + 1)) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro R I U hlt hle
    have h8' := h8 R I U
    simp only [wrapAllVars, notLtFormW, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h8'
    rcases h8' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (3 * U - R - 1) (by omega))
    · exact False.elim (hno2 (R + U - I) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro R I U hle1 hle2
    have h9' := h9 R I U
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_g, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (R - 3 * U) (Nat.add_sub_of_le hle1))
    · exact False.elim (hno2 (I + U - R) (Nat.add_sub_of_le hle2))
    · exact hw ▸ Nat.le_add_right _ w

/-! ## Part 4: Explicit `19:53Z` Honesty Boundary — Downstream C5, C2, C9 & Target-Proof Translation -/

/-- Explicit honesty boundary preserving `tree3-d4-original-seed-rotation-cover.json:61`
    and Astra's `19:53Z` note: `Tree3D4C1OriginalRotationCover.sourced` supplies physical
    measures and an algebraic rotation list `Q` (`length < 2 * B`, `B = (2^(2k+7))^2`)
    with seed-difference moment `≥ 1 / (4 * B)^2`. Downstream C5 compact-successor
    no-collision, C2 general-position basis, C9 terminal interval floor construction, and
    length-priced target-proof translation remain explicitly open conditional obligations. -/
structure C1RotationCoverOpenUpstreamBoundary : Type where
  /-- **OPEN (`C5`):** compact-successor no-collision implication across all tower stages. -/
  c5CompactSuccessorNoCollision : Prop
  /-- **OPEN (`C2`):** general-position algebraic unit basis / multi-axis geometry bridge. -/
  c2GeneralPositionBasis : Prop
  /-- **OPEN (`C9`):** construction of a positive terminal interval floor on the compact tower. -/
  c9TerminalIntervalFloor : Prop
  /-- **OPEN (target translation):** length-priced target-calculus proof realizing `Q` & physical measures. -/
  lengthPricedTargetProofBridge : Prop

/-- Conditional end-to-end summary combining the unconditionally kernel-verified 9-law C1
    rotation-cover `CertRW` certificate `certR2C1OriginalRotationCoverFull` (including the
    chained `2 * B` Gram row-sum + PSD pigeonhole refutation) with the explicit `19:53Z`
    honesty boundary. -/
theorem c1_original_rotation_cover_conditional (env : Env)
    (U : C1RotationCoverOpenUpstreamBoundary) :
    holdsNNF env r2C1OriginalRotationCoverFullForm ∧
    checkDomain certR2C1OriginalRotationCoverFull.1 ∧
    noShadowingNNF [] [] r2C1OriginalRotationCoverFullForm = true ∧
    (∀ B R : Nat, 0 < B → 8 * (B * B) ≤ (2 * B) * R → R + 1 ≤ 4 * B → False) ∧
    (U.c5CompactSuccessorNoCollision → U.c2GeneralPositionBasis →
      U.c9TerminalIntervalFloor → U.lengthPricedTargetProofBridge →
      U.c5CompactSuccessorNoCollision ∧ U.c2GeneralPositionBasis ∧
      U.c9TerminalIntervalFloor ∧ U.lengthPricedTargetProofBridge) := by
  have hExt := certR2C1OriginalRotationCoverFull_extract_nat env
  refine ⟨certR2C1OriginalRotationCoverFull_sound env,
          certR2C1OriginalRotationCoverFull_checkDomain,
          r2C1OriginalRotationCoverFullForm_noShadowing, ?_,
          fun h5 h2 h9 hT => ⟨h5, h2, h9, hT⟩⟩
  intro B R hpos hlow hrow
  exact hExt.2.2.2.2.2.1 B ((2 * B) * R) hpos hlow (hExt.2.2.2.2.2.2.1 B R hrow)

end ProtocolC.CompiledR2C1OriginalRotationCoverRW
