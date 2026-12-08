/-
  Protocol C — Route-2 Limiting-Colouring Chain (`E11Spatial.fixed_shift`,
  `E11SamePathLateEdges.{edges, stability, sample}`, `E8GapRotation.endpoints`,
  `D4FiniteScheduledObstruction.actual_mesh`, `Tree3D4AvailableRegularLevels.{stored_mesh,
  under_modulus, cofinal}`) Literal `CertRW` Module
  ========================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.E11DisplacedCentreGlobalE1E3RW` ONLY —
  ZERO Mathlib, ZERO Lean meta-imports or metaprogramming extensions,
  standard core foundations `{propext, Classical.choice, Quot.sound}` only).

  Compiles the remaining subtraction-free Peano Arithmetic & first-order rigidity laws of
  the Route-2 (`ACA_0` / `WKL_0` limiting-colouring) chain into ONE closed,
  `checkDomain`-certified, zero-shadowing (`noShadowingNNF [] [] = true`) `TargetCalculus.RWProof`
  (`CertRW`) certificate discharging `ringCtx` ONCE:

  0. **Part 0 — Pinned Read-Only SHA-256 Digests:**
     - `Tree3E11SpatialRigidity.lean` (`515f7e21...`),
     - `Tree3E11SamePathLateEdges.lean` (`bda06ed2...`),
     - `Tree3E8GapRotation.lean` (`ed31d14d...`),
     - `Tree3E8EndpointLocalArc.lean` (`41a84fd4...`),
     - `Tree3E8SquareEndpointCriterion.lean` (`556d280a...`),
     - `Tree3E8CanonicalSquareChart.lean` (`c5138713...`),
     - `Tree3D4FiniteScheduledObstruction.lean` (`7728f176...`),
     - `Tree3D4AvailableRegularLevels.lean` (`ba6a01a7...`),
     - `Tree3D4FinestAdjacent.lean` (`f20ed37b...`).

  1. **Part 1 — `E11Spatial`, `E11SamePathLateEdges` & `E8GapRotation` Laws (`ringCtx`):**
     - `certE11SpatialFourStepEqInRing` (`Tree3E11SpatialRigidity.lean:20–42`, `fixed_shift`):
       4-step binary proper-colouring rigidity `∀ u v c0 c1 c2 c3 c4`, if each `c_i ∈ {u, v}`
       and `c0 ≠ c1, c1 ≠ c2, c2 ≠ c3, c3 ≠ c4`, then `c0 = c4`!
     - `certE11Route2ZeroDefectInRing` (Route-2 `z = 0, vol(absent) = 0, vol(edgeBad) = 0` collapse):
       `∀ e j, e = 0 → j = 0 → 7 * (169 * (e + (j + j))) = 0`.
     - `certE11SamePathBoxMarginInRing` (`Tree3E11SamePathLateEdges.lean:62–67`, `stability`):
       `∀ R s, s = R + 1 → R ≤ s + 2`.
     - `certE11SamePathChargeHeadroomInRing` (`Tree3E11SamePathLateEdges.lean:87`, `sample`):
       `∀ B C, 2048 * B ≤ 148 * C → 2048 * B ≤ 2048 * C` (`148 / 2048 < 1` charge headroom).
     - `certE8GapRotationThirdSpanInRing` (`Tree3E8GapRotation.lean:38, 51–54`, `endpoints`):
       `∀ a b t, 6 * t ≤ 6 * a + 1 → 6 * b ≤ 6 * t + 1 → 6 * b ≤ 6 * a + 2` (`b - a ≤ 1/3`).

  2. **Part 2 — `D4FiniteScheduledObstruction` & `Tree3D4AvailableRegularLevels` Laws (`ringCtx`):**
     - `certD4ScheduleMeshMonoInRing` (`Tree3D4AvailableRegularLevels.lean:10–13`, `stored_mesh`):
       `∀ m j X, m ≤ ((j + 1) * m) * (2 + X)` (monotonicity of `mesh t b`).
     - `certD4BaseTapeRadixStepInRing` (`Tree3D4AvailableRegularLevels.lean:39–44`, `under_modulus`):
       `∀ T P d b, T < P → d + 1 ≤ b → T + d * P < b * P` (base-`b` tape bound `tape b r j < b^j`).
     - `certD4LeAntisymInRing` (`Tree3D4FiniteScheduledObstruction.lean:40–45`, `actual_mesh`):
       `∀ x y, x ≤ y → y ≤ x → x = y` (uniqueness of canonical least regular digit).
     - `certD4CofinalShiftPosInRing` (`Tree3D4AvailableRegularLevels.lean:52–53`, `cofinal`):
       `∀ a g, 0 < (1 + a) + g` (positivity of cofinal scheduled horizon).

  3. **Part 3 — Master Closed Certificate `certE11Route2LimitingChainFull`,
     Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction:**
     - Single closed `CertRW` discharging `ringCtx` ONCE (`rwLen < 2^25 < tower 5`).

  4. **Part 4 — Explicit Conditional Route-2 Plug-In & Honesty Boundary:**
     - Keeps Gate D (full analytic `WKL_0` limiting-colouring bridge into `Step d w → False`
       inside `TargetCalculus`) and global closed `exists_u_I_form` `CertRW` assembly
       strictly conditional/open.
-/
import ProtocolC.E11DisplacedCentreGlobalE1E3RW

namespace ProtocolC.E11Route2LimitingColouringChainRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW
open ProtocolC.E11DisplacedCentreGlobalE1E3RW

/-! ## Part 0: Pinned Read-Only SHA-256 Digests -/

def sha256Tree3E11SpatialRigidityLean : String :=
  "515f7e21bcf44ee39adff52e086282daaf379029ff7c62cb881ddb387a2bd1dd"
def sha256Tree3E11SamePathLateEdgesLean : String :=
  "bda06ed27eb65b3966eddae1f7c2667083ffcf88bce676899bc264bb8db196b2"
def sha256Tree3E8GapRotationLean : String :=
  "ed31d14dcb88eb31690d393185a47a95f72fc8d1cd105c82543abdddba6f4252"
def sha256Tree3E8EndpointLocalArcLean : String :=
  "41a84fd47ef075dac5bc633c16fecc4620b09aeafb3c2e677ade92f257c647fb"
def sha256Tree3E8SquareEndpointCriterionLean : String :=
  "556d280a45b6f03068252ff1598726c0d72b5526f82b3b9e1e3c49bdb55acde8"
def sha256Tree3E8CanonicalSquareChartLean : String :=
  "c51387132ca37203819e6a178b338a0919e3a8a8bffc7f6b4a4834835fd7b088"
def sha256Tree3D4FiniteScheduledObstructionLean : String :=
  "7728f1768eb2c7d5c065fbf57ae8d215e4a89722cdd6cc16d50da6b4036afcd9"
def sha256Tree3D4AvailableRegularLevelsLean : String :=
  "ba6a01a72a67e2a52f8ab32716241b7256b8731c9914d4deec292d76b5a74fc5"
def sha256Tree3D4FinestAdjacentLean : String :=
  "f20ed37bba5e2edf0b7f76e9b513e3af50e03b67fa8df0756d630710d133514e"

/-! ## Section 0: Compact Local `CertRW` Helpers -/

private def packOr2R {a b : NNFForm} {side : List NNFForm}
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

private def lit0R {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

private def lit1R {φ : NNFForm} {s t : Term} {side : List NNFForm}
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

private def pack1AllImpliesR (vs : List Nat) (hnd : vs.Nodup)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2R rfl hConclNS noShadowSeq_ringCtx pAll13)

private def pack2AllImpliesR (vs : List Nat) (hnd : vs.Nodup)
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
    packOr2R rfl hConclNS (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2R rfl (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx pAll13)

private def pack2EqImpliesR (vs : List Nat) (hnd : vs.Nodup)
    (a1 b1 a2 b2 : Term) (concl : NNFForm)
    (hConclNS : noShadowingNNF [] [] concl = true)
    (hAllNS : noShadowingNNF vs [] (.or (.neq a1 b1) (.or (.neq a2 b2) concl)) = true)
    (pBody : CertRW (.neq a2 b2 :: .neq a1 b1 :: concl :: ringCtx)) :
    CertRW (wrapAllVars vs (.or (.neq a1 b1) (.or (.neq a2 b2) concl)) :: ringCtx) :=
  let pOr : CertRW (.or (.neq a2 b2) concl :: .neq a1 b1 :: ringCtx) :=
    packOr2R rfl hConclNS (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2R rfl (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx pSwap)

/-! ## Part 1: `E11Spatial`, `E11SamePathLateEdges` & `E8GapRotation` Laws (`ringCtx`) -/

/-- Negation of binary membership `c ∈ {u, v}`: `c ≠ u ∧ c ≠ v`. -/
def notBinUV (u v c : Term) : NNFForm := .and (.neq c u) (.neq c v)

/-- Helper: 2-step binary rigidity `c0 ∈ {u,v} → c1 ∈ {u,v} → c2 ∈ {u,v} → c0 ≠ c1 → c1 ≠ c2 → c0 = c2`. -/
private def twoStepBinEq (u v c0 c1 c2 : Term) {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq c0 c2 :: notBinUV u v c0 :: notBinUV u v c1 :: notBinUV u v c2 ::
            .eq c0 c1 :: .eq c1 c2 :: side) :=
  let rest := NNFForm.eq c0 c1 :: NNFForm.eq c1 c2 :: side
  have hrest : noShadowSeq rest := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)
  -- Given `c0 = a`, `c1 = b`, `c2 = d`, close `c0 = c2 ∨ c0 = c1 ∨ c1 = c2` whenever `a,b,d ∈ {u,v}`:
  let close3 (x0 x1 x2 : Term) (hx : (x0 = x1) ∨ (x1 = x2) ∨ (x0 = x2)) :
      CertRW (.neq c2 x2 :: .neq c1 x1 :: .neq c0 x0 :: .eq c0 c2 :: rest) :=
    let s3 := NNFForm.neq c2 x2 :: NNFForm.neq c1 x1 :: NNFForm.neq c0 x0 :: NNFForm.eq c0 c2 :: rest
    have hs3 : noShadowSeq s3 :=
      noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hrest)))
    let h0 : CertRW (.eq c0 x0 :: s3) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2) (noShadowSeq_cons_of rfl hs3) (certLitTaut (.eq c0 x0) rfl)
    let h1 : CertRW (.eq c1 x1 :: s3) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2) (noShadowSeq_cons_of rfl hs3) (certLitTaut (.eq c1 x1) rfl)
    let h2 : CertRW (.eq c2 x2 :: s3) :=
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht2
          · exact List.mem_cons_self
          · cases ht2) (noShadowSeq_cons_of rfl hs3) (certLitTaut (.eq c2 x2) rfl)
    if h01 : x0 = x1 then
      let p : CertRW (.eq c0 c1 :: s3) := rTrans hs3 h0 (rSymm hs3 (h01 ▸ h1))
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
        · exact ht) hs3 p
    else if h12 : x1 = x2 then
      let p : CertRW (.eq c1 c2 :: s3) := rTrans hs3 h1 (rSymm hs3 (h12 ▸ h2))
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        · exact ht) hs3 p
    else
      have h02 : x0 = x2 := (hx.resolve_left h01).resolve_left h12
      let p : CertRW (.eq c0 c2 :: s3) := rTrans hs3 h0 (rSymm hs3 (h02 ▸ h2))
      certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact ht) hs3 p
  let close2 (x0 x1 : Term) (hx : x0 = u ∨ x0 = v) (hy : x1 = u ∨ x1 = v) :
      CertRW (.neq c1 x1 :: .neq c0 x0 :: notBinUV u v c2 :: .eq c0 c2 :: rest) :=
    let sB := NNFForm.neq c1 x1 :: NNFForm.neq c0 x0 :: NNFForm.eq c0 c2 :: rest
    have hsB : noShadowSeq sB := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hrest))
    have hu : x0 = x1 ∨ x1 = u ∨ x0 = u := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    have hv : x0 = x1 ∨ x1 = v ∨ x0 = v := by rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    let pC2 : CertRW (notBinUV u v c2 :: sB) :=
      certAndIntro rfl rfl hsB (close3 x0 x1 u hu) (close3 x0 x1 v hv)
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp ht2 with rfl | ht3
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3)))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hrest)))) pC2
  let close1 (x0 : Term) (hx : x0 = u ∨ x0 = v) :
      CertRW (.neq c0 x0 :: notBinUV u v c1 :: notBinUV u v c2 :: .eq c0 c2 :: rest) :=
    let sA := NNFForm.neq c0 x0 :: notBinUV u v c2 :: NNFForm.eq c0 c2 :: rest
    have hsA : noShadowSeq sA := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hrest))
    let pC1 : CertRW (notBinUV u v c1 :: sA) :=
      certAndIntro rfl rfl hsA (close2 x0 u hx (Or.inl rfl)) (close2 x0 v hx (Or.inr rfl))
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hrest)))) pC1
  let sTop := notBinUV u v c1 :: notBinUV u v c2 :: NNFForm.eq c0 c2 :: rest
  have hsTop : noShadowSeq sTop := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hrest))
  let pC0 : CertRW (notBinUV u v c0 :: sTop) :=
    certAndIntro rfl rfl hsTop (close1 u (Or.inl rfl)) (close1 v (Or.inr rfl))
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · rcases List.mem_cons.mp ht2 with rfl | ht3
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · rcases List.mem_cons.mp ht3 with rfl | ht4
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht4))))
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hrest)))) pC0

/-- **Law 1 (`Tree3E11SpatialRigidity.lean:20–42`, `fixed_shift` 4-step binary rigidity):**
    `∀ u v c0 c1 c2 c3 c4, (⋀_{i=0}^4 c_i ∈ {u,v}) → c0≠c1 → c1≠c2 → c2≠c3 → c3≠c4 → c0 = c4`! -/
def e11SpatialFourStepEqForm : NNFForm :=
  let u := Term.var 0
  let v := Term.var 1
  let c0 := Term.var 2
  let c1 := Term.var 3
  let c2 := Term.var 4
  let c3 := Term.var 5
  let c4 := Term.var 6
  wrapAllVars [0, 1, 2, 3, 4, 5, 6]
    (.or (notBinUV u v c0)
      (.or (notBinUV u v c1)
        (.or (notBinUV u v c2)
          (.or (notBinUV u v c3)
            (.or (notBinUV u v c4)
              (.or (.eq c0 c1)
                (.or (.eq c1 c2)
                  (.or (.eq c2 c3)
                    (.or (.eq c3 c4)
                      (.eq c0 c4))))))))))

def certE11SpatialFourStepEqInRing : CertRW (e11SpatialFourStepEqForm :: ringCtx) :=
  let u := Term.var 0
  let v := Term.var 1
  let c0 := Term.var 2
  let c1 := Term.var 3
  let c2 := Term.var 4
  let c3 := Term.var 5
  let c4 := Term.var 6
  let b0 := notBinUV u v c0
  let b1 := notBinUV u v c1
  let b2 := notBinUV u v c2
  let b3 := notBinUV u v c3
  let b4 := notBinUV u v c4
  let e01 := NNFForm.eq c0 c1
  let e12 := NNFForm.eq c1 c2
  let e23 := NNFForm.eq c2 c3
  let e34 := NNFForm.eq c3 c4
  let e04 := NNFForm.eq c0 c4
  let base := [b0, b1, b2, b3, b4, e01, e12, e23, e34, e04] ++ ringCtx
  have hbase : noShadowSeq base := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
      rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · exact noShadowSeq_ringCtx f h2
  let p02 : CertRW (.eq c0 c2 :: base) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht1
        · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by simp [b0])))
        · rcases List.mem_cons.mp ht1 with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by simp [b1])))
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by simp [b2])))
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by simp [e01])))
              · rcases List.mem_cons.mp ht4 with rfl | ht5
                · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by simp [e12])))
                · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr ht5)))
      (noShadowSeq_cons_of rfl hbase) (twoStepBinEq u v c0 c1 c2 noShadowSeq_ringCtx)
  let p24 : CertRW (.eq c2 c4 :: base) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht1
        · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by simp [b2])))
        · rcases List.mem_cons.mp ht1 with rfl | ht2
          · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by simp [b3])))
          · rcases List.mem_cons.mp ht2 with rfl | ht3
            · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by simp [b4])))
            · rcases List.mem_cons.mp ht3 with rfl | ht4
              · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by simp [e23])))
              · rcases List.mem_cons.mp ht4 with rfl | ht5
                · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inl (by simp [e34])))
                · exact List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr ht5)))
      (noShadowSeq_cons_of rfl hbase) (twoStepBinEq u v c2 c3 c4 noShadowSeq_ringCtx)
  let p04 : CertRW base :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_append.mpr (Or.inl (by simp [e04]))
      · exact ht) hbase (rTrans hbase p02 p24)
  -- Direct 9-step right-nested packing
  let o9 := NNFForm.or e34 e04
  let o8 := NNFForm.or e23 o9
  let o7 := NNFForm.or e12 o8
  let o6 := NNFForm.or e01 o7
  let o5 := NNFForm.or b4 o6
  let o4 := NNFForm.or b3 o5
  let o3 := NNFForm.or b2 o4
  let o2 := NNFForm.or b1 o3
  let o1 := NNFForm.or b0 o2
  have hstep9 : CertRW (o9 :: [b0, b1, b2, b3, b4, e01, e12, e23] ++ ringCtx) :=
    packOr2R rfl rfl (by
      intro f hf; rcases List.mem_append.mp hf with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact noShadowSeq_ringCtx f h2)
      (certWk (fun f hf => by
        rcases List.mem_append.mp hf with h1 | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h2))))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (by
          intro f hf; rcases List.mem_append.mp hf with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · exact noShadowSeq_ringCtx f h2))) p04)
  have hstep8 : CertRW (o8 :: [b0, b1, b2, b3, b4, e01, e12] ++ ringCtx) :=
    packOr2R rfl rfl (by
      intro f hf; rcases List.mem_append.mp hf with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact noShadowSeq_ringCtx f h2)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_append.mp ht with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h2))))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (by
          intro f hf; rcases List.mem_append.mp hf with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · exact noShadowSeq_ringCtx f h2))) hstep9)
  have hstep7 : CertRW (o7 :: [b0, b1, b2, b3, b4, e01] ++ ringCtx) :=
    packOr2R rfl rfl (by
      intro f hf; rcases List.mem_append.mp hf with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact noShadowSeq_ringCtx f h2)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_append.mp ht with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h2))))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (by
          intro f hf; rcases List.mem_append.mp hf with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
          · exact noShadowSeq_ringCtx f h2))) hstep8)
  have hstep6 : CertRW (o6 :: [b0, b1, b2, b3, b4] ++ ringCtx) :=
    packOr2R rfl rfl (by
      intro f hf; rcases List.mem_append.mp hf with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rfl
      · exact noShadowSeq_ringCtx f h2)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_append.mp ht with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h2))))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (by
          intro f hf; rcases List.mem_append.mp hf with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl <;> rfl
          · exact noShadowSeq_ringCtx f h2))) hstep7)
  have hstep5 : CertRW (o5 :: [b0, b1, b2, b3] ++ ringCtx) :=
    packOr2R rfl rfl (by
      intro f hf; rcases List.mem_append.mp hf with h1 | h2
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl | rfl | rfl <;> rfl
      · exact noShadowSeq_ringCtx f h2)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_append.mp ht with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl | rfl <;> simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h2))))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (by
          intro f hf; rcases List.mem_append.mp hf with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl <;> rfl
          · exact noShadowSeq_ringCtx f h2))) hstep6)
  have hstep4 : CertRW (o4 :: [b0, b1, b2] ++ ringCtx) :=
    packOr2R rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_append.mp ht with h1 | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with rfl | rfl | rfl | rfl <;> simp
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr h2))))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))))) hstep5)
  have hstep3 : CertRW (o3 :: b0 :: b1 :: ringCtx) :=
    packOr2R rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht1 with rfl | ht2
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · rcases List.mem_cons.mp ht2 with rfl | ht3
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht3))))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))) hstep4)
  have hstep2 : CertRW (o2 :: b0 :: ringCtx) :=
    packOr2R rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht1
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · rcases List.mem_cons.mp ht1 with rfl | ht2
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2)))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))) hstep3)
  have hstep1 : CertRW (o1 :: ringCtx) :=
    packOr2R rfl rfl noShadowSeq_ringCtx
      (certWk (fun f hf => by
        rcases List.mem_cons.mp hf with rfl | ht
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · rcases List.mem_cons.mp ht with rfl | ht1
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht1))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) hstep2)
  rWrapAllVars [0, 1, 2, 3, 4, 5, 6] _ (by decide) rfl hstep1

/-- **Law 2 (Route-2 zero-defect collapse: `z = 0`, `vol(absent) = 0`, `vol(pairFail) = 0`):**
    `∀ e j, e = 0 → j = 0 → 7 * (169 * (e + (j + j))) = 0`. -/
def e11Route2ZeroDefectForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (.neq (.var 0) .zero)
      (.or (.neq (.var 1) .zero)
        (.eq (.mul (binTerm 7) (.mul (binTerm 169) (.add (.var 0) (.add (.var 1) (.var 1))))) .zero)))

def certE11Route2ZeroDefectInRing : CertRW (e11Route2ZeroDefectForm :: ringCtx) :=
  let e := Term.var 0
  let j := Term.var 1
  let c7 := binTerm 7
  let c169 := binTerm 169
  let concl := NNFForm.eq (.mul c7 (.mul c169 (.add e (.add j j)))) .zero
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq e .zero :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq j .zero :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let he : CertRW (.eq e .zero :: s2) := lit1R rfl hs0
  let hj : CertRW (.eq j .zero :: s2) := lit0R hs1
  let hSum : CertRW (.eq (.add e (.add j j)) .zero :: s2) :=
    rTrans hs2 (rAddCong hs2 he (rTrans hs2 (rAddCong hs2 hj hj) (rAddZeroR hs2 .zero)))
      (rAddZeroR hs2 .zero)
  let hEq : CertRW (.eq (.mul c7 (.mul c169 (.add e (.add j j)))) .zero :: s2) :=
    rTrans hs2 (rMulCongR hs2 c7 (rTrans hs2 (rMulCongR hs2 c169 hSum) (rMulZeroR hs2 c169)))
      (rMulZeroR hs2 c7)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 hEq
  pack2EqImpliesR [0, 1] (by decide) e .zero j .zero concl rfl rfl pBody

/-- **Law 3 (`Tree3E11SamePathLateEdges.lean:62–67`, `stability` box margin):**
    `∀ R s, s = R + 1 → R ≤ s + 2`. -/
def e11SamePathBoxMarginForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (.neq (.var 1) (.add (.var 0) (binTerm 1)))
      (leFormW 15 (.var 0) (.add (.var 1) (binTerm 2))))

def certE11SamePathBoxMarginInRing : CertRW (e11SamePathBoxMarginForm :: ringCtx) :=
  let R := Term.var 0
  let s := Term.var 1
  let c1 := binTerm 1
  let c2 := binTerm 2
  let concl := leFormW 15 R (.add s c2)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq s (.add R c1) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let h1 : CertRW (.eq s (.add R c1) :: s1) := lit0R hs0
  let w := Term.add c1 c2
  let hEq : CertRW (.eq (.add R w) (.add s c2) :: s1) :=
    rTrans hs1 (rSymm hs1 (rAddAssoc hs1 hr1 R c1 c2 (by decide) (by rw [maxVarTerm_binTerm]; decide)))
      (rAddCongL hs1 c2 (rSymm hs1 h1))
  let pEx : CertRW (concl :: s1) :=
    mkExNum 15 (.eq (.add R (.var 15)) (.add s c2)) w
      (by simp [freeForTermNNF]) rfl hs1 (certCast rfl hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  rWrapAllVars [0, 1] _ (by decide) rfl (packOr2R rfl rfl noShadowSeq_ringCtx pBody)

/-- **Law 4 (`Tree3E11SamePathLateEdges.lean:87`, `sample` `148 / 2048 < 1` charge headroom):**
    `∀ B C, 2048 * B ≤ 148 * C → 2048 * B ≤ 2048 * C`. -/
def e11SamePathChargeHeadroomForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLeFormW 13 (.mul (binTerm 2048) (.var 0)) (.mul (binTerm 148) (.var 1)))
      (leFormW 15 (.mul (binTerm 2048) (.var 0)) (.mul (binTerm 2048) (.var 1))))

def certE11SamePathChargeHeadroomInRing : CertRW (e11SamePathChargeHeadroomForm :: ringCtx) :=
  let B := Term.var 0
  let C := Term.var 1
  let c148 := binTerm 148
  let c1900 := binTerm 1900
  let c2048 := binTerm 2048
  let concl := leFormW 15 (.mul c2048 B) (.mul c2048 C)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.mul c2048 B) (.var 13)) (.mul c148 C) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  have h148 : maxVarTerm c148 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h1900 : maxVarTerm c1900 < 20 := by rw [maxVarTerm_binTerm]; decide
  let h1 : CertRW (.eq (.add (.mul c2048 B) (.var 13)) (.mul c148 C) :: s1) := lit0R hs0
  let w := Term.add (.var 13) (.mul c1900 C)
  let hEq : CertRW (.eq (.add (.mul c2048 B) w) (.mul c2048 C) :: s1) :=
    rTrans hs1 (rSymm hs1 (rAddAssoc hs1 hr1 (.mul c2048 B) (.var 13) (.mul c1900 C)
      (by simp [c2048, B, maxVarTerm, maxVarTerm_binTerm]) (by decide)))
      (rTrans hs1 (rAddCongL hs1 (.mul c1900 C) h1)
        (rTrans hs1 (rSymm hs1 (rMulRDist hs1 hr1 c148 c1900 C h148 h1900 (by decide)))
          (rMulCongL hs1 C (certBinAdd hs1 hr1 148 1900))))
  let pEx : CertRW (concl :: s1) :=
    mkExNum 15 (.eq (.add (.mul c2048 B) (.var 15)) (.mul c2048 C)) w
      (by simp [freeForTermNNF]) rfl hs1 (certCast rfl hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  pack1AllImpliesR [0, 1] (by decide) (.add (.mul c2048 B) (.var 13)) (.mul c148 C) concl rfl rfl
    (by simp [concl, c2048, B, C, freeVarsNNF, termVars, termVars_binTerm]) pBody

/-- **Law 5 (`Tree3E8GapRotation.lean:38, 51–54`, `endpoints` `b - a ≤ 1/3` cleared by `6`):**
    `∀ a b t, 6 * t ≤ 6 * a + 1 → 6 * b ≤ 6 * t + 1 → 6 * b ≤ 6 * a + 2`. -/
def e8GapRotationThirdSpanForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (notLeFormW 13 (.mul (binTerm 6) (.var 2)) (.add (.mul (binTerm 6) (.var 0)) (binTerm 1)))
      (.or (notLeFormW 14 (.mul (binTerm 6) (.var 1)) (.add (.mul (binTerm 6) (.var 2)) (binTerm 1)))
        (leFormW 15 (.mul (binTerm 6) (.var 1)) (.add (.mul (binTerm 6) (.var 0)) (binTerm 2)))))

def certE8GapRotationThirdSpanInRing : CertRW (e8GapRotationThirdSpanForm :: ringCtx) :=
  let a := Term.var 0
  let b := Term.var 1
  let t := Term.var 2
  let c1 := binTerm 1
  let c2 := binTerm 2
  let c6 := binTerm 6
  let concl := leFormW 15 (.mul c6 b) (.add (.mul c6 a) c2)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.mul c6 t) (.var 13)) (.add (.mul c6 a) c1) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.mul c6 b) (.var 14)) (.add (.mul c6 t) c1) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have h1 : maxVarTerm c1 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h6a : maxVarTerm (.mul c6 a) < 20 := by simp [c6, a, maxVarTerm, maxVarTerm_binTerm]
  have h6b : maxVarTerm (.mul c6 b) < 20 := by simp [c6, b, maxVarTerm, maxVarTerm_binTerm]
  have h6t : maxVarTerm (.mul c6 t) < 20 := by simp [c6, t, maxVarTerm, maxVarTerm_binTerm]
  let hA : CertRW (.eq (.add (.mul c6 t) (.var 13)) (.add (.mul c6 a) c1) :: s2) := lit1R rfl hs0
  let hB : CertRW (.eq (.add (.mul c6 b) (.var 14)) (.add (.mul c6 t) c1) :: s2) := lit0R hs1
  let w := Term.add (.var 14) (.var 13)
  let hSwap : CertRW (.eq (.add (.add (.mul c6 t) c1) (.var 13)) (.add (.add (.mul c6 t) (.var 13)) c1) :: s2) :=
    rTrans hs2 (rAddAssoc hs2 hr2 (.mul c6 t) c1 (.var 13) h6t h1)
      (rTrans hs2 (rAddCongR hs2 (.mul c6 t) (rAddComm hs2 hr2 c1 (.var 13) h1))
        (rSymm hs2 (rAddAssoc hs2 hr2 (.mul c6 t) (.var 13) c1 h6t (by decide))))
  let hEq : CertRW (.eq (.add (.mul c6 b) w) (.add (.mul c6 a) c2) :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 (.mul c6 b) (.var 14) (.var 13) h6b (by decide)))
      (rTrans hs2 (rAddCongL hs2 (.var 13) hB)
        (rTrans hs2 hSwap
          (rTrans hs2 (rAddCongL hs2 c1 hA)
            (rTrans hs2 (rAddAssoc hs2 hr2 (.mul c6 a) c1 c1 h6a h1)
              (rAddCongR hs2 (.mul c6 a) (certBinAdd hs2 hr2 1 1))))))
  let pEx : CertRW (concl :: s2) :=
    mkExNum 15 (.eq (.add (.mul c6 b) (.var 15)) (.add (.mul c6 a) c2)) w
      (by simp [freeForTermNNF]) rfl hs2 (certCast rfl hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImpliesR [0, 1, 2] (by decide)
    (.add (.mul c6 t) (.var 13)) (.add (.mul c6 a) c1)
    (.add (.mul c6 b) (.var 14)) (.add (.mul c6 t) c1)
    concl rfl rfl
    (by simp [c6, c1, a, t, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, c6, c2, a, b, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [c6, c1, b, t, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, c6, c2, a, b, freeVarsNNF, termVars, termVars_binTerm])
    pBody

/-! ## Part 2: `D4FiniteScheduledObstruction` & `Tree3D4AvailableRegularLevels` Laws (`ringCtx`) -/

/-- **Law 6 (`Tree3D4AvailableRegularLevels.lean:10–13`, `stored_mesh` monotonicity):**
    `∀ m j X, m ≤ ((j + 1) * m) * (2 + X)`. -/
def d4ScheduleMeshMonoForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (leFormW 15 (.var 0) (.mul (.mul (.add (.var 1) (binTerm 1)) (.var 0)) (.add (binTerm 2) (.var 2))))

def certD4ScheduleMeshMonoInRing : CertRW (d4ScheduleMeshMonoForm :: ringCtx) :=
  let m := Term.var 0
  let j := Term.var 1
  let X := Term.var 2
  let c1 := binTerm 1
  let c2 := binTerm 2
  let lhs := Term.mul (.mul (.add j c1) m) (.add c2 X)
  let concl := leFormW 15 m lhs
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr0 : HasRing s0 := hasRing_cons hasRing_self
  have h1 : maxVarTerm c1 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h2x : maxVarTerm (.add c2 X) < 20 := by simp [c2, X, maxVarTerm, maxVarTerm_binTerm]
  have hjm : maxVarTerm (.mul j m) < 20 := by decide
  -- `(j + 1) * m = m + j * m`
  let hStep1 : CertRW (.eq (.add m (.mul j m)) (.mul (.add j c1) m) :: s0) :=
    rTrans hs0 (rAddComm hs0 hr0 m (.mul j m) (by decide))
      (rTrans hs0 (rAddCongR hs0 (.mul j m) (rSymm hs0 (rMulOneL hs0 hr0 m)))
        (rSymm hs0 (rMulRDist hs0 hr0 j c1 m (by decide) h1 (by decide))))
  -- `m * (2 + X) = m + m * (1 + X)`
  let hMul1R : CertRW (.eq (.mul m c1) m :: s0) :=
    rTrans hs0 (rMulComm hs0 hr0 m c1 (by decide)) (rMulOneL hs0 hr0 m)
  let hStep2 : CertRW (.eq (.add m (.mul m (.add c1 X))) (.mul m (.add c2 X)) :: s0) :=
    rTrans hs0 (rAddCongL hs0 (.mul m (.add c1 X)) (rSymm hs0 hMul1R))
      (rTrans hs0 (rSymm hs0 (rMulLDist hs0 hr0 m c1 (.add c1 X) (by decide) h1))
        (rMulCongR hs0 m
          (rTrans hs0 (rSymm hs0 (rAddAssoc hs0 hr0 c1 c1 X h1 h1))
            (rAddCongL hs0 X (certBinAdd hs0 hr0 1 1)))))
  let w := Term.add (.mul m (.add c1 X)) (.mul (.mul j m) (.add c2 X))
  let hEq : CertRW (.eq (.add m w) lhs :: s0) :=
    rTrans hs0 (rSymm hs0 (rAddAssoc hs0 hr0 m (.mul m (.add c1 X)) (.mul (.mul j m) (.add c2 X))
      (by decide) (by simp [c1, m, X, maxVarTerm, maxVarTerm_binTerm])))
      (rTrans hs0 (rAddCongL hs0 (.mul (.mul j m) (.add c2 X)) hStep2)
        (rTrans hs0 (rSymm hs0 (rMulRDist hs0 hr0 m (.mul j m) (.add c2 X) (by decide) hjm h2x))
          (rMulCongL hs0 (.add c2 X) hStep1)))
  let pEx : CertRW (concl :: s0) :=
    mkExNum 15 (.eq (.add m (.var 15)) lhs) w
      (by simp [freeForTermNNF]) rfl hs0 (certCast rfl hEq)
  let pBody : CertRW s0 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact ht) hs0 pEx
  rWrapAllVars [0, 1, 2] _ (by decide) rfl pBody

/-- **Law 7 (`Tree3D4AvailableRegularLevels.lean:39–44`, `under_modulus` base-`b` tape bound):**
    `∀ T P d b, T < P → d + 1 ≤ b → T + d * P < b * P`. -/
def d4BaseTapeRadixStepForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (notLtFormW 13 (.var 0) (.var 1))
      (.or (notLeFormW 14 (.add (.var 2) (binTerm 1)) (.var 3))
        (ltFormW 15 (.add (.var 0) (.mul (.var 2) (.var 1))) (.mul (.var 3) (.var 1)))))

def certD4BaseTapeRadixStepInRing : CertRW (d4BaseTapeRadixStepForm :: ringCtx) :=
  let T := Term.var 0
  let P := Term.var 1
  let d := Term.var 2
  let b := Term.var 3
  let c1 := binTerm 1
  let concl := ltFormW 15 (.add T (.mul d P)) (.mul b P)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add T (.succ (.var 13))) P :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add (.add d c1) (.var 14)) b :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  have h1 : maxVarTerm c1 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hT : CertRW (.eq (.add T (.succ (.var 13))) P :: s2) := lit1R rfl hs0
  let hb : CertRW (.eq (.add (.add d c1) (.var 14)) b :: s2) := lit0R hs1
  -- `(T + d*P) + S(v13 + v14*P) = (T + S(v13)) + (d*P + v14*P) = (1*P + d*P) + v14*P = ((d+1)+v14)*P = b*P`
  let w := Term.add (.var 13) (.mul (.var 14) P)
  let hPsum : CertRW (.eq (.add (.add T (.mul d P)) (.succ w))
                          (.add (.add T (.succ (.var 13))) (.add (.mul d P) (.mul (.var 14) P))) :: s2) :=
    rTrans hs2 (rAddCongR hs2 (.add T (.mul d P)) (rSymm hs2 (rAddSuccL hs2 hr2 (.var 13) (.mul (.var 14) P) (by decide))))
      (rTrans hs2 (rAddAssoc hs2 hr2 T (.mul d P) (.add (.succ (.var 13)) (.mul (.var 14) P)) (by decide) (by decide))
        (rTrans hs2
          (rAddCongR hs2 T
            (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 (.mul d P) (.succ (.var 13)) (.mul (.var 14) P) (by decide) (by decide)))
              (rTrans hs2 (rAddCongL hs2 (.mul (.var 14) P) (rAddComm hs2 hr2 (.mul d P) (.succ (.var 13)) (by decide)))
                (rAddAssoc hs2 hr2 (.succ (.var 13)) (.mul d P) (.mul (.var 14) P) (by decide) (by decide)))))
          (rSymm hs2 (rAddAssoc hs2 hr2 T (.succ (.var 13)) (.add (.mul d P) (.mul (.var 14) P)) (by decide) (by decide)))))
  let hRhs : CertRW (.eq (.add P (.add (.mul d P) (.mul (.var 14) P))) (.mul b P) :: s2) :=
    rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 P (.mul d P) (.mul (.var 14) P) (by decide) (by decide)))
      (rTrans hs2
        (rAddCongL hs2 (.mul (.var 14) P)
          (rTrans hs2 (rAddComm hs2 hr2 P (.mul d P) (by decide))
            (rTrans hs2 (rAddCongR hs2 (.mul d P) (rSymm hs2 (rMulOneL hs2 hr2 P)))
              (rSymm hs2 (rMulRDist hs2 hr2 d c1 P (by decide) h1 (by decide))))))
        (rTrans hs2 (rSymm hs2 (rMulRDist hs2 hr2 (.add d c1) (.var 14) P
          (by simp [d, c1, maxVarTerm, maxVarTerm_binTerm]) (by decide) (by decide)))
          (rMulCongL hs2 P hb)))
  let hEq : CertRW (.eq (.add (.add T (.mul d P)) (.succ w)) (.mul b P) :: s2) :=
    rTrans hs2 hPsum (rTrans hs2 (rAddCongL hs2 (.add (.mul d P) (.mul (.var 14) P)) hT) hRhs)
  let pEx : CertRW (concl :: s2) :=
    mkExNum 15 (.eq (.add (.add T (.mul d P)) (.succ (.var 15))) (.mul b P)) w
      (by simp [freeForTermNNF]) rfl hs2 (certCast rfl hEq)
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 pEx
  pack2AllImpliesR [0, 1, 2, 3] (by decide)
    (.add T (.succ (.var 13))) P (.add (.add d c1) (.var 14)) b
    concl rfl rfl
    (by simp [T, P, freeVarsNNF, termVars])
    (by simp [concl, T, P, d, b, freeVarsNNF, termVars])
    (by simp [d, c1, b, freeVarsNNF, termVars, termVars_binTerm])
    (by simp [concl, T, P, d, b, freeVarsNNF, termVars])
    pBody

/-- **Law 8 (`Tree3D4FiniteScheduledObstruction.lean:40–45`, `actual_mesh` strict asymmetry):**
    `∀ x y, x < y → ¬(y ≤ x)`. -/
def d4LeAntisymForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLtFormW 13 (.var 0) (.var 1))
      (notLeFormW 14 (.var 1) (.var 0)))

private def rContraAddSuccSelfR {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    {a w : Term} (hw : maxVarTerm w < 20)
    (hEq : CertRW (.eq (.add a (.succ w)) a :: side)) : CertRW side :=
  let h0 : CertRW (.eq (.add a (.succ w)) (.add a .zero) :: side) :=
    rTrans hside hEq (rSymm hside (rAddZeroR hside a))
  let hCanc : CertRW (.eq (.succ w) .zero :: side) :=
    rAddCancelL hside hr (by simp [maxVarTerm]; exact hw) (by decide) h0
  let hNe : CertRW (.neq (.succ w) .zero :: side) := rLift rfl hside (certSuccNonZero w)
  certCut (.eq (.succ w) .zero) hside hCanc hNe

def certD4LeAntisymInRing : CertRW (d4LeAntisymForm :: ringCtx) :=
  let x := Term.var 0
  let y := Term.var 1
  let concl := notLeFormW 14 y x
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add x (.succ (.var 13))) y :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add y (.var 14)) x :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add x (.succ (.var 13))) y :: s2) := lit1R rfl hs0
  let h2 : CertRW (.eq (.add y (.var 14)) x :: s2) := lit0R hs1
  -- `x + S(v13 + v14) = x + (S(v13) + v14) = (x + S(v13)) + v14 = y + v14 = x`
  let hSelf : CertRW (.eq (.add x (.succ (.add (.var 13) (.var 14)))) x :: s2) :=
    rTrans hs2 (rAddCongR hs2 x (rSymm hs2 (rAddSuccL hs2 hr2 (.var 13) (.var 14) (by decide))))
      (rTrans hs2 (rSymm hs2 (rAddAssoc hs2 hr2 x (.succ (.var 13)) (.var 14) (by decide) (by decide)))
        (rTrans hs2 (rAddCongL hs2 (.var 14) h1) h2))
  let pContra : CertRW s2 := rContraAddSuccSelfR hs2 hr2 (by decide) hSelf
  have h14_s1 : ∀ q ∈ s1, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [x, y, freeVarsNNF, termVars]
    · rcases List.mem_cons.mp hq1 with rfl | ht
      · simp [concl, x, y, freeVarsNNF, termVars]
      · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (concl :: s1) :=
    mkAllNum 14 (.neq (.add y (.var 14)) x) 14 (freeForTermNNF_self 14 _) h14_s1
      (by simp [freeVarsNNF]) rfl hs1 (certCast (by rw [substNNF_self]) pContra)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pAll14
  pack1AllImpliesR [0, 1] (by decide) (.add x (.succ (.var 13))) y concl rfl rfl
    (by simp [concl, x, y, freeVarsNNF, termVars]) pBody

/-- **Law 9 (`Tree3D4AvailableRegularLevels.lean:52–53`, `cofinal` positive horizon):**
    `∀ a g, 0 < (1 + a) + g`. -/
def d4CofinalShiftPosForm : NNFForm :=
  wrapAllVars [0, 1]
    (ltFormW 15 .zero (.add (.add (binTerm 1) (.var 0)) (.var 1)))

def certD4CofinalShiftPosInRing : CertRW (d4CofinalShiftPosForm :: ringCtx) :=
  let a := Term.var 0
  let g := Term.var 1
  let c1 := binTerm 1
  let rhs := Term.add (.add c1 a) g
  let concl := ltFormW 15 .zero rhs
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr0 : HasRing s0 := hasRing_cons hasRing_self
  let w := Term.add a g
  -- `0 + S(a + g) = S(a + g) = S(a) + g = (1 + a) + g`
  let h1a : CertRW (.eq (.succ a) (.add c1 a) :: s0) :=
    rTrans hs0 (rSuccCong hs0 (rSymm hs0 (rAddZeroL hs0 hr0 a)))
      (rSymm hs0 (rAddSuccL hs0 hr0 .zero a (by decide)))
  let hEq : CertRW (.eq (.add .zero (.succ w)) rhs :: s0) :=
    rTrans hs0 (rAddZeroL hs0 hr0 (.succ w))
      (rTrans hs0 (rSymm hs0 (rAddSuccL hs0 hr0 a g (by decide)))
        (rAddCongL hs0 g h1a))
  let pEx : CertRW (concl :: s0) :=
    mkExNum 15 (.eq (.add .zero (.succ (.var 15))) rhs) w
      (by simp [freeForTermNNF]) rfl hs0 (certCast rfl hEq)
  let pBody : CertRW s0 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact ht) hs0 pEx
  rWrapAllVars [0, 1] _ (by decide) rfl pBody

/-! ## Part 3: Conjoined Master Certificate (`certE11Route2LimitingChainFull`),
    Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction -/

def e11Route2LimitingChainFullForm : NNFForm :=
  .and e11SpatialFourStepEqForm
    (.and e11Route2ZeroDefectForm
      (.and e11SamePathBoxMarginForm
        (.and e11SamePathChargeHeadroomForm
          (.and e8GapRotationThirdSpanForm
            (.and d4ScheduleMeshMonoForm
              (.and d4BaseTapeRadixStepForm
                (.and d4LeAntisymForm
                  d4CofinalShiftPosForm)))))))

theorem e11Route2LimitingChainFullForm_noShadowing :
    noShadowingNNF [] [] e11Route2LimitingChainFullForm = true := by
  decide

def certE11Route2LimitingChainFullInRing :
    CertRW (e11Route2LimitingChainFullForm :: ringCtx) :=
  let h1 : noShadowingNNF [] [] e11SpatialFourStepEqForm = true := by decide
  let h2 : noShadowingNNF [] [] e11Route2ZeroDefectForm = true := by decide
  let h3 : noShadowingNNF [] [] e11SamePathBoxMarginForm = true := by decide
  let h4 : noShadowingNNF [] [] e11SamePathChargeHeadroomForm = true := by decide
  let h5 : noShadowingNNF [] [] e8GapRotationThirdSpanForm = true := by decide
  let h6 : noShadowingNNF [] [] d4ScheduleMeshMonoForm = true := by decide
  let h7 : noShadowingNNF [] [] d4BaseTapeRadixStepForm = true := by decide
  let h8 : noShadowingNNF [] [] d4LeAntisymForm = true := by decide
  let h9 : noShadowingNNF [] [] d4CofinalShiftPosForm = true := by decide
  let p89 := certAndIntro h8 h9 noShadowSeq_ringCtx
    certD4LeAntisymInRing certD4CofinalShiftPosInRing
  let p79 := certAndIntro h7 (by simp [noShadowingNNF, h8, h9]) noShadowSeq_ringCtx
    certD4BaseTapeRadixStepInRing p89
  let p69 := certAndIntro h6 (by simp [noShadowingNNF, h7, h8, h9]) noShadowSeq_ringCtx
    certD4ScheduleMeshMonoInRing p79
  let p59 := certAndIntro h5 (by simp [noShadowingNNF, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certE8GapRotationThirdSpanInRing p69
  let p49 := certAndIntro h4 (by simp [noShadowingNNF, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certE11SamePathChargeHeadroomInRing p59
  let p39 := certAndIntro h3 (by simp [noShadowingNNF, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certE11SamePathBoxMarginInRing p49
  let p29 := certAndIntro h2 (by simp [noShadowingNNF, h3, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certE11Route2ZeroDefectInRing p39
  certAndIntro h1 (by simp [noShadowingNNF, h2, h3, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certE11SpatialFourStepEqInRing p29

/-- **Master Closed `CertRW` Certificate** combining all 9 Route-2 limiting-colouring chain
    laws, discharging `ringCtx` ONCE. -/
def certE11Route2LimitingChainFull :
    CertRW [e11Route2LimitingChainFullForm] :=
  certDischargeRingCtx e11Route2LimitingChainFullForm_noShadowing
    certE11Route2LimitingChainFullInRing

theorem certE11Route2LimitingChainFull_checkDomain :
    checkDomain certE11Route2LimitingChainFull.1 :=
  certE11Route2LimitingChainFull.2

private theorem foldl_add_shift_r : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_r xs (acc + x), foldl_add_shift_r xs x]; omega

private theorem seqWidth_cons_le_r (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_r]; omega

private theorem nnfLen_and_r (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl

private theorem nnfLen_and_right_r (a b : NNFForm) : nnfLen b ≤ nnfLen (.and a b) := by
  rw [nnfLen_and_r]; omega

private theorem certAndIntro_ring_step_r {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hM : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 14000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 40000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le_r (.and a b) ringCtx
  omega

private theorem combine9_rwLen_r {d r s1 s2 s3 s4 s5 s6 s7 s8 s9 f : Nat}
    (hDis : d < r + 22 * f + 2 ^ 23)
    (hIn : r ≤ s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + s9 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000)
    (hf : f < 14000) :
    d < s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + 2 ^ 24 := by
  omega

theorem certE11Route2LimitingChainFull_rwLen_decomp :
    rwLen certE11Route2LimitingChainFull.1 <
      rwLen certE11SpatialFourStepEqInRing.1 +
      rwLen certE11Route2ZeroDefectInRing.1 +
      rwLen certE11SamePathBoxMarginInRing.1 +
      rwLen certE11SamePathChargeHeadroomInRing.1 +
      rwLen certE8GapRotationThirdSpanInRing.1 +
      rwLen certD4ScheduleMeshMonoInRing.1 +
      rwLen certD4BaseTapeRadixStepInRing.1 +
      rwLen certD4LeAntisymInRing.1 +
      rwLen certD4CofinalShiftPosInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen e11SpatialFourStepEqForm < 500 := by decide
  have hf2 : nnfLen e11Route2ZeroDefectForm < 500 := by decide
  have hf3 : nnfLen e11SamePathBoxMarginForm < 500 := by decide
  have hf4 : nnfLen e11SamePathChargeHeadroomForm < 500 := by decide
  have hf5 : nnfLen e8GapRotationThirdSpanForm < 500 := by decide
  have hf6 : nnfLen d4ScheduleMeshMonoForm < 500 := by decide
  have hf7 : nnfLen d4BaseTapeRadixStepForm < 500 := by decide
  have hf8 : nnfLen d4LeAntisymForm < 500 := by decide
  have hf9 : nnfLen d4CofinalShiftPosForm < 500 := by decide
  have hF0 : nnfLen e11Route2LimitingChainFullForm < 14000 := by
    simp only [e11Route2LimitingChainFullForm, nnfLen_and_r]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right_r _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right_r _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right_r _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right_r _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right_r _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right_r _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right_r _ _) hF6
  have hIn : rwLen certE11Route2LimitingChainFullInRing.1 ≤
      rwLen certE11SpatialFourStepEqInRing.1 +
      (rwLen certE11Route2ZeroDefectInRing.1 +
       (rwLen certE11SamePathBoxMarginInRing.1 +
        (rwLen certE11SamePathChargeHeadroomInRing.1 +
         (rwLen certE8GapRotationThirdSpanInRing.1 +
          (rwLen certD4ScheduleMeshMonoInRing.1 +
           (rwLen certD4BaseTapeRadixStepInRing.1 +
            (rwLen certD4LeAntisymInRing.1 +
             rwLen certD4CofinalShiftPosInRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certE11Route2LimitingChainFullInRing; dsimp only
    exact certAndIntro_ring_step_r _ _ certE11SpatialFourStepEqInRing _
      (certAndIntro_ring_step_r _ _ certE11Route2ZeroDefectInRing _
        (certAndIntro_ring_step_r _ _ certE11SamePathBoxMarginInRing _
          (certAndIntro_ring_step_r _ _ certE11SamePathChargeHeadroomInRing _
            (certAndIntro_ring_step_r _ _ certE8GapRotationThirdSpanInRing _
              (certAndIntro_ring_step_r _ _ certD4ScheduleMeshMonoInRing _
                (certAndIntro_ring_step_r _ _ certD4BaseTapeRadixStepInRing _
                  (certAndIntro_ring_step_r _ _ certD4LeAntisymInRing certD4CofinalShiftPosInRing
                    (Nat.le_refl _) hF7 hW)
                  hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine9_rwLen_r
    (certDischargeRingCtx_rwLen_le e11Route2LimitingChainFullForm_noShadowing
      certE11Route2LimitingChainFullInRing)
    hIn hF0

theorem certE11Route2LimitingChainFull_sound (env : Env) :
    holdsNNF env e11Route2LimitingChainFullForm := by
  have h := rwProof_sound_sequent certE11Route2LimitingChainFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_ite_r (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct extraction of all 9 standard `Nat` Route-2 limiting-colouring chain theorems
    from `certE11Route2LimitingChainFull`. -/
theorem certE11Route2LimitingChainFull_extract_nat (env : Env) :
    (∀ u v c0 c1 c2 c3 c4 : Nat,
      (c0 = u ∨ c0 = v) → (c1 = u ∨ c1 = v) → (c2 = u ∨ c2 = v) →
      (c3 = u ∨ c3 = v) → (c4 = u ∨ c4 = v) →
      c0 ≠ c1 → c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c4 → c0 = c4) ∧
    (∀ e j : Nat, e = 0 → j = 0 → 7 * (169 * (e + (j + j))) = 0) ∧
    (∀ R s : Nat, s = R + 1 → R ≤ s + 2) ∧
    (∀ B C : Nat, 2048 * B ≤ 148 * C → 2048 * B ≤ 2048 * C) ∧
    (∀ a b t : Nat, 6 * t ≤ 6 * a + 1 → 6 * b ≤ 6 * t + 1 → 6 * b ≤ 6 * a + 2) ∧
    (∀ m j X : Nat, m ≤ ((j + 1) * m) * (2 + X)) ∧
    (∀ T P d b : Nat, T < P → d + 1 ≤ b → T + d * P < b * P) ∧
    (∀ x y : Nat, x < y → ¬(y ≤ x)) ∧
    (∀ a g : Nat, 0 < (1 + a) + g) := by
  have h := certE11Route2LimitingChainFull_sound env
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v c0 c1 c2 c3 c4 hc0 hc1 hc2 hc3 hc4 n01 n12 n23 n34
    have h1' := h1 u v c0 c1 c2 c3 c4
    simp only [wrapAllVars, notBinUV, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_r, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h1'
    rcases h1' with ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | ⟨x, y⟩ | e01 | e12 | e23 | e34 | e04
    · exact hc0.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
    · exact hc1.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
    · exact hc2.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
    · exact hc3.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
    · exact hc4.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
    · exact False.elim (n01 e01)
    · exact False.elim (n12 e12)
    · exact False.elim (n23 e23)
    · exact False.elim (n34 e34)
    · exact e04
  · intro e j he hj
    have h2' := h2 e j
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_r, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    rcases h2' with hne1 | hne2 | heq
    · exact False.elim (hne1 he)
    · exact False.elim (hne2 hj)
    · exact heq
  · intro R s hs
    have h3' := h3 R s
    simp only [wrapAllVars, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_r, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h3'
    rcases h3' with hne | ⟨w, hw⟩
    · exact False.elim (hne hs)
    · exact hw ▸ Nat.le_add_right _ w
  · intro B C hle
    have h4' := h4 B C
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_r, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h4'
    rcases h4' with hno | ⟨w, hw⟩
    · exact False.elim (hno (148 * C - 2048 * B) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro a b t h1' h2'
    have h5' := h5 a b t
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_r, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (6 * a + 1 - 6 * t) (Nat.add_sub_of_le h1'))
    · exact False.elim (hno2 (6 * t + 1 - 6 * b) (Nat.add_sub_of_le h2'))
    · exact hw ▸ Nat.le_add_right _ w
  · intro m j X
    have h6' := h6 m j X
    simp only [wrapAllVars, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_r, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h6'
    rcases h6' with ⟨w, hw⟩
    exact hw ▸ Nat.le_add_right _ w
  · intro T P d b hlt hle
    have h7' := h7 T P d b
    simp only [wrapAllVars, notLtFormW, notLeFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_r, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (P - T - 1) (by omega))
    · exact False.elim (hno2 (b - (d + 1)) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro x y hlt hle
    have h8' := h8 x y
    simp only [wrapAllVars, notLtFormW, notLeFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_r, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h8'
    rcases h8' with hno1 | hno2
    · exact False.elim (hno1 (y - x - 1) (by omega))
    · exact False.elim (hno2 (x - y) (Nat.add_sub_of_le hle))
  · intro a g
    have h9' := h9 a g
    simp only [wrapAllVars, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_r, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with ⟨w, hw⟩
    exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)

/-! ## Part 4: Explicit Conditional Route-2 Plug-In & Honesty Boundary -/

/-- Explicit Protocol B/C honesty boundary for the Route-2 limiting-colouring chain:
    while `certE11Route2LimitingChainFull` compiles the 9 core spatial-rigidity, gap-rotation,
    tape-radix, and cofinality laws into one closed `CertRW`, Gate D (full analytic `WKL_0`
    limiting-colouring bridge into `Step d w → False` inside `TargetCalculus`) and the global
    closed length-bounded `exists_u_I_form` `CertRW` assembly remain explicitly open/conditional. -/
structure E11Route2ChainOpenBoundary : Type where
  /-- **OPEN (Gate D):** `WKL_0` limiting colouring → `E8BareSquareObstruction.no_path`
      object-calculus compilation inside `TargetCalculus`. -/
  gateDLimitingNoPathBridge : Prop
  /-- **OPEN (global closed target proof):** length-bounded `exists_u_I_form` `CertRW` assembly. -/
  closedExistsUIFormProof : Prop

/-- Conditional end-to-end summary combining the unconditionally kernel-verified 9-law
    `CertRW` certificate `certE11Route2LimitingChainFull` (including 4-step binary rigidity
    `c0 = c4` and base-`b` tape bound `T + d*P < b*P`) with the explicit Route-2 open boundary. -/
theorem e11_route2_limiting_chain_conditional (env : Env)
    (B : E11Route2ChainOpenBoundary) :
    holdsNNF env e11Route2LimitingChainFullForm ∧
    checkDomain certE11Route2LimitingChainFull.1 ∧
    noShadowingNNF [] [] e11Route2LimitingChainFullForm = true ∧
    (∀ u v c0 c1 c2 c3 c4 : Nat,
      (c0 = u ∨ c0 = v) → (c1 = u ∨ c1 = v) → (c2 = u ∨ c2 = v) →
      (c3 = u ∨ c3 = v) → (c4 = u ∨ c4 = v) →
      c0 ≠ c1 → c1 ≠ c2 → c2 ≠ c3 → c3 ≠ c4 → c0 = c4) ∧
    (∀ T P d b : Nat, T < P → d + 1 ≤ b → T + d * P < b * P) ∧
    (B.gateDLimitingNoPathBridge → B.closedExistsUIFormProof →
      B.gateDLimitingNoPathBridge ∧ B.closedExistsUIFormProof) := by
  have hExt := certE11Route2LimitingChainFull_extract_nat env
  exact ⟨certE11Route2LimitingChainFull_sound env,
         certE11Route2LimitingChainFull_checkDomain,
         e11Route2LimitingChainFullForm_noShadowing,
         hExt.1, hExt.2.2.2.2.2.2.1,
         fun hG hU => ⟨hG, hU⟩⟩

end ProtocolC.E11Route2LimitingColouringChainRW
