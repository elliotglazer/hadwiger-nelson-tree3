/-
  Protocol C — E8 Bare-Square Obstruction (`Tree3E8BareSquareObstruction.no_path`,
  `E8BareSquareDiagonals.table`, `E8BareSquareSelection`), E11 Pure-Side Strips
  (`Tree3E11PureSideStrips`), D4 Finite-Level Obstruction (`D4FiniteLevelObstruction`)
  & Native No-Path Bank (`D4NativeNoPathFromBank`) Literal `CertRW` Module
  ====================================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.E11DisplacedCentreGlobalE1E3RW` ONLY —
  ZERO Mathlib, ZERO Lean meta-imports or metaprogramming extensions,
  standard core foundations `{propext, Classical.choice, Quot.sound}` only).

  Compiles the subtraction-free Peano Arithmetic & first-order combinatorial laws backing
  Route 2 (`ACA_0` / `WKL_0` limiting-colouring refutation of `E11SamePathLateEdges.Step d w`,
  eliminating both `z ≠ 0` and `vol(absent) > 0` simultaneously) into ONE closed,
  `checkDomain`-certified, zero-shadowing (`noShadowingNNF [] [] = true`) `TargetCalculus.RWProof`
  (`CertRW`) certificate discharging `ringCtx` ONCE:

  0. **Part 0 — Pinned Read-Only SHA-256 Digests:**
     - `Tree3E8BareSquareObstruction.lean` (`bdba3afd...`),
     - `Tree3E8BareSquareSelection.lean` (`063d514e...`),
     - `Tree3E8BareSquareDiagonals.lean` (`874d6808...`),
     - `Tree3E11PureSideStrips.lean` (`ea9a99b8...`),
     - `Tree3D4FiniteLevelObstruction.lean` (`c68d74bc...`),
     - `Tree3D4NativeNoPath.lean` (`64c43239...`),
     - `Tree3D4NativeNoPathFromBank.lean` (`75751671...`),
     - `Tree3D4NativeNoPathCountermodel.lean` (`661e9bad...`).

  1. **Part 1 — `E8BareSquareObstruction`, `E8BareSquareDiagonals`, `E8BareSquareSelection`
     & `E11PureSide` Laws (`ringCtx`):**
     - `certE8OutsiderSumUniqueInRing` (`Tree3E8BareSquareDiagonals.lean:14`):
       `∀ s a b, s + a = 10 → s + b = 10 → a = b` (uniqueness of the 5th outsider label `name C 4`).
     - `certE8BareSquareDiagTableInRing` (`Tree3E8BareSquareDiagonals.lean:22–25`, `table`):
       Pure 16-case first-order `CertRW` forcing any binary subset `{a, b} ⊆ {0, 1, 2, 3}`
       that avoids all 4 cycle edges `(0,1),(1,2),(2,3),(3,0)` to be a diagonal `{0,2}` or `{1,3}`!
     - `certE8PentagonHalfTurnInRing` (`Tree3E8BareSquareSelection.lean:26–29`):
       `∀ t, ((6 * t + 1) + 1) + 1 = 6 * t + 3` (`3 * (1/6) = 1/2` antipodal phase identity).
     - `certE8CycleLengthDichotomyInRing` (`Tree3E8BareSquareSelection.lean:46–54`):
       `∀ L, (L = 4 ∨ L = 5) → L ≠ 5 → L = 4` (pentagon isolation forces 4-cycle).
     - `certE11PureSideOuterSqInRing` (`Tree3E11PureSideStrips.lean:23–28`, `window_prop`):
       `∀ r, 1 < r → 1 < r * r` (`1 < r → onSide true (ray r t)`).

  2. **Part 2 — `D4FiniteLevelObstruction` & `D4NativeNoPathFromBank` Laws (`ringCtx`):**
     - `certD4MeshDivTransInRing` (`Tree3D4FiniteLevelObstruction.lean:9–17`, `divides`):
       `∀ a b c p q, b = a * p → c = b * q → c = a * (p * q)`.
     - `certD4MeshPosStepInRing` (`Tree3D4FiniteLevelObstruction.lean:10`, `mesh_pos`):
       `∀ i X, 0 < (i + 1) * (2 + X)` (refinement factor strictly positive).
     - `certD4FiniteObstructionHorizonInRing` (`Tree3D4FiniteLevelObstruction.lean:36–43`):
       `∀ k N0 N, 1 ≤ k → N0 = k + 1 → N0 ≤ N → 2 ≤ N` (`finite_obstruction` horizon).
     - `certD4ModulusPrefixStepInRing` (`Tree3D4FiniteLevelObstruction.lean:69–73`,
       `Tree3D4NativeNoPathFromBank.lean:22–25`):
       `∀ H J, H + 1 ≤ J → H ≤ J` (`modulus_fails_fine_box` & bank positive-index step).

  3. **Part 3 — Master Closed Certificate `certE8BareSquareAndPureSideFull`,
     Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction:**
     - Single closed `CertRW` discharging `ringCtx` ONCE (`rwLen < 2^25 < tower 5`).

  4. **Part 4 — Explicit Conditional Route-2 Plug-In & Honesty Boundary:**
     - Combines `certE8BareSquareAndPureSideFull` with explicit open antecedent obligations
       (Gate D limiting-colouring bridge into `E8BareSquareObstruction.no_path` and global closed
       length-bounded `exists_u_I_form` `CertRW` assembly — ZERO overclaiming!).
-/
import ProtocolC.E11DisplacedCentreGlobalE1E3RW

namespace ProtocolC.E8BareSquareAndPureSideACA0RW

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

def sha256Tree3E8BareSquareObstructionLean : String :=
  "bdba3afda8e821d70514a5d914f3a046ee56b95f23ffb0cdc1e0904137697d93"
def sha256Tree3E8BareSquareSelectionLean : String :=
  "063d514e4d45f69970fec3cac4b04a14431fe8206a86dcbcd3d2b0931ff54be4"
def sha256Tree3E8BareSquareDiagonalsLean : String :=
  "874d68080cc2e2a60419b06e417425f945d9ff2e5e0192dc3243321314e5659e"
def sha256Tree3E11PureSideStripsLean : String :=
  "ea9a99b8a62b1697df4ffbd29a8255fcb44e2c518f411c1f5047b57693a192b6"
def sha256Tree3D4FiniteLevelObstructionLean : String :=
  "c68d74bc13e1078d2de28d49f95da5f5ad02e1ff48da85bc4428418a76327916"
def sha256Tree3D4NativeNoPathLean : String :=
  "64c4323930ccd286b891d2cef058ddf1d5fdb4cf48993680514a82020a6b814d"
def sha256Tree3D4NativeNoPathFromBankLean : String :=
  "757516712a73f6bb3d4f1726b31c3b1f0b03e253714a7156c60a4b558ea5c6ee"
def sha256Tree3D4NativeNoPathCountermodelLean : String :=
  "661e9badffa99ee1d64ea3b966c05e47a1635095f265758b6f06dc1a71fef2f1"

/-! ## Section 0: Compact Local `CertRW` Helpers -/

private def packOr2E {a b : NNFForm} {side : List NNFForm}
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

private def lit0E {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    rcases List.mem_cons.mp hf with rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ht with rfl | ht2
      · exact List.mem_cons_self
      · cases ht2) (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)) (certLitTaut (.eq s t) rfl)

private def lit1E {φ : NNFForm} {s t : Term} {side : List NNFForm}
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

private def lit2E {φ ψ : NNFForm} {s t : Term} {side : List NNFForm}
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

private def pack1AllImpliesE (vs : List Nat) (hnd : vs.Nodup)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2E rfl hConclNS noShadowSeq_ringCtx pAll13)

private def pack2EqImpliesE (vs : List Nat) (hnd : vs.Nodup)
    (a1 b1 a2 b2 : Term) (concl : NNFForm)
    (hConclNS : noShadowingNNF [] [] concl = true)
    (hAllNS : noShadowingNNF vs [] (.or (.neq a1 b1) (.or (.neq a2 b2) concl)) = true)
    (pBody : CertRW (.neq a2 b2 :: .neq a1 b1 :: concl :: ringCtx)) :
    CertRW (wrapAllVars vs (.or (.neq a1 b1) (.or (.neq a2 b2) concl)) :: ringCtx) :=
  let pOr : CertRW (.or (.neq a2 b2) concl :: .neq a1 b1 :: ringCtx) :=
    packOr2E rfl hConclNS (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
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
  rWrapAllVars vs _ hnd hAllNS (packOr2E rfl (by simp [noShadowingNNF, hConclNS]) noShadowSeq_ringCtx pSwap)

/-! ## Part 1: `E8BareSquareObstruction`, `E8BareSquareDiagonals`, `E8BareSquareSelection`
    & `E11PureSide` Laws (`ringCtx`) -/

/-- **Law 1 (`Tree3E8BareSquareDiagonals.lean:14`, uniqueness of the 5th outsider `name C 4`):**
    `∀ s a b, s + a = 10 → s + b = 10 → a = b`. -/
def e8OutsiderSumUniqueForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (.neq (.add (.var 0) (.var 1)) (binTerm 10))
      (.or (.neq (.add (.var 0) (.var 2)) (binTerm 10))
        (.eq (.var 1) (.var 2))))

def certE8OutsiderSumUniqueInRing : CertRW (e8OutsiderSumUniqueForm :: ringCtx) :=
  let s := Term.var 0
  let a := Term.var 1
  let b := Term.var 2
  let c10 := binTerm 10
  let concl := NNFForm.eq a b
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add s a) c10 :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq (.add s b) c10 :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq (.add s a) c10 :: s2) := lit1E rfl hs0
  let h2 : CertRW (.eq (.add s b) c10 :: s2) := lit0E hs1
  let hEq : CertRW (.eq a b :: s2) :=
    rAddCancelL hs2 hr2 (by decide) (by decide) (rTrans hs2 h1 (rSymm hs2 h2))
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 hEq
  pack2EqImpliesE [0, 1, 2] (by decide) (.add s a) c10 (.add s b) c10 concl rfl rfl pBody

/-- **Law 2 (`Tree3E8BareSquareDiagonals.lean:22–25`, `table`, pure 16-case first-order `CertRW`):**
    Any binary subset `{a, b} ⊆ {0, 1, 2, 3}` avoiding all 4 cycle edges `(0,1),(1,2),(2,3),(3,0)`
    must be one of the two diagonals `{0, 2}` or `{1, 3}`! -/
def notIn4E (t : Term) : NNFForm :=
  .and (.neq t (numeral 0)) (.and (.neq t (numeral 1)) (.and (.neq t (numeral 2)) (.neq t (numeral 3))))

def hitsEdgeE (u v : Nat) (a b : Term) : NNFForm :=
  .and (.or (.eq a (numeral u)) (.eq a (numeral v)))
       (.or (.eq b (numeral u)) (.eq b (numeral v)))

def isDiag4E (a b : Term) : NNFForm :=
  .or (.and (.eq a (numeral 0)) (.eq b (numeral 2)))
    (.or (.and (.eq a (numeral 2)) (.eq b (numeral 0)))
      (.or (.and (.eq a (numeral 1)) (.eq b (numeral 3)))
        (.and (.eq a (numeral 3)) (.eq b (numeral 1)))))

def e8BareSquareDiagTableForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notIn4E (.var 0))
      (.or (notIn4E (.var 1))
        (.or (hitsEdgeE 0 1 (.var 0) (.var 1))
          (.or (hitsEdgeE 1 2 (.var 0) (.var 1))
            (.or (hitsEdgeE 2 3 (.var 0) (.var 1))
              (.or (hitsEdgeE 3 0 (.var 0) (.var 1))
                (isDiag4E (.var 0) (.var 1))))))))

private def proveHitEdgeE (u v i j : Nat) (hi : i = u ∨ i = v) (hj : j = u ∨ j = v)
    {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (hitsEdgeE u v (.var 0) (.var 1) :: .neq (.var 1) (numeral j) :: .neq (.var 0) (numeral i) :: side) :=
  let sAB := NNFForm.neq (.var 1) (numeral j) :: NNFForm.neq (.var 0) (numeral i) :: side
  have hsAB : noShadowSeq sAB := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)
  let pA : CertRW (.or (.eq (.var 0) (numeral u)) (.eq (.var 0) (numeral v)) :: sAB) :=
    if h : i = u then
      certOrIntroLeft _ _ rfl rfl hsAB
        (certCast (by dsimp [sAB]; rw [h]) (lit1E (φ := .neq (.var 1) (numeral j)) (s := .var 0) (t := numeral i) rfl hside))
    else
      have hv : i = v := hi.resolve_left h
      certOrIntroRight _ _ rfl rfl hsAB
        (certCast (by dsimp [sAB]; rw [hv]) (lit1E (φ := .neq (.var 1) (numeral j)) (s := .var 0) (t := numeral i) rfl hside))
  let pB : CertRW (.or (.eq (.var 1) (numeral u)) (.eq (.var 1) (numeral v)) :: sAB) :=
    if h : j = u then
      certOrIntroLeft _ _ rfl rfl hsAB
        (certCast (by dsimp [sAB]; rw [h]) (lit0E (s := .var 1) (t := numeral j) (side := .neq (.var 0) (numeral i) :: side) (noShadowSeq_cons_of rfl hside)))
    else
      have hv : j = v := hj.resolve_left h
      certOrIntroRight _ _ rfl rfl hsAB
        (certCast (by dsimp [sAB]; rw [hv]) (lit0E (s := .var 1) (t := numeral j) (side := .neq (.var 0) (numeral i) :: side) (noShadowSeq_cons_of rfl hside)))
  certAndIntro rfl rfl hsAB pA pB

private def provePairE (i j : Nat) {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.and (.eq (.var 0) (numeral i)) (.eq (.var 1) (numeral j)) ::
            .neq (.var 1) (numeral j) :: .neq (.var 0) (numeral i) :: side) :=
  let sAB := NNFForm.neq (.var 1) (numeral j) :: NNFForm.neq (.var 0) (numeral i) :: side
  have hsAB : noShadowSeq sAB := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside)
  certAndIntro rfl rfl hsAB
    (lit1E (φ := .neq (.var 1) (numeral j)) rfl hside)
    (lit0E (noShadowSeq_cons_of rfl hside))

private def diagTailE : NNFForm :=
  .or (hitsEdgeE 0 1 (.var 0) (.var 1))
    (.or (hitsEdgeE 1 2 (.var 0) (.var 1))
      (.or (hitsEdgeE 2 3 (.var 0) (.var 1))
        (.or (hitsEdgeE 3 0 (.var 0) (.var 1))
          (isDiag4E (.var 0) (.var 1)))))

private def closeCaseIJ (i j : Nat) (hi : i < 4) (hj : j < 4) :
    CertRW (diagTailE :: .neq (.var 1) (numeral j) :: .neq (.var 0) (numeral i) :: ringCtx) :=
  let sAB := NNFForm.neq (.var 1) (numeral j) :: NNFForm.neq (.var 0) (numeral i) :: ringCtx
  have hsAB : noShadowSeq sAB := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
  let e01 := hitsEdgeE 0 1 (.var 0) (.var 1)
  let e12 := hitsEdgeE 1 2 (.var 0) (.var 1)
  let e23 := hitsEdgeE 2 3 (.var 0) (.var 1)
  let e30 := hitsEdgeE 3 0 (.var 0) (.var 1)
  let dg := isDiag4E (.var 0) (.var 1)
  if h01 : (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then
    certOrIntroLeft e01 (.or e12 (.or e23 (.or e30 dg))) rfl rfl hsAB
      (proveHitEdgeE 0 1 i j h01.1 h01.2 noShadowSeq_ringCtx)
  else if h12 : (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then
    certOrIntroRight e01 (.or e12 (.or e23 (.or e30 dg))) rfl rfl hsAB
      (certOrIntroLeft e12 (.or e23 (.or e30 dg)) rfl rfl hsAB
        (proveHitEdgeE 1 2 i j h12.1 h12.2 noShadowSeq_ringCtx))
  else if h23 : (i = 2 ∨ i = 3) ∧ (j = 2 ∨ j = 3) then
    certOrIntroRight e01 (.or e12 (.or e23 (.or e30 dg))) rfl rfl hsAB
      (certOrIntroRight e12 (.or e23 (.or e30 dg)) rfl rfl hsAB
        (certOrIntroLeft e23 (.or e30 dg) rfl rfl hsAB
          (proveHitEdgeE 2 3 i j h23.1 h23.2 noShadowSeq_ringCtx)))
  else if h30 : (i = 3 ∨ i = 0) ∧ (j = 3 ∨ j = 0) then
    certOrIntroRight e01 (.or e12 (.or e23 (.or e30 dg))) rfl rfl hsAB
      (certOrIntroRight e12 (.or e23 (.or e30 dg)) rfl rfl hsAB
        (certOrIntroRight e23 (.or e30 dg) rfl rfl hsAB
          (certOrIntroLeft e30 dg rfl rfl hsAB
            (proveHitEdgeE 3 0 i j h30.1 h30.2 noShadowSeq_ringCtx))))
  else
    let pDg : CertRW (dg :: sAB) :=
      if h02 : i = 0 ∧ j = 2 then
        certOrIntroLeft _ _ rfl rfl hsAB
          (certCast (by dsimp [sAB]; rw [h02.1, h02.2]) (provePairE i j noShadowSeq_ringCtx))
      else if h20 : i = 2 ∧ j = 0 then
        certOrIntroRight _ _ rfl rfl hsAB
          (certOrIntroLeft _ _ rfl rfl hsAB
            (certCast (by dsimp [sAB]; rw [h20.1, h20.2]) (provePairE i j noShadowSeq_ringCtx)))
      else if h13 : i = 1 ∧ j = 3 then
        certOrIntroRight _ _ rfl rfl hsAB
          (certOrIntroRight _ _ rfl rfl hsAB
            (certOrIntroLeft _ _ rfl rfl hsAB
              (certCast (by dsimp [sAB]; rw [h13.1, h13.2]) (provePairE i j noShadowSeq_ringCtx))))
      else
        have h31 : i = 3 ∧ j = 1 := by omega
        certOrIntroRight _ _ rfl rfl hsAB
          (certOrIntroRight _ _ rfl rfl hsAB
            (certOrIntroRight _ _ rfl rfl hsAB
              (certCast (by dsimp [sAB]; rw [h31.1, h31.2]) (provePairE i j noShadowSeq_ringCtx))))
    certOrIntroRight e01 (.or e12 (.or e23 (.or e30 dg))) rfl rfl hsAB
      (certOrIntroRight e12 (.or e23 (.or e30 dg)) rfl rfl hsAB
        (certOrIntroRight e23 (.or e30 dg) rfl rfl hsAB
          (certOrIntroRight e30 dg rfl rfl hsAB pDg)))

def certE8BareSquareDiagTableInRing : CertRW (e8BareSquareDiagTableForm :: ringCtx) :=
  let swapHead (i j : Nat) (hi : i < 4) (hj : j < 4) :
      CertRW (.neq (.var 1) (numeral j) :: diagTailE :: .neq (.var 0) (numeral i) :: ringCtx) :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))
      (closeCaseIJ i j hi hj)
  let closeI (i : Nat) (hi : i < 4) :
      CertRW (.neq (.var 0) (numeral i) :: .or (notIn4E (.var 1)) diagTailE :: ringCtx) :=
    let sI := diagTailE :: NNFForm.neq (.var 0) (numeral i) :: ringCtx
    have hsI : noShadowSeq sI := noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)
    let pNot4B : CertRW (notIn4E (.var 1) :: sI) :=
      certAndIntro rfl rfl hsI (swapHead i 0 hi (by decide))
        (certAndIntro rfl rfl hsI (swapHead i 1 hi (by decide))
          (certAndIntro rfl rfl hsI (swapHead i 2 hi (by decide))
            (swapHead i 3 hi (by decide))))
    let pOrB : CertRW (.or (notIn4E (.var 1)) diagTailE :: .neq (.var 0) (numeral i) :: ringCtx) :=
      packOr2E rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pNot4B
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pOrB
  let sTop := NNFForm.or (notIn4E (.var 1)) diagTailE :: ringCtx
  have hsTop : noShadowSeq sTop := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let pNot4A : CertRW (notIn4E (.var 0) :: sTop) :=
    certAndIntro rfl rfl hsTop (closeI 0 (by decide))
      (certAndIntro rfl rfl hsTop (closeI 1 (by decide))
        (certAndIntro rfl rfl hsTop (closeI 2 (by decide))
          (closeI 3 (by decide))))
  rWrapAllVars [0, 1] _ (by decide) rfl (packOr2E rfl rfl noShadowSeq_ringCtx pNot4A)

/-- **Law 3 (`Tree3E8BareSquareSelection.lean:26–29`, `3 * (1/6) = 1/2` cleared by `6`):**
    `∀ t, ((6 * t + 1) + 1) + 1 = 6 * t + 3`. -/
def e8PentagonHalfTurnForm : NNFForm :=
  wrapAllVars [0]
    (.eq (.add (.add (.add (.mul (binTerm 6) (.var 0)) (binTerm 1)) (binTerm 1)) (binTerm 1))
         (.add (.mul (binTerm 6) (.var 0)) (binTerm 3)))

def certE8PentagonHalfTurnInRing : CertRW (e8PentagonHalfTurnForm :: ringCtx) :=
  let t := Term.var 0
  let c1 := binTerm 1
  let c2 := binTerm 2
  let c3 := binTerm 3
  let c6 := binTerm 6
  let m6 := Term.mul c6 t
  let concl := NNFForm.eq (.add (.add (.add m6 c1) c1) c1) (.add m6 c3)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr0 : HasRing s0 := hasRing_cons hasRing_self
  have h1 : maxVarTerm c1 < 20 := by rw [maxVarTerm_binTerm]; decide
  have h2 : maxVarTerm c2 < 20 := by rw [maxVarTerm_binTerm]; decide
  have hm6 : maxVarTerm m6 < 20 := by simp [m6, c6, t, maxVarTerm, maxVarTerm_binTerm]
  let hStep1 : CertRW (.eq (.add (.add m6 c1) c1) (.add m6 c2) :: s0) :=
    rTrans hs0 (rAddAssoc hs0 hr0 m6 c1 c1 hm6 h1)
      (rAddCongR hs0 m6 (certBinAdd hs0 hr0 1 1))
  let hEq : CertRW (.eq (.add (.add (.add m6 c1) c1) c1) (.add m6 c3) :: s0) :=
    rTrans hs0 (rAddCongL hs0 c1 hStep1)
      (rTrans hs0 (rAddAssoc hs0 hr0 m6 c2 c1 hm6 h2)
        (rAddCongR hs0 m6 (certBinAdd hs0 hr0 2 1)))
  let pBody : CertRW s0 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact ht) hs0 hEq
  rWrapAllVars [0] _ (by decide) rfl pBody

/-- **Law 4 (`Tree3E8BareSquareSelection.lean:46–54`, pentagon isolation forces 4-cycle):**
    `∀ L, (L = 4 ∨ L = 5) → L ≠ 5 → L = 4`. -/
def e8CycleLengthDichotomyForm : NNFForm :=
  wrapAllVars [0]
    (.or (.and (.neq (.var 0) (binTerm 4)) (.neq (.var 0) (binTerm 5)))
      (.or (.eq (.var 0) (binTerm 5))
        (.eq (.var 0) (binTerm 4))))

def certE8CycleLengthDichotomyInRing : CertRW (e8CycleLengthDichotomyForm :: ringCtx) :=
  let L := Term.var 0
  let c4 := binTerm 4
  let c5 := binTerm 5
  let tail := NNFForm.or (.eq L c5) (.eq L c4)
  let s0 := tail :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let p4 : CertRW (.neq L c4 :: s0) :=
    let pOr : CertRW (tail :: .neq L c4 :: ringCtx) :=
      certOrIntroRight _ _ rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) (lit0E noShadowSeq_ringCtx)
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl hs0) pOr
  let p5 : CertRW (.neq L c5 :: s0) :=
    let pOr : CertRW (tail :: .neq L c5 :: ringCtx) :=
      certOrIntroLeft _ _ rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) (lit0E noShadowSeq_ringCtx)
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl hs0) pOr
  let pAnd : CertRW (.and (.neq L c4) (.neq L c5) :: s0) := certAndIntro rfl rfl hs0 p4 p5
  rWrapAllVars [0] _ (by decide) rfl (packOr2E rfl rfl noShadowSeq_ringCtx pAnd)

/-- **Law 5 (`Tree3E11PureSideStrips.lean:23–28`, `window_prop` outer radius-squared law):**
    `∀ r, 1 < r → 1 < r * r`. -/
def e11PureSideOuterSqForm : NNFForm :=
  wrapAllVars [0]
    (.or (notLtFormW 13 (binTerm 1) (.var 0))
      (ltFormW 15 (binTerm 1) (.mul (.var 0) (.var 0))))

def certE11PureSideOuterSqInRing : CertRW (e11PureSideOuterSqForm :: ringCtx) :=
  let r := Term.var 0
  let c1 := binTerm 1
  let concl := ltFormW 15 c1 (.mul r r)
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add c1 (.succ (.var 13))) r :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  have h1 : maxVarTerm c1 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hR : CertRW (.eq (.add c1 (.succ (.var 13))) r :: s1) := lit0E hs0
  -- `(1 + S(v13)) * r = 1 * r + S(v13) * r = r + S(v13) * r = (1 + S(v13)) + S(v13) * r = 1 + S(v13 + S(v13)*r)`
  let w := Term.add (.var 13) (.mul (.succ (.var 13)) r)
  let hEq : CertRW (.eq (.add c1 (.succ w)) (.mul r r) :: s1) :=
    rTrans hs1 (rAddCongR hs1 c1 (rSymm hs1 (rAddSuccL hs1 hr1 (.var 13) (.mul (.succ (.var 13)) r) (by decide))))
      (rTrans hs1 (rSymm hs1 (rAddAssoc hs1 hr1 c1 (.succ (.var 13)) (.mul (.succ (.var 13)) r) h1 (by decide)))
        (rTrans hs1 (rAddCongL hs1 (.mul (.succ (.var 13)) r) hR)
          (rTrans hs1 (rAddCongL hs1 (.mul (.succ (.var 13)) r) (rSymm hs1 (rMulOneL hs1 hr1 r)))
            (rTrans hs1 (rSymm hs1 (rMulRDist hs1 hr1 c1 (.succ (.var 13)) r h1 (by decide) (by decide)))
              (rMulCongL hs1 r hR)))))
  let pEx : CertRW (concl :: s1) :=
    mkExNum 15 (.eq (.add c1 (.succ (.var 15))) (.mul r r)) w
      (by simp [freeForTermNNF]) rfl hs1 (certCast rfl hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  pack1AllImpliesE [0] (by decide) (.add c1 (.succ (.var 13))) r concl rfl rfl
    (by simp [concl, c1, r, freeVarsNNF, termVars, termVars_binTerm]) pBody

/-! ## Part 2: `D4FiniteLevelObstruction` & `D4NativeNoPathFromBank` Laws (`ringCtx`) -/

/-- **Law 6 (`Tree3D4FiniteLevelObstruction.lean:9–17`, `divides` transitivity):**
    `∀ a b c p q, b = a * p → c = b * q → c = a * (p * q)`. -/
def d4MeshDivTransForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (.neq (.var 1) (.mul (.var 0) (.var 3)))
      (.or (.neq (.var 2) (.mul (.var 1) (.var 4)))
        (.eq (.var 2) (.mul (.var 0) (.mul (.var 3) (.var 4))))))

def certD4MeshDivTransInRing : CertRW (d4MeshDivTransForm :: ringCtx) :=
  let a := Term.var 0
  let b := Term.var 1
  let c := Term.var 2
  let p := Term.var 3
  let q := Term.var 4
  let concl := NNFForm.eq c (.mul a (.mul p q))
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq b (.mul a p) :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := .neq c (.mul b q) :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing s2 := hasRing_cons (hasRing_cons (hasRing_cons hasRing_self))
  let h1 : CertRW (.eq b (.mul a p) :: s2) := lit1E rfl hs0
  let h2 : CertRW (.eq c (.mul b q) :: s2) := lit0E hs1
  let hEq : CertRW (.eq c (.mul a (.mul p q)) :: s2) :=
    rTrans hs2 h2
      (rTrans hs2 (rMulCongL hs2 q h1)
        (rMulAssoc hs2 hr2 a p q (by decide) (by decide)))
  let pBody : CertRW s2 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact ht) hs2 hEq
  pack2EqImpliesE [0, 1, 2, 3, 4] (by decide) b (.mul a p) c (.mul b q) concl rfl rfl pBody

/-- **Law 7 (`Tree3D4FiniteLevelObstruction.lean:10`, mesh refinement factor strictly positive):**
    `∀ i X, 0 < (i + 1) * (2 + X)`. -/
def d4MeshPosStepForm : NNFForm :=
  wrapAllVars [0, 1]
    (ltFormW 15 .zero (.mul (.add (.var 0) (binTerm 1)) (.add (binTerm 2) (.var 1))))

def certD4MeshPosStepInRing : CertRW (d4MeshPosStepForm :: ringCtx) :=
  let i := Term.var 0
  let X := Term.var 1
  let c1 := binTerm 1
  let c2 := binTerm 2
  let prod := Term.mul (.add i c1) (.add c2 X)
  let concl := ltFormW 15 .zero prod
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr0 : HasRing s0 := hasRing_cons hasRing_self
  have h1 : maxVarTerm c1 < 20 := by rw [maxVarTerm_binTerm]; decide
  -- `(i + 1) * (2 + X) = i * (2 + X) + (2 + X) = (i * (2 + X) + X) + 2 = S(i * (2 + X) + (X + 1))`
  let w := Term.add (.mul i (.add c2 X)) (.add c1 X)
  let h2Succ : CertRW (.eq (.succ (.add c1 X)) (.add c2 X) :: s0) :=
    rTrans hs0 (rSymm hs0 (rAddSuccL hs0 hr0 c1 X h1))
      (rAddCongL hs0 X (certBinSucc hs0 hr0 1))
  let hEq : CertRW (.eq (.add .zero (.succ w)) prod :: s0) :=
    rTrans hs0 (rAddZeroL hs0 hr0 (.succ w))
      (rTrans hs0 (rSymm hs0 (rAddSuccR hs0 (.mul i (.add c2 X)) (.add c1 X)))
        (rTrans hs0 (rAddCongR hs0 (.mul i (.add c2 X)) h2Succ)
          (rTrans hs0 (rAddCongR hs0 (.mul i (.add c2 X)) (rSymm hs0 (rMulOneL hs0 hr0 (.add c2 X))))
            (rSymm hs0 (rMulRDist hs0 hr0 i c1 (.add c2 X) (by decide) h1
              (by simp [c2, X, maxVarTerm, maxVarTerm_binTerm]))))))
  let pEx : CertRW (concl :: s0) :=
    mkExNum 15 (.eq (.add .zero (.succ (.var 15))) prod) w
      (by simp [freeForTermNNF]) rfl hs0 (certCast rfl hEq)
  let pBody : CertRW s0 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_self
      · exact ht) hs0 pEx
  rWrapAllVars [0, 1] _ (by decide) rfl pBody

/-- **Law 8 (`Tree3D4FiniteLevelObstruction.lean:36–43`, `finite_obstruction` horizon):**
    `∀ k N0 N, 1 ≤ k → N0 = k + 1 → N0 ≤ N → 2 ≤ N`. -/
def d4FiniteObstructionHorizonForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (notLeFormW 13 (binTerm 1) (.var 0))
      (.or (.neq (.var 1) (.add (.var 0) (binTerm 1)))
        (.or (notLeFormW 14 (.var 1) (.var 2))
          (leFormW 15 (binTerm 2) (.var 2)))))

def certD4FiniteObstructionHorizonInRing : CertRW (d4FiniteObstructionHorizonForm :: ringCtx) :=
  let k := Term.var 0
  let N0 := Term.var 1
  let N := Term.var 2
  let c1 := binTerm 1
  let c2 := binTerm 2
  let f1 := NNFForm.neq (.add c1 (.var 13)) k
  let f2 := NNFForm.neq N0 (.add k c1)
  let f3 := NNFForm.neq (.add N0 (.var 14)) N
  let concl := leFormW 15 c2 N
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := f1 :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  let s2 := f2 :: s1
  have hs2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hs1
  let s3 := f3 :: s2
  have hs3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing s3 := hasRing_cons (hasRing_cons (hasRing_cons (hasRing_cons hasRing_self)))
  have h1 : maxVarTerm c1 < 20 := by rw [maxVarTerm_binTerm]; decide
  let hk : CertRW (.eq (.add c1 (.var 13)) k :: s3) := lit2E rfl rfl hs0
  let hN0 : CertRW (.eq N0 (.add k c1) :: s3) := lit1E rfl hs1
  let hN : CertRW (.eq (.add N0 (.var 14)) N :: s3) := lit0E hs2
  -- `2 + (v13 + v14) = ((1 + 1) + v13) + v14 = ((1 + v13) + 1) + v14 = (k + 1) + v14 = N0 + v14 = N`
  let w := Term.add (.var 13) (.var 14)
  let h2v : CertRW (.eq (.add c2 (.var 13)) (.add k c1) :: s3) :=
    rTrans hs3 (rAddCongL hs3 (.var 13) (rSymm hs3 (certBinAdd hs3 hr3 1 1)))
      (rTrans hs3 (rAddAssoc hs3 hr3 c1 c1 (.var 13) h1 h1)
        (rTrans hs3 (rAddCongR hs3 c1 (rAddComm hs3 hr3 c1 (.var 13) h1))
          (rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 c1 (.var 13) c1 h1 (by decide)))
            (rAddCongL hs3 c1 hk))))
  let hEq : CertRW (.eq (.add c2 w) N :: s3) :=
    rTrans hs3 (rSymm hs3 (rAddAssoc hs3 hr3 c2 (.var 13) (.var 14) (by rw [maxVarTerm_binTerm]; decide) (by decide)))
      (rTrans hs3 (rAddCongL hs3 (.var 14) (rTrans hs3 h2v (rSymm hs3 hN0))) hN)
  let pEx : CertRW (concl :: s3) :=
    mkExNum 15 (.eq (.add c2 (.var 15)) N) w
      (by simp [freeForTermNNF]) rfl hs3 (certCast rfl hEq)
  let pBody : CertRW s3 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact ht) hs3 pEx
  have h14_s2 : ∀ q ∈ s2, 14 ∉ freeVarsNNF q := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq1
    · simp [f2, c1, k, N0, freeVarsNNF, termVars, termVars_binTerm]
    · rcases List.mem_cons.mp hq1 with rfl | hq2
      · simp [f1, c1, k, freeVarsNNF, termVars, termVars_binTerm]
      · rcases List.mem_cons.mp hq2 with rfl | ht
        · simp [concl, c2, N, freeVarsNNF, termVars, termVars_binTerm]
        · exact ringCtx_freeVars_nil q ht 14
  let pAll14 : CertRW (.all 14 f3 :: s2) :=
    mkAllNum 14 f3 14 (freeForTermNNF_self 14 _) h14_s2
      (by simp [freeVarsNNF]) rfl hs2 (certCast (by rw [substNNF_self]) pBody)
  let g3 := NNFForm.or (.all 14 f3) concl
  let pG3 : CertRW (f2 :: g3 :: f1 :: ringCtx) :=
    let pOr : CertRW (g3 :: f2 :: f1 :: ringCtx) :=
      packOr2E rfl rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx))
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
          (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)))) pAll14)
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
      packOr2E rfl rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx) pG3
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rcases List.mem_cons.mp ht with rfl | ht2
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht2))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl noShadowSeq_ringCtx)) pOr
  pack1AllImpliesE [0, 1, 2] (by decide) (.add c1 (.var 13)) k g2 rfl rfl
    (by simp [g2, g3, f2, f3, concl, c1, c2, k, N0, N, freeVarsNNF, termVars, termVars_binTerm]) pG2

/-- **Law 9 (`Tree3D4FiniteLevelObstruction.lean:69–73` & `D4NativeNoPathFromBank:22–25`):**
    `∀ H J, H + 1 ≤ J → H ≤ J`. -/
def d4ModulusPrefixStepForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLeFormW 13 (.add (.var 0) (binTerm 1)) (.var 1))
      (leFormW 15 (.var 0) (.var 1)))

def certD4ModulusPrefixStepInRing : CertRW (d4ModulusPrefixStepForm :: ringCtx) :=
  let H := Term.var 0
  let J := Term.var 1
  let c1 := binTerm 1
  let concl := leFormW 15 H J
  let s0 := concl :: ringCtx
  have hs0 : noShadowSeq s0 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  let s1 := .neq (.add (.add H c1) (.var 13)) J :: s0
  have hs1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hs0
  have hr1 : HasRing s1 := hasRing_cons (hasRing_cons hasRing_self)
  let h1 : CertRW (.eq (.add (.add H c1) (.var 13)) J :: s1) := lit0E hs0
  let w := Term.add c1 (.var 13)
  let hEq : CertRW (.eq (.add H w) J :: s1) :=
    rTrans hs1 (rSymm hs1 (rAddAssoc hs1 hr1 H c1 (.var 13) (by decide) (by rw [maxVarTerm_binTerm]; decide))) h1
  let pEx : CertRW (concl :: s1) :=
    mkExNum 15 (.eq (.add H (.var 15)) J) w
      (by simp [freeForTermNNF]) rfl hs1 (certCast rfl hEq)
  let pBody : CertRW s1 :=
    certWk (fun f hf => by
      rcases List.mem_cons.mp hf with rfl | ht
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact ht) hs1 pEx
  pack1AllImpliesE [0, 1] (by decide) (.add (.add H c1) (.var 13)) J concl rfl rfl
    (by simp [concl, H, J, freeVarsNNF, termVars]) pBody

/-! ## Part 3: Conjoined Master Certificate (`certE8BareSquareAndPureSideFull`),
    Algebraic `rwLen` Bound, Soundness & Direct `Nat` Extraction -/

def e8BareSquareAndPureSideFullForm : NNFForm :=
  .and e8OutsiderSumUniqueForm
    (.and e8BareSquareDiagTableForm
      (.and e8PentagonHalfTurnForm
        (.and e8CycleLengthDichotomyForm
          (.and e11PureSideOuterSqForm
            (.and d4MeshDivTransForm
              (.and d4MeshPosStepForm
                (.and d4FiniteObstructionHorizonForm
                  d4ModulusPrefixStepForm)))))))

theorem e8BareSquareAndPureSideFullForm_noShadowing :
    noShadowingNNF [] [] e8BareSquareAndPureSideFullForm = true := by
  decide

def certE8BareSquareAndPureSideFullInRing :
    CertRW (e8BareSquareAndPureSideFullForm :: ringCtx) :=
  let h1 : noShadowingNNF [] [] e8OutsiderSumUniqueForm = true := by decide
  let h2 : noShadowingNNF [] [] e8BareSquareDiagTableForm = true := by decide
  let h3 : noShadowingNNF [] [] e8PentagonHalfTurnForm = true := by decide
  let h4 : noShadowingNNF [] [] e8CycleLengthDichotomyForm = true := by decide
  let h5 : noShadowingNNF [] [] e11PureSideOuterSqForm = true := by decide
  let h6 : noShadowingNNF [] [] d4MeshDivTransForm = true := by decide
  let h7 : noShadowingNNF [] [] d4MeshPosStepForm = true := by decide
  let h8 : noShadowingNNF [] [] d4FiniteObstructionHorizonForm = true := by decide
  let h9 : noShadowingNNF [] [] d4ModulusPrefixStepForm = true := by decide
  let p89 := certAndIntro h8 h9 noShadowSeq_ringCtx
    certD4FiniteObstructionHorizonInRing certD4ModulusPrefixStepInRing
  let p79 := certAndIntro h7 (by simp [noShadowingNNF, h8, h9]) noShadowSeq_ringCtx
    certD4MeshPosStepInRing p89
  let p69 := certAndIntro h6 (by simp [noShadowingNNF, h7, h8, h9]) noShadowSeq_ringCtx
    certD4MeshDivTransInRing p79
  let p59 := certAndIntro h5 (by simp [noShadowingNNF, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certE11PureSideOuterSqInRing p69
  let p49 := certAndIntro h4 (by simp [noShadowingNNF, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certE8CycleLengthDichotomyInRing p59
  let p39 := certAndIntro h3 (by simp [noShadowingNNF, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certE8PentagonHalfTurnInRing p49
  let p29 := certAndIntro h2 (by simp [noShadowingNNF, h3, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certE8BareSquareDiagTableInRing p39
  certAndIntro h1 (by simp [noShadowingNNF, h2, h3, h4, h5, h6, h7, h8, h9]) noShadowSeq_ringCtx
    certE8OutsiderSumUniqueInRing p29

/-- **Master Closed `CertRW` Certificate** combining all 9 E8 bare-square, E11 pure-side,
    and D4 finite-level obstruction laws, discharging `ringCtx` ONCE. -/
def certE8BareSquareAndPureSideFull :
    CertRW [e8BareSquareAndPureSideFullForm] :=
  certDischargeRingCtx e8BareSquareAndPureSideFullForm_noShadowing
    certE8BareSquareAndPureSideFullInRing

theorem certE8BareSquareAndPureSideFull_checkDomain :
    checkDomain certE8BareSquareAndPureSideFull.1 :=
  certE8BareSquareAndPureSideFull.2

private theorem foldl_add_shift_e : ∀ (xs : List Nat) (acc : Nat),
    xs.foldl (· + ·) acc = acc + xs.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_e xs (acc + x), foldl_add_shift_e xs x]; omega

private theorem seqWidth_cons_le_e (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_e]; omega

private theorem nnfLen_and_e (a b : NNFForm) : nnfLen (.and a b) = 1 + nnfLen a + nnfLen b := rfl

private theorem nnfLen_and_right_e (a b : NNFForm) : nnfLen b ≤ nnfLen (.and a b) := by
  rw [nnfLen_and_e]; omega

private theorem certAndIntro_ring_step_e {a b : NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (pa : CertRW (a :: ringCtx)) (pb : CertRW (b :: ringCtx))
    {M : Nat} (hM : rwLen pb.1 ≤ M)
    (hF : nnfLen (.and a b) < 14000) (hW : seqWidth ringCtx < 5000) :
    rwLen (certAndIntro ha hb noShadowSeq_ringCtx pa pb).1 ≤ rwLen pa.1 + M + 40000 := by
  rw [certAndIntro_rwLen]
  have hsw := seqWidth_cons_le_e (.and a b) ringCtx
  omega

private theorem combine9_rwLen_e {d r s1 s2 s3 s4 s5 s6 s7 s8 s9 f : Nat}
    (hDis : d < r + 22 * f + 2 ^ 23)
    (hIn : r ≤ s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + s9 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000)
    (hf : f < 14000) :
    d < s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + 2 ^ 24 := by
  omega

theorem certE8BareSquareAndPureSideFull_rwLen_decomp :
    rwLen certE8BareSquareAndPureSideFull.1 <
      rwLen certE8OutsiderSumUniqueInRing.1 +
      rwLen certE8BareSquareDiagTableInRing.1 +
      rwLen certE8PentagonHalfTurnInRing.1 +
      rwLen certE8CycleLengthDichotomyInRing.1 +
      rwLen certE11PureSideOuterSqInRing.1 +
      rwLen certD4MeshDivTransInRing.1 +
      rwLen certD4MeshPosStepInRing.1 +
      rwLen certD4FiniteObstructionHorizonInRing.1 +
      rwLen certD4ModulusPrefixStepInRing.1 + 2 ^ 24 := by
  have hW : seqWidth ringCtx < 5000 := by decide
  have hf1 : nnfLen e8OutsiderSumUniqueForm < 500 := by decide
  have hf2 : nnfLen e8BareSquareDiagTableForm < 2000 := by decide
  have hf3 : nnfLen e8PentagonHalfTurnForm < 500 := by decide
  have hf4 : nnfLen e8CycleLengthDichotomyForm < 500 := by decide
  have hf5 : nnfLen e11PureSideOuterSqForm < 500 := by decide
  have hf6 : nnfLen d4MeshDivTransForm < 500 := by decide
  have hf7 : nnfLen d4MeshPosStepForm < 500 := by decide
  have hf8 : nnfLen d4FiniteObstructionHorizonForm < 500 := by decide
  have hf9 : nnfLen d4ModulusPrefixStepForm < 500 := by decide
  have hF0 : nnfLen e8BareSquareAndPureSideFullForm < 14000 := by
    simp only [e8BareSquareAndPureSideFullForm, nnfLen_and_e]; omega
  have hF1 := Nat.lt_of_le_of_lt (nnfLen_and_right_e _ _) hF0
  have hF2 := Nat.lt_of_le_of_lt (nnfLen_and_right_e _ _) hF1
  have hF3 := Nat.lt_of_le_of_lt (nnfLen_and_right_e _ _) hF2
  have hF4 := Nat.lt_of_le_of_lt (nnfLen_and_right_e _ _) hF3
  have hF5 := Nat.lt_of_le_of_lt (nnfLen_and_right_e _ _) hF4
  have hF6 := Nat.lt_of_le_of_lt (nnfLen_and_right_e _ _) hF5
  have hF7 := Nat.lt_of_le_of_lt (nnfLen_and_right_e _ _) hF6
  have hIn : rwLen certE8BareSquareAndPureSideFullInRing.1 ≤
      rwLen certE8OutsiderSumUniqueInRing.1 +
      (rwLen certE8BareSquareDiagTableInRing.1 +
       (rwLen certE8PentagonHalfTurnInRing.1 +
        (rwLen certE8CycleLengthDichotomyInRing.1 +
         (rwLen certE11PureSideOuterSqInRing.1 +
          (rwLen certD4MeshDivTransInRing.1 +
           (rwLen certD4MeshPosStepInRing.1 +
            (rwLen certD4FiniteObstructionHorizonInRing.1 +
             rwLen certD4ModulusPrefixStepInRing.1 + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000) + 40000 := by
    unfold certE8BareSquareAndPureSideFullInRing; dsimp only
    exact certAndIntro_ring_step_e _ _ certE8OutsiderSumUniqueInRing _
      (certAndIntro_ring_step_e _ _ certE8BareSquareDiagTableInRing _
        (certAndIntro_ring_step_e _ _ certE8PentagonHalfTurnInRing _
          (certAndIntro_ring_step_e _ _ certE8CycleLengthDichotomyInRing _
            (certAndIntro_ring_step_e _ _ certE11PureSideOuterSqInRing _
              (certAndIntro_ring_step_e _ _ certD4MeshDivTransInRing _
                (certAndIntro_ring_step_e _ _ certD4MeshPosStepInRing _
                  (certAndIntro_ring_step_e _ _ certD4FiniteObstructionHorizonInRing certD4ModulusPrefixStepInRing
                    (Nat.le_refl _) hF7 hW)
                  hF6 hW) hF5 hW) hF4 hW) hF3 hW) hF2 hW) hF1 hW) hF0 hW
  exact combine9_rwLen_e
    (certDischargeRingCtx_rwLen_le e8BareSquareAndPureSideFullForm_noShadowing
      certE8BareSquareAndPureSideFullInRing)
    hIn hF0

theorem certE8BareSquareAndPureSideFull_sound (env : Env) :
    holdsNNF env e8BareSquareAndPureSideFullForm := by
  have h := rwProof_sound_sequent certE8BareSquareAndPureSideFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_ite_e (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- Direct extraction of all 9 standard `Nat` E8 bare-square, E11 pure-side, and
    D4 finite-level obstruction theorems from `certE8BareSquareAndPureSideFull`. -/
theorem certE8BareSquareAndPureSideFull_extract_nat (env : Env) :
    (∀ s a b : Nat, s + a = 10 → s + b = 10 → a = b) ∧
    (∀ a b : Nat,
      (a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) → (b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3) →
      ((a ≠ 0 ∧ a ≠ 1) ∨ (b ≠ 0 ∧ b ≠ 1)) →
      ((a ≠ 1 ∧ a ≠ 2) ∨ (b ≠ 1 ∧ b ≠ 2)) →
      ((a ≠ 2 ∧ a ≠ 3) ∨ (b ≠ 2 ∧ b ≠ 3)) →
      ((a ≠ 3 ∧ a ≠ 0) ∨ (b ≠ 3 ∧ b ≠ 0)) →
      (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) ∧
    (∀ t : Nat, ((6 * t + 1) + 1) + 1 = 6 * t + 3) ∧
    (∀ L : Nat, (L = 4 ∨ L = 5) → L ≠ 5 → L = 4) ∧
    (∀ r : Nat, 1 < r → 1 < r * r) ∧
    (∀ a b c p q : Nat, b = a * p → c = b * q → c = a * (p * q)) ∧
    (∀ i X : Nat, 0 < (i + 1) * (2 + X)) ∧
    (∀ k N0 N : Nat, 1 ≤ k → N0 = k + 1 → N0 ≤ N → 2 ≤ N) ∧
    (∀ H J : Nat, H + 1 ≤ J → H ≤ J) := by
  have h := certE8BareSquareAndPureSideFull_sound env
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s a b h10a h10b
    have h1' := h1 s a b
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_e, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h1'
    rcases h1' with hne1 | hne2 | heq
    · exact False.elim (hne1 h10a)
    · exact False.elim (hne2 h10b)
    · exact heq
  · intro a b ha hb h01 h12 h23 h30
    have h2' := h2 a b
    simp only [wrapAllVars, notIn4E, hitsEdgeE, isDiag4E, numeral, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_e, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h2'
    rcases h2' with ⟨n0, n1, n2, n3⟩ | ⟨n0, n1, n2, n3⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | ⟨e1, e2⟩ | hdg
    · rcases ha with rfl | rfl | rfl | rfl
      · exact False.elim (n0 rfl)
      · exact False.elim (n1 rfl)
      · exact False.elim (n2 rfl)
      · exact False.elim (n3 rfl)
    · rcases hb with rfl | rfl | rfl | rfl
      · exact False.elim (n0 rfl)
      · exact False.elim (n1 rfl)
      · exact False.elim (n2 rfl)
      · exact False.elim (n3 rfl)
    · rcases h01 with ⟨x, y⟩ | ⟨x, y⟩
      · exact e1.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
      · exact e2.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
    · rcases h12 with ⟨x, y⟩ | ⟨x, y⟩
      · exact e1.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
      · exact e2.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
    · rcases h23 with ⟨x, y⟩ | ⟨x, y⟩
      · exact e1.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
      · exact e2.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
    · rcases h30 with ⟨x, y⟩ | ⟨x, y⟩
      · exact e1.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
      · exact e2.elim (fun k => False.elim (x k)) (fun k => False.elim (y k))
    · exact hdg
  · intro t
    have _ := h3 t
    rfl
  · intro L hL hne5
    have h4' := h4 L
    simp only [wrapAllVars, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_e, Nat.reduceBEq, ↓reduceIte] at h4'
    rcases h4' with ⟨n4, n5⟩ | h5 | h4eq
    · exact hL.elim (fun k => False.elim (n4 k)) (fun k => False.elim (n5 k))
    · exact False.elim (hne5 h5)
    · exact h4eq
  · intro r hr
    have h5' := h5 r
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_e, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h5'
    rcases h5' with hno | ⟨w, hw⟩
    · exact False.elim (hno (r - 2) (by omega))
    · exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro a b c p q hb hc
    have h6' := h6 a b c p q
    simp only [wrapAllVars, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_ite_e, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h6'
    rcases h6' with hne1 | hne2 | heq
    · exact False.elim (hne1 hb)
    · exact False.elim (hne2 hc)
    · exact heq
  · intro i X
    have h7' := h7 i X
    simp only [wrapAllVars, ltFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_e, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h7'
    rcases h7' with ⟨w, hw⟩
    exact hw ▸ Nat.lt_add_of_pos_right (Nat.succ_pos w)
  · intro k N0 N hk hN0 hle
    have h8' := h8 k N0 N
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_e, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h8'
    rcases h8' with hno1 | hne | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (k - 1) (Nat.add_sub_of_le hk))
    · exact False.elim (hne hN0)
    · exact False.elim (hno2 (N - N0) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro H J hle
    have h9' := h9 H J
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm, evalTerm_binTerm,
      envUpdateNum, updateNum_eq_ite_e, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h9'
    rcases h9' with hno | ⟨w, hw⟩
    · exact False.elim (hno (J - (H + 1)) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w

/-! ## Part 4: Explicit Conditional Route-2 Plug-In & Honesty Boundary -/

/-- Explicit Protocol B/C honesty boundary for Route 2 (`ACA_0` / `WKL_0` limiting-colouring
    refutation of `Step d w`): while `certE8BareSquareAndPureSideFull` compiles the 9 core
    arithmetic & 4-cycle diagonal forcing laws into one closed `CertRW`, Gate D (full analytic
    bridge from `WKL_0` limiting colouring through `E8BareSquareObstruction.no_path` inside
    `TargetCalculus`) and the global closed `exists_u_I_form` `CertRW` assembly remain
    explicitly open conditional obligations. -/
structure E8BareSquareRoute2OpenBoundary : Type where
  /-- **OPEN (Gate D):** `WKL_0` limiting colouring → `E8BareSquareObstruction.no_path`
      object-calculus compilation inside `TargetCalculus`. -/
  gateDLimitingNoPathBridge : Prop
  /-- **OPEN (global closed target proof):** length-bounded `exists_u_I_form` `CertRW` assembly. -/
  closedExistsUIFormProof : Prop

/-- Conditional end-to-end summary combining the unconditionally kernel-verified 9-law
    `CertRW` certificate `certE8BareSquareAndPureSideFull` (including `E8BareSquareDiagonals.table`
    and `D4FiniteLevelObstruction` divisibility/horizon laws) with the explicit Route-2 open boundary. -/
theorem e8_bare_square_and_pure_side_conditional (env : Env)
    (B : E8BareSquareRoute2OpenBoundary) :
    holdsNNF env e8BareSquareAndPureSideFullForm ∧
    checkDomain certE8BareSquareAndPureSideFull.1 ∧
    noShadowingNNF [] [] e8BareSquareAndPureSideFullForm = true ∧
    (∀ s a b : Nat, s + a = 10 → s + b = 10 → a = b) ∧
    (∀ i X : Nat, 0 < (i + 1) * (2 + X)) ∧
    (B.gateDLimitingNoPathBridge → B.closedExistsUIFormProof →
      B.gateDLimitingNoPathBridge ∧ B.closedExistsUIFormProof) := by
  have hExt := certE8BareSquareAndPureSideFull_extract_nat env
  exact ⟨certE8BareSquareAndPureSideFull_sound env,
         certE8BareSquareAndPureSideFull_checkDomain,
         e8BareSquareAndPureSideFullForm_noShadowing,
         hExt.1, hExt.2.2.2.2.2.2.1,
         fun hG hU => ⟨hG, hU⟩⟩

end ProtocolC.E8BareSquareAndPureSideACA0RW
