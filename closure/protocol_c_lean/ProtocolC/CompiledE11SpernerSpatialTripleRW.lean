/-
  Protocol C — Compiled E11-D4 Finite Sperner Spatial Triple & Mixed Triangle
  in Literal `TargetCalculus.RWProof` (`CertRW`)
  ===========================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.{D4AndE11BudgetInequalitiesRW,
  ReceiptComposition}` ONLY — ZERO Mathlib, ZERO `lake build`, ZERO unproven
  placeholders, ZERO unchecked native evaluators, ZERO custom axioms;
  kernel axioms strictly `⊆ {propext, Classical.choice, Quot.sound}`).

  Standalone target-calculus consumer for upstream transfer commit `b3d7ff44`
  (`Verify original seed rotation cover, finite Sperner triangle and priced source advances`),
  specifically compiling the discrete PA arithmetic and finite combinatorial clearance
  laws backing:
    - `E11D4SpernerSpatialTriple.uniform` (`Tree3E11D4SpernerSpatialTriple.lean`)
    - `E11D4SpernerMixedTriangle.uniform` (`Tree3E11D4SpernerMixedTriangle.lean`)
  and pinning the full 16-module Sperner source-map SHA-256 manifest
  (`cutoff-e11-s2b-sperner-source-map.json`, composite `Tree3E11D4SpernerTripleComposite.lean`).

  Contents:
    1. **Pinned Cryptographic Manifest & Parameters (Section 1):**
       Exact SHA-256 digests of `Tree3E11D4SpernerTripleComposite.lean` and all 16
       verified Sperner Lean source modules from `b3d7ff44`, plus exact integer/dyadic
       parameters (`49 × 49 × 5 = 12,005` probe fields, `12,006` trials, `α = 1/8`,
       `β = 1/64`, denominator floor `1 - 5α = 3/8`, outer unit cover `6145 × 6145 < 2^26`,
       collar factor `1088`, minimum pad `M ≥ 40`, `3` persistent colours per window).
    2. **Literal `checkDomain`-Certified `TargetCalculus.RWProof` (`CertRW`) Suite (Sections 3–4):**
       Ten literal one-sided Tait / Rathjen–Weiermann PA proofs discharged in a single
       shared 11-law PA semiring context (`ringCtx`):
         * **S1 (`SpernerProbeGap`):**
           `∀ low mid hi, low < mid → mid < hi → low < hi`
           (disjoint menu-band strict ordering backing `12,006` bands vs `12,005` probes),
         * **S2 (`SpernerPlan` & `SpernerOriginalBill`):**
           `∀ K eK col mot mu, K * (2 * eK) < mu → K * col ≤ mu → K * mot ≤ mu → K * ((2 * eK + col) + mot) < 4 * mu`
           (scaled collar + crop-shift + unit-cover bill clearance `4 * (2*eps_k + collar + motion) < μ / 64`),
         * **S3 (`SpernerSpatialTriple`):**
           `∀ rMin rK, rMin ≤ rK → rMin * rMin ≤ rK * rK`
           (quadratic minimum-radius square-area reserve `r_min^2 / 2 ≤ (1/8) * (2*r_k)^2`),
         * **S4 (`SpernerTripleRoots.reserves`):**
           `∀ A v, 0 < A → A * v < A * (2 * (v + 1))`
           (Fubini triple-overlap reserve `b * V < a^2` and `c * V < b * a`),
         * **S5 (`SpernerTripleRoots` & `SpernerMesoscopicEdges`):**
           `∀ v e c, 2 * v ≤ c → 8 * e < c → 8 * (v + 3 * e) < 8 * c`
           (3-copy crop-error tail-persistence retention `v + 3 * eps_M < c`),
         * **S6 (`SpernerMesoscopicEdges`):**
           `∀ d r h, 16 * r < d → 8 * h < d → 16 * (r + h) < 4 * d`
           (mesoscopic edge ball containment `dist z q < d/16 ∧ dist h 0 < d/8 → dist (z+h) q < d/4`),
         * **S7 (`SpernerTripleGeometry.sameWindow`):**
           `∀ d h z, 8 * h < d → 4 * z ≤ d → 8 * (h + z) < 3 * d`
           (common mesoscopic window containment `dist h 0 < d/8 ∧ dist z 0 ≤ d/4 → dist ((x+h)+z) x < 3d/8 < d`),
         * **S8 (`SpernerMixedTriangle.fees` fibre budget):**
           `∀ τ B D s, 0 < τ → τ * (4 * ((1 + B) + D)) = s → B * τ + τ * D < s`
           (E3 fibre-volume & margin clearance),
         * **S9 (`SpernerMixedTriangle.fees` E3 error budget):**
           `∀ ep R ee τ, ep * (4 * (1 + R)) ≤ ee * τ → 3 * (ep * R) ≤ ee * τ`
           (3-offset E3 failure budget clearance `3 * (eps_p * R) ≤ eps_e * τ`),
         * **S10 (`b3d7ff44` concrete discrete clearances):**
           `(5 * 1 + 3 = 8) ∧ (4 * ((2 + 4) + 4) < 8 * 8) ∧ ((3 + 1) + 3 * 8 ≤ 5 * 8 + 2)`
           (5-colour threshold floor `1 - 5/8 = 3/8`, bill fraction `40/4096 < 64/4096`,
            and `fitRoom` / `SpernerCropShift` pad clearance `3 + 1 + 24 ≤ 42`).
    3. **Master Conjoined Portfolio Certificate (`certE11SpernerSpatialTripleFull`, Section 5):**
       Single closed `CertRW [e11SpernerSpatialTripleFullForm]` with kernel-verified
       `checkDomain`, `noShadowingNNF [] [] = true`, explicit closed
       `rwLen < 2 ^ 26 < ProtocolC.ReceiptComposition.tower 5` (and `≤ tower 1000`),
       standard-model soundness, and direct extraction of all 10 standard `Nat` theorems.
    4. **Explicit Conditional Downstream Bridge Interface (Section 6 — ZERO OVERCLAIM):**
       Strictly documents and types the 3 remaining open downstream premises NOT closed
       by `b3d7ff44`:
         1. **Fourth-Colour Construction (`fourthColorPairSupply`):**
            `E11D4SpernerMixedTriangle.uniform` supplies `3` distinct persistent colours in
            one common mesoscopic patch; the E5 four-cycle / finite contact transport requires
            `4` distinct labels split into two disjoint colour pairs in prescribed angular bins
            (and `E11D4TerminalDiagonalNull.null` shows the terminal diagonal 4-label pair
            event is null on a single finite word).
         2. **Common-Circle / Fixed-Offset Transfer (`commonCircleFixedOffsetTransfer`):**
            The `3` offsets `off : Fin 3 → Plane` and centre `q` in
            `E11D4SpernerMixedTriangle.uniform` are word-dependent with a finite-scale area
            floor `v` that can deteriorate with `n`; it does not establish E5's all-neighbourhood
            positive linear-area slope at one limiting point, fixed horizontal offsets, or
            prescribed `511/512` angular density on a fixed shrinking bin about one centre.
         3. **Node-451 & Literal Target-Calculus Bridge (`node451TargetCalculusClosure`):**
            `cutoff-e11-s2b-sperner-source-map.json` records semantic Lean kernel declarations
            with no literal Rathjen–Weiermann symbol count. Compiling the upstream Mathlib
            measure-theoretic / compactness derivations (`directionNet`, `E8OuterEndgame.failedPath`,
            `E11D4LocalPairOverlap.three`, `E11D4ConstellationE3.simultaneous`) into a closed
            `TargetCalculus.RWProof` discharging Node 451 / E11-05 under `rwLen ≤ tower 1000`
            remains open.
-/

import ProtocolC.D4AndE11BudgetInequalitiesRW
import ProtocolC.ReceiptComposition

namespace ProtocolC.CompiledE11SpernerSpatialTripleRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PASemiringLawsRW
open ProtocolC.D4AndE11BudgetInequalitiesRW

/-! ## Section 1. Pinned Cryptographic Manifest & Parameters (`b3d7ff44`) -/

/-- Structured SHA-256 entry for one upstream verified Sperner Lean source module. -/
structure SpernerModuleEntry where
  moduleName : String
  sha256     : String
  keyDecls   : List String
  deriving DecidableEq, Repr

/-- Exact pinned receipt manifest for commit `b3d7ff44`
    (`cutoff-e11-s2b-sperner-source-map.json`, `Tree3E11D4SpernerTripleComposite.lean`). -/
structure SpernerSpatialTripleReceiptB3d7ff44 where
  commitShort           : String := "b3d7ff44"
  commitFull            : String := "b3d7ff444dfab0eed3947d11a16ba5e9ad4f4fb2"
  toolchain             : String := "leanprover/lean4:v4.30.0-rc2"
  compositeFile         : String := "Tree3E11D4SpernerTripleComposite.lean"
  compositeLines        : Nat    := 1155
  compositeSha256       : String := "13888ebde13f0b6e4cbbbe0c349d6dbae1052a0222e11081765d29d11ba0523a"
  -- Exact integer & dyadic parameters of the Sperner pipeline
  probeGridSide         : Nat    := 49
  numColors             : Nat    := 5
  probeFields           : Nat    := 12005
  trialCount            : Nat    := 12006
  alphaNum              : Nat    := 1
  alphaDen              : Nat    := 8
  betaDen               : Nat    := 64
  thresholdDenFloorNum  : Nat    := 3
  unitCoverGridSide     : Nat    := 6145
  unitCoverBoxSide      : Nat    := 12
  unitCoverMeshDen      : Nat    := 512
  unitCoverPow2Cap      : Nat    := 26
  collarCoeff           : Nat    := 1088
  collarRadiusPow2      : Nat    := 23
  collisionEpsPow2      : Nat    := 26
  collisionClearPow2    : Nat    := 37
  stageMinPad           : Nat    := 40
  fitRoomBoxMax         : Nat    := 3
  fitRoomShiftPad       : Nat    := 1
  fitRoomExtraPad       : Nat    := 24
  tripleColorCount      : Nat    := 3
  -- All 16 verified Sperner source modules in dependency order
  modules               : List SpernerModuleEntry := [
    ⟨"Tree3E11D4SpernerProbeGap",
     "4ee7df1df8e324d637bd3886830430d35a17d04378e2e42dc7541a5389394514",
     ["E11D4SpernerProbeGap.actual", "E11D4SpernerProbeGap.sparse"]⟩,
    ⟨"Tree3E11D4SpernerCropShift",
     "e93997cefd26d11b0269a8a093dbed776586ccfefe32dbae9eacf1bd1828ca91",
     ["E11D4SpernerCropShift.shift"]⟩,
    ⟨"Tree3E11D4SpernerUnitCover",
     "d76aec42fbaa7754235bb775df2b02aa038eac2980d646b17c6837d8b0ee84e4",
     ["E11D4SpernerUnitCover.covers", "E11D4SpernerUnitCover.area"]⟩,
    ⟨"Tree3E11D4LocalPairOverlap",
     "a3fb4f1000b94f4898b93918e602f0e982af0cf25cffa4dc93c22dbd24847624",
     ["E11D4LocalPairOverlap.three", "E11D4LocalPairOverlap.findShift"]⟩,
    ⟨"Tree3E11D4CycleSourceShift",
     "3e6de3d3f213280fa0ec0b859e6c2bdeba1e7323b90abf468ad30b18dc42d079",
     ["E11D4CycleSourceShift.spatial"]⟩,
    ⟨"Tree3E11D4SpernerFiniteCharge",
     "9905d196ec6a569df65ac4e8335f93c07ef93949773e228b836891e760ae657f",
     ["E11D4SpernerFiniteCharge.point", "E11D4SpernerFiniteCharge.flip"]⟩,
    ⟨"Tree3E11D4SpernerOriginalBill",
     "9c897b0f7f1043e1bea29a6d38606e3a3714fb29b00b362d401e7aa88cbb85c4",
     ["E11D4SpernerOriginalBill.bill"]⟩,
    ⟨"Tree3E11D4SpernerTrial",
     "52c62c6eb4dd4bb38b83ea51e8798254d4f3b602aba2201a5d7ceb87f13248bf",
     ["E11D4SpernerTrial.heavy"]⟩,
    ⟨"Tree3E11D4SpernerPlan",
     "8a4e1cc03ad23378d6c7fd5aa9f16e84625e27bdfba7eea93fa91a237e5bcddf",
     ["E11D4SpernerPlan.directionNet", "E11D4SpernerPlan.existsPlan"]⟩,
    ⟨"Tree3E11D4SpernerSpatialTriple",
     "857851f878b169be62a40e0a99044b28ac8f55f2a0894a7cbc4e92135914bbc7",
     ["E11D4SpernerSpatialTriple.uniform"]⟩,
    ⟨"Tree3E11D4PlacedConstellation",
     "f03b7916c7069d964657ba35fd308521fdc3cbd708ae5fed343e2846a26dfed2",
     ["E11D4PlacedConstellation.joint"]⟩,
    ⟨"Tree3E11D4ConstellationE3",
     "ac2e72df9450342b5a424a713ad5ba9a9902fe3aa1ac963a75e3aa1a89e80179",
     ["E11D4ConstellationE3.simultaneous"]⟩,
    ⟨"Tree3E11D4SpernerTripleRoots",
     "188d3a259ffc96f68152e88fbb1687c538be20fc1e3946827f8c42da8b2bec40",
     ["E11D4SpernerTripleRoots.uniform"]⟩,
    ⟨"Tree3E11D4SpernerTripleGeometry",
     "5e903eb16084f91913ad03c091368ccb28fa1dc3c13ebc4ebf7993d910943f89",
     ["E11D4SpernerTripleGeometry.fitRoom", "E11D4SpernerTripleGeometry.sameWindow"]⟩,
    ⟨"Tree3E11D4SpernerMesoscopicEdges",
     "e342ee31e2d20cf2267667a703bdf03267b87765420d69168f27c70f2d9a710d",
     ["E11D4SpernerMesoscopicEdges.uniform"]⟩,
    ⟨"Tree3E11D4SpernerMixedTriangle",
     "487973e57077e235cc554c93034e369e7fce73bed7383ebabd71af6ed4079c79",
     ["E11D4SpernerMixedTriangle.uniform"]⟩
  ]
  deriving DecidableEq, Repr

def pinnedSpernerReceiptB3d7ff44 : SpernerSpatialTripleReceiptB3d7ff44 := {}

/-- Kernel check that the pinned `b3d7ff44` Sperner manifest has all 16 modules and
    satisfies every discrete parameter consistency identity of the Sperner pipeline. -/
theorem pinned_sperner_receipts_wellFormed :
    pinnedSpernerReceiptB3d7ff44.modules.length = 16 ∧
    pinnedSpernerReceiptB3d7ff44.probeGridSide * pinnedSpernerReceiptB3d7ff44.probeGridSide *
      pinnedSpernerReceiptB3d7ff44.numColors = pinnedSpernerReceiptB3d7ff44.probeFields ∧
    pinnedSpernerReceiptB3d7ff44.probeFields + 1 = pinnedSpernerReceiptB3d7ff44.trialCount ∧
    pinnedSpernerReceiptB3d7ff44.numColors * pinnedSpernerReceiptB3d7ff44.alphaNum +
      pinnedSpernerReceiptB3d7ff44.thresholdDenFloorNum = pinnedSpernerReceiptB3d7ff44.alphaDen ∧
    pinnedSpernerReceiptB3d7ff44.alphaDen * pinnedSpernerReceiptB3d7ff44.alphaDen =
      pinnedSpernerReceiptB3d7ff44.betaDen ∧
    pinnedSpernerReceiptB3d7ff44.unitCoverBoxSide * pinnedSpernerReceiptB3d7ff44.unitCoverMeshDen + 1 =
      pinnedSpernerReceiptB3d7ff44.unitCoverGridSide ∧
    pinnedSpernerReceiptB3d7ff44.unitCoverGridSide * pinnedSpernerReceiptB3d7ff44.unitCoverGridSide <
      2 ^ pinnedSpernerReceiptB3d7ff44.unitCoverPow2Cap ∧
    pinnedSpernerReceiptB3d7ff44.collarCoeff * 4 * 1024 <
      2 ^ pinnedSpernerReceiptB3d7ff44.collarRadiusPow2 ∧
    2 ^ pinnedSpernerReceiptB3d7ff44.collisionEpsPow2 * 1024 <
      2 ^ pinnedSpernerReceiptB3d7ff44.collisionClearPow2 ∧
    pinnedSpernerReceiptB3d7ff44.fitRoomBoxMax + pinnedSpernerReceiptB3d7ff44.fitRoomShiftPad +
      pinnedSpernerReceiptB3d7ff44.fitRoomExtraPad ≤ pinnedSpernerReceiptB3d7ff44.stageMinPad + 2 ∧
    pinnedSpernerReceiptB3d7ff44.tripleColorCount < pinnedSpernerReceiptB3d7ff44.numColors :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Section 2. Compact Constant Terms & Lightweight `ringCtx` Combinators -/

/-- Compact exact PA constant terms (`t1..t5` unary, `t8 = 2*4`, `t16 = 2*8`)
    giving one-step multiplicative factoring in `ringCtx`. -/
private abbrev t1  : Term := .succ .zero
private abbrev t2  : Term := .succ t1
private abbrev t3  : Term := .succ t2
private abbrev t4  : Term := .succ t3
private abbrev t5  : Term := .succ t4
private abbrev t8  : Term := .mul t2 t4
private abbrev t16 : Term := .mul t2 t8

private def swap2 {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) : CertRW (b :: a :: s) :=
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
    (noShadowSeq_cons_of hb (noShadowSeq_cons_of ha hs)) p

private def litHyp0 {s t : Term} {side : List NNFForm} (hside : noShadowSeq side) :
    CertRW (.eq s t :: .neq s t :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self)
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hside))
    ⟨.ax1 [] (.eq s t) rfl, noShadowSeq_pair rfl rfl⟩

private def litHyp1 {φ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ :: .neq s t :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ (noShadowSeq_cons_of rfl hside)))
    ⟨.ax1 [] (.eq s t) rfl, noShadowSeq_pair rfl rfl⟩

private def litHyp2 {φ ψ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (hside : noShadowSeq side) :
    CertRW (.eq s t :: φ :: ψ :: .neq s t :: side) :=
  certWk (fun f hf => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    (noShadowSeq_cons_of rfl (noShadowSeq_cons_of hφ (noShadowSeq_cons_of hψ (noShadowSeq_cons_of rfl hside))))
    ⟨.ax1 [] (.eq s t) rfl, noShadowSeq_pair rfl rfl⟩

private def packOr2 {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) : CertRW (.or a b :: s) :=
  have hOr : noShadowingNNF [] [] (.or a b) = true := by simp [noShadowingNNF, ha, hb]
  let p1 : CertRW (.or a b :: b :: s) := certOrIntroLeft a b ha hb (noShadowSeq_cons_of hb hs) p
  let p2 : CertRW (b :: .or a b :: s) := swap2 hOr hb hs p1
  let p3 : CertRW (.or a b :: .or a b :: s) :=
    certOrIntroRight a b ha hb (noShadowSeq_cons_of hOr hs) p2
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | rfl | ht
    · exact List.mem_cons_self
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ht)
    (noShadowSeq_cons_of hOr hs) p3

private theorem substNNF_self_local (x : Nat) : ∀ φ : NNFForm, substNNF x (.var x) φ = φ
  | .eq a b => by simp [substNNF, substTerm_self]
  | .neq a b => by simp [substNNF, substTerm_self]
  | .mem t X => by simp [substNNF, substTerm_self]
  | .nmem t X => by simp [substNNF, substTerm_self]
  | .and a b => by simp [substNNF, substNNF_self_local x a, substNNF_self_local x b]
  | .or a b => by simp [substNNF, substNNF_self_local x a, substNNF_self_local x b]
  | .all y f => by
    simp only [substNNF]
    split
    · rfl
    · rw [substNNF_self_local x f]
  | .ex y f => by
    simp only [substNNF]
    split
    · rfl
    · rw [substNNF_self_local x f]
  | .allSet X f => by simp [substNNF, substNNF_self_local x f]
  | .exSet X f => by simp [substNNF, substNNF_self_local x f]

private theorem freeForTermNNF_self_local (x : Nat) : ∀ φ : NNFForm, freeForTermNNF x (.var x) φ = true
  | .eq _ _ | .neq _ _ | .mem _ _ | .nmem _ _ => rfl
  | .and a b | .or a b => by simp [freeForTermNNF, freeForTermNNF_self_local x a, freeForTermNNF_self_local x b]
  | .all y f | .ex y f => by
    simp only [freeForTermNNF]
    split
    · rfl
    · rename_i hne
      have hne' : y ≠ x := fun h => hne (by simp [h])
      simp [termVars, hne', freeForTermNNF_self_local x f]
  | .allSet _ f | .exSet _ f => by simp [freeForTermNNF, freeForTermNNF_self_local x f]

private theorem foldl_add_shift_local : ∀ (ws : List Nat) (acc : Nat),
    ws.foldl (· + ·) acc = acc + ws.foldl (· + ·) 0
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, Nat.zero_add]
    rw [foldl_add_shift_local xs (acc + x), foldl_add_shift_local xs x]
    omega

private theorem seqWidth_cons_le_local (a : NNFForm) (s : List NNFForm) :
    seqWidth (a :: s) ≤ nnfLen a + seqWidth s + 1 := by
  simp only [seqWidth, groupWidth, List.map_cons, List.length_cons, List.foldl_cons, Nat.zero_add]
  rw [foldl_add_shift_local]
  omega

private theorem not_mem_freeVars_ringCtx (x : Nat) : ∀ q ∈ ringCtx, x ∉ freeVarsNNF q := by
  intro q hq
  simp only [ringCtx, ringLaws, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [dualNNF, freeVarsNNF, termVars]

private def closeNotLe {w : Nat} {a b : Term} {concl : NNFForm} {s : List NNFForm}
    (hConcl : noShadowingNNF [] [] concl = true) (hs : noShadowSeq s)
    (hwConcl : w ∉ freeVarsNNF concl) (hwSide : ∀ q ∈ s, w ∉ freeVarsNNF q)
    (p : CertRW (concl :: .neq (.add a (.var w)) b :: s)) :
    CertRW (.or (notLeFormW w a b) concl :: s) :=
  have hwAll : ∀ q ∈ concl :: s, w ∉ freeVarsNNF q := fun q hq => by
    simp only [List.mem_cons] at hq
    rcases hq with rfl | ht; exact hwConcl; exact hwSide q ht
  let pSub : CertRW (substNNF w (.var w) (.neq (.add a (.var w)) b) :: concl :: s) :=
    certCast (by rw [substNNF_self_local]) (swap2 hConcl rfl hs p)
  let pAll : CertRW (notLeFormW w a b :: concl :: s) :=
    mkAllNum w (.neq (.add a (.var w)) b) w (freeForTermNNF_self_local w _) hwAll
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of hConcl hs) pSub
  packOr2 rfl hConcl hs pAll

private def closeNotLt {w : Nat} {a b : Term} {concl : NNFForm} {s : List NNFForm}
    (hConcl : noShadowingNNF [] [] concl = true) (hs : noShadowSeq s)
    (hwConcl : w ∉ freeVarsNNF concl) (hwSide : ∀ q ∈ s, w ∉ freeVarsNNF q)
    (p : CertRW (concl :: .neq (.add a (.succ (.var w))) b :: s)) :
    CertRW (.or (notLtFormW w a b) concl :: s) :=
  have hwAll : ∀ q ∈ concl :: s, w ∉ freeVarsNNF q := fun q hq => by
    simp only [List.mem_cons] at hq
    rcases hq with rfl | ht; exact hwConcl; exact hwSide q ht
  let pSub : CertRW (substNNF w (.var w) (.neq (.add a (.succ (.var w))) b) :: concl :: s) :=
    certCast (by rw [substNNF_self_local]) (swap2 hConcl rfl hs p)
  let pAll : CertRW (notLtFormW w a b :: concl :: s) :=
    mkAllNum w (.neq (.add a (.succ (.var w))) b) w (freeForTermNNF_self_local w _) hwAll
      (by simp [freeVarsNNF]) rfl (noShadowSeq_cons_of hConcl hs) pSub
  packOr2 rfl hConcl hs pAll

private def closeNeqPrem {a b : Term} {concl : NNFForm} {s : List NNFForm}
    (hConcl : noShadowingNNF [] [] concl = true) (hs : noShadowSeq s)
    (p : CertRW (concl :: .neq a b :: s)) :
    CertRW (.or (.neq a b) concl :: s) :=
  packOr2 rfl hConcl hs (swap2 hConcl rfl hs p)

/-! ## Section 2b. Zero-Reduction Symbolic `rwLen` Bounds for `ringCtx` Combinators -/

private theorem seqWidth_ringCtx_lt : seqWidth ringCtx < 5000 := by decide

private theorem seqWidth_cons_ringCtx_le {φ : NNFForm} (hφ : nnfLen φ ≤ 250) :
    seqWidth (φ :: ringCtx) ≤ 5300 := by
  have h1 := seqWidth_cons_le_local φ ringCtx
  have h2 := seqWidth_ringCtx_lt
  omega

private theorem seqWidth_cons2_ringCtx_le {φ ψ : NNFForm} (hφ : nnfLen φ ≤ 250) (hψ : nnfLen ψ ≤ 250) :
    seqWidth (φ :: ψ :: ringCtx) ≤ 5600 := by
  have h1 := seqWidth_cons_le_local φ (ψ :: ringCtx)
  have h2 := seqWidth_cons_ringCtx_le hψ
  omega

private theorem seqWidth_cons3_ringCtx_le {φ ψ χ : NNFForm}
    (hφ : nnfLen φ ≤ 250) (hψ : nnfLen ψ ≤ 250) (hχ : nnfLen χ ≤ 250) :
    seqWidth (φ :: ψ :: χ :: ringCtx) ≤ 5900 := by
  have h1 := seqWidth_cons_le_local φ (ψ :: χ :: ringCtx)
  have h2 := seqWidth_cons2_ringCtx_le hψ hχ
  omega

private theorem strLen_Ax1_local : "Ax1".length = 3 := rfl
private theorem strLen_Cut_local : "Cut".length = 3 := rfl
private theorem strLen_All_local : "All".length = 3 := rfl
private theorem strLen_Exists_local : "Exists".length = 6 := rfl

private theorem groupWidth_one_local (a : Nat) : groupWidth [a] = 2 + a := by
  simp [groupWidth]

private theorem groupWidth_two_local (a b : Nat) : groupWidth [a, b] = 3 + a + b := by
  simp [groupWidth]; omega

private theorem rwLen_cut_plain {side : List NNFForm} (f : NNFForm)
    (p1 : RWProof (f :: side)) (p2 : RWProof (dualNNF f :: side)) :
    rwLen (.cut side f p1 p2) =
      3 + seqWidth side + (2 + nnfLen f) + seqWidth side + 3 + rwLen p1 + rwLen p2 := by
  simp [rwLen, strLen_Cut_local, groupWidth_one_local]

private theorem rwLen_wk_local {Γ Δ : List NNFForm} (h : ∀ f ∈ Γ, f ∈ Δ) (p : RWProof Γ) :
    rwLen (.wk h p) = rwLen p := rfl

private theorem rwLen_exNum_local {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true) (p : RWProof (substNNF x t body :: side)) :
    rwLen (.exNum side x body t hfree p) =
      6 + seqWidth side + (3 + nnfLen (.ex x body) + termLen t) + seqWidth (.ex x body :: side) + 2 + rwLen p := by
  simp [rwLen, strLen_Exists_local, groupWidth_two_local]

private theorem litHyp0_rwLen_le {s t : Term} {side : List NNFForm} (hside : noShadowSeq side)
    (hs : termLen s ≤ 300) (ht : termLen t ≤ 300) :
    rwLen (litHyp0 (s := s) (t := t) hside).1 ≤ 2500 := by
  unfold litHyp0; rw [certWk_rwLen]
  simp only [rwLen, seqWidth, groupWidth, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add, dualNNF, nnfLen, strLen_Ax1_local]
  omega

private theorem litHyp1_rwLen_le {φ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side)
    (hs : termLen s ≤ 300) (ht : termLen t ≤ 300) :
    rwLen (litHyp1 (φ := φ) (s := s) (t := t) hφ hside).1 ≤ 2500 := by
  unfold litHyp1; rw [certWk_rwLen]
  simp only [rwLen, seqWidth, groupWidth, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add, dualNNF, nnfLen, strLen_Ax1_local]
  omega

private theorem litHyp2_rwLen_le {φ ψ : NNFForm} {s t : Term} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hψ : noShadowingNNF [] [] ψ = true)
    (hside : noShadowSeq side) (hs : termLen s ≤ 300) (ht : termLen t ≤ 300) :
    rwLen (litHyp2 (φ := φ) (ψ := ψ) (s := s) (t := t) hφ hψ hside).1 ≤ 2500 := by
  unfold litHyp2; rw [certWk_rwLen]
  simp only [rwLen, seqWidth, groupWidth, List.map_cons, List.map_nil, List.length_cons,
    List.length_nil, List.foldl_cons, List.foldl_nil, Nat.zero_add, dualNNF, nnfLen, strLen_Ax1_local]
  omega

private theorem swap2_rwLen {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s)) :
    rwLen (swap2 ha hb hs p).1 = rwLen p.1 := rfl

private theorem packOr2_rwLen_le {a b : NNFForm} {s : List NNFForm}
    (ha : noShadowingNNF [] [] a = true) (hb : noShadowingNNF [] [] b = true)
    (hs : noShadowSeq s) (p : CertRW (a :: b :: s))
    (hW : seqWidth s ≤ 6000) (haL : nnfLen a ≤ 700) (hbL : nnfLen b ≤ 700) :
    rwLen (packOr2 ha hb hs p).1 ≤ rwLen p.1 + 40000 := by
  unfold packOr2; dsimp only
  rw [certWk_rwLen, certOrIntroRight_rwLen, swap2_rwLen, certOrIntroLeft_rwLen]
  have hOrL : nnfLen (.or a b) ≤ 1405 := by simp [nnfLen]; omega
  have h1 := seqWidth_cons_le_local (.or a b) s
  have h2 := seqWidth_cons_le_local (.or a b) (.or a b :: s)
  have h3 := seqWidth_cons_le_local (.or a b) (b :: s)
  have h4 := seqWidth_cons_le_local b s
  omega

private theorem closeNotLe_rwLen_le {w : Nat} {a b : Term} {concl : NNFForm} {s : List NNFForm}
    (hConcl : noShadowingNNF [] [] concl = true) (hs : noShadowSeq s)
    (hwConcl : w ∉ freeVarsNNF concl) (hwSide : ∀ q ∈ s, w ∉ freeVarsNNF q)
    (p : CertRW (concl :: .neq (.add a (.var w)) b :: s))
    (hW : seqWidth s ≤ 6000) (hw : w ≤ 20) (ha : termLen a ≤ 100) (hb : termLen b ≤ 100)
    (hCL : nnfLen concl ≤ 600) :
    rwLen (closeNotLe hConcl hs hwConcl hwSide p).1 ≤ rwLen p.1 + 60000 := by
  unfold closeNotLe; dsimp only
  have hN : nnfLen (.all w (.neq (.add a (.var w)) b)) ≤ 260 := by
    simp [nnfLen, termLen]; omega
  refine Nat.le_trans (packOr2_rwLen_le (a := notLeFormW w a b) (b := concl) rfl hConcl hs _ hW
    (by change nnfLen (.all w (.neq (.add a (.var w)) b)) ≤ 700; omega) (by omega)) ?_
  simp only [mkAllNum, rwLen, certCast_rwLen, swap2_rwLen, strLen_All_local, groupWidth_two_local]
  have h1 := seqWidth_cons_le_local (.all w (.neq (.add a (.var w)) b)) (concl :: s)
  have h2 := seqWidth_cons_le_local concl s
  omega

private theorem closeNotLt_rwLen_le {w : Nat} {a b : Term} {concl : NNFForm} {s : List NNFForm}
    (hConcl : noShadowingNNF [] [] concl = true) (hs : noShadowSeq s)
    (hwConcl : w ∉ freeVarsNNF concl) (hwSide : ∀ q ∈ s, w ∉ freeVarsNNF q)
    (p : CertRW (concl :: .neq (.add a (.succ (.var w))) b :: s))
    (hW : seqWidth s ≤ 6000) (hw : w ≤ 20) (ha : termLen a ≤ 100) (hb : termLen b ≤ 100)
    (hCL : nnfLen concl ≤ 600) :
    rwLen (closeNotLt hConcl hs hwConcl hwSide p).1 ≤ rwLen p.1 + 60000 := by
  unfold closeNotLt; dsimp only
  have hN : nnfLen (.all w (.neq (.add a (.succ (.var w))) b)) ≤ 265 := by
    simp [nnfLen, termLen]; omega
  refine Nat.le_trans (packOr2_rwLen_le (a := notLtFormW w a b) (b := concl) rfl hConcl hs _ hW
    (by change nnfLen (.all w (.neq (.add a (.succ (.var w))) b)) ≤ 700; omega) (by omega)) ?_
  simp only [mkAllNum, rwLen, certCast_rwLen, swap2_rwLen, strLen_All_local, groupWidth_two_local]
  have h1 := seqWidth_cons_le_local (.all w (.neq (.add a (.succ (.var w))) b)) (concl :: s)
  have h2 := seqWidth_cons_le_local concl s
  omega

private theorem closeNeqPrem_rwLen_le {a b : Term} {concl : NNFForm} {s : List NNFForm}
    (hConcl : noShadowingNNF [] [] concl = true) (hs : noShadowSeq s)
    (p : CertRW (concl :: .neq a b :: s))
    (hW : seqWidth s ≤ 6000) (ha : termLen a ≤ 150) (hb : termLen b ≤ 150)
    (hCL : nnfLen concl ≤ 600) :
    rwLen (closeNeqPrem hConcl hs p).1 ≤ rwLen p.1 + 40000 := by
  unfold closeNeqPrem
  refine Nat.le_trans (packOr2_rwLen_le (a := .neq a b) (b := concl) rfl hConcl hs _ hW
    (by simp [nnfLen]; omega) (by omega)) ?_
  rw [swap2_rwLen]; exact Nat.le_refl _

private theorem certExNumIntro_rwLen_le {side : List NNFForm} (x : Nat) (body : NNFForm) (t : Term)
    (hfree : freeForTermNNF x t body = true) (hns : noShadowingNNF [] [] (.ex x body) = true)
    (hside : noShadowSeq side) (p : CertRW (substNNF x t body :: side))
    (hW : seqWidth side ≤ 6000) (hx : x ≤ 20) (ht : termLen t ≤ 450) (hB : nnfLen body ≤ 700) :
    rwLen (certExNumIntro x body t hfree hns hside p).1 ≤ rwLen p.1 + 15000 := by
  simp only [certExNumIntro, rwLen, strLen_Exists_local, groupWidth_two_local]
  have h1 := seqWidth_cons_le_local (.ex x body) side
  simp only [nnfLen] at h1 ⊢
  omega

private theorem rWrapAllVars_rwLen_le : ∀ (vs : List Nat) (body : NNFForm)
    (hnd : vs.Nodup) (hns : noShadowingNNF vs [] body = true)
    (p : CertRW (body :: ringCtx)),
    nnfLen body ≤ 600 → vs.length ≤ 6 → (∀ v ∈ vs, v ≤ 20) →
    rwLen (rWrapAllVars vs body hnd hns p).1 ≤ rwLen p.1 + vs.length * 14000
  | [], _, _, _, _, _, _, _ => by
      simp only [rWrapAllVars, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | v :: vs, body, hnd, hns, p, hB, hL, hvs => by
    unfold rWrapAllVars; dsimp only
    simp only [mkAllNum, rwLen, certCast_rwLen, strLen_All_local, groupWidth_two_local]
    have hnd' := List.nodup_cons.mp hnd
    have hv : v ≤ 20 := hvs v List.mem_cons_self
    have hnsTail : noShadowingNNF vs [] body = true :=
      noShadowingNNF_mono (fun x hx => List.mem_cons_of_mem v hx) (fun _ h => by cases h) hns
    have hih := rWrapAllVars_rwLen_le vs body hnd'.2 hnsTail p hB (by simp at hL; omega)
      (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    have hwrapL : ∀ (ws : List Nat) (φ : NNFForm), (∀ u ∈ ws, u ≤ 20) →
        nnfLen (wrapAllVars ws φ) ≤ 25 * ws.length + nnfLen φ := by
      intro ws φ hws; induction ws with
      | nil => simp [wrapAllVars]
      | cons u tl ih =>
        have hu : u ≤ 20 := hws u List.mem_cons_self
        have htl := ih (fun x hx => hws x (List.mem_cons_of_mem _ hx))
        simp only [wrapAllVars, nnfLen, List.length_cons] at htl ⊢
        omega
    have hwl := hwrapL vs body (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    have hsw := seqWidth_cons_le_local (.all v (wrapAllVars vs body)) ringCtx
    have hrc := seqWidth_ringCtx_lt
    simp only [nnfLen, List.length_cons] at hsw hL ⊢
    omega

private theorem rLift_rwLen {φ : NNFForm} {side : List NNFForm}
    (hφ : noShadowingNNF [] [] φ = true) (hside : noShadowSeq side) (p : CertRW [φ]) :
    rwLen (rLift hφ hside p).1 = rwLen p.1 := rfl

private theorem rSymm_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {s t : Term}
    (p : CertRW (.eq s t :: side))
    (hW : seqWidth side ≤ 6000) (hs : termLen s ≤ 1000) (ht : termLen t ≤ 1000) :
    rwLen (rSymm hside p).1 ≤ rwLen p.1 + 50000 := by
  unfold rSymm; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certEqSymm s t).1 ≤ _
  have hsym := certEqSymm_rwLen_le s t
  have h1 := seqWidth_cons_le_local (.eq t s) side
  simp only [nnfLen] at h1 ⊢
  omega

private theorem rTrans_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b c : Term}
    (p1 : CertRW (.eq a b :: side)) (p2 : CertRW (.eq b c :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 1000) (hb : termLen b ≤ 1000) (hc : termLen c ≤ 1000) :
    rwLen (rTrans hside p1 p2).1 ≤ rwLen p1.1 + rwLen p2.1 + 70000 := by
  unfold rTrans; dsimp only [certCut, certWk]
  refine Nat.le_trans (Nat.le_of_eq (rwLen_cut_plain _ _ _)) ?_
  refine Nat.le_trans (Nat.add_le_add_left (Nat.le_of_eq (rwLen_cut_plain _ _ _)) _) ?_
  change _ + rwLen p2.1 + (_ + rwLen p1.1 + rwLen (certEqTrans a b c).1) ≤ _
  have htr := certEqTrans_rwLen_le a b c
  have h1 := seqWidth_cons_le_local (.eq a c) side
  have h2 := seqWidth_cons_le_local (.neq b c) (.eq a c :: side)
  simp only [dualNNF, nnfLen] at h1 h2 ⊢
  omega

private theorem rSuccCong_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (p : CertRW (.eq a b :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 800) (hb : termLen b ≤ 800) :
    rwLen (rSuccCong hside p).1 ≤ rwLen p.1 + 50000 := by
  unfold rSuccCong; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certSuccCong a b).1 ≤ _
  have hcg := certSuccCong_rwLen_le a b
  have h1 := seqWidth_cons_le_local (.eq (.succ a) (.succ b)) side
  simp only [nnfLen, termLen] at h1 ⊢
  omega

private theorem rAddCongL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (c : Term) (p : CertRW (.eq a b :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500) :
    rwLen (rAddCongL hside c p).1 ≤ rwLen p.1 + 50000 := by
  unfold rAddCongL; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certAddCongLeft a b c).1 ≤ _
  have hcg := certAddCongLeft_rwLen_le a b c
  have h1 := seqWidth_cons_le_local (.eq (.add a c) (.add b c)) side
  simp only [nnfLen, termLen] at h1 ⊢
  omega

private theorem rAddCongR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (a : Term)
    {b c : Term} (p : CertRW (.eq b c :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 600) (hc : termLen c ≤ 600) :
    rwLen (rAddCongR hside a p).1 ≤ rwLen p.1 + 50000 := by
  unfold rAddCongR; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certAddCongRight a b c).1 ≤ _
  have hcg := certAddCongRight_rwLen_le a b c
  have h1 := seqWidth_cons_le_local (.eq (.add a b) (.add a c)) side
  simp only [nnfLen, termLen] at h1 ⊢
  omega

private theorem rAddCong_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b c d : Term}
    (p1 : CertRW (.eq a b :: side)) (p2 : CertRW (.eq c d :: side))
    (hW : seqWidth side ≤ 6000)
    (ha : termLen a ≤ 400) (hb : termLen b ≤ 400) (hc : termLen c ≤ 400) (hd : termLen d ≤ 400) :
    rwLen (rAddCong hside p1 p2).1 ≤ rwLen p1.1 + rwLen p2.1 + 170000 := by
  unfold rAddCong
  have htr := rTrans_rwLen_le hside (rAddCongL hside c p1) (rAddCongR hside b p2)
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have hL := rAddCongL_rwLen_le hside c p1 hW (by omega) (by omega) (by omega)
  have hR := rAddCongR_rwLen_le hside b p2 hW (by omega) (by omega) (by omega)
  omega

private theorem rMulCongL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    (c : Term) (p : CertRW (.eq a b :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500) :
    rwLen (rMulCongL hside c p).1 ≤ rwLen p.1 + 50000 := by
  unfold rMulCongL; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certMulCongLeft a b c).1 ≤ _
  have hcg := certMulCongLeft_rwLen_le a b c
  have h1 := seqWidth_cons_le_local (.eq (.mul a c) (.mul b c)) side
  simp only [nnfLen, termLen] at h1 ⊢
  omega

private theorem rMulCongR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (a : Term)
    {b c : Term} (p : CertRW (.eq b c :: side))
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500) :
    rwLen (rMulCongR hside a p).1 ≤ rwLen p.1 + 50000 := by
  unfold rMulCongR; dsimp only [certCut, certWk]
  rw [rwLen_cut_plain]
  change _ + rwLen p.1 + rwLen (certMulCongRight a b c).1 ≤ _
  have hcg := certMulCongRight_rwLen_le a b c
  have h1 := seqWidth_cons_le_local (.eq (.mul a b) (.mul a c)) side
  simp only [nnfLen, termLen] at h1 ⊢
  omega

private theorem rInst1Eq_rwLen_le {side : List NNFForm} (hside : noShadowSeq side)
    (l r s : Term) (hmem : dualNNF (.all 20 (.eq l r)) ∈ side)
    (hW : seqWidth side ≤ 6000) (hl : termLen l ≤ 80) (hr : termLen r ≤ 80) (hsL : termLen s ≤ 500)
    (hls : termLen (substTerm 20 s l) ≤ 1000) (hrs : termLen (substTerm 20 s r) ≤ 1000) :
    rwLen (rInst1Eq hside l r s hmem).1 ≤ 30000 := by
  unfold rInst1Eq; dsimp only [certWk, mkExNum]
  simp only [rwLen_wk_local, rwLen_exNum_local]
  change _ + rwLen (certLitTaut (.eq (substTerm 20 s l) (substTerm 20 s r)) rfl).1 ≤ _
  have hax := certLitTaut_rwLen_le (.eq (substTerm 20 s l) (substTerm 20 s r)) rfl
  have h1 := seqWidth_cons_le_local (.eq (substTerm 20 s l) (substTerm 20 s r)) side
  have h2 := seqWidth_cons_le_local (.ex 20 (.neq l r)) (.eq (substTerm 20 s l) (substTerm 20 s r) :: side)
  simp only [nnfLen] at hax h1 h2 ⊢
  omega

private theorem rInst2Eq_rwLen_le {side : List NNFForm} (hside : noShadowSeq side)
    (l r s t : Term) (hs : maxVarTerm s < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.eq l r))) ∈ side)
    (hW : seqWidth side ≤ 6000) (hl : termLen l ≤ 80) (hr : termLen r ≤ 80)
    (hsL : termLen s ≤ 500) (htL : termLen t ≤ 500)
    (hl1 : termLen (substTerm 20 s l) ≤ 800) (hr1 : termLen (substTerm 20 s r) ≤ 800)
    (hl2 : termLen (substTerm 21 t (substTerm 20 s l)) ≤ 1000)
    (hr2 : termLen (substTerm 21 t (substTerm 20 s r)) ≤ 1000) :
    rwLen (rInst2Eq hside l r s t hs hmem).1 ≤ 55000 := by
  unfold rInst2Eq; dsimp only [certWk, mkExNum]
  simp only [rwLen_wk_local, rwLen_exNum_local, certCast_rwLen]
  change _ + (_ + rwLen (certLitTaut (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r))) rfl).1) ≤ _
  have hax := certLitTaut_rwLen_le
    (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r))) rfl
  have h1 := seqWidth_cons_le_local (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r))) side
  have h2 := seqWidth_cons_le_local (.ex 20 (.ex 21 (.neq l r)))
    (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r)) :: side)
  have h3 := seqWidth_cons_le_local (.ex 21 (substNNF 20 s (.neq l r)))
    (.eq (substTerm 21 t (substTerm 20 s l)) (substTerm 21 t (substTerm 20 s r)) :: side)
  simp only [substNNF, nnfLen] at hax h1 h2 h3 ⊢
  omega

private theorem rInst3Eq_rwLen_le {side : List NNFForm} (hside : noShadowSeq side)
    (l r s t u : Term) (hs : maxVarTerm s < 20) (ht : maxVarTerm t < 20)
    (hmem : dualNNF (.all 20 (.all 21 (.all 22 (.eq l r)))) ∈ side)
    (hW : seqWidth side ≤ 6000) (hl : termLen l ≤ 100) (hr : termLen r ≤ 100)
    (hsL : termLen s ≤ 500) (htL : termLen t ≤ 500) (huL : termLen u ≤ 500)
    (hl1 : termLen (substTerm 20 s l) ≤ 600) (hr1 : termLen (substTerm 20 s r) ≤ 600)
    (hl2 : termLen (substTerm 21 t (substTerm 20 s l)) ≤ 800)
    (hr2 : termLen (substTerm 21 t (substTerm 20 s r)) ≤ 800)
    (hl3 : termLen (substTerm 22 u (substTerm 21 t (substTerm 20 s l))) ≤ 1000)
    (hr3 : termLen (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) ≤ 1000) :
    rwLen (rInst3Eq hside l r s t u hs ht hmem).1 ≤ 75000 := by
  unfold rInst3Eq; dsimp only [certWk, mkExNum]
  simp only [rwLen_wk_local, rwLen_exNum_local, certCast_rwLen]
  change _ + (_ + (_ + rwLen (certLitTaut (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
    (substTerm 22 u (substTerm 21 t (substTerm 20 s r)))) rfl).1)) ≤ _
  have hax := certLitTaut_rwLen_le
    (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
         (substTerm 22 u (substTerm 21 t (substTerm 20 s r)))) rfl
  have h1 := seqWidth_cons_le_local
    (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
         (substTerm 22 u (substTerm 21 t (substTerm 20 s r)))) side
  have h2 := seqWidth_cons_le_local (.ex 20 (.ex 21 (.ex 22 (.neq l r))))
    (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
         (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side)
  have h3 := seqWidth_cons_le_local (.ex 21 (.ex 22 (substNNF 20 s (.neq l r))))
    (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
         (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side)
  have h4 := seqWidth_cons_le_local (.ex 22 (substNNF 21 t (substNNF 20 s (.neq l r))))
    (.eq (substTerm 22 u (substTerm 21 t (substTerm 20 s l)))
         (substTerm 22 u (substTerm 21 t (substTerm 20 s r))) :: side)
  simp only [substNNF, nnfLen] at hax h1 h2 h3 h4 ⊢
  omega

private theorem substTerm_lt20_local (x : Nat) {s t : Term} (hx : 20 ≤ x) (ht : maxVarTerm t < 20) :
    substTerm x s t = t :=
  substTerm_of_not_mem (fun hm => by have := termVars_le_maxVarTerm hm; omega)

private theorem rAddComm_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Term) (ha : maxVarTerm a < 20) (hW : seqWidth side ≤ 6000)
    (haL : termLen a ≤ 450) (hbL : termLen b ≤ 450) :
    rwLen (rAddComm hside hr a b ha).1 ≤ 55000 := by
  unfold rAddComm; rw [certCast_rwLen]
  exact rInst2Eq_rwLen_le hside _ _ a b ha _ hW (by decide) (by decide) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)

private theorem rAddAssoc_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hW : seqWidth side ≤ 6000) (haL : termLen a ≤ 200) (hbL : termLen b ≤ 320) (hcL : termLen c ≤ 450) :
    rwLen (rAddAssoc hside hr a b c ha hb).1 ≤ 75000 := by
  unfold rAddAssoc; rw [certCast_rwLen]
  exact rInst3Eq_rwLen_le hside _ _ a b c ha hb _ hW (by decide) (by decide) (by omega) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)

private theorem rMulComm_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Term) (ha : maxVarTerm a < 20) (hW : seqWidth side ≤ 6000)
    (haL : termLen a ≤ 450) (hbL : termLen b ≤ 450) :
    rwLen (rMulComm hside hr a b ha).1 ≤ 55000 := by
  unfold rMulComm; rw [certCast_rwLen]
  exact rInst2Eq_rwLen_le hside _ _ a b ha _ hW (by decide) (by decide) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)

private theorem rMulAssoc_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hW : seqWidth side ≤ 6000) (haL : termLen a ≤ 300) (hbL : termLen b ≤ 300) (hcL : termLen c ≤ 300) :
    rwLen (rMulAssoc hside hr a b c ha hb).1 ≤ 75000 := by
  unfold rMulAssoc; rw [certCast_rwLen]
  exact rInst3Eq_rwLen_le hside _ _ a b c ha hb _ hW (by decide) (by decide) (by omega) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)

private theorem rMulLDist_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hW : seqWidth side ≤ 6000) (haL : termLen a ≤ 40) (hbL : termLen b ≤ 350) (hcL : termLen c ≤ 350) :
    rwLen (rMulLDist hside hr a b c ha hb).1 ≤ 75000 := by
  unfold rMulLDist; rw [certCast_rwLen]
  exact rInst3Eq_rwLen_le hside _ _ a b c ha hb _ hW (by decide) (by decide) (by omega) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, substTerm_lt20_local 22 (by omega) ha, substTerm_lt20_local 22 (by omega) hb, termLen]; omega)

private theorem rMulRDist_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20)
    (hW : seqWidth side ≤ 6000) (haL : termLen a ≤ 60) (hbL : termLen b ≤ 60) (hcL : termLen c ≤ 40) :
    rwLen (rMulRDist hside hr a b c ha hb hc).1 ≤ 600000 := by
  unfold rMulRDist; dsimp only
  have h1 := rTrans_rwLen_le hside
    (rMulComm hside hr (.add a b) c (by simp [maxVarTerm]; omega))
    (rTrans hside (rMulLDist hside hr c a b hc ha)
      (rAddCong hside (rMulComm hside hr c a hc) (rMulComm hside hr c b hc)))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2 := rMulComm_rwLen_le hside hr (.add a b) c (by simp [maxVarTerm]; omega) hW
    (by simp [termLen]; omega) (by omega)
  have h3 := rTrans_rwLen_le hside (rMulLDist hside hr c a b hc ha)
    (rAddCong hside (rMulComm hside hr c a hc) (rMulComm hside hr c b hc))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h4 := rMulLDist_rwLen_le hside hr c a b hc ha hW (by omega) (by omega) (by omega)
  have h5 := rAddCong_rwLen_le hside (rMulComm hside hr c a hc) (rMulComm hside hr c b hc) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega)
    (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h6 := rMulComm_rwLen_le hside hr c a hc hW (by omega) (by omega)
  have h7 := rMulComm_rwLen_le hside hr c b hc hW (by omega) (by omega)
  omega

private theorem rMulSuccL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Term) (ha : maxVarTerm a < 20) (hW : seqWidth side ≤ 6000)
    (haL : termLen a ≤ 100) (hbL : termLen b ≤ 200) :
    rwLen (rMulSuccL hside hr a b ha).1 ≤ 55000 := by
  unfold rMulSuccL; rw [certCast_rwLen]
  exact rInst2Eq_rwLen_le hside _ _ a b ha _ hW (by decide) (by decide) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)

private theorem rAddSuccL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b : Term) (ha : maxVarTerm a < 20) (hW : seqWidth side ≤ 6000)
    (haL : termLen a ≤ 200) (hbL : termLen b ≤ 200) :
    rwLen (rAddSuccL hside hr a b ha).1 ≤ 55000 := by
  unfold rAddSuccL; rw [certCast_rwLen]
  exact rInst2Eq_rwLen_le hside _ _ a b ha _ hW (by decide) (by decide) (by omega) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)
    (by simp [substTerm, substTerm_lt20_local 21 (by omega) ha, termLen]; omega)

private theorem rAddZeroL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (hW : seqWidth side ≤ 6000) (ht : termLen t ≤ 200) :
    rwLen (rAddZeroL hside hr t).1 ≤ 35000 := by
  unfold rAddZeroL; rw [certCast_rwLen]
  refine Nat.le_trans (rInst1Eq_rwLen_le hside _ _ t _ hW (by decide) (by decide) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm]; omega)) (by omega)

private theorem rAddZeroR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (t : Term)
    (ht : termLen t ≤ 400) :
    rwLen (rAddZeroR hside t).1 ≤ 8000 := by
  unfold rAddZeroR; rw [rLift_rwLen]
  have h2 := certAddZero_rwLen_le t
  omega

private theorem rAddSuccR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (s t : Term)
    (hs : termLen s ≤ 140) (ht : termLen t ≤ 140) :
    rwLen (rAddSuccR hside s t).1 ≤ 50000 := by
  unfold rAddSuccR; rw [rLift_rwLen]
  have h2 := certAddSuccS_rwLen_le s t
  omega

private theorem rMulOneL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (hW : seqWidth side ≤ 6000) (ht : termLen t ≤ 200) :
    rwLen (rMulOneL hside hr t).1 ≤ 35000 := by
  unfold rMulOneL; rw [certCast_rwLen]
  refine Nat.le_trans (rInst1Eq_rwLen_le hside _ _ t _ hW (by decide) (by decide) (by omega)
    (by simp [substTerm, termLen]; omega) (by simp [substTerm]; omega)) (by omega)

private theorem rMulOneR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (t : Term) (ht : maxVarTerm t < 20) (hW : seqWidth side ≤ 6000) (htL : termLen t ≤ 140) :
    rwLen (rMulOneR hside hr t ht).1 ≤ 170000 := by
  unfold rMulOneR
  have h1 := rTrans_rwLen_le hside (rMulComm hside hr t (.succ .zero) ht) (rMulOneL hside hr t)
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by omega)
  have h2 := rMulComm_rwLen_le hside hr t (.succ .zero) ht hW (by omega) (by decide)
  have h3 := rMulOneL_rwLen_le hside hr t hW (by omega)
  omega

private theorem rMulSuccR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (s t : Term)
    (hs : termLen s ≤ 100) (ht : termLen t ≤ 100) :
    rwLen (rMulSuccR hside s t).1 ≤ 50000 := by
  unfold rMulSuccR; rw [rLift_rwLen]
  have h2 := certMulSuccS_rwLen_le s t
  omega

private theorem rAddLeftComm_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hW : seqWidth side ≤ 6000) (haL : termLen a ≤ 200) (hbL : termLen b ≤ 200) (hcL : termLen c ≤ 200) :
    rwLen (rAddLeftComm hside hr a b c ha hb).1 ≤ 500000 := by
  unfold rAddLeftComm
  have h1 := rTrans_rwLen_le hside
    (rSymm hside (rAddAssoc hside hr a b c ha hb))
    (rTrans hside (rAddCongL hside c (rAddComm hside hr a b ha)) (rAddAssoc hside hr b a c hb ha))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2 := rSymm_rwLen_le hside (rAddAssoc hside hr a b c ha hb) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h3 := rAddAssoc_rwLen_le hside hr a b c ha hb hW (by omega) (by omega) (by omega)
  have h4 := rTrans_rwLen_le hside (rAddCongL hside c (rAddComm hside hr a b ha))
    (rAddAssoc hside hr b a c hb ha) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h5 := rAddCongL_rwLen_le hside c (rAddComm hside hr a b ha) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by omega)
  have h6 := rAddComm_rwLen_le hside hr a b ha hW (by omega) (by omega)
  have h7 := rAddAssoc_rwLen_le hside hr b a c hb ha hW (by omega) (by omega) (by omega)
  omega

private theorem rAddFourMid_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c d : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) (hc : maxVarTerm c < 20)
    (hW : seqWidth side ≤ 6000)
    (haL : termLen a ≤ 100) (hbL : termLen b ≤ 200) (hcL : termLen c ≤ 100) (hdL : termLen d ≤ 200) :
    rwLen (rAddFourMid hside hr a b c d ha hb hc).1 ≤ 1000000 := by
  unfold rAddFourMid
  have h1 := rTrans_rwLen_le hside
    (rAddAssoc hside hr a b (.add c d) ha hb)
    (rTrans hside (rAddCongR hside a (rAddLeftComm hside hr b c d hb hc))
      (rSymm hside (rAddAssoc hside hr a c (.add b d) ha hc)))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2 := rAddAssoc_rwLen_le hside hr a b (.add c d) ha hb hW (by omega) (by omega)
    (by simp [termLen]; omega)
  have h3 := rTrans_rwLen_le hside
    (rAddCongR hside a (rAddLeftComm hside hr b c d hb hc))
    (rSymm hside (rAddAssoc hside hr a c (.add b d) ha hc))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h4 := rAddCongR_rwLen_le hside a (rAddLeftComm hside hr b c d hb hc) hW
    (by omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h5 := rAddLeftComm_rwLen_le hside hr b c d hb hc hW hbL (by omega) hdL
  have h6 := rSymm_rwLen_le hside (rAddAssoc hside hr a c (.add b d) ha hc) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h7 := rAddAssoc_rwLen_le hside hr a c (.add b d) ha hc hW (by omega) (by omega)
    (by simp [termLen]; omega)
  omega

/-- Reusable helper `t2 * x = x + x` inside `ringCtx`. -/
private def rMulTwoL {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (x : Term) : CertRW (.eq (.mul t2 x) (.add x x) :: side) :=
  rTrans hside (rMulSuccL hside hr t1 x (by decide))
    (rAddCongL hside x (rMulOneL hside hr x))

private theorem rMulTwoL_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (x : Term) (hW : seqWidth side ≤ 6000) (hx : termLen x ≤ 150) :
    rwLen (rMulTwoL hside hr x).1 ≤ 220000 := by
  unfold rMulTwoL
  have h1 := rTrans_rwLen_le hside (rMulSuccL hside hr t1 x (by decide))
    (rAddCongL hside x (rMulOneL hside hr x)) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2 := rMulSuccL_rwLen_le hside hr t1 x (by decide) hW (by decide) (by omega)
  have h3 := rAddCongL_rwLen_le hside x (rMulOneL hside hr x) hW
    (by simp [termLen]; omega) (by omega) (by omega)
  have h4 := rMulOneL_rwLen_le hside hr x hW (by omega)
  omega

/-- Reusable helper `t + t1 = S(t)` inside `ringCtx`. -/
private def rAddOneR {side : List NNFForm} (hside : noShadowSeq side) (t : Term) :
    CertRW (.eq (.add t t1) (.succ t) :: side) :=
  rTrans hside (rAddSuccR hside t .zero) (rSuccCong hside (rAddZeroR hside t))

private theorem rAddOneR_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (t : Term)
    (hW : seqWidth side ≤ 6000) (ht : termLen t ≤ 100) :
    rwLen (rAddOneR hside t).1 ≤ 180000 := by
  unfold rAddOneR
  have h1 := rTrans_rwLen_le hside (rAddSuccR hside t .zero) (rSuccCong hside (rAddZeroR hside t))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2 := rAddSuccR_rwLen_le hside t .zero (by omega) (by decide)
  have h3 := rSuccCong_rwLen_le hside (rAddZeroR hside t) hW (by simp [termLen]; omega) (by omega)
  have h4 := rAddZeroR_rwLen_le hside t (by omega)
  omega

/-- Reusable helper `a * (b * c) = b * (a * c)` inside `ringCtx`. -/
private def rMulLeftComm {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20) :
    CertRW (.eq (.mul a (.mul b c)) (.mul b (.mul a c)) :: side) :=
  rTrans hside (rSymm hside (rMulAssoc hside hr a b c ha hb))
    (rTrans hside (rMulCongL hside c (rMulComm hside hr a b ha))
      (rMulAssoc hside hr b a c hb ha))

private theorem rMulLeftComm_rwLen_le {side : List NNFForm} (hside : noShadowSeq side) (hr : HasRing side)
    (a b c : Term) (ha : maxVarTerm a < 20) (hb : maxVarTerm b < 20)
    (hW : seqWidth side ≤ 6000) (haL : termLen a ≤ 100) (hbL : termLen b ≤ 100) (hcL : termLen c ≤ 100) :
    rwLen (rMulLeftComm hside hr a b c ha hb).1 ≤ 500000 := by
  unfold rMulLeftComm
  have h1 := rTrans_rwLen_le hside (rSymm hside (rMulAssoc hside hr a b c ha hb))
    (rTrans hside (rMulCongL hside c (rMulComm hside hr a b ha)) (rMulAssoc hside hr b a c hb ha))
    hW (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h2 := rSymm_rwLen_le hside (rMulAssoc hside hr a b c ha hb) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h3 := rMulAssoc_rwLen_le hside hr a b c ha hb hW (by omega) (by omega) (by omega)
  have h4 := rTrans_rwLen_le hside (rMulCongL hside c (rMulComm hside hr a b ha))
    (rMulAssoc hside hr b a c hb ha) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by simp [termLen]; omega)
  have h5 := rMulCongL_rwLen_le hside c (rMulComm hside hr a b ha) hW
    (by simp [termLen]; omega) (by simp [termLen]; omega) (by omega)
  have h6 := rMulComm_rwLen_le hside hr a b ha hW (by omega) (by omega)
  have h7 := rMulAssoc_rwLen_le hside hr b a c hb ha hW (by omega) (by omega) (by omega)
  omega

-- Compositional arithmetic bound combinators
private theorem trans_le_sum {side : List NNFForm} (hside : noShadowSeq side) {a b c : Term}
    {p1 : CertRW (.eq a b :: side)} {p2 : CertRW (.eq b c :: side)} {B1 B2 : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 1000) (hb : termLen b ≤ 1000) (hc : termLen c ≤ 1000)
    (h1 : rwLen p1.1 ≤ B1) (h2 : rwLen p2.1 ≤ B2) :
    rwLen (rTrans hside p1 p2).1 ≤ B1 + B2 + 70000 :=
  Nat.le_trans (rTrans_rwLen_le hside p1 p2 hW ha hb hc) (Nat.add_le_add_right (Nat.add_le_add h1 h2) 70000)

private theorem symm_le_add {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    {p : CertRW (.eq a b :: side)} {B : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 1000) (hb : termLen b ≤ 1000)
    (h1 : rwLen p.1 ≤ B) :
    rwLen (rSymm hside p).1 ≤ B + 50000 :=
  Nat.le_trans (rSymm_rwLen_le hside p hW ha hb) (Nat.add_le_add_right h1 50000)

private theorem succCong_le_add {side : List NNFForm} (hside : noShadowSeq side) {a b : Term}
    {p : CertRW (.eq a b :: side)} {B : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 800) (hb : termLen b ≤ 800)
    (h1 : rwLen p.1 ≤ B) :
    rwLen (rSuccCong hside p).1 ≤ B + 50000 :=
  Nat.le_trans (rSuccCong_rwLen_le hside p hW ha hb) (Nat.add_le_add_right h1 50000)

private theorem addCongL_le_add {side : List NNFForm} (hside : noShadowSeq side) {a b : Term} (c : Term)
    {p : CertRW (.eq a b :: side)} {B : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500)
    (h1 : rwLen p.1 ≤ B) :
    rwLen (rAddCongL hside c p).1 ≤ B + 50000 :=
  Nat.le_trans (rAddCongL_rwLen_le hside c p hW ha hb hc) (Nat.add_le_add_right h1 50000)

private theorem addCongR_le_add {side : List NNFForm} (hside : noShadowSeq side) (a : Term) {b c : Term}
    {p : CertRW (.eq b c :: side)} {B : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 600) (hc : termLen c ≤ 600)
    (h1 : rwLen p.1 ≤ B) :
    rwLen (rAddCongR hside a p).1 ≤ B + 50000 :=
  Nat.le_trans (rAddCongR_rwLen_le hside a p hW ha hb hc) (Nat.add_le_add_right h1 50000)

private theorem addCong_le_sum {side : List NNFForm} (hside : noShadowSeq side) {a b c d : Term}
    {p1 : CertRW (.eq a b :: side)} {p2 : CertRW (.eq c d :: side)} {B1 B2 : Nat}
    (hW : seqWidth side ≤ 6000)
    (ha : termLen a ≤ 400) (hb : termLen b ≤ 400) (hc : termLen c ≤ 400) (hd : termLen d ≤ 400)
    (h1 : rwLen p1.1 ≤ B1) (h2 : rwLen p2.1 ≤ B2) :
    rwLen (rAddCong hside p1 p2).1 ≤ B1 + B2 + 170000 :=
  Nat.le_trans (rAddCong_rwLen_le hside p1 p2 hW ha hb hc hd)
    (Nat.add_le_add_right (Nat.add_le_add h1 h2) 170000)

private theorem mulCongL_le_add {side : List NNFForm} (hside : noShadowSeq side) {a b : Term} (c : Term)
    {p : CertRW (.eq a b :: side)} {B : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500)
    (h1 : rwLen p.1 ≤ B) :
    rwLen (rMulCongL hside c p).1 ≤ B + 50000 :=
  Nat.le_trans (rMulCongL_rwLen_le hside c p hW ha hb hc) (Nat.add_le_add_right h1 50000)

private theorem mulCongR_le_add {side : List NNFForm} (hside : noShadowSeq side) (a : Term) {b c : Term}
    {p : CertRW (.eq b c :: side)} {B : Nat}
    (hW : seqWidth side ≤ 6000) (ha : termLen a ≤ 500) (hb : termLen b ≤ 500) (hc : termLen c ≤ 500)
    (h1 : rwLen p.1 ≤ B) :
    rwLen (rMulCongR hside a p).1 ≤ B + 50000 :=
  Nat.le_trans (rMulCongR_rwLen_le hside a p hW ha hb hc) (Nat.add_le_add_right h1 50000)

private theorem certAndIntro_rwLen_le_local {A B : NNFForm} {side : List NNFForm}
    (hA : noShadowingNNF [] [] A = true) (hB : noShadowingNNF [] [] B = true)
    (hside : noShadowSeq side) (pA : CertRW (A :: side)) (pB : CertRW (B :: side))
    (hA_len : nnfLen A ≤ 3000) (hB_len : nnfLen B ≤ 3000) (hsideW : seqWidth side < 5000) :
    rwLen (certAndIntro hA hB hside pA pB).1 ≤ rwLen pA.1 + rwLen pB.1 + 27000 := by
  rw [certAndIntro_rwLen]
  have h1 := seqWidth_cons_le_local (.and A B) side
  simp only [nnfLen] at h1 ⊢
  omega

/-! ## Section 3. Literal `CertRW` Suite for `E11D4SpernerSpatialTriple` & `E11D4SpernerMixedTriangle` -/

/-! ### S1 (`Tree3E11D4SpernerProbeGap`): Disjoint Menu-Band Strict Transitivity
    `∀ low mid hi, low < mid → mid < hi → low < hi`. -/

def spernerBandTransForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (notLtFormW 10 (.var 0) (.var 1))
         (.or (notLtFormW 11 (.var 1) (.var 2))
              (ltFormW 12 (.var 0) (.var 2))))

theorem spernerBandTrans_noShadowing :
    noShadowingNNF [] [] spernerBandTransForm = true := by decide

def certSpernerBandTransInRing : CertRW (spernerBandTransForm :: ringCtx) :=
  let low : Term := .var 0
  let mid : Term := .var 1
  let hi  : Term := .var 2
  let w1  : Term := .var 10
  let w2  : Term := .var 11
  let h1Lit : NNFForm := .neq (.add low (.succ w1)) mid
  let h2Lit : NNFForm := .neq (.add mid (.succ w2)) hi
  let side1 : List NNFForm := h1Lit :: ringCtx
  let side2 : List NNFForm := h2Lit :: side1
  have hs1 : noShadowSeq side1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hs2 : noShadowSeq side2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing side2 := fun f hf =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)
  let h1 : CertRW (.eq (.add low (.succ w1)) mid :: side2) := litHyp1 rfl noShadowSeq_ringCtx
  let h2 : CertRW (.eq (.add mid (.succ w2)) hi  :: side2) := litHyp0 hs1
  let wit : Term := .add (.succ w1) w2
  let e1 : CertRW (.eq (.add low (.succ wit)) (.add low (.add (.succ w1) (.succ w2))) :: side2) :=
    rAddCongR hs2 low (rSymm hs2 (rAddSuccR hs2 (.succ w1) w2))
  let e2 : CertRW (.eq (.add low (.add (.succ w1) (.succ w2))) (.add (.add low (.succ w1)) (.succ w2)) :: side2) :=
    rSymm hs2 (rAddAssoc hs2 hr2 low (.succ w1) (.succ w2) (by decide) (by decide))
  let e3 : CertRW (.eq (.add (.add low (.succ w1)) (.succ w2)) (.add mid (.succ w2)) :: side2) :=
    rAddCongL hs2 (.succ w2) h1
  let eqFull : CertRW (.eq (.add low (.succ wit)) hi :: side2) :=
    rTrans hs2 e1 (rTrans hs2 e2 (rTrans hs2 e3 h2))
  let pEx : CertRW (ltFormW 12 low hi :: side2) :=
    certExNumIntro 12 (.eq (.add low (.succ (.var 12))) hi) wit rfl rfl hs2
      (certCast (by simp [substNNF, substTerm, low, hi, wit]) eqFull)
  let pC2 : CertRW (.or (notLtFormW 11 mid hi) (ltFormW 12 low hi) :: side1) :=
    closeNotLt rfl hs1 (by decide) (fun q hq => by
      simp only [side1, h1Lit, List.mem_cons] at hq
      rcases hq with rfl | hrc
      · decide
      · exact not_mem_freeVars_ringCtx 11 q hrc) pEx
  let pC1 : CertRW (.or (notLtFormW 10 low mid)
                        (.or (notLtFormW 11 mid hi) (ltFormW 12 low hi)) :: ringCtx) :=
    closeNotLt rfl noShadowSeq_ringCtx (by decide)
      (fun q hq => not_mem_freeVars_ringCtx 10 q hq) pC2
  rWrapAllVars [0, 1, 2] _ (by decide) (by decide) pC1

/-! ### S2 (`Tree3E11D4SpernerPlan` & `Tree3E11D4SpernerOriginalBill`):
    Scaled Collar + Crop-Shift + Unit-Cover Bill Clearance:
    `∀ K eK col mot mu, K * (2 * eK) < mu → K * col ≤ mu → K * mot ≤ mu → K * ((2 * eK + col) + mot) < 4 * mu`. -/

def spernerOriginalBillForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3, 4]
    (.or (notLtFormW 10 (.mul (.var 0) (.mul t2 (.var 1))) (.var 4))
         (.or (notLeFormW 11 (.mul (.var 0) (.var 2)) (.var 4))
              (.or (notLeFormW 12 (.mul (.var 0) (.var 3)) (.var 4))
                   (ltFormW 13 (.mul (.var 0) (.add (.add (.mul t2 (.var 1)) (.var 2)) (.var 3)))
                               (.mul t4 (.var 4))))))

theorem spernerOriginalBill_noShadowing :
    noShadowingNNF [] [] spernerOriginalBillForm = true := by decide

def certSpernerOriginalBillInRing : CertRW (spernerOriginalBillForm :: ringCtx) :=
  let K   : Term := .var 0
  let eK  : Term := .var 1
  let col : Term := .var 2
  let mot : Term := .var 3
  let mu  : Term := .var 4
  let w1  : Term := .var 10
  let w2  : Term := .var 11
  let w3  : Term := .var 12
  let A   : Term := .mul K (.mul t2 eK)
  let B   : Term := .mul K col
  let C   : Term := .mul K mot
  let lhs : Term := .mul K (.add (.add (.mul t2 eK) col) mot)
  let h1Lit : NNFForm := .neq (.add A (.succ w1)) mu
  let h2Lit : NNFForm := .neq (.add B w2) mu
  let h3Lit : NNFForm := .neq (.add C w3) mu
  let side1 : List NNFForm := h1Lit :: ringCtx
  let side2 : List NNFForm := h2Lit :: side1
  let side3 : List NNFForm := h3Lit :: side2
  have hs1 : noShadowSeq side1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hs2 : noShadowSeq side2 := noShadowSeq_cons_of rfl hs1
  have hs3 : noShadowSeq side3 := noShadowSeq_cons_of rfl hs2
  have hr3 : HasRing side3 := fun f hf =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
  let h1 : CertRW (.eq (.add A (.succ w1)) mu :: side3) := litHyp2 rfl rfl noShadowSeq_ringCtx
  let h2 : CertRW (.eq (.add B w2) mu :: side3)         := litHyp1 rfl hs1
  let h3 : CertRW (.eq (.add C w3) mu :: side3)         := litHyp0 hs2
  let wit : Term := .add (.add (.add w1 w2) w3) mu
  -- Step 1: distribute K * ((2*eK + col) + mot) = (A + B) + C
  let dK : CertRW (.eq lhs (.add (.add A B) C) :: side3) :=
    rTrans hs3 (rMulLDist hs3 hr3 K (.add (.mul t2 eK) col) mot (by decide) (by decide))
      (rAddCongL hs3 C (rMulLDist hs3 hr3 K (.mul t2 eK) col (by decide) (by decide)))
  -- Step 2: push S down through ((w1 + w2) + w3) + mu
  let sPush : CertRW (.eq (.succ wit) (.add (.add (.add (.succ w1) w2) w3) mu) :: side3) :=
    rSymm hs3
      (rTrans hs3 (rAddCongL hs3 mu (rAddCongL hs3 w3 (rAddSuccL hs3 hr3 w1 w2 (by decide))))
        (rTrans hs3 (rAddCongL hs3 mu (rAddSuccL hs3 hr3 (.add w1 w2) w3 (by decide)))
          (rAddSuccL hs3 hr3 (.add (.add w1 w2) w3) mu (by decide))))
  -- Step 3: combine lhs + S(wit) = (((A + B) + C) + (((S w1 + w2) + w3) + mu))
  let e1 : CertRW (.eq (.add lhs (.succ wit))
      (.add (.add (.add A B) C) (.add (.add (.add (.succ w1) w2) w3) mu)) :: side3) :=
    rAddCong hs3 dK sPush
  -- Step 4: peel off + mu on the right
  let e2 : CertRW (.eq (.add (.add (.add A B) C) (.add (.add (.add (.succ w1) w2) w3) mu))
      (.add (.add (.add (.add A B) C) (.add (.add (.succ w1) w2) w3)) mu) :: side3) :=
    rSymm hs3 (rAddAssoc hs3 hr3 (.add (.add A B) C) (.add (.add (.succ w1) w2) w3) mu (by decide) (by decide))
  -- Step 5: regroup ((A+B)+C) + ((S w1 + w2) + w3) = ((A+S w1) + (B+w2)) + (C+w3)
  let e3Inner : CertRW (.eq (.add (.add (.add A B) C) (.add (.add (.succ w1) w2) w3))
      (.add (.add (.add A (.succ w1)) (.add B w2)) (.add C w3)) :: side3) :=
    rTrans hs3
      (rAddFourMid hs3 hr3 (.add A B) C (.add (.succ w1) w2) w3 (by decide) (by decide) (by decide))
      (rAddCongL hs3 (.add C w3)
        (rAddFourMid hs3 hr3 A B (.succ w1) w2 (by decide) (by decide) (by decide)))
  -- Step 6: substitute h1, h2, h3 to get ((mu + mu) + mu) + mu
  let e4Inner : CertRW (.eq (.add (.add (.add A (.succ w1)) (.add B w2)) (.add C w3))
      (.add (.add mu mu) mu) :: side3) :=
    rAddCong hs3 (rAddCong hs3 h1 h2) h3
  let e34 : CertRW (.eq (.add (.add (.add (.add A B) C) (.add (.add (.succ w1) w2) w3)) mu)
      (.add (.add (.add mu mu) mu) mu) :: side3) :=
    rAddCongL hs3 mu (rTrans hs3 e3Inner e4Inner)
  -- Step 7: ((mu + mu) + mu) + mu = t4 * mu
  let e4mu : CertRW (.eq (.add (.add (.add mu mu) mu) mu) (.mul t4 mu) :: side3) :=
    rSymm hs3
      (rTrans hs3 (rMulSuccL hs3 hr3 t3 mu (by decide))
        (rAddCongL hs3 mu
          (rTrans hs3 (rMulSuccL hs3 hr3 t2 mu (by decide))
            (rAddCongL hs3 mu (rMulTwoL hs3 hr3 mu)))))
  let eqFull : CertRW (.eq (.add lhs (.succ wit)) (.mul t4 mu) :: side3) :=
    rTrans hs3 e1 (rTrans hs3 e2 (rTrans hs3 e34 e4mu))
  let pEx : CertRW (ltFormW 13 lhs (.mul t4 mu) :: side3) :=
    certExNumIntro 13 (.eq (.add lhs (.succ (.var 13))) (.mul t4 mu)) wit rfl rfl hs3
      (certCast (by simp [substNNF, substTerm, lhs, mu, wit, K, eK, col, mot, w1, w2, w3]) eqFull)
  let pC3 : CertRW (.or (notLeFormW 12 C mu) (ltFormW 13 lhs (.mul t4 mu)) :: side2) :=
    closeNotLe rfl hs2 (by decide) (fun q hq => by
      simp only [side2, side1, h2Lit, h1Lit, List.mem_cons] at hq
      rcases hq with rfl | rfl | hrc
      · decide
      · decide
      · exact not_mem_freeVars_ringCtx 12 q hrc) pEx
  let pC2 : CertRW (.or (notLeFormW 11 B mu)
                        (.or (notLeFormW 12 C mu) (ltFormW 13 lhs (.mul t4 mu))) :: side1) :=
    closeNotLe rfl hs1 (by decide) (fun q hq => by
      simp only [side1, h1Lit, List.mem_cons] at hq
      rcases hq with rfl | hrc
      · decide
      · exact not_mem_freeVars_ringCtx 11 q hrc) pC3
  let pC1 : CertRW (.or (notLtFormW 10 A mu)
                        (.or (notLeFormW 11 B mu)
                             (.or (notLeFormW 12 C mu) (ltFormW 13 lhs (.mul t4 mu)))) :: ringCtx) :=
    closeNotLt rfl noShadowSeq_ringCtx (by decide)
      (fun q hq => not_mem_freeVars_ringCtx 10 q hq) pC2
  rWrapAllVars [0, 1, 2, 3, 4] _ (by decide) (by decide) pC1

/-! ### S3 (`Tree3E11D4SpernerSpatialTriple`): Minimum-Radius Quadratic Area Reserve
    `∀ rMin rK, rMin ≤ rK → rMin * rMin ≤ rK * rK`. -/

def spernerQuadAreaReserveForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLeFormW 10 (.var 0) (.var 1))
         (leFormW 11 (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))

theorem spernerQuadAreaReserve_noShadowing :
    noShadowingNNF [] [] spernerQuadAreaReserveForm = true := by decide

def certSpernerQuadAreaReserveInRing : CertRW (spernerQuadAreaReserveForm :: ringCtx) :=
  let rMin : Term := .var 0
  let rK   : Term := .var 1
  let w1   : Term := .var 10
  let hLit : NNFForm := .neq (.add rMin w1) rK
  let side1 : List NNFForm := hLit :: ringCtx
  have hs1 : noShadowSeq side1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr1 : HasRing side1 := fun f hf => List.mem_cons_of_mem _ hf
  let h1 : CertRW (.eq (.add rMin w1) rK :: side1) := litHyp0 noShadowSeq_ringCtx
  let wit : Term := .add (.mul rMin w1) (.mul w1 rK)
  let e1 : CertRW (.eq (.add (.mul rMin rMin) wit)
      (.add (.add (.mul rMin rMin) (.mul rMin w1)) (.mul w1 rK)) :: side1) :=
    rSymm hs1 (rAddAssoc hs1 hr1 (.mul rMin rMin) (.mul rMin w1) (.mul w1 rK) (by decide) (by decide))
  let e2 : CertRW (.eq (.add (.add (.mul rMin rMin) (.mul rMin w1)) (.mul w1 rK))
      (.add (.mul rMin (.add rMin w1)) (.mul w1 rK)) :: side1) :=
    rAddCongL hs1 (.mul w1 rK) (rSymm hs1 (rMulLDist hs1 hr1 rMin rMin w1 (by decide) (by decide)))
  let e3 : CertRW (.eq (.add (.mul rMin (.add rMin w1)) (.mul w1 rK))
      (.add (.mul rMin rK) (.mul w1 rK)) :: side1) :=
    rAddCongL hs1 (.mul w1 rK) (rMulCongR hs1 rMin h1)
  let e4 : CertRW (.eq (.add (.mul rMin rK) (.mul w1 rK)) (.mul (.add rMin w1) rK) :: side1) :=
    rSymm hs1 (rMulRDist hs1 hr1 rMin w1 rK (by decide) (by decide) (by decide))
  let e5 : CertRW (.eq (.mul (.add rMin w1) rK) (.mul rK rK) :: side1) :=
    rMulCongL hs1 rK h1
  let eqFull : CertRW (.eq (.add (.mul rMin rMin) wit) (.mul rK rK) :: side1) :=
    rTrans hs1 e1 (rTrans hs1 e2 (rTrans hs1 e3 (rTrans hs1 e4 e5)))
  let pEx : CertRW (leFormW 11 (.mul rMin rMin) (.mul rK rK) :: side1) :=
    certExNumIntro 11 (.eq (.add (.mul rMin rMin) (.var 11)) (.mul rK rK)) wit rfl rfl hs1
      (certCast (by simp [substNNF, substTerm, rMin, rK, wit]) eqFull)
  let pC1 : CertRW (.or (notLeFormW 10 rMin rK) (leFormW 11 (.mul rMin rMin) (.mul rK rK)) :: ringCtx) :=
    closeNotLe rfl noShadowSeq_ringCtx (by decide)
      (fun q hq => not_mem_freeVars_ringCtx 10 q hq) pEx
  rWrapAllVars [0, 1] _ (by decide) (by decide) pC1

/-! ### S4 (`Tree3E11D4SpernerTripleRoots.reserves`): Fubini Triple-Overlap Reserve
    `∀ A v, 0 < A → A * v < A * (2 * (v + 1))`. -/

def spernerOverlapReserveForm : NNFForm :=
  wrapAllVars [0, 1]
    (.or (notLtFormW 10 .zero (.var 0))
         (ltFormW 11 (.mul (.var 0) (.var 1)) (.mul (.var 0) (.mul t2 (.succ (.var 1))))))

theorem spernerOverlapReserve_noShadowing :
    noShadowingNNF [] [] spernerOverlapReserveForm = true := by decide

def certSpernerOverlapReserveInRing : CertRW (spernerOverlapReserveForm :: ringCtx) :=
  let A  : Term := .var 0
  let v  : Term := .var 1
  let w1 : Term := .var 10
  let hLit : NNFForm := .neq (.add .zero (.succ w1)) A
  let side1 : List NNFForm := hLit :: ringCtx
  have hs1 : noShadowSeq side1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr1 : HasRing side1 := fun f hf => List.mem_cons_of_mem _ hf
  let h1 : CertRW (.eq (.add .zero (.succ w1)) A :: side1) := litHyp0 noShadowSeq_ringCtx
  let hSw1 : CertRW (.eq (.succ w1) A :: side1) :=
    rTrans hs1 (rSymm hs1 (rAddZeroL hs1 hr1 (.succ w1))) h1
  let wit : Term := .add (.mul A (.succ v)) w1
  let e1 : CertRW (.eq (.add (.mul A v) (.succ wit))
      (.add (.mul A v) (.add (.mul A (.succ v)) (.succ w1))) :: side1) :=
    rAddCongR hs1 (.mul A v) (rSymm hs1 (rAddSuccR hs1 (.mul A (.succ v)) w1))
  let e2 : CertRW (.eq (.add (.mul A v) (.add (.mul A (.succ v)) (.succ w1)))
      (.add (.mul A v) (.add (.mul A (.succ v)) A)) :: side1) :=
    rAddCongR hs1 (.mul A v) (rAddCongR hs1 (.mul A (.succ v)) hSw1)
  let e3 : CertRW (.eq (.add (.mul A v) (.add (.mul A (.succ v)) A))
      (.add (.add (.mul A v) (.mul A (.succ v))) A) :: side1) :=
    rSymm hs1 (rAddAssoc hs1 hr1 (.mul A v) (.mul A (.succ v)) A (by decide) (by decide))
  let e4 : CertRW (.eq (.add (.add (.mul A v) (.mul A (.succ v))) A)
      (.add (.mul A (.add v (.succ v))) A) :: side1) :=
    rAddCongL hs1 A (rSymm hs1 (rMulLDist hs1 hr1 A v (.succ v) (by decide) (by decide)))
  let e5 : CertRW (.eq (.add (.mul A (.add v (.succ v))) A)
      (.mul A (.succ (.add v (.succ v)))) :: side1) :=
    rSymm hs1 (rMulSuccR hs1 A (.add v (.succ v)))
  let eInner : CertRW (.eq (.succ (.add v (.succ v))) (.mul t2 (.succ v)) :: side1) :=
    rTrans hs1 (rSymm hs1 (rAddSuccL hs1 hr1 v (.succ v) (by decide)))
      (rSymm hs1 (rMulTwoL hs1 hr1 (.succ v)))
  let e6 : CertRW (.eq (.mul A (.succ (.add v (.succ v)))) (.mul A (.mul t2 (.succ v))) :: side1) :=
    rMulCongR hs1 A eInner
  let eqFull : CertRW (.eq (.add (.mul A v) (.succ wit)) (.mul A (.mul t2 (.succ v))) :: side1) :=
    rTrans hs1 e1 (rTrans hs1 e2 (rTrans hs1 e3 (rTrans hs1 e4 (rTrans hs1 e5 e6))))
  let pEx : CertRW (ltFormW 11 (.mul A v) (.mul A (.mul t2 (.succ v))) :: side1) :=
    certExNumIntro 11 (.eq (.add (.mul A v) (.succ (.var 11))) (.mul A (.mul t2 (.succ v)))) wit rfl rfl hs1
      (certCast (by simp [substNNF, substTerm, A, v, wit]) eqFull)
  let pC1 : CertRW (.or (notLtFormW 10 .zero A)
                        (ltFormW 11 (.mul A v) (.mul A (.mul t2 (.succ v)))) :: ringCtx) :=
    closeNotLt rfl noShadowSeq_ringCtx (by decide)
      (fun q hq => not_mem_freeVars_ringCtx 10 q hq) pEx
  rWrapAllVars [0, 1] _ (by decide) (by decide) pC1

/-! ### S5 (`Tree3E11D4SpernerTripleRoots` & `Tree3E11D4SpernerMesoscopicEdges`):
    3-Copy Crop-Error Tail-Persistence Retention:
    `∀ v e c, 2 * v ≤ c → 8 * e < c → 8 * (v + 3 * e) < 8 * c`. -/

def spernerTailRetentionForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (notLeFormW 10 (.mul t2 (.var 0)) (.var 2))
         (.or (notLtFormW 11 (.mul t8 (.var 1)) (.var 2))
              (ltFormW 12 (.mul t8 (.add (.var 0) (.mul t3 (.var 1)))) (.mul t8 (.var 2)))))

theorem spernerTailRetention_noShadowing :
    noShadowingNNF [] [] spernerTailRetentionForm = true := by decide

def certSpernerTailRetentionInRing : CertRW (spernerTailRetentionForm :: ringCtx) :=
  let v  : Term := .var 0
  let e  : Term := .var 1
  let c  : Term := .var 2
  let w1 : Term := .var 10
  let w2 : Term := .var 11
  let h1Lit : NNFForm := .neq (.add (.mul t2 v) w1) c
  let h2Lit : NNFForm := .neq (.add (.mul t8 e) (.succ w2)) c
  let side1 : List NNFForm := h1Lit :: ringCtx
  let side2 : List NNFForm := h2Lit :: side1
  have hs1 : noShadowSeq side1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hs2 : noShadowSeq side2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing side2 := fun f hf =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)
  let h1 : CertRW (.eq (.add (.mul t2 v) w1) c :: side2) := litHyp1 rfl noShadowSeq_ringCtx
  let h2 : CertRW (.eq (.add (.mul t8 e) (.succ w2)) c :: side2) := litHyp0 hs1
  let wit : Term := .add (.add (.mul t4 w1) (.add (.mul t2 (.succ w2)) w2)) c
  -- Step 1: 8 * (v + 3*e) = 4*(2*v) + 3*(8*e)
  let d8v : CertRW (.eq (.mul t8 v) (.mul t4 (.mul t2 v)) :: side2) :=
    rTrans hs2 (rMulCongL hs2 v (rMulComm hs2 hr2 t2 t4 (by decide)))
      (rMulAssoc hs2 hr2 t4 t2 v (by decide) (by decide))
  let d8e : CertRW (.eq (.mul t8 (.mul t3 e)) (.mul t3 (.mul t8 e)) :: side2) :=
    rMulLeftComm hs2 hr2 t8 t3 e (by decide) (by decide)
  let dLhs : CertRW (.eq (.mul t8 (.add v (.mul t3 e)))
      (.add (.mul t4 (.mul t2 v)) (.mul t3 (.mul t8 e))) :: side2) :=
    rTrans hs2 (rMulLDist hs2 hr2 t8 v (.mul t3 e) (by decide) (by decide))
      (rAddCong hs2 d8v d8e)
  -- Step 2: S(wit) = (4*w1 + 3*S(w2)) + c
  let e3Sw2 : CertRW (.eq (.succ (.add (.mul t2 (.succ w2)) w2)) (.mul t3 (.succ w2)) :: side2) :=
    rTrans hs2 (rSymm hs2 (rAddSuccR hs2 (.mul t2 (.succ w2)) w2))
      (rSymm hs2 (rMulSuccL hs2 hr2 t2 (.succ w2) (by decide)))
  let sPush : CertRW (.eq (.succ wit) (.add (.add (.mul t4 w1) (.mul t3 (.succ w2))) c) :: side2) :=
    rTrans hs2
      (rSymm hs2 (rAddSuccL hs2 hr2 (.add (.mul t4 w1) (.add (.mul t2 (.succ w2)) w2)) c (by decide)))
      (rAddCongL hs2 c
        (rTrans hs2 (rSymm hs2 (rAddSuccR hs2 (.mul t4 w1) (.add (.mul t2 (.succ w2)) w2)))
          (rAddCongR hs2 (.mul t4 w1) e3Sw2)))
  -- Step 3: combine lhs + S(wit) and peel + c
  let e1 : CertRW (.eq (.add (.mul t8 (.add v (.mul t3 e))) (.succ wit))
      (.add (.add (.mul t4 (.mul t2 v)) (.mul t3 (.mul t8 e)))
            (.add (.add (.mul t4 w1) (.mul t3 (.succ w2))) c)) :: side2) :=
    rAddCong hs2 dLhs sPush
  let e2 : CertRW (.eq (.add (.add (.mul t4 (.mul t2 v)) (.mul t3 (.mul t8 e)))
                             (.add (.add (.mul t4 w1) (.mul t3 (.succ w2))) c))
      (.add (.add (.add (.mul t4 (.mul t2 v)) (.mul t3 (.mul t8 e)))
                  (.add (.mul t4 w1) (.mul t3 (.succ w2)))) c) :: side2) :=
    rSymm hs2 (rAddAssoc hs2 hr2 (.add (.mul t4 (.mul t2 v)) (.mul t3 (.mul t8 e)))
      (.add (.mul t4 w1) (.mul t3 (.succ w2))) c (by decide) (by decide))
  -- Step 4: regroup (4*(2v) + 3*(8e)) + (4*w1 + 3*S w2) = 4*c + 3*c
  let e3Inner : CertRW (.eq (.add (.add (.mul t4 (.mul t2 v)) (.mul t3 (.mul t8 e)))
                                  (.add (.mul t4 w1) (.mul t3 (.succ w2))))
      (.add (.mul t4 c) (.mul t3 c)) :: side2) :=
    rTrans hs2
      (rAddFourMid hs2 hr2 (.mul t4 (.mul t2 v)) (.mul t3 (.mul t8 e))
        (.mul t4 w1) (.mul t3 (.succ w2)) (by decide) (by decide) (by decide))
      (rAddCong hs2
        (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 t4 (.mul t2 v) w1 (by decide) (by decide)))
          (rMulCongR hs2 t4 h1))
        (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 t3 (.mul t8 e) (.succ w2) (by decide) (by decide)))
          (rMulCongR hs2 t3 h2)))
  let e3 : CertRW (.eq (.add (.add (.add (.mul t4 (.mul t2 v)) (.mul t3 (.mul t8 e)))
                                   (.add (.mul t4 w1) (.mul t3 (.succ w2)))) c)
      (.add (.add (.mul t4 c) (.mul t3 c)) c) :: side2) :=
    rAddCongL hs2 c e3Inner
  -- Step 5: (4*c + 3*c) + c = 4*c + 4*c = 2*(4*c) = (2*4)*c = 8*c
  let e4 : CertRW (.eq (.add (.add (.mul t4 c) (.mul t3 c)) c) (.mul t8 c) :: side2) :=
    rTrans hs2 (rAddAssoc hs2 hr2 (.mul t4 c) (.mul t3 c) c (by decide) (by decide))
      (rTrans hs2 (rAddCongR hs2 (.mul t4 c) (rSymm hs2 (rMulSuccL hs2 hr2 t3 c (by decide))))
        (rTrans hs2 (rSymm hs2 (rMulTwoL hs2 hr2 (.mul t4 c)))
          (rSymm hs2 (rMulAssoc hs2 hr2 t2 t4 c (by decide) (by decide)))))
  let eqFull : CertRW (.eq (.add (.mul t8 (.add v (.mul t3 e))) (.succ wit)) (.mul t8 c) :: side2) :=
    rTrans hs2 e1 (rTrans hs2 e2 (rTrans hs2 e3 e4))
  let pEx : CertRW (ltFormW 12 (.mul t8 (.add v (.mul t3 e))) (.mul t8 c) :: side2) :=
    certExNumIntro 12 (.eq (.add (.mul t8 (.add v (.mul t3 e))) (.succ (.var 12))) (.mul t8 c)) wit
      rfl rfl hs2 (certCast (by simp [substNNF, substTerm, v, e, c, wit]) eqFull)
  let pC2 : CertRW (.or (notLtFormW 11 (.mul t8 e) c)
                        (ltFormW 12 (.mul t8 (.add v (.mul t3 e))) (.mul t8 c)) :: side1) :=
    closeNotLt rfl hs1 (by decide) (fun q hq => by
      simp only [side1, h1Lit, List.mem_cons] at hq
      rcases hq with rfl | hrc
      · decide
      · exact not_mem_freeVars_ringCtx 11 q hrc) pEx
  let pC1 : CertRW (.or (notLeFormW 10 (.mul t2 v) c)
                        (.or (notLtFormW 11 (.mul t8 e) c)
                             (ltFormW 12 (.mul t8 (.add v (.mul t3 e))) (.mul t8 c))) :: ringCtx) :=
    closeNotLe rfl noShadowSeq_ringCtx (by decide)
      (fun q hq => not_mem_freeVars_ringCtx 10 q hq) pC2
  rWrapAllVars [0, 1, 2] _ (by decide) (by decide) pC1

/-! ### S6 (`Tree3E11D4SpernerMesoscopicEdges`): Mesoscopic Edge Ball Inclusion
    `∀ d r h, 16 * r < d → 8 * h < d → 16 * (r + h) < 4 * d`. -/

def spernerMesoscopicBallForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (notLtFormW 10 (.mul t16 (.var 1)) (.var 0))
         (.or (notLtFormW 11 (.mul t8 (.var 2)) (.var 0))
              (ltFormW 12 (.mul t16 (.add (.var 1) (.var 2))) (.mul t4 (.var 0)))))

theorem spernerMesoscopicBall_noShadowing :
    noShadowingNNF [] [] spernerMesoscopicBallForm = true := by decide

def certSpernerMesoscopicBallInRing : CertRW (spernerMesoscopicBallForm :: ringCtx) :=
  let d  : Term := .var 0
  let r  : Term := .var 1
  let h  : Term := .var 2
  let w1 : Term := .var 10
  let w2 : Term := .var 11
  let h1Lit : NNFForm := .neq (.add (.mul t16 r) (.succ w1)) d
  let h2Lit : NNFForm := .neq (.add (.mul t8 h) (.succ w2)) d
  let side1 : List NNFForm := h1Lit :: ringCtx
  let side2 : List NNFForm := h2Lit :: side1
  have hs1 : noShadowSeq side1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hs2 : noShadowSeq side2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing side2 := fun f hf =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)
  let h1 : CertRW (.eq (.add (.mul t16 r) (.succ w1)) d :: side2) := litHyp1 rfl noShadowSeq_ringCtx
  let h2 : CertRW (.eq (.add (.mul t8 h) (.succ w2)) d :: side2)  := litHyp0 hs1
  let wit : Term := .add (.add w1 (.mul t2 (.succ w2))) d
  -- Step 1: 16 * (r + h) = 16*r + 2*(8*h)
  let dLhs : CertRW (.eq (.mul t16 (.add r h)) (.add (.mul t16 r) (.mul t2 (.mul t8 h))) :: side2) :=
    rTrans hs2 (rMulLDist hs2 hr2 t16 r h (by decide) (by decide))
      (rAddCongR hs2 (.mul t16 r) (rMulAssoc hs2 hr2 t2 t8 h (by decide) (by decide)))
  -- Step 2: S(wit) = (S w1 + 2*(S w2)) + d
  let sPush : CertRW (.eq (.succ wit) (.add (.add (.succ w1) (.mul t2 (.succ w2))) d) :: side2) :=
    rSymm hs2
      (rTrans hs2 (rAddCongL hs2 d (rAddSuccL hs2 hr2 w1 (.mul t2 (.succ w2)) (by decide)))
        (rAddSuccL hs2 hr2 (.add w1 (.mul t2 (.succ w2))) d (by decide)))
  -- Step 3: combine and peel + d
  let e1 : CertRW (.eq (.add (.mul t16 (.add r h)) (.succ wit))
      (.add (.add (.mul t16 r) (.mul t2 (.mul t8 h)))
            (.add (.add (.succ w1) (.mul t2 (.succ w2))) d)) :: side2) :=
    rAddCong hs2 dLhs sPush
  let e2 : CertRW (.eq (.add (.add (.mul t16 r) (.mul t2 (.mul t8 h)))
                             (.add (.add (.succ w1) (.mul t2 (.succ w2))) d))
      (.add (.add (.add (.mul t16 r) (.mul t2 (.mul t8 h)))
                  (.add (.succ w1) (.mul t2 (.succ w2)))) d) :: side2) :=
    rSymm hs2 (rAddAssoc hs2 hr2 (.add (.mul t16 r) (.mul t2 (.mul t8 h)))
      (.add (.succ w1) (.mul t2 (.succ w2))) d (by decide) (by decide))
  -- Step 4: regroup = (d + 2*d) + d
  let e3Inner : CertRW (.eq (.add (.add (.mul t16 r) (.mul t2 (.mul t8 h)))
                                  (.add (.succ w1) (.mul t2 (.succ w2))))
      (.add d (.mul t2 d)) :: side2) :=
    rTrans hs2
      (rAddFourMid hs2 hr2 (.mul t16 r) (.mul t2 (.mul t8 h))
        (.succ w1) (.mul t2 (.succ w2)) (by decide) (by decide) (by decide))
      (rAddCong hs2 h1
        (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 t2 (.mul t8 h) (.succ w2) (by decide) (by decide)))
          (rMulCongR hs2 t2 h2)))
  let e3 : CertRW (.eq (.add (.add (.add (.mul t16 r) (.mul t2 (.mul t8 h)))
                                   (.add (.succ w1) (.mul t2 (.succ w2)))) d)
      (.add (.add d (.mul t2 d)) d) :: side2) :=
    rAddCongL hs2 d e3Inner
  -- Step 5: (d + 2*d) + d = 3*d + d = 4*d
  let e4 : CertRW (.eq (.add (.add d (.mul t2 d)) d) (.mul t4 d) :: side2) :=
    rTrans hs2
      (rAddCongL hs2 d
        (rTrans hs2 (rAddComm hs2 hr2 d (.mul t2 d) (by decide))
          (rSymm hs2 (rMulSuccL hs2 hr2 t2 d (by decide)))))
      (rSymm hs2 (rMulSuccL hs2 hr2 t3 d (by decide)))
  let eqFull : CertRW (.eq (.add (.mul t16 (.add r h)) (.succ wit)) (.mul t4 d) :: side2) :=
    rTrans hs2 e1 (rTrans hs2 e2 (rTrans hs2 e3 e4))
  let pEx : CertRW (ltFormW 12 (.mul t16 (.add r h)) (.mul t4 d) :: side2) :=
    certExNumIntro 12 (.eq (.add (.mul t16 (.add r h)) (.succ (.var 12))) (.mul t4 d)) wit
      rfl rfl hs2 (certCast (by simp [substNNF, substTerm, d, r, h, wit]) eqFull)
  let pC2 : CertRW (.or (notLtFormW 11 (.mul t8 h) d)
                        (ltFormW 12 (.mul t16 (.add r h)) (.mul t4 d)) :: side1) :=
    closeNotLt rfl hs1 (by decide) (fun q hq => by
      simp only [side1, h1Lit, List.mem_cons] at hq
      rcases hq with rfl | hrc
      · decide
      · exact not_mem_freeVars_ringCtx 11 q hrc) pEx
  let pC1 : CertRW (.or (notLtFormW 10 (.mul t16 r) d)
                        (.or (notLtFormW 11 (.mul t8 h) d)
                             (ltFormW 12 (.mul t16 (.add r h)) (.mul t4 d))) :: ringCtx) :=
    closeNotLt rfl noShadowSeq_ringCtx (by decide)
      (fun q hq => not_mem_freeVars_ringCtx 10 q hq) pC2
  rWrapAllVars [0, 1, 2] _ (by decide) (by decide) pC1

/-! ### S7 (`Tree3E11D4SpernerTripleGeometry.sameWindow`): Common Mesoscopic Window Inclusion
    `∀ d h z, 8 * h < d → 4 * z ≤ d → 8 * (h + z) < 3 * d`. -/

def spernerSameWindowForm : NNFForm :=
  wrapAllVars [0, 1, 2]
    (.or (notLtFormW 10 (.mul t8 (.var 1)) (.var 0))
         (.or (notLeFormW 11 (.mul t4 (.var 2)) (.var 0))
              (ltFormW 12 (.mul t8 (.add (.var 1) (.var 2))) (.mul t3 (.var 0)))))

theorem spernerSameWindow_noShadowing :
    noShadowingNNF [] [] spernerSameWindowForm = true := by decide

def certSpernerSameWindowInRing : CertRW (spernerSameWindowForm :: ringCtx) :=
  let d  : Term := .var 0
  let h  : Term := .var 1
  let z  : Term := .var 2
  let w1 : Term := .var 10
  let w2 : Term := .var 11
  let h1Lit : NNFForm := .neq (.add (.mul t8 h) (.succ w1)) d
  let h2Lit : NNFForm := .neq (.add (.mul t4 z) w2) d
  let side1 : List NNFForm := h1Lit :: ringCtx
  let side2 : List NNFForm := h2Lit :: side1
  have hs1 : noShadowSeq side1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hs2 : noShadowSeq side2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing side2 := fun f hf =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)
  let h1 : CertRW (.eq (.add (.mul t8 h) (.succ w1)) d :: side2) := litHyp1 rfl noShadowSeq_ringCtx
  let h2 : CertRW (.eq (.add (.mul t4 z) w2) d :: side2)         := litHyp0 hs1
  let wit : Term := .add w1 (.mul t2 w2)
  let dLhs : CertRW (.eq (.mul t8 (.add h z)) (.add (.mul t8 h) (.mul t2 (.mul t4 z))) :: side2) :=
    rTrans hs2 (rMulLDist hs2 hr2 t8 h z (by decide) (by decide))
      (rAddCongR hs2 (.mul t8 h) (rMulAssoc hs2 hr2 t2 t4 z (by decide) (by decide)))
  let sPush : CertRW (.eq (.succ wit) (.add (.succ w1) (.mul t2 w2)) :: side2) :=
    rSymm hs2 (rAddSuccL hs2 hr2 w1 (.mul t2 w2) (by decide))
  let e1 : CertRW (.eq (.add (.mul t8 (.add h z)) (.succ wit))
      (.add (.add (.mul t8 h) (.mul t2 (.mul t4 z))) (.add (.succ w1) (.mul t2 w2))) :: side2) :=
    rAddCong hs2 dLhs sPush
  let e2 : CertRW (.eq (.add (.add (.mul t8 h) (.mul t2 (.mul t4 z))) (.add (.succ w1) (.mul t2 w2)))
      (.add d (.mul t2 d)) :: side2) :=
    rTrans hs2
      (rAddFourMid hs2 hr2 (.mul t8 h) (.mul t2 (.mul t4 z)) (.succ w1) (.mul t2 w2) (by decide) (by decide) (by decide))
      (rAddCong hs2 h1
        (rTrans hs2 (rSymm hs2 (rMulLDist hs2 hr2 t2 (.mul t4 z) w2 (by decide) (by decide)))
          (rMulCongR hs2 t2 h2)))
  let e3 : CertRW (.eq (.add d (.mul t2 d)) (.mul t3 d) :: side2) :=
    rTrans hs2 (rAddComm hs2 hr2 d (.mul t2 d) (by decide))
      (rSymm hs2 (rMulSuccL hs2 hr2 t2 d (by decide)))
  let eqFull : CertRW (.eq (.add (.mul t8 (.add h z)) (.succ wit)) (.mul t3 d) :: side2) :=
    rTrans hs2 e1 (rTrans hs2 e2 e3)
  let pEx : CertRW (ltFormW 12 (.mul t8 (.add h z)) (.mul t3 d) :: side2) :=
    certExNumIntro 12 (.eq (.add (.mul t8 (.add h z)) (.succ (.var 12))) (.mul t3 d)) wit
      rfl rfl hs2 (certCast (by simp [substNNF, substTerm, d, h, z, wit]) eqFull)
  let pC2 : CertRW (.or (notLeFormW 11 (.mul t4 z) d)
                        (ltFormW 12 (.mul t8 (.add h z)) (.mul t3 d)) :: side1) :=
    closeNotLe rfl hs1 (by decide) (fun q hq => by
      simp only [side1, h1Lit, List.mem_cons] at hq
      rcases hq with rfl | hrc
      · decide
      · exact not_mem_freeVars_ringCtx 11 q hrc) pEx
  let pC1 : CertRW (.or (notLtFormW 10 (.mul t8 h) d)
                        (.or (notLeFormW 11 (.mul t4 z) d)
                             (ltFormW 12 (.mul t8 (.add h z)) (.mul t3 d))) :: ringCtx) :=
    closeNotLt rfl noShadowSeq_ringCtx (by decide)
      (fun q hq => not_mem_freeVars_ringCtx 10 q hq) pC2
  rWrapAllVars [0, 1, 2] _ (by decide) (by decide) pC1

/-! ### S8 (`Tree3E11D4SpernerMixedTriangle.fees` fibre budget):
    `∀ τ B D s, 0 < τ → τ * (4 * ((1 + B) + D)) = s → B * τ + τ * D < s`. -/

def spernerMixedFibreFeeForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (notLtFormW 10 .zero (.var 0))
         (.or (.neq (.mul (.var 0) (.mul t4 (.add (.add t1 (.var 1)) (.var 2)))) (.var 3))
              (ltFormW 11 (.add (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 2))) (.var 3))))

theorem spernerMixedFibreFee_noShadowing :
    noShadowingNNF [] [] spernerMixedFibreFeeForm = true := by decide

def certSpernerMixedFibreFeeInRing : CertRW (spernerMixedFibreFeeForm :: ringCtx) :=
  let τ  : Term := .var 0
  let B  : Term := .var 1
  let D  : Term := .var 2
  let s  : Term := .var 3
  let w1 : Term := .var 10
  let sum1BD : Term := .add (.add t1 B) D
  let tauSum : Term := .mul τ sum1BD
  let h1Lit : NNFForm := .neq (.add .zero (.succ w1)) τ
  let h2Lit : NNFForm := .neq (.mul τ (.mul t4 sum1BD)) s
  let side1 : List NNFForm := h1Lit :: ringCtx
  let side2 : List NNFForm := h2Lit :: side1
  have hs1 : noShadowSeq side1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hs2 : noShadowSeq side2 := noShadowSeq_cons_of rfl hs1
  have hr2 : HasRing side2 := fun f hf =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf)
  let h1 : CertRW (.eq (.add .zero (.succ w1)) τ :: side2) := litHyp1 rfl noShadowSeq_ringCtx
  let h2 : CertRW (.eq (.mul τ (.mul t4 sum1BD)) s :: side2) := litHyp0 hs1
  let hSw1 : CertRW (.eq (.succ w1) τ :: side2) :=
    rTrans hs2 (rSymm hs2 (rAddZeroL hs2 hr2 (.succ w1))) h1
  let wit : Term := .add (.mul t3 tauSum) w1
  -- Step 1: S(wit) = 3 * tauSum + τ
  let eWit : CertRW (.eq (.succ wit) (.add (.mul t3 tauSum) τ) :: side2) :=
    rTrans hs2 (rSymm hs2 (rAddSuccR hs2 (.mul t3 tauSum) w1))
      (rAddCongR hs2 (.mul t3 tauSum) hSw1)
  -- Step 2: (B*τ + τ*D) + (3*tauSum + τ) = 3*tauSum + (τ + (B*τ + τ*D))
  let e1 : CertRW (.eq (.add (.add (.mul B τ) (.mul τ D)) (.succ wit))
      (.add (.add (.mul B τ) (.mul τ D)) (.add (.mul t3 tauSum) τ)) :: side2) :=
    rAddCongR hs2 (.add (.mul B τ) (.mul τ D)) eWit
  let e2 : CertRW (.eq (.add (.add (.mul B τ) (.mul τ D)) (.add (.mul t3 tauSum) τ))
      (.add (.mul t3 tauSum) (.add τ (.add (.mul B τ) (.mul τ D)))) :: side2) :=
    rTrans hs2
      (rAddLeftComm hs2 hr2 (.add (.mul B τ) (.mul τ D)) (.mul t3 tauSum) τ (by decide) (by decide))
      (rAddCongR hs2 (.mul t3 tauSum)
        (rAddComm hs2 hr2 (.add (.mul B τ) (.mul τ D)) τ (by decide)))
  -- Step 3: τ + (B*τ + τ*D) = tauSum
  let eTauSum : CertRW (.eq (.add τ (.add (.mul B τ) (.mul τ D))) tauSum :: side2) :=
    rTrans hs2
      (rSymm hs2 (rAddAssoc hs2 hr2 τ (.mul B τ) (.mul τ D) (by decide) (by decide)))
      (rTrans hs2
        (rAddCongL hs2 (.mul τ D)
          (rTrans hs2
            (rAddCong hs2 (rSymm hs2 (rMulOneR hs2 hr2 τ (by decide)))
              (rMulComm hs2 hr2 B τ (by decide)))
            (rSymm hs2 (rMulLDist hs2 hr2 τ t1 B (by decide) (by decide)))))
        (rSymm hs2 (rMulLDist hs2 hr2 τ (.add t1 B) D (by decide) (by decide))))
  -- Step 4: 3*tauSum + tauSum = 4*tauSum = τ*(4*sum1BD) = s
  let e3 : CertRW (.eq (.add (.mul t3 tauSum) (.add τ (.add (.mul B τ) (.mul τ D))))
      (.mul t4 tauSum) :: side2) :=
    rTrans hs2 (rAddCongR hs2 (.mul t3 tauSum) eTauSum)
      (rSymm hs2 (rMulSuccL hs2 hr2 t3 tauSum (by decide)))
  let e4 : CertRW (.eq (.mul t4 tauSum) s :: side2) :=
    rTrans hs2 (rMulLeftComm hs2 hr2 t4 τ sum1BD (by decide) (by decide)) h2
  let eqFull : CertRW (.eq (.add (.add (.mul B τ) (.mul τ D)) (.succ wit)) s :: side2) :=
    rTrans hs2 e1 (rTrans hs2 e2 (rTrans hs2 e3 e4))
  let pEx : CertRW (ltFormW 11 (.add (.mul B τ) (.mul τ D)) s :: side2) :=
    certExNumIntro 11 (.eq (.add (.add (.mul B τ) (.mul τ D)) (.succ (.var 11))) s) wit
      rfl rfl hs2 (certCast (by simp [substNNF, substTerm, τ, B, D, s, wit, tauSum, sum1BD]) eqFull)
  let pC2 : CertRW (.or h2Lit (ltFormW 11 (.add (.mul B τ) (.mul τ D)) s) :: side1) :=
    closeNeqPrem rfl hs1 pEx
  let pC1 : CertRW (.or (notLtFormW 10 .zero τ)
                        (.or h2Lit (ltFormW 11 (.add (.mul B τ) (.mul τ D)) s)) :: ringCtx) :=
    closeNotLt rfl noShadowSeq_ringCtx (by decide)
      (fun q hq => not_mem_freeVars_ringCtx 10 q hq) pC2
  rWrapAllVars [0, 1, 2, 3] _ (by decide) (by decide) pC1

/-! ### S9 (`Tree3E11D4SpernerMixedTriangle.fees` E3 error budget):
    `∀ ep R ee τ, ep * (4 * (1 + R)) ≤ ee * τ → 3 * (ep * R) ≤ ee * τ`. -/

def spernerMixedE3BudgetForm : NNFForm :=
  wrapAllVars [0, 1, 2, 3]
    (.or (notLeFormW 10 (.mul (.var 0) (.mul t4 (.add t1 (.var 1)))) (.mul (.var 2) (.var 3)))
         (leFormW 11 (.mul t3 (.mul (.var 0) (.var 1))) (.mul (.var 2) (.var 3))))

theorem spernerMixedE3Budget_noShadowing :
    noShadowingNNF [] [] spernerMixedE3BudgetForm = true := by decide

def certSpernerMixedE3BudgetInRing : CertRW (spernerMixedE3BudgetForm :: ringCtx) :=
  let ep : Term := .var 0
  let R  : Term := .var 1
  let ee : Term := .var 2
  let τ  : Term := .var 3
  let w1 : Term := .var 10
  let epR : Term := .mul ep R
  let hLit : NNFForm := .neq (.add (.mul ep (.mul t4 (.add t1 R))) w1) (.mul ee τ)
  let side1 : List NNFForm := hLit :: ringCtx
  have hs1 : noShadowSeq side1 := noShadowSeq_cons_of rfl noShadowSeq_ringCtx
  have hr1 : HasRing side1 := fun f hf => List.mem_cons_of_mem _ hf
  let h1 : CertRW (.eq (.add (.mul ep (.mul t4 (.add t1 R))) w1) (.mul ee τ) :: side1) :=
    litHyp0 noShadowSeq_ringCtx
  let wit : Term := .add (.add epR (.mul t4 ep)) w1
  -- Step 1: 3*(ep*R) + ((ep*R + 4*ep) + w1) = ((3*(ep*R) + ep*R) + 4*ep) + w1
  let e1 : CertRW (.eq (.add (.mul t3 epR) wit)
      (.add (.add (.add (.mul t3 epR) epR) (.mul t4 ep)) w1) :: side1) :=
    rTrans hs1
      (rSymm hs1 (rAddAssoc hs1 hr1 (.mul t3 epR) (.add epR (.mul t4 ep)) w1 (by decide) (by decide)))
      (rAddCongL hs1 w1
        (rSymm hs1 (rAddAssoc hs1 hr1 (.mul t3 epR) epR (.mul t4 ep) (by decide) (by decide))))
  -- Step 2: (3*(ep*R) + ep*R) + 4*ep = 4*(ep*(1 + R)) = ep*(4*(1 + R))
  let e2Inner : CertRW (.eq (.add (.add (.mul t3 epR) epR) (.mul t4 ep))
      (.mul ep (.mul t4 (.add t1 R))) :: side1) :=
    rTrans hs1 (rAddCongL hs1 (.mul t4 ep) (rSymm hs1 (rMulSuccL hs1 hr1 t3 epR (by decide))))
      (rTrans hs1 (rAddComm hs1 hr1 (.mul t4 epR) (.mul t4 ep) (by decide))
        (rTrans hs1 (rSymm hs1 (rMulLDist hs1 hr1 t4 ep epR (by decide) (by decide)))
          (rTrans hs1
            (rMulCongR hs1 t4
              (rTrans hs1 (rAddCongL hs1 epR (rSymm hs1 (rMulOneR hs1 hr1 ep (by decide))))
                (rSymm hs1 (rMulLDist hs1 hr1 ep t1 R (by decide) (by decide)))))
            (rMulLeftComm hs1 hr1 t4 ep (.add t1 R) (by decide) (by decide)))))
  let eqFull : CertRW (.eq (.add (.mul t3 epR) wit) (.mul ee τ) :: side1) :=
    rTrans hs1 e1 (rTrans hs1 (rAddCongL hs1 w1 e2Inner) h1)
  let pEx : CertRW (leFormW 11 (.mul t3 epR) (.mul ee τ) :: side1) :=
    certExNumIntro 11 (.eq (.add (.mul t3 epR) (.var 11)) (.mul ee τ)) wit rfl rfl hs1
      (certCast (by simp [substNNF, substTerm, ep, R, ee, τ, epR, wit]) eqFull)
  let pC1 : CertRW (.or (notLeFormW 10 (.mul ep (.mul t4 (.add t1 R))) (.mul ee τ))
                        (leFormW 11 (.mul t3 epR) (.mul ee τ)) :: ringCtx) :=
    closeNotLe rfl noShadowSeq_ringCtx (by decide)
      (fun q hq => not_mem_freeVars_ringCtx 10 q hq) pEx
  rWrapAllVars [0, 1, 2, 3] _ (by decide) (by decide) pC1

/-! ### S10 (`b3d7ff44` Concrete Discrete Parameter Clearances):
    `(5 * 1 + 3 = 8) ∧ (4 * ((2 + 4) + 4) < 8 * 8) ∧ ((3 + 1) + 3 * 8 ≤ 5 * 8 + 2)`. -/

def spernerThresholdFloorForm : NNFForm :=
  .eq (.add (.mul t5 t1) t3) t8

def spernerBillFractionForm : NNFForm :=
  ltFormW 10 (.mul t4 (.add (.add t2 t4) t4)) (.mul t8 t8)

def spernerFitRoomClearanceForm : NNFForm :=
  leFormW 11 (.add (.add t3 t1) (.mul t3 t8)) (.add (.mul t5 t8) t2)

def spernerConcreteClearanceForm : NNFForm :=
  .and spernerThresholdFloorForm (.and spernerBillFractionForm spernerFitRoomClearanceForm)

theorem spernerConcreteClearance_noShadowing :
    noShadowingNNF [] [] spernerConcreteClearanceForm = true := by decide

/-- Helper inside `ringCtx`: `t2 + t2 = t4`. -/
private def rTwoPlusTwoEqFour : CertRW (.eq (.add t2 t2) t4 :: ringCtx) :=
  rTrans noShadowSeq_ringCtx (rAddSuccR noShadowSeq_ringCtx t2 t1)
    (rSuccCong noShadowSeq_ringCtx (rAddOneR noShadowSeq_ringCtx t2))

private theorem rTwoPlusTwoEqFour_rwLen_le : rwLen rTwoPlusTwoEqFour.1 ≤ 360000 := by
  have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  unfold rTwoPlusTwoEqFour
  exact Nat.le_trans
    (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
      (rAddSuccR_rwLen_le noShadowSeq_ringCtx t2 t1 (by decide) (by decide))
      (succCong_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
        (rAddOneR_rwLen_le noShadowSeq_ringCtx t2 hW (by decide))))
    (by decide)

/-- Helper inside `ringCtx`: `t4 + t4 = t8`. -/
private def rFourPlusFourEqEight : CertRW (.eq (.add t4 t4) t8 :: ringCtx) :=
  rSymm noShadowSeq_ringCtx (rMulTwoL noShadowSeq_ringCtx (fun _ h => h) t4)

private theorem rFourPlusFourEqEight_rwLen_le : rwLen rFourPlusFourEqEight.1 ≤ 280000 := by
  have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  unfold rFourPlusFourEqEight
  exact Nat.le_trans
    (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
      (rMulTwoL_rwLen_le noShadowSeq_ringCtx (fun _ h => h) t4 hW (by decide)))
    (by decide)

/-- S10a: `5 * 1 + 3 = 8` (`E9MaskSquare` / `SpernerSpatialTriple` denominator floor `1 - 5/8 = 3/8`). -/
def certSpernerThresholdFloorInRing : CertRW (spernerThresholdFloorForm :: ringCtx) :=
  have hs : noShadowSeq ringCtx := noShadowSeq_ringCtx
  have hr : HasRing ringCtx := fun _ h => h
  let e1 : CertRW (.eq (.add (.mul t5 t1) t3) (.add t5 t3) :: ringCtx) :=
    rAddCongL hs t3 (rMulOneR hs hr t5 (by decide))
  let e2 : CertRW (.eq (.add t5 t3) (.add t4 t4) :: ringCtx) :=
    rTrans hs (rAddSuccL hs hr t4 t3 (by decide)) (rSymm hs (rAddSuccR hs t4 t3))
  rTrans hs e1 (rTrans hs e2 rFourPlusFourEqEight)

/-- S10b: `4 * ((2 + 4) + 4) < 8 * 8` (`SpernerPlan.one` bill margin `40/4096 < 64/4096`). -/
def certSpernerBillFractionInRing : CertRW (spernerBillFractionForm :: ringCtx) :=
  have hs : noShadowSeq ringCtx := noShadowSeq_ringCtx
  have hr : HasRing ringCtx := fun _ h => h
  let t6 : Term := .add t2 t4
  let wit : Term := .add (.mul t3 t6) (.add t2 t3)
  -- Step 1: S(wit) = 4 * (2 + 4)
  let eWit : CertRW (.eq (.succ wit) (.mul t4 t6) :: ringCtx) :=
    rTrans hs (rSymm hs (rAddSuccR hs (.mul t3 t6) (.add t2 t3)))
      (rTrans hs (rAddCongR hs (.mul t3 t6) (rSymm hs (rAddSuccR hs t2 t3)))
        (rSymm hs (rMulSuccL hs hr t3 t6 (by decide))))
  -- Step 2: 4 * ((2+4) + 4) + S(wit) = 4 * (((2+4) + 4) + (2+4))
  let e1 : CertRW (.eq (.add (.mul t4 (.add t6 t4)) (.succ wit))
      (.mul t4 (.add (.add t6 t4) t6)) :: ringCtx) :=
    rTrans hs (rAddCongR hs (.mul t4 (.add t6 t4)) eWit)
      (rSymm hs (rMulLDist hs hr t4 (.add t6 t4) t6 (by decide) (by decide)))
  -- Step 3: ((2+4) + 4) + (2+4) = 4 * 4
  let e66 : CertRW (.eq (.add t6 t6) (.add t4 (.add t4 t4)) :: ringCtx) :=
    rTrans hs (rAddFourMid hs hr t2 t4 t2 t4 (by decide) (by decide) (by decide))
      (rAddCongL hs (.add t4 t4) rTwoPlusTwoEqFour)
  let e16 : CertRW (.eq (.add (.add t6 t4) t6) (.mul t4 t4) :: ringCtx) :=
    rTrans hs
      (rTrans hs (rAddAssoc hs hr t6 t4 t6 (by decide) (by decide))
        (rTrans hs (rAddCongR hs t6 (rAddComm hs hr t4 t6 (by decide)))
          (rSymm hs (rAddAssoc hs hr t6 t6 t4 (by decide) (by decide)))))
      (rTrans hs (rAddCongL hs t4 e66)
        (rTrans hs (rAddCongL hs t4 (rSymm hs (rAddAssoc hs hr t4 t4 t4 (by decide) (by decide))))
          (rSymm hs
            (rTrans hs (rMulSuccL hs hr t3 t4 (by decide))
              (rAddCongL hs t4
                (rTrans hs (rMulSuccL hs hr t2 t4 (by decide))
                  (rAddCongL hs t4 (rMulTwoL hs hr t4))))))))
  -- Step 4: 4 * (4 * 4) = 8 * 8
  let e22eq4 : CertRW (.eq t4 (.mul t2 t2) :: ringCtx) :=
    rSymm hs (rTrans hs (rMulTwoL hs hr t2) rTwoPlusTwoEqFour)
  let e64 : CertRW (.eq (.mul t4 (.mul t4 t4)) (.mul t8 t8) :: ringCtx) :=
    rTrans hs (rMulCongL hs (.mul t4 t4) e22eq4)
      (rTrans hs (rMulAssoc hs hr t2 t2 (.mul t4 t4) (by decide) (by decide))
        (rTrans hs
          (rMulCongR hs t2
            (rTrans hs (rSymm hs (rMulAssoc hs hr t2 t4 t4 (by decide) (by decide)))
              (rMulComm hs hr t8 t4 (by decide))))
          (rSymm hs (rMulAssoc hs hr t2 t4 t8 (by decide) (by decide)))))
  let eqFull : CertRW (.eq (.add (.mul t4 (.add t6 t4)) (.succ wit)) (.mul t8 t8) :: ringCtx) :=
    rTrans hs e1 (rTrans hs (rMulCongR hs t4 e16) e64)
  certExNumIntro 10 (.eq (.add (.mul t4 (.add t6 t4)) (.succ (.var 10))) (.mul t8 t8)) wit
    rfl rfl hs (certCast (by simp [substNNF, substTerm, t6, wit]) eqFull)

/-- S10c: `(3 + 1) + 3 * 8 ≤ 5 * 8 + 2` (`SpernerTripleGeometry.fitRoom` & `SpernerCropShift`: `28 ≤ 42`). -/
def certSpernerFitRoomClearanceInRing : CertRW (spernerFitRoomClearanceForm :: ringCtx) :=
  have hs : noShadowSeq ringCtx := noShadowSeq_ringCtx
  have hr : HasRing ringCtx := fun _ h => h
  let wit : Term := .add (.add t4 t8) t2
  let e1 : CertRW (.eq (.add (.add (.add t3 t1) (.mul t3 t8)) wit)
      (.add (.add t4 (.mul t3 t8)) (.add (.add t4 t8) t2)) :: ringCtx) :=
    rAddCongL hs wit (rAddCongL hs (.mul t3 t8) (rAddOneR hs t3))
  let e2 : CertRW (.eq (.add (.add t4 (.mul t3 t8)) (.add (.add t4 t8) t2))
      (.add (.add (.add t4 (.mul t3 t8)) (.add t4 t8)) t2) :: ringCtx) :=
    rSymm hs (rAddAssoc hs hr (.add t4 (.mul t3 t8)) (.add t4 t8) t2 (by decide) (by decide))
  let e3Inner : CertRW (.eq (.add (.add t4 (.mul t3 t8)) (.add t4 t8)) (.mul t5 t8) :: ringCtx) :=
    rTrans hs (rAddFourMid hs hr t4 (.mul t3 t8) t4 t8 (by decide) (by decide) (by decide))
      (rTrans hs
        (rAddCong hs rFourPlusFourEqEight (rSymm hs (rMulSuccL hs hr t3 t8 (by decide))))
        (rTrans hs (rAddComm hs hr t8 (.mul t4 t8) (by decide))
          (rSymm hs (rMulSuccL hs hr t4 t8 (by decide)))))
  let eqFull : CertRW (.eq (.add (.add (.add t3 t1) (.mul t3 t8)) wit) (.add (.mul t5 t8) t2) :: ringCtx) :=
    rTrans hs e1 (rTrans hs e2 (rAddCongL hs t2 e3Inner))
  certExNumIntro 11 (.eq (.add (.add (.add t3 t1) (.mul t3 t8)) (.var 11)) (.add (.mul t5 t8) t2)) wit
    rfl rfl hs (certCast (by simp [substNNF, substTerm, wit]) eqFull)

def certSpernerConcreteClearanceInRing : CertRW (spernerConcreteClearanceForm :: ringCtx) :=
  certAndIntro rfl rfl noShadowSeq_ringCtx
    certSpernerThresholdFloorInRing
    (certAndIntro rfl rfl noShadowSeq_ringCtx
      certSpernerBillFractionInRing certSpernerFitRoomClearanceInRing)

/-! ## Section 4. Master Conjoined Portfolio Formula & Single-Discharge Closed `RWProof` -/

/-- Master conjoined sentence of all 10 `b3d7ff44` Sperner Spatial Triple & Mixed Triangle PA laws. -/
def e11SpernerSpatialTripleFullForm : NNFForm :=
  .and spernerBandTransForm
    (.and spernerOriginalBillForm
      (.and spernerQuadAreaReserveForm
        (.and spernerOverlapReserveForm
          (.and spernerTailRetentionForm
            (.and spernerMesoscopicBallForm
              (.and spernerSameWindowForm
                (.and spernerMixedFibreFeeForm
                  (.and spernerMixedE3BudgetForm
                        spernerConcreteClearanceForm))))))))

theorem e11SpernerSpatialTripleFull_noShadowing :
    noShadowingNNF [] [] e11SpernerSpatialTripleFullForm = true := by decide

private theorem nnfLen_e11SpernerSpatialTripleFull_le :
    nnfLen e11SpernerSpatialTripleFullForm ≤ 3500 := by decide

/-- Conjoined 10-law `CertRW` inside the shared 11-law PA semiring context `ringCtx`. -/
def certE11SpernerSpatialTripleInRing : CertRW (e11SpernerSpatialTripleFullForm :: ringCtx) :=
  let c9 := certAndIntro (by decide) (by decide) noShadowSeq_ringCtx
    certSpernerMixedE3BudgetInRing certSpernerConcreteClearanceInRing
  let c8 := certAndIntro (by decide) (by decide) noShadowSeq_ringCtx
    certSpernerMixedFibreFeeInRing c9
  let c7 := certAndIntro (by decide) (by decide) noShadowSeq_ringCtx
    certSpernerSameWindowInRing c8
  let c6 := certAndIntro (by decide) (by decide) noShadowSeq_ringCtx
    certSpernerMesoscopicBallInRing c7
  let c5 := certAndIntro (by decide) (by decide) noShadowSeq_ringCtx
    certSpernerTailRetentionInRing c6
  let c4 := certAndIntro (by decide) (by decide) noShadowSeq_ringCtx
    certSpernerOverlapReserveInRing c5
  let c3 := certAndIntro (by decide) (by decide) noShadowSeq_ringCtx
    certSpernerQuadAreaReserveInRing c4
  let c2 := certAndIntro (by decide) (by decide) noShadowSeq_ringCtx
    certSpernerOriginalBillInRing c3
  certAndIntro (by decide) (by decide) noShadowSeq_ringCtx
    certSpernerBandTransInRing c2

/-- **Single Closed `TargetCalculus.RWProof` (`CertRW`)** for all 10 `b3d7ff44` Sperner Spatial Triple
    & Mixed Triangle PA laws, with `ringCtx` discharged ONCE at top level. -/
def certE11SpernerSpatialTripleFull : CertRW [e11SpernerSpatialTripleFullForm] :=
  certDischargeRingCtx e11SpernerSpatialTripleFull_noShadowing certE11SpernerSpatialTripleInRing

/-- `checkDomain` passes on the closed 10-theorem Sperner Spatial Triple `RWProof`. -/
theorem certE11SpernerSpatialTripleFull_checkDomain :
    checkDomain certE11SpernerSpatialTripleFull.1 :=
  certE11SpernerSpatialTripleFull.2

/-! ## Section 5. Closed Symbolic `rwLen` Upper Bounds (`< 2 ^ 26 < tower 5 ≤ tower 1000`),
    Standard-Model Soundness & Direct `Nat` Extraction -/

private theorem add_step_nat {x a b rest C D : Nat}
    (h1 : x ≤ a + b + 27000) (h2 : b ≤ rest + C) (hCD : C + 27000 ≤ D) :
    x ≤ a + rest + D := by omega

private theorem discharge_bound_nat {x y L s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : Nat}
    (hDis : x < y + 22 * L + 2 ^ 23) (hLen : L ≤ 3500)
    (hIn : y ≤ s1 + (s2 + (s3 + (s4 + (s5 + (s6 + (s7 + (s8 + (s9 + s10)))))))) + 243000) :
    x < s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + 2 ^ 24 := by omega

private theorem rwLen_and_step {A B : NNFForm} {hA : noShadowingNNF [] [] A = true}
    {hB : noShadowingNNF [] [] B = true} (pA : CertRW (A :: ringCtx)) (pB : CertRW (B :: ringCtx))
    {rest D : Nat} (C : Nat) (hA_len : nnfLen A ≤ 3000) (hB_len : nnfLen B ≤ 3000)
    (hCD : C + 27000 ≤ D) (hB_le : rwLen pB.1 ≤ rest + C) :
    rwLen (certAndIntro hA hB noShadowSeq_ringCtx pA pB).1 ≤ rwLen pA.1 + rest + D :=
  add_step_nat (certAndIntro_rwLen_le_local hA hB noShadowSeq_ringCtx pA pB hA_len hB_len seqWidth_ringCtx_lt) hB_le hCD

theorem certE11SpernerSpatialTripleFull_rwLen_bound :
    rwLen certE11SpernerSpatialTripleFull.1 <
      rwLen certSpernerBandTransInRing.1 +
      rwLen certSpernerOriginalBillInRing.1 +
      rwLen certSpernerQuadAreaReserveInRing.1 +
      rwLen certSpernerOverlapReserveInRing.1 +
      rwLen certSpernerTailRetentionInRing.1 +
      rwLen certSpernerMesoscopicBallInRing.1 +
      rwLen certSpernerSameWindowInRing.1 +
      rwLen certSpernerMixedFibreFeeInRing.1 +
      rwLen certSpernerMixedE3BudgetInRing.1 +
      rwLen certSpernerConcreteClearanceInRing.1 + 2 ^ 24 := by
  have hDis := certDischargeRingCtx_rwLen_le e11SpernerSpatialTripleFull_noShadowing
    certE11SpernerSpatialTripleInRing
  have hLen := nnfLen_e11SpernerSpatialTripleFull_le
  have hIn : rwLen certE11SpernerSpatialTripleInRing.1 ≤
      rwLen certSpernerBandTransInRing.1 +
      (rwLen certSpernerOriginalBillInRing.1 +
      (rwLen certSpernerQuadAreaReserveInRing.1 +
      (rwLen certSpernerOverlapReserveInRing.1 +
      (rwLen certSpernerTailRetentionInRing.1 +
      (rwLen certSpernerMesoscopicBallInRing.1 +
      (rwLen certSpernerSameWindowInRing.1 +
      (rwLen certSpernerMixedFibreFeeInRing.1 +
      (rwLen certSpernerMixedE3BudgetInRing.1 +
       rwLen certSpernerConcreteClearanceInRing.1)))))))) + 243000 := by
    unfold certE11SpernerSpatialTripleInRing; dsimp only
    refine rwLen_and_step _ _ 216000 (by decide) (by decide) (by decide) ?_
    refine rwLen_and_step _ _ 189000 (by decide) (by decide) (by decide) ?_
    refine rwLen_and_step _ _ 162000 (by decide) (by decide) (by decide) ?_
    refine rwLen_and_step _ _ 135000 (by decide) (by decide) (by decide) ?_
    refine rwLen_and_step _ _ 108000 (by decide) (by decide) (by decide) ?_
    refine rwLen_and_step _ _ 81000  (by decide) (by decide) (by decide) ?_
    refine rwLen_and_step _ _ 54000  (by decide) (by decide) (by decide) ?_
    refine rwLen_and_step _ _ 27000  (by decide) (by decide) (by decide) ?_
    refine rwLen_and_step _ _ 0      (by decide) (by decide) (by decide) (Nat.le_refl _)
  exact discharge_bound_nat hDis hLen hIn

private theorem rwLen_S1_le : rwLen certSpernerBandTransInRing.1 ≤ 1000000 := by
  unfold certSpernerBandTransInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.var 0) (.succ (.var 10))) (.var 1) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.add (.var 1) (.succ (.var 11))) (.var 2) ::
                       .neq (.add (.var 0) (.succ (.var 10))) (.var 1) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons2_ringCtx_le (by decide) (by decide)) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLt_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLt_rwLen_le rfl _ _ _ _ hW1 (by decide) (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 12 _ _ rfl rfl _ _ hW2 (by decide) (by decide) (by decide)) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
      (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
        (symm_le_add _ hW2 (by decide) (by decide) (rAddSuccR_rwLen_le _ _ _ (by decide) (by decide))))
      (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
        (symm_le_add _ hW2 (by decide) (by decide)
          (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (addCongL_le_add _ _ hW2 (by decide) (by decide) (by decide) (litHyp1_rwLen_le _ _ (by decide) (by decide)))
          (litHyp0_rwLen_le _ (by decide) (by decide))))) _) _) _) _) (by decide)

private theorem rwLen_S2_le : rwLen certSpernerOriginalBillInRing.1 ≤ 5000000 := by
  unfold certSpernerOriginalBillInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.mul (.var 0) (.mul t2 (.var 1))) (.succ (.var 10))) (.var 4) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.add (.mul (.var 0) (.var 2)) (.var 11)) (.var 4) ::
                       .neq (.add (.mul (.var 0) (.mul t2 (.var 1))) (.succ (.var 10))) (.var 4) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons2_ringCtx_le (by decide) (by decide)) (by decide)
  have hW3 : seqWidth (.neq (.add (.mul (.var 0) (.var 3)) (.var 12)) (.var 4) ::
                       .neq (.add (.mul (.var 0) (.var 2)) (.var 11)) (.var 4) ::
                       .neq (.add (.mul (.var 0) (.mul t2 (.var 1))) (.succ (.var 10))) (.var 4) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons3_ringCtx_le (by decide) (by decide) (by decide)) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2, 3, 4] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLt_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLe_rwLen_le rfl _ _ _ _ hW1 (by decide) (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLe_rwLen_le rfl _ _ _ _ hW2 (by decide) (by decide) (by decide) (by decide)) _) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 13 _ _ rfl rfl _ _ hW3 (by decide) (by decide) (by decide)) _) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW3 (by decide) (by decide) (by decide)
      (addCong_le_sum _ hW3 (by decide) (by decide) (by decide) (by decide)
        (trans_le_sum _ hW3 (by decide) (by decide) (by decide)
          (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW3 (by decide) (by decide) (by decide))
          (addCongL_le_add _ _ hW3 (by decide) (by decide) (by decide)
            (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW3 (by decide) (by decide) (by decide))))
        (symm_le_add _ hW3 (by decide) (by decide)
          (trans_le_sum _ hW3 (by decide) (by decide) (by decide)
            (addCongL_le_add _ _ hW3 (by decide) (by decide) (by decide)
              (addCongL_le_add _ _ hW3 (by decide) (by decide) (by decide)
                (rAddSuccL_rwLen_le _ _ _ _ _ hW3 (by decide) (by decide))))
            (trans_le_sum _ hW3 (by decide) (by decide) (by decide)
              (addCongL_le_add _ _ hW3 (by decide) (by decide) (by decide)
                (rAddSuccL_rwLen_le _ _ _ _ _ hW3 (by decide) (by decide)))
              (rAddSuccL_rwLen_le _ _ _ _ _ hW3 (by decide) (by decide))))))
      (trans_le_sum _ hW3 (by decide) (by decide) (by decide)
        (symm_le_add _ hW3 (by decide) (by decide)
          (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW3 (by decide) (by decide) (by decide)))
        (trans_le_sum _ hW3 (by decide) (by decide) (by decide)
          (addCongL_le_add _ _ hW3 (by decide) (by decide) (by decide)
            (trans_le_sum _ hW3 (by decide) (by decide) (by decide)
              (trans_le_sum _ hW3 (by decide) (by decide) (by decide)
                (rAddFourMid_rwLen_le _ _ _ _ _ _ _ _ _ hW3 (by decide) (by decide) (by decide) (by decide))
                (addCongL_le_add _ _ hW3 (by decide) (by decide) (by decide)
                  (rAddFourMid_rwLen_le _ _ _ _ _ _ _ _ _ hW3 (by decide) (by decide) (by decide) (by decide))))
              (addCong_le_sum _ hW3 (by decide) (by decide) (by decide) (by decide)
                (addCong_le_sum _ hW3 (by decide) (by decide) (by decide) (by decide)
                  (litHyp2_rwLen_le _ _ _ (by decide) (by decide))
                  (litHyp1_rwLen_le _ _ (by decide) (by decide)))
                (litHyp0_rwLen_le _ (by decide) (by decide)))))
          (symm_le_add _ hW3 (by decide) (by decide)
            (trans_le_sum _ hW3 (by decide) (by decide) (by decide)
              (rMulSuccL_rwLen_le _ _ _ _ _ hW3 (by decide) (by decide))
              (addCongL_le_add _ _ hW3 (by decide) (by decide) (by decide)
                (trans_le_sum _ hW3 (by decide) (by decide) (by decide)
                  (rMulSuccL_rwLen_le _ _ _ _ _ hW3 (by decide) (by decide))
                  (addCongL_le_add _ _ hW3 (by decide) (by decide) (by decide)
                    (rMulTwoL_rwLen_le _ _ _ hW3 (by decide)))))))))) _) _) _) _) _) (by decide)

private theorem rwLen_S3_le : rwLen certSpernerQuadAreaReserveInRing.1 ≤ 1500000 := by
  unfold certSpernerQuadAreaReserveInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.var 0) (.var 10)) (.var 1) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLe_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 11 _ _ rfl rfl _ _ hW1 (by decide) (by decide) (by decide)) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
      (symm_le_add _ hW1 (by decide) (by decide)
        (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide)))
      (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
        (addCongL_le_add _ _ hW1 (by decide) (by decide) (by decide)
          (symm_le_add _ hW1 (by decide) (by decide)
            (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide))))
        (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
          (addCongL_le_add _ _ hW1 (by decide) (by decide) (by decide)
            (mulCongR_le_add _ _ hW1 (by decide) (by decide) (by decide) (litHyp0_rwLen_le _ (by decide) (by decide))))
          (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
            (symm_le_add _ hW1 (by decide) (by decide)
              (rMulRDist_rwLen_le _ _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide)))
            (mulCongL_le_add _ _ hW1 (by decide) (by decide) (by decide) (litHyp0_rwLen_le _ (by decide) (by decide))))))) _) _) _) (by decide)

private theorem rwLen_S4_le : rwLen certSpernerOverlapReserveInRing.1 ≤ 1800000 := by
  unfold certSpernerOverlapReserveInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add .zero (.succ (.var 10))) (.var 0) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLt_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 11 _ _ rfl rfl _ _ hW1 (by decide) (by decide) (by decide)) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
      (addCongR_le_add _ _ hW1 (by decide) (by decide) (by decide)
        (symm_le_add _ hW1 (by decide) (by decide) (rAddSuccR_rwLen_le _ _ _ (by decide) (by decide))))
      (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
        (addCongR_le_add _ _ hW1 (by decide) (by decide) (by decide)
          (addCongR_le_add _ _ hW1 (by decide) (by decide) (by decide)
            (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
              (symm_le_add _ hW1 (by decide) (by decide) (rAddZeroL_rwLen_le _ _ _ hW1 (by decide)))
              (litHyp0_rwLen_le _ (by decide) (by decide)))))
        (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
          (symm_le_add _ hW1 (by decide) (by decide)
            (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide)))
          (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
            (addCongL_le_add _ _ hW1 (by decide) (by decide) (by decide)
              (symm_le_add _ hW1 (by decide) (by decide)
                (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide))))
            (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
              (symm_le_add _ hW1 (by decide) (by decide) (rMulSuccR_rwLen_le _ _ _ (by decide) (by decide)))
              (mulCongR_le_add _ _ hW1 (by decide) (by decide) (by decide)
                (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
                  (symm_le_add _ hW1 (by decide) (by decide)
                    (rAddSuccL_rwLen_le _ _ _ _ _ hW1 (by decide) (by decide)))
                  (symm_le_add _ hW1 (by decide) (by decide)
                    (rMulTwoL_rwLen_le _ _ _ hW1 (by decide)))))))))) _) _) _) (by decide)

private theorem rwLen_S5_le : rwLen certSpernerTailRetentionInRing.1 ≤ 5500000 := by
  unfold certSpernerTailRetentionInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.mul t2 (.var 0)) (.var 10)) (.var 2) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.add (.mul t8 (.var 1)) (.succ (.var 11))) (.var 2) ::
                       .neq (.add (.mul t2 (.var 0)) (.var 10)) (.var 2) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons2_ringCtx_le (by decide) (by decide)) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLe_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLt_rwLen_le rfl _ _ _ _ hW1 (by decide) (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 12 _ _ rfl rfl _ _ hW2 (by decide) (by decide) (by decide)) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
      (addCong_le_sum _ hW2 (by decide) (by decide) (by decide) (by decide)
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))
          (addCong_le_sum _ hW2 (by decide) (by decide) (by decide) (by decide)
            (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
              (mulCongL_le_add _ _ hW2 (by decide) (by decide) (by decide)
                (rMulComm_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide)))
              (rMulAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
            (rMulLeftComm_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))))
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (symm_le_add _ hW2 (by decide) (by decide)
            (rAddSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide)))
          (addCongL_le_add _ _ hW2 (by decide) (by decide) (by decide)
            (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
              (symm_le_add _ hW2 (by decide) (by decide) (rAddSuccR_rwLen_le _ _ _ (by decide) (by decide)))
              (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
                (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                  (symm_le_add _ hW2 (by decide) (by decide) (rAddSuccR_rwLen_le _ _ _ (by decide) (by decide)))
                  (symm_le_add _ hW2 (by decide) (by decide)
                    (rMulSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide)))))))))
      (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
        (symm_le_add _ hW2 (by decide) (by decide)
          (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (addCongL_le_add _ _ hW2 (by decide) (by decide) (by decide)
            (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
              (rAddFourMid_rwLen_le _ _ _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide) (by decide))
              (addCong_le_sum _ hW2 (by decide) (by decide) (by decide) (by decide)
                (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                  (symm_le_add _ hW2 (by decide) (by decide)
                    (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
                  (mulCongR_le_add _ _ hW2 (by decide) (by decide) (by decide) (litHyp1_rwLen_le _ _ (by decide) (by decide))))
                (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                  (symm_le_add _ hW2 (by decide) (by decide)
                    (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
                  (mulCongR_le_add _ _ hW2 (by decide) (by decide) (by decide) (litHyp0_rwLen_le _ (by decide) (by decide)))))))
          (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
            (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))
            (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
              (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
                (symm_le_add _ hW2 (by decide) (by decide)
                  (rMulSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))))
              (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                (symm_le_add _ hW2 (by decide) (by decide) (rMulTwoL_rwLen_le _ _ _ hW2 (by decide)))
                (symm_le_add _ hW2 (by decide) (by decide)
                  (rMulAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))))))))) _) _) _) _) (by decide)

private theorem rwLen_S6_le : rwLen certSpernerMesoscopicBallInRing.1 ≤ 3500000 := by
  unfold certSpernerMesoscopicBallInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.mul t16 (.var 1)) (.succ (.var 10))) (.var 0) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.add (.mul t8 (.var 2)) (.succ (.var 11))) (.var 0) ::
                       .neq (.add (.mul t16 (.var 1)) (.succ (.var 10))) (.var 0) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons2_ringCtx_le (by decide) (by decide)) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLt_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLt_rwLen_le rfl _ _ _ _ hW1 (by decide) (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 12 _ _ rfl rfl _ _ hW2 (by decide) (by decide) (by decide)) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
      (addCong_le_sum _ hW2 (by decide) (by decide) (by decide) (by decide)
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))
          (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
            (rMulAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))))
        (symm_le_add _ hW2 (by decide) (by decide)
          (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
            (addCongL_le_add _ _ hW2 (by decide) (by decide) (by decide)
              (rAddSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide)))
            (rAddSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide)))))
      (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
        (symm_le_add _ hW2 (by decide) (by decide)
          (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (addCongL_le_add _ _ hW2 (by decide) (by decide) (by decide)
            (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
              (rAddFourMid_rwLen_le _ _ _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide) (by decide))
              (addCong_le_sum _ hW2 (by decide) (by decide) (by decide) (by decide)
                (litHyp1_rwLen_le _ _ (by decide) (by decide))
                (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                  (symm_le_add _ hW2 (by decide) (by decide)
                    (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
                  (mulCongR_le_add _ _ hW2 (by decide) (by decide) (by decide) (litHyp0_rwLen_le _ (by decide) (by decide)))))))
          (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
            (addCongL_le_add _ _ hW2 (by decide) (by decide) (by decide)
              (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                (rAddComm_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))
                (symm_le_add _ hW2 (by decide) (by decide)
                  (rMulSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide)))))
            (symm_le_add _ hW2 (by decide) (by decide)
              (rMulSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))))))) _) _) _) _) (by decide)

private theorem rwLen_S7_le : rwLen certSpernerSameWindowInRing.1 ≤ 2600000 := by
  unfold certSpernerSameWindowInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.mul t8 (.var 1)) (.succ (.var 10))) (.var 0) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.add (.mul t4 (.var 2)) (.var 11)) (.var 0) ::
                       .neq (.add (.mul t8 (.var 1)) (.succ (.var 10))) (.var 0) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons2_ringCtx_le (by decide) (by decide)) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLt_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNotLe_rwLen_le rfl _ _ _ _ hW1 (by decide) (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 12 _ _ rfl rfl _ _ hW2 (by decide) (by decide) (by decide)) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
      (addCong_le_sum _ hW2 (by decide) (by decide) (by decide) (by decide)
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))
          (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
            (rMulAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))))
        (symm_le_add _ hW2 (by decide) (by decide)
          (rAddSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))))
      (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (rAddFourMid_rwLen_le _ _ _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide) (by decide))
          (addCong_le_sum _ hW2 (by decide) (by decide) (by decide) (by decide)
            (litHyp1_rwLen_le _ _ (by decide) (by decide))
            (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
              (symm_le_add _ hW2 (by decide) (by decide)
                (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
              (mulCongR_le_add _ _ hW2 (by decide) (by decide) (by decide) (litHyp0_rwLen_le _ (by decide) (by decide))))))
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (rAddComm_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))
          (symm_le_add _ hW2 (by decide) (by decide)
            (rMulSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide)))))) _) _) _) _) (by decide)

private theorem rwLen_S8_le : rwLen certSpernerMixedFibreFeeInRing.1 ≤ 3500000 := by
  unfold certSpernerMixedFibreFeeInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add .zero (.succ (.var 10))) (.var 0) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  have hW2 : seqWidth (.neq (.mul (.var 0) (.mul t4 (.add (.add t1 (.var 1)) (.var 2)))) (.var 3) ::
                       .neq (.add .zero (.succ (.var 10))) (.var 0) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons2_ringCtx_le (by decide) (by decide)) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2, 3] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLt_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (closeNeqPrem_rwLen_le rfl _ _ hW1 (by decide) (by decide) (by decide)) _) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 11 _ _ rfl rfl _ _ hW2 (by decide) (by decide) (by decide)) _) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
      (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (symm_le_add _ hW2 (by decide) (by decide) (rAddSuccR_rwLen_le _ _ _ (by decide) (by decide)))
          (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
            (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
              (symm_le_add _ hW2 (by decide) (by decide) (rAddZeroL_rwLen_le _ _ _ hW2 (by decide)))
              (litHyp1_rwLen_le _ _ (by decide) (by decide))))))
      (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (rAddLeftComm_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))
          (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
            (rAddComm_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))))
        (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
          (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
            (addCongR_le_add _ _ hW2 (by decide) (by decide) (by decide)
              (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                (symm_le_add _ hW2 (by decide) (by decide)
                  (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))
                (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                  (addCongL_le_add _ _ hW2 (by decide) (by decide) (by decide)
                    (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
                      (addCong_le_sum _ hW2 (by decide) (by decide) (by decide) (by decide)
                        (symm_le_add _ hW2 (by decide) (by decide) (rMulOneR_rwLen_le _ _ _ _ hW2 (by decide)))
                        (rMulComm_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide)))
                      (symm_le_add _ hW2 (by decide) (by decide)
                        (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide)))))
                  (symm_le_add _ hW2 (by decide) (by decide)
                    (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))))))
            (symm_le_add _ hW2 (by decide) (by decide)
              (rMulSuccL_rwLen_le _ _ _ _ _ hW2 (by decide) (by decide))))
          (trans_le_sum _ hW2 (by decide) (by decide) (by decide)
            (rMulLeftComm_rwLen_le _ _ _ _ _ _ _ hW2 (by decide) (by decide) (by decide))
            (litHyp0_rwLen_le _ (by decide) (by decide)))))) _) _) _) _) (by decide)

private theorem rwLen_S9_le : rwLen certSpernerMixedE3BudgetInRing.1 ≤ 2600000 := by
  unfold certSpernerMixedE3BudgetInRing; dsimp only
  have hW0 : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  have hW1 : seqWidth (.neq (.add (.mul (.var 0) (.mul t4 (.add t1 (.var 1)))) (.var 10)) (.mul (.var 2) (.var 3)) :: ringCtx) ≤ 6000 :=
    Nat.le_trans (seqWidth_cons_ringCtx_le (by decide)) (by decide)
  refine Nat.le_trans (rWrapAllVars_rwLen_le [0, 1, 2, 3] _ _ _ _ (by decide) (by decide) (by decide)) ?_
  refine Nat.le_trans (Nat.add_le_add_right (closeNotLe_rwLen_le rfl noShadowSeq_ringCtx _ _ _ hW0 (by decide) (by decide) (by decide) (by decide)) _) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (certExNumIntro_rwLen_le 11 _ _ rfl rfl _ _ hW1 (by decide) (by decide) (by decide)) _) _) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
      (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
        (symm_le_add _ hW1 (by decide) (by decide)
          (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide)))
        (addCongL_le_add _ _ hW1 (by decide) (by decide) (by decide)
          (symm_le_add _ hW1 (by decide) (by decide)
            (rAddAssoc_rwLen_le _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide)))))
      (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
        (addCongL_le_add _ _ hW1 (by decide) (by decide) (by decide)
          (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
            (addCongL_le_add _ _ hW1 (by decide) (by decide) (by decide)
              (symm_le_add _ hW1 (by decide) (by decide)
                (rMulSuccL_rwLen_le _ _ _ _ _ hW1 (by decide) (by decide))))
            (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
              (rAddComm_rwLen_le _ _ _ _ _ hW1 (by decide) (by decide))
              (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
                (symm_le_add _ hW1 (by decide) (by decide)
                  (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide)))
                (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
                  (mulCongR_le_add _ _ hW1 (by decide) (by decide) (by decide)
                    (trans_le_sum _ hW1 (by decide) (by decide) (by decide)
                      (addCongL_le_add _ _ hW1 (by decide) (by decide) (by decide)
                        (symm_le_add _ hW1 (by decide) (by decide) (rMulOneR_rwLen_le _ _ _ _ hW1 (by decide))))
                      (symm_le_add _ hW1 (by decide) (by decide)
                        (rMulLDist_rwLen_le _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide)))))
                  (rMulLeftComm_rwLen_le _ _ _ _ _ _ _ hW1 (by decide) (by decide) (by decide)))))))
        (litHyp0_rwLen_le _ (by decide) (by decide)))) _) _) _) (by decide)

private theorem rwLen_S10a_le : rwLen certSpernerThresholdFloorInRing.1 ≤ 900000 := by
  have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  unfold certSpernerThresholdFloorInRing; dsimp only
  exact Nat.le_trans
    (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
      (addCongL_le_add noShadowSeq_ringCtx t3 hW (by decide) (by decide) (by decide)
        (rMulOneR_rwLen_le noShadowSeq_ringCtx (fun _ h => h) t5 (by decide) hW (by decide)))
      (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
        (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
          (rAddSuccL_rwLen_le noShadowSeq_ringCtx (fun _ h => h) t4 t3 (by decide) hW (by decide) (by decide))
          (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
            (rAddSuccR_rwLen_le noShadowSeq_ringCtx t4 t3 (by decide) (by decide))))
        rFourPlusFourEqEight_rwLen_le))
    (by decide)

private theorem rwLen_S10b_le : rwLen certSpernerBillFractionInRing.1 ≤ 5500000 := by
  have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  unfold certSpernerBillFractionInRing; dsimp only
  refine Nat.le_trans (certExNumIntro_rwLen_le 10 _ _ rfl rfl noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right
    (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
      (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
        (addCongR_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
          (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
            (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
              (rAddSuccR_rwLen_le noShadowSeq_ringCtx _ _ (by decide) (by decide)))
            (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
              (addCongR_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
                (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
                  (rAddSuccR_rwLen_le noShadowSeq_ringCtx _ _ (by decide) (by decide))))
              (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
                (rMulSuccL_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ (by decide) hW (by decide) (by decide))))))
        (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
          (rMulLDist_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ _ (by decide) (by decide) hW (by decide) (by decide) (by decide))))
      (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
        (mulCongR_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
          (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
            (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
              (rAddAssoc_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ _ (by decide) (by decide) hW (by decide) (by decide) (by decide))
              (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
                (addCongR_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
                  (rAddComm_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ (by decide) hW (by decide) (by decide)))
                (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
                  (rAddAssoc_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ _ (by decide) (by decide) hW (by decide) (by decide) (by decide)))))
            (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
              (addCongL_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
                (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
                  (rAddFourMid_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ _ _ (by decide) (by decide) (by decide) hW (by decide) (by decide) (by decide) (by decide))
                  (addCongL_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide) rTwoPlusTwoEqFour_rwLen_le)))
              (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
                (addCongL_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
                  (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
                    (rAddAssoc_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ _ (by decide) (by decide) hW (by decide) (by decide) (by decide))))
                (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
                  (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
                    (rMulSuccL_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ (by decide) hW (by decide) (by decide))
                    (addCongL_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
                      (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
                        (rMulSuccL_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ (by decide) hW (by decide) (by decide))
                        (addCongL_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
                          (rMulTwoL_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ hW (by decide)))))))))))
        (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
          (mulCongL_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
            (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
              (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
                (rMulTwoL_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ hW (by decide))
                rTwoPlusTwoEqFour_rwLen_le)))
          (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
            (rMulAssoc_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ _ (by decide) (by decide) hW (by decide) (by decide) (by decide))
            (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
              (mulCongR_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
                (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
                  (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
                    (rMulAssoc_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ _ (by decide) (by decide) hW (by decide) (by decide) (by decide)))
                  (rMulComm_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ (by decide) hW (by decide) (by decide))))
              (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
                (rMulAssoc_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ _ (by decide) (by decide) hW (by decide) (by decide) (by decide)))))))) _) (by decide)

private theorem rwLen_S10c_le : rwLen certSpernerFitRoomClearanceInRing.1 ≤ 2600000 := by
  have hW : seqWidth ringCtx ≤ 6000 := Nat.le_of_lt (Nat.lt_trans seqWidth_ringCtx_lt (by decide))
  unfold certSpernerFitRoomClearanceInRing; dsimp only
  refine Nat.le_trans (certExNumIntro_rwLen_le 11 _ _ rfl rfl noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)) ?_
  rw [certCast_rwLen]
  refine Nat.le_trans (Nat.add_le_add_right
    (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
      (addCongL_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
        (addCongL_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
          (rAddOneR_rwLen_le noShadowSeq_ringCtx _ hW (by decide))))
      (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
        (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
          (rAddAssoc_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ _ (by decide) (by decide) hW (by decide) (by decide) (by decide)))
        (addCongL_le_add noShadowSeq_ringCtx _ hW (by decide) (by decide) (by decide)
          (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
            (rAddFourMid_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ _ _ (by decide) (by decide) (by decide) hW (by decide) (by decide) (by decide) (by decide))
            (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
              (addCong_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide) (by decide)
                rFourPlusFourEqEight_rwLen_le
                (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
                  (rMulSuccL_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ (by decide) hW (by decide) (by decide))))
              (trans_le_sum noShadowSeq_ringCtx hW (by decide) (by decide) (by decide)
                (rAddComm_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ (by decide) hW (by decide) (by decide))
                (symm_le_add noShadowSeq_ringCtx hW (by decide) (by decide)
                  (rMulSuccL_rwLen_le noShadowSeq_ringCtx (fun _ h => h) _ _ (by decide) hW (by decide) (by decide))))))))) _) (by decide)

private theorem rwLen_S10_le : rwLen certSpernerConcreteClearanceInRing.1 ≤ 9500000 := by
  have hIn : rwLen certSpernerConcreteClearanceInRing.1 ≤
      rwLen certSpernerThresholdFloorInRing.1 +
      (rwLen certSpernerBillFractionInRing.1 + rwLen certSpernerFitRoomClearanceInRing.1) + 54000 := by
    unfold certSpernerConcreteClearanceInRing
    refine rwLen_and_step _ _ 27000 (by decide) (by decide) (by decide) ?_
    refine rwLen_and_step _ _ 0     (by decide) (by decide) (by decide) (Nat.le_refl _)
  have ha := rwLen_S10a_le
  have hb := rwLen_S10b_le
  have hc := rwLen_S10c_le
  omega

private theorem combine10_lt_pow26_local
    {x s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 : Nat}
    (h0 : x < s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + 2 ^ 24)
    (h1 : s1 ≤ 1000000) (h2 : s2 ≤ 5000000) (h3 : s3 ≤ 1500000) (h4 : s4 ≤ 1800000)
    (h5 : s5 ≤ 5500000) (h6 : s6 ≤ 3500000) (h7 : s7 ≤ 2600000) (h8 : s8 ≤ 3500000)
    (h9 : s9 ≤ 2600000) (h10 : s10 ≤ 9500000) :
    x < 2 ^ 26 := by
  omega

/-- **Closed Power-of-2 `rwLen` Upper Bound (`< 2 ^ 26`):**
    100% kernel-verified closed upper bound on the entire 10-theorem Sperner Spatial Triple
    & Mixed Triangle `TargetCalculus.RWProof`. -/
theorem certE11SpernerSpatialTripleFull_rwLen_lt_pow26 :
    rwLen certE11SpernerSpatialTripleFull.1 < 2 ^ 26 :=
  combine10_lt_pow26_local certE11SpernerSpatialTripleFull_rwLen_bound
    rwLen_S1_le rwLen_S2_le rwLen_S3_le rwLen_S4_le rwLen_S5_le
    rwLen_S6_le rwLen_S7_le rwLen_S8_le rwLen_S9_le rwLen_S10_le

/-- **Closed Tower-5 `rwLen` Bound (`< ProtocolC.ReceiptComposition.tower 5`):**
    Proves `rwLen certE11SpernerSpatialTripleFull.1 < tower 5 = 2 ^ 65536`. -/
theorem certE11SpernerSpatialTripleFull_rwLen_lt_tower5 :
    rwLen certE11SpernerSpatialTripleFull.1 < ProtocolC.ReceiptComposition.tower 5 := by
  have h1 := certE11SpernerSpatialTripleFull_rwLen_lt_pow26
  rw [ProtocolC.ReceiptComposition.tower_succ]
  have h4 : 26 < ProtocolC.ReceiptComposition.tower 4 := by
    rw [ProtocolC.ReceiptComposition.tower_four]; decide
  exact Nat.lt_trans h1 (Nat.pow_lt_pow_right (by decide : 1 < 2) h4)

/-- **Protocol C Release-Gate Budget Headroom (`≤ tower 1000`):**
    Proves `rwLen certE11SpernerSpatialTripleFull.1 ≤ ProtocolC.ReceiptComposition.tower 1000`. -/
theorem certE11SpernerSpatialTripleFull_rwLen_le_tower1000 :
    rwLen certE11SpernerSpatialTripleFull.1 ≤ ProtocolC.ReceiptComposition.tower 1000 :=
  Nat.le_trans (Nat.le_of_lt certE11SpernerSpatialTripleFull_rwLen_lt_tower5)
    (ProtocolC.ReceiptComposition.tower_mono (by decide : 5 ≤ 1000))

/-- Standard-model soundness of `certE11SpernerSpatialTripleFull` in `(ℕ, 𝒫(ℕ))`. -/
theorem certE11SpernerSpatialTripleFull_sound (env : Env) :
    holdsNNF env e11SpernerSpatialTripleFullForm := by
  have h := rwProof_sound_sequent certE11SpernerSpatialTripleFull.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

private theorem updateNum_eq_beq_local (m : Nat → Nat) (x v y : Nat) :
    updateNum m x v y = if (y == x) then v else m y := by
  simp [updateNum]

/-- **Direct `Nat` Extraction from the Single Literal `RWProof`:**
    Extracts all 10 `b3d7ff44` Sperner Spatial Triple & Mixed Triangle PA arithmetic laws
    directly from `certE11SpernerSpatialTripleFull`. -/
theorem certE11SpernerSpatialTripleFull_extract_nat (env : Env) :
    (∀ low mid hi : Nat, low < mid → mid < hi → low < hi) ∧
    (∀ K eK col mot mu : Nat,
      K * (2 * eK) < mu → K * col ≤ mu → K * mot ≤ mu → K * ((2 * eK + col) + mot) < 4 * mu) ∧
    (∀ rMin rK : Nat, rMin ≤ rK → rMin * rMin ≤ rK * rK) ∧
    (∀ A v : Nat, 0 < A → A * v < A * (2 * (v + 1))) ∧
    (∀ v e c : Nat, 2 * v ≤ c → 8 * e < c → 8 * (v + 3 * e) < 8 * c) ∧
    (∀ d r h : Nat, 16 * r < d → 8 * h < d → 16 * (r + h) < 4 * d) ∧
    (∀ d h z : Nat, 8 * h < d → 4 * z ≤ d → 8 * (h + z) < 3 * d) ∧
    (∀ τ B D s : Nat, 0 < τ → τ * (4 * ((1 + B) + D)) = s → B * τ + τ * D < s) ∧
    (∀ ep R ee τ : Nat, ep * (4 * (1 + R)) ≤ ee * τ → 3 * (ep * R) ≤ ee * τ) ∧
    ((5 * 1 + 3 = 8) ∧ (4 * ((2 + 4) + 4) < 8 * 8) ∧ ((3 + 1) + 3 * 8 ≤ 5 * 8 + 2)) := by
  have h := certE11SpernerSpatialTripleFull_sound env
  rcases h with ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro low mid hi h1 h2
    have h' := hs1 low mid hi
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (mid - low - 1) (by omega))
    · exact False.elim (hno2 (hi - mid - 1) (by omega))
    · omega
  · intro K eK col mot mu h1 h2 h3
    have h' := hs2 K eK col mot mu
    simp only [wrapAllVars, notLtFormW, notLeFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, Nat.reduceAdd] at h'
    rcases h' with hno1 | hno2 | hno3 | ⟨w, hw⟩
    · exact False.elim (hno1 (mu - K * (2 * eK) - 1) (by omega))
    · exact False.elim (hno2 (mu - K * col) (Nat.add_sub_of_le h2))
    · exact False.elim (hno3 (mu - K * mot) (Nat.add_sub_of_le h3))
    · omega
  · intro rMin rK hle
    have h' := hs3 rMin rK
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte] at h'
    rcases h' with hno | ⟨w, hw⟩
    · exact False.elim (hno (rK - rMin) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · intro A v hA
    have h' := hs4 A v
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, Nat.reduceAdd] at h'
    rcases h' with hno | ⟨w, hw⟩
    · exact False.elim (hno (A - 1) (by omega))
    · omega
  · intro v e c h1 h2
    have h' := hs5 v e c
    simp only [wrapAllVars, notLeFormW, notLtFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceMul] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (c - 2 * v) (Nat.add_sub_of_le h1))
    · exact False.elim (hno2 (c - 8 * e - 1) (by omega))
    · omega
  · intro d r h h1 h2
    have h' := hs6 d r h
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceMul] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (d - 16 * r - 1) (by omega))
    · exact False.elim (hno2 (d - 8 * h - 1) (by omega))
    · omega
  · intro d h z h1 h2
    have h' := hs7 d h z
    simp only [wrapAllVars, notLtFormW, notLeFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceMul] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (d - 8 * h - 1) (by omega))
    · exact False.elim (hno2 (d - 4 * z) (Nat.add_sub_of_le h2))
    · omega
  · intro τ B D s hτ heq
    have h' := hs8 τ B D s
    simp only [wrapAllVars, notLtFormW, ltFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, Nat.reduceAdd] at h'
    rcases h' with hno1 | hno2 | ⟨w, hw⟩
    · exact False.elim (hno1 (τ - 1) (by omega))
    · exact False.elim (hno2 heq)
    · omega
  · intro ep R ee τ hle
    have h' := hs9 ep R ee τ
    simp only [wrapAllVars, notLeFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_add, Nat.reduceAdd] at h'
    rcases h' with hno | ⟨w, hw⟩
    · exact False.elim (hno (ee * τ - ep * (4 * (1 + R))) (Nat.add_sub_of_le hle))
    · exact hw ▸ Nat.le_add_right _ w
  · rcases hs10 with ⟨h10a, h10b, h10c⟩
    dsimp only [spernerThresholdFloorForm, holdsNNF, evalTerm] at h10a
    simp only [spernerBillFractionForm, spernerFitRoomClearanceForm,
      ltFormW, leFormW, holdsNNF, evalTerm,
      envUpdateNum, updateNum_eq_beq_local, Nat.reduceBEq, ↓reduceIte,
      Nat.zero_add, Nat.reduceAdd, Nat.reduceMul] at h10b h10c
    rcases h10b with ⟨w1, hw1⟩
    rcases h10c with ⟨w2, hw2⟩
    exact ⟨h10a, by omega, by omega⟩

/-! ## Section 6. Explicit Conditional Downstream Bridge Interface (Zero Overclaim) -/

/-- Explicit record of the remaining unclosed downstream bridge premises separating
    commit `b3d7ff44` (`E11D4SpernerSpatialTriple.uniform` & `E11D4SpernerMixedTriangle.uniform`)
    from a closed `TargetCalculus.RWProof` discharging Node 451 / E11-05.
    None of these three premises is discharged in this module. -/
structure SpernerDownstreamBridgePremises
    (fourthColorProp commonCircleProp node451Prop : Prop) : Prop where
  /-- Supply of a 4th persistent colour (splitting into two disjoint colour pairs in
      prescribed angular groups for E5 four-cycle / finite contact transport). -/
  fourthColorPairSupply          : fourthColorProp
  /-- Common-circle / fixed-offset transfer removing word-dependence of `(q, off)` and
      deterioration of finite area floor `v` across scales. -/
  commonCircleFixedOffsetTransfer : commonCircleProp
  /-- Literal target-calculus compilation discharging Node 451 / E11-05 under
      `rwLen ≤ tower 1000` (beyond the semantic Mathlib declarations of `b3d7ff44`). -/
  node451TargetCalculusClosure   : node451Prop

/-- Conditional composition hook: given explicit downstream bridge witnesses, packages
    the closed `b3d7ff44` Sperner target-calculus certificate (`rwLen < 2 ^ 26 < tower 5`)
    together with the conditional downstream conclusions without overclaiming closure. -/
theorem conditional_sperner_to_downstream_bridge
    {fourthColorProp commonCircleProp node451Prop : Prop}
    (hDownstream : SpernerDownstreamBridgePremises fourthColorProp commonCircleProp node451Prop) :
    (∃ p : RWProof [e11SpernerSpatialTripleFullForm],
        checkDomain p ∧ rwLen p < 2 ^ 26 ∧ rwLen p < ProtocolC.ReceiptComposition.tower 5) ∧
      fourthColorProp ∧ commonCircleProp ∧ node451Prop :=
  ⟨⟨certE11SpernerSpatialTripleFull.1,
    certE11SpernerSpatialTripleFull_checkDomain,
    certE11SpernerSpatialTripleFull_rwLen_lt_pow26,
    certE11SpernerSpatialTripleFull_rwLen_lt_tower5⟩,
   hDownstream.fourthColorPairSupply,
   hDownstream.commonCircleFixedOffsetTransfer,
   hDownstream.node451TargetCalculusClosure⟩

end ProtocolC.CompiledE11SpernerSpatialTripleRW
