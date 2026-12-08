/-
  Protocol C — Agent `PC-GOLOMB-18FLAG-RW`: Literal `checkDomain`-Certified
  `TargetCalculus.RWProof`s for the Golomb Graph, 18-Flag 5-Color Moser Spindle
  Exclusion (`fcc9179e`), and Hexagonal Wheel `H_7`
  =============================================================================
  Pure Lean 4 (`v4.30.0-rc2`, `Init` + `ProtocolC.FiniteGraphColoringRW` +
  `ProtocolC.MoserSpindleAndThreeCover` ONLY — ZERO Mathlib, ZERO `sorry`,
  ZERO `admit`, ZERO `native_decide`, ZERO custom axioms,
  `#print axioms ⊆ {propext, Classical.choice, Quot.sound}`).

  Constructs actual, literal `checkDomain`-certified `TargetCalculus.RWProof`s (`CertRW`,
  ZERO proxy cost, `noShadowingNNF [] [] = true`) directly inside `TargetCalculus`:

  1. **Structural Non-3-Colorability of the 10-Vertex, 18-Edge Golomb Graph
     (`certGolombNot3Colorable`):**
     - Canonical unit-distance Golomb graph `golombEdges` (hub `0`, outer hexagon `1..6`,
       inner equilateral triangle `7, 8, 9`, bridges `(1,7), (3,8), (5,9)` — 18 edges).
     - Compact structural proof (ZERO `3^10 = 59,049` brute force!): two 16-node spoke-fan
       forcings (`certHubFanForcesEq 0 1 2 3` → `c1 = c3`, `certHubFanForcesEq 0 3 4 5` →
       `c3 = c5`) composed via 2 `Cut`s into an 18-leaf inner-triangle forcing
       (`certTriangleAvoidSharedMid 1 3 5 7 8 9`).
     - Proved shadowing-free (`certGolombNot3Colorable_noShadowing`), kernel-checked for
       exact `rwLen` and power-of-2 upper bound, and sound (`certGolombNot3Colorable_sound`).

  2. **Parametric 2-Color-Avoidance 5-Color Moser Spindle (`certMoser5ColorAvoidPair`) &
     Exact E11 18-Flag Exclusion (`certSpindle18Flags5Color`):**
     - Exact 18-flag disjunction `spindle18FlagsForm a b` (`7` forbidden-color site flags
       `c_i = a ∨ c_i = b` + `11` monochromatic Moser spindle edges) matching
       `MoserSpindleAndThreeCover.spindleFlag` / `spindle_18_flags_cover_all`.
     - For EVERY pair of distinct colors `{a, b} ⊂ {0,1,2,3,4}`, `certMoser5ColorAvoidPair`
       reduces 5 colors to the 3 remaining colors via 0-cut branch reduction and invokes
       the 3-color Moser spindle certificate in **1 single `Cut`** (reusing
       `FiniteGraphColoringRW.certMoserNot3Colorable` directly for `{3, 4}`!).
     - Includes `certSpindle18Flags5Color`, `spindle18FlagsForm_noShadowing`,
       `certMoser5ColorAvoidPair_sound`, and semantic bridge theorems directly deriving
       `MoserSpindleAndThreeCover.spindleFlag` from `TargetCalculus` soundness!

  3. **Hexagonal Wheel `H_7` (`certWheelH7Not2Colorable` & `certWheelH7Proper3Colorable`):**
     - `H_7` (`7` vertices, `12` edges, `χ(H_7) = 3`): non-2-colorability certified in 1
       single `Cut` directly reusing `FiniteGraphColoringRW.certK3Not2Colorable`, and
       proper 3-colorability witnessed literally via `(0, 1, 2, 1, 2, 1, 2)` +
       `12 × certNumeralNe` + `7 × certExNumIntroClosed`!
-/
import ProtocolC.FiniteGraphColoringRW
import ProtocolC.MoserSpindleAndThreeCover

namespace ProtocolC.GolombAndEighteenFlagRW

set_option Elab.async false

open ProtocolC.TargetCalculus
open ProtocolC.AlphaNormalizationNoShadow
open ProtocolC.AlphaNormProofLifting
open ProtocolC.RWProofCombinatorLibrary
open ProtocolC.Phase19DistinctnessAndPAAxiomsRW
open ProtocolC.PrimitiveRecursiveEvalRW
open ProtocolC.DivModPow2AndBitOpsRW
open ProtocolC.FiniteGraphColoringRW

/-! ## Part 1: Shared Tait Combinators (Universal/Existential Dual Lifting & Parametric Diamond) -/

/-- De Morgan dual of `wrapAllVars` is `wrapExVars` of the dual body. -/
theorem dualNNF_wrapAllVars :
    ∀ (vs : List Nat) (body : NNFForm),
      dualNNF (wrapAllVars vs body) = wrapExVars vs (dualNNF body)
  | [], _ => rfl
  | v :: vs, body => by
    simp [wrapAllVars, wrapExVars, dualNNF, dualNNF_wrapAllVars vs body]

/-- De Morgan dual of `disjList` is `conjList` of duals (for non-empty lists). -/
theorem dualNNF_disjList :
    ∀ (fs : List NNFForm), fs ≠ [] →
      dualNNF (disjList fs) = conjList (fs.map dualNNF)
  | [], hne => False.elim (hne rfl)
  | [f], _ => rfl
  | f :: g :: rest, _ => by
    simp [disjList, conjList, dualNNF, dualNNF_disjList (g :: rest) (by simp)]

/-- De Morgan dual of `notInColorsList v cs` is `inColorsList v cs`. -/
theorem dualNNF_notInColorsList (v : Nat) (cs : List Nat) :
    dualNNF (notInColorsList v cs) = inColorsList v cs := by
  rw [← dualNNF_inColorsList, dualNNF_involutive]

/-- `noShadowingNNF` for `wrapAllVars` over a nodup list of variables and quantifier-free body. -/
theorem noShadowingNNF_wrapAllVars :
    ∀ (vs ns : List Nat) (body : NNFForm),
      vs.Nodup → (∀ v ∈ vs, v ∉ ns) → isQuantFreeNNF body = true →
      noShadowingNNF ns [] (wrapAllVars vs body) = true
  | [], ns, body, _, _, hqf => noShadowingNNF_of_quantFree ns [] body hqf
  | v :: vs, ns, body, hnd, hdisj, hqf => by
    simp only [List.nodup_cons] at hnd
    simp only [wrapAllVars, noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨hdisj v List.mem_cons_self, noShadowingNNF_wrapAllVars vs (v :: ns) body hnd.2 ?_ hqf⟩
    intro u hu hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | htail
    · exact hnd.1 hu
    · exact hdisj u (List.mem_cons_of_mem v hu) htail

/-- `noShadowingNNF` for `wrapExVars` over a nodup list of variables and quantifier-free body. -/
theorem noShadowingNNF_wrapExVars :
    ∀ (vs ns : List Nat) (body : NNFForm),
      vs.Nodup → (∀ v ∈ vs, v ∉ ns) → isQuantFreeNNF body = true →
      noShadowingNNF ns [] (wrapExVars vs body) = true
  | [], ns, body, _, _, hqf => noShadowingNNF_of_quantFree ns [] body hqf
  | v :: vs, ns, body, hnd, hdisj, hqf => by
    simp only [List.nodup_cons] at hnd
    simp only [wrapExVars, noShadowingNNF, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    refine ⟨hdisj v List.mem_cons_self, noShadowingNNF_wrapExVars vs (v :: ns) body hnd.2 ?_ hqf⟩
    intro u hu hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | htail
    · exact hnd.1 hu
    · exact hdisj u (List.mem_cons_of_mem v hu) htail

/-- Wrap `CertRW (body :: side)` into `CertRW (wrapExVars vs body :: side)` by instantiating
    every existential variable `v ∈ vs` with `.var v` itself (`substNNF v (.var v) = id`). -/
def certWrapExVarsSelf :
    ∀ (vs : List Nat) (body : NNFForm) (side : List NNFForm),
      vs.Nodup → isQuantFreeNNF body = true → noShadowSeq side →
      CertRW (body :: side) →
      CertRW (wrapExVars vs body :: side)
  | [], _, _, _, _, _, p => p
  | v :: vs, body, side, hnd, hqf, hside, p =>
    have hnd' : v ∉ vs ∧ vs.Nodup := List.nodup_cons.mp hnd
    let pInner : CertRW (wrapExVars vs body :: side) :=
      certWrapExVarsSelf vs body side hnd'.2 hqf hside p
    have hnsOuter : noShadowingNNF [] [] (.ex v (wrapExVars vs body)) = true :=
      noShadowingNNF_wrapExVars (v :: vs) [] body hnd (fun _ _ h => by cases h) hqf
    let pCast : CertRW (substNNF v (.var v) (wrapExVars vs body) :: side) :=
      certCast (by rw [substNNF_self]) pInner
    ⟨.exNum side v (wrapExVars vs body) (.var v) (freeForTermNNF_self v _) pCast.1,
     ⟨noShadowSeq_cons_of hnsOuter hside, pCast.2⟩⟩

/-- Prove `CertRW (conjList (xs.map g) :: side)` from branch proofs for every `x ∈ xs` (`xs ≠ []`),
    avoiding `Exists` elimination into `Type`. -/
def certConjListMapIntro {α : Type} :
    ∀ (xs : List α) (g : α → NNFForm) (side : List NNFForm),
      xs ≠ [] →
      (∀ x ∈ xs, noShadowingNNF [] [] (g x) = true) →
      noShadowSeq side →
      (∀ x ∈ xs, CertRW (g x :: side)) →
      CertRW (conjList (xs.map g) :: side)
  | [], _, _, hne, _, _, _ => False.elim (hne rfl)
  | [x], _, _, _, _, _, hbr => hbr x List.mem_cons_self
  | x :: y :: rest, g, side, _, hns, hside, hbr =>
    have hx : noShadowingNNF [] [] (g x) = true := hns x List.mem_cons_self
    have htail : ∀ z ∈ y :: rest, noShadowingNNF [] [] (g z) = true :=
      fun z hz => hns z (List.mem_cons_of_mem x hz)
    have hconjTail : noShadowingNNF [] [] (conjList ((y :: rest).map g)) = true := by
      have rec_ns : ∀ (zs : List α), zs ≠ [] →
          (∀ z ∈ zs, noShadowingNNF [] [] (g z) = true) →
          noShadowingNNF [] [] (conjList (zs.map g)) = true := by
        intro zs
        induction zs with
        | nil => intro h; exact False.elim (h rfl)
        | cons a as ih =>
          cases as with
          | nil => intro _ h; exact h a List.mem_cons_self
          | cons b bs =>
            intro _ h
            simp only [List.map_cons, conjList, noShadowingNNF, Bool.and_eq_true]
            exact ⟨h a List.mem_cons_self,
              ih (by simp) (fun z hz => h z (List.mem_cons_of_mem a hz))⟩
      exact rec_ns (y :: rest) (by simp) htail
    certAndIntro hx hconjTail hside
      (hbr x List.mem_cons_self)
      (certConjListMapIntro (y :: rest) g side (by simp) htail hside
        (fun z hz => hbr z (List.mem_cons_of_mem x hz)))

/-- **Bridge Color Collision (`certBridgeColorCollision`)**:
    Given `a = col`, `a = b`, and `v = col`, derives `b = v` in 1 `Cut` on `a = v`
    (combining `certSameColorCollision a v col` and `certEqForkTrans a b v`). -/
def certBridgeColorCollision (a b v col : Nat) :
    CertRW [.neq (.var a) (numTerm col), .neq (.var a) (.var b),
            .neq (.var v) (numTerm col), .eq (.var b) (.var v)] :=
  let side : List NNFForm :=
    [.neq (.var a) (numTerm col), .neq (.var a) (.var b),
     .neq (.var v) (numTerm col), .eq (.var b) (.var v)]
  have hside : noShadowSeq side := fun f hf => by
    simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> rfl
  let p1 : CertRW (.eq (.var a) (.var v) :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hside) (certSameColorCollision a v col)
  let p2 : CertRW (.neq (.var a) (.var v) :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      (noShadowSeq_cons_of rfl hside) (certEqForkTrans a b v)
  certCut (.eq (.var a) (.var v)) hside p1 p2

/-- **Reversed-Equation Bridge Color Collision (`certBridgeColorCollisionRev`)**:
    Given `b = col`, `a = b`, and `v = col`, derives `a = v` in 1 `Cut` on `b = v`
    (combining `certSameColorCollision b v col` and `certEqTrans`). -/
def certBridgeColorCollisionRev (a b v col : Nat) :
    CertRW [.neq (.var b) (numTerm col), .neq (.var a) (.var b),
            .neq (.var v) (numTerm col), .eq (.var a) (.var v)] :=
  let side : List NNFForm :=
    [.neq (.var b) (numTerm col), .neq (.var a) (.var b),
     .neq (.var v) (numTerm col), .eq (.var a) (.var v)]
  have hside : noShadowSeq side := fun f hf => by
    simp only [side, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> rfl
  let p1 : CertRW (.eq (.var b) (.var v) :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hside) (certSameColorCollision b v col)
  let p2 : CertRW (.neq (.var b) (.var v) :: side) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ List.mem_cons_self))))
      (noShadowSeq_cons_of rfl hside) (certEqTrans (.var a) (.var b) (.var v))
  certCut (.eq (.var b) (.var v)) hside p1 p2

/-! ## Part 2: Structural Non-3-Colorability of the 10-Vertex, 18-Edge Golomb Graph -/

/-- Exact 18 unit-distance edges of the 10-vertex Golomb graph (`χ = 4`):
    - 6 hub spokes from center `0` to outer hexagon `1..6`,
    - 6 outer hexagon rim edges `1-2-3-4-5-6-1`,
    - 3 inner equilateral triangle edges `7-8-9-7`,
    - 3 connecting bridges `(1,7), (3,8), (5,9)`. -/
def golombEdges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
   (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (1, 6),
   (7, 8), (8, 9), (7, 9),
   (1, 7), (3, 8), (5, 9)]

theorem golombEdges_length : golombEdges.length = 18 := rfl

/-- Closed NNF sentence asserting the 10-vertex, 18-edge Golomb graph is NOT 3-colorable. -/
def golombNot3ColorableForm : NNFForm :=
  nonColorableForm 10 3 golombEdges

theorem certGolombNot3Colorable_noShadowing :
    noShadowingNNF [] [] golombNot3ColorableForm = true :=
  nonColorableForm_noShadowing 10 3 golombEdges

/-- **Structural Spoke-Fan Forcing Lemma (`certHubFanForcesEq`)**:
    In ANY 3-coloring of a 2-triangle hub fan `{h, u, m, v}` with edges
    `(h, u), (h, m), (h, v), (u, m), (m, v)`, forces `c_u = c_v` using ONLY 16 internal
    branching nodes (ZERO brute force)! -/
def certHubFanForcesEq (h u m v : Nat) :
    CertRW [notInColorsList h [0, 1, 2], notInColorsList u [0, 1, 2],
            notInColorsList m [0, 1, 2], notInColorsList v [0, 1, 2],
            .eq (.var h) (.var u), .eq (.var h) (.var m), .eq (.var h) (.var v),
            .eq (.var u) (.var m), .eq (.var m) (.var v), .eq (.var u) (.var v)] :=
  let base : List NNFForm :=
    [notInColorsList h [0, 1, 2], notInColorsList u [0, 1, 2],
     notInColorsList m [0, 1, 2], notInColorsList v [0, 1, 2],
     .eq (.var h) (.var u), .eq (.var h) (.var m), .eq (.var h) (.var v),
     .eq (.var u) (.var m), .eq (.var m) (.var v), .eq (.var u) (.var v)]
  have hnsBase : noShadowSeq base := fun f hf => by
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let splitH : CertRW (notInColorsList h [0, 1, 2] :: base) :=
    certSplitNotInColors h [0, 1, 2] base (by simp) hnsBase fun ch hch =>
      let sH := .neq (.var h) (numTerm ch) :: base
      have hnsH : noShadowSeq sH := noShadowSeq_cons_of rfl hnsBase
      let splitM : CertRW (notInColorsList m [0, 1, 2] :: sH) :=
        certSplitNotInColors m [0, 1, 2] sH (by simp) hnsH fun cm hcm =>
          let sM := .neq (.var m) (numTerm cm) :: sH
          have hnsM : noShadowSeq sM := noShadowSeq_cons_of rfl hnsH
          if hmh : cm = ch then
            certWk (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl
              · simp [sH]
              · rw [← hmh]; simp
              · simp [sH, base]) hnsM (certSameColorCollision h m ch)
          else
            let splitU : CertRW (notInColorsList u [0, 1, 2] :: sM) :=
              certSplitNotInColors u [0, 1, 2] sM (by simp) hnsM fun cu hcu =>
                let sU := .neq (.var u) (numTerm cu) :: sM
                have hnsU : noShadowSeq sU := noShadowSeq_cons_of rfl hnsM
                if huh : cu = ch then
                  certWk (fun f hf => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl | rfl
                    · simp [sM, sH]
                    · rw [← huh]; simp
                    · simp [sM, sH, base]) hnsU (certSameColorCollision h u ch)
                else if hum : cu = cm then
                  certWk (fun f hf => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl | rfl
                    · rw [← hum]; simp
                    · simp [sM]
                    · simp [sM, sH, base]) hnsU (certSameColorCollision u m cm)
                else
                  let splitV : CertRW (notInColorsList v [0, 1, 2] :: sU) :=
                    certSplitNotInColors v [0, 1, 2] sU (by simp) hnsU fun cv hcv =>
                      let sV := .neq (.var v) (numTerm cv) :: sU
                      have hnsV : noShadowSeq sV := noShadowSeq_cons_of rfl hnsU
                      if hvh : cv = ch then
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sU, sM, sH]
                          · rw [← hvh]; simp
                          · simp [sU, sM, sH, base]) hnsV (certSameColorCollision h v ch)
                      else if hvm : cv = cm then
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sU, sM]
                          · rw [← hvm]; simp
                          · simp [sU, sM, sH, base]) hnsV (certSameColorCollision m v cm)
                      else
                        have hvu : cv = cu := by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hch hcm hcu hcv
                          omega
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sU]
                          · rw [← hvu]; simp
                          · simp [sU, sM, sH, base]) hnsV (certSameColorCollision u v cu)
                  certWk (fun f hf => by
                    simp only [List.mem_cons] at hf
                    rcases hf with rfl | ht
                    · simp [sM, sH, base]
                    · exact ht) hnsU splitV
            certWk (fun f hf => by
              simp only [List.mem_cons] at hf
              rcases hf with rfl | ht
              · simp [sH, base]
              · exact ht) hnsM splitU
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf
        rcases hf with rfl | ht
        · simp [base]
        · exact ht) hnsH splitM
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | ht
    · simp
    · exact ht) hnsBase splitH

/-- **Inner-Triangle Shared-Color Refutation (`certTriangleAvoidSharedMid`)**:
    Given `c_a = c_b`, `c_b = c_c`, bridges `(a, t1), (b, t2), (c, t3)`, and inner triangle
    `(t1, t2), (t2, t3), (t1, t3)` over colors `{0, 1, 2}`, derives a contradiction in ONLY
    `3 × 6 = 18` leaf collisions (`b` fixes 1 color, leaving only 2 colors for `K_3` `{t1, t2, t3}`)! -/
def certTriangleAvoidSharedMid (a b c t1 t2 t3 : Nat) :
    CertRW [notInColorsList b [0, 1, 2], notInColorsList t1 [0, 1, 2],
            notInColorsList t2 [0, 1, 2], notInColorsList t3 [0, 1, 2],
            .neq (.var a) (.var b), .neq (.var b) (.var c),
            .eq (.var a) (.var t1), .eq (.var b) (.var t2), .eq (.var c) (.var t3),
            .eq (.var t1) (.var t2), .eq (.var t2) (.var t3), .eq (.var t1) (.var t3)] :=
  let base : List NNFForm :=
    [notInColorsList b [0, 1, 2], notInColorsList t1 [0, 1, 2],
     notInColorsList t2 [0, 1, 2], notInColorsList t3 [0, 1, 2],
     .neq (.var a) (.var b), .neq (.var b) (.var c),
     .eq (.var a) (.var t1), .eq (.var b) (.var t2), .eq (.var c) (.var t3),
     .eq (.var t1) (.var t2), .eq (.var t2) (.var t3), .eq (.var t1) (.var t3)]
  have hnsBase : noShadowSeq base := fun f hf => by
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  -- Split the middle outer vertex b ∈ {0, 1, 2}
  let splitB : CertRW (notInColorsList b [0, 1, 2] :: base) :=
    certSplitNotInColors b [0, 1, 2] base (by simp) hnsBase fun cb hcb =>
      let sB := .neq (.var b) (numTerm cb) :: base
      have hnsB : noShadowSeq sB := noShadowSeq_cons_of rfl hnsBase
      -- Split t2 ∈ {0, 1, 2} (directly adjacent to b via (b, t2))
      let splitT2 : CertRW (notInColorsList t2 [0, 1, 2] :: sB) :=
        certSplitNotInColors t2 [0, 1, 2] sB (by simp) hnsB fun c2 hc2 =>
          let s2 := .neq (.var t2) (numTerm c2) :: sB
          have hns2 : noShadowSeq s2 := noShadowSeq_cons_of rfl hnsB
          if h2b : c2 = cb then
            certWk (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl
              · simp [sB]
              · rw [← h2b]; simp
              · simp [sB, base]) hns2 (certSameColorCollision b t2 cb)
          else
            -- Split t1 ∈ {0, 1, 2} (adjacent to a = b via (a, t1), and to t2 via (t1, t2))
            let splitT1 : CertRW (notInColorsList t1 [0, 1, 2] :: s2) :=
              certSplitNotInColors t1 [0, 1, 2] s2 (by simp) hns2 fun c1 hc1 =>
                let s1 := .neq (.var t1) (numTerm c1) :: s2
                have hns1 : noShadowSeq s1 := noShadowSeq_cons_of rfl hns2
                if h1b : c1 = cb then
                  certWk (fun f hf => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl | rfl | rfl
                    · simp [s2, sB]
                    · simp [s2, sB, base]
                    · rw [← h1b]; simp
                    · simp [s2, sB, base]) hns1 (certBridgeColorCollisionRev a b t1 cb)
                else if h12 : c1 = c2 then
                  certWk (fun f hf => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl | rfl
                    · rw [← h12]; simp
                    · simp [s2]
                    · simp [s2, sB, base]) hns1 (certSameColorCollision t1 t2 c2)
                else
                  -- Split t3 ∈ {0, 1, 2}: every color collides with c (= b), t1, or t2!
                  let splitT3 : CertRW (notInColorsList t3 [0, 1, 2] :: s1) :=
                    certSplitNotInColors t3 [0, 1, 2] s1 (by simp) hns1 fun c3 hc3 =>
                      let s3 := .neq (.var t3) (numTerm c3) :: s1
                      have hns3 : noShadowSeq s3 := noShadowSeq_cons_of rfl hns1
                      if h3b : c3 = cb then
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl | rfl
                          · simp [s1, s2, sB]
                          · simp [s1, s2, sB, base]
                          · rw [← h3b]; simp
                          · simp [s1, s2, sB, base]) hns3 (certBridgeColorCollision b c t3 cb)
                      else if h32 : c3 = c2 then
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [s1, s2]
                          · rw [← h32]; simp
                          · simp [s1, s2, sB, base]) hns3 (certSameColorCollision t2 t3 c2)
                      else
                        have h31 : c3 = c1 := by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcb hc2 hc1 hc3
                          omega
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [s1]
                          · rw [← h31]; simp
                          · simp [s1, s2, sB, base]) hns3 (certSameColorCollision t1 t3 c1)
                  certWk (fun f hf => by
                    simp only [List.mem_cons] at hf
                    rcases hf with rfl | ht
                    · simp [s2, sB, base]
                    · exact ht) hns1 splitT3
            certWk (fun f hf => by
              simp only [List.mem_cons] at hf
              rcases hf with rfl | ht
              · simp [sB, base]
              · exact ht) hns2 splitT1
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf
        rcases hf with rfl | ht
        · simp [base]
        · exact ht) hnsB splitT2
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | ht
    · simp
    · exact ht) hnsBase splitB

/-- **Literal `checkDomain`-Certified `TargetCalculus.RWProof` of Non-3-Colorability of the
    10-Vertex, 18-Edge Golomb Graph (`certGolombNot3Colorable`)**:
    Composes `certHubFanForcesEq 0 1 2 3` (`c1 = c3`) and `certHubFanForcesEq 0 3 4 5`
    (`c3 = c5`) via 2 `Cut`s into `certTriangleAvoidSharedMid 1 3 5 7 8 9` (ZERO `3^10` brute force!). -/
def certGolombNot3Colorable : CertRW [golombNot3ColorableForm] :=
  let core := nonColorableSeq 10 3 golombEdges
  have hnsCore : noShadowSeq core := nonColorableSeq_noShadow 10 3 golombEdges
  have hmemVert : ∀ v < 10, notInColorsList v [0, 1, 2] ∈ core := by
    intro v hv
    simp only [core, nonColorableSeq, List.mem_append, List.mem_map]
    exact Or.inl ⟨v, List.mem_range.mpr hv, rfl⟩
  have hmemEdge : ∀ e ∈ golombEdges, .eq (.var e.1) (.var e.2) ∈ core := by
    intro e he
    simp only [core, nonColorableSeq, List.mem_append, List.mem_map]
    exact Or.inr ⟨e, he, rfl⟩
  -- Fan 1: hub 0 + {1, 2, 3} forces c1 = c3
  let pFan1 : CertRW (.eq (.var 1) (.var 3) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (hmemVert 0 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 1 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 2 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 3 (by omega))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 1) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 2) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 3) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (1, 2) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (2, 3) (by decide))
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hnsCore) (certHubFanForcesEq 0 1 2 3)
  -- Fan 2: hub 0 + {3, 4, 5} forces c3 = c5
  let pFan2 : CertRW (.eq (.var 3) (.var 5) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (hmemVert 0 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 3 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 4 (by omega))
      · exact List.mem_cons_of_mem _ (hmemVert 5 (by omega))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 3) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 4) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (0, 5) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (3, 4) (by decide))
      · exact List.mem_cons_of_mem _ (hmemEdge (4, 5) (by decide))
      · exact List.mem_cons_self)
      (noShadowSeq_cons_of rfl hnsCore) (certHubFanForcesEq 0 3 4 5)
  -- Inner triangle {7, 8, 9} contradicts c1 = c3 = c5
  let pTri : CertRW (.neq (.var 1) (.var 3) :: .neq (.var 3) (.var 5) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemVert 3 (by omega)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemVert 7 (by omega)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemVert 8 (by omega)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemVert 9 (by omega)))
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemEdge (1, 7) (by decide)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemEdge (3, 8) (by decide)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemEdge (5, 9) (by decide)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemEdge (7, 8) (by decide)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemEdge (8, 9) (by decide)))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemEdge (7, 9) (by decide))))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hnsCore))
      (certTriangleAvoidSharedMid 1 3 5 7 8 9)
  let pFan1' : CertRW (.eq (.var 1) (.var 3) :: .neq (.var 3) (.var 5) :: core) :=
    certWk (fun f hf => by
      simp only [List.mem_cons] at hf
      rcases hf with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
      (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hnsCore)) pFan1
  -- Cut 1: eliminate c1 = c3
  let pMid : CertRW (.neq (.var 3) (.var 5) :: core) :=
    certCut (.eq (.var 1) (.var 3)) (noShadowSeq_cons_of rfl hnsCore) pFan1' pTri
  -- Cut 2: eliminate c3 = c5 → CertRW core
  let pCore : CertRW core := certCut (.eq (.var 3) (.var 5)) hnsCore pFan2 pMid
  -- Pack sequent and close ∀ c0..c9
  let pBody := certPackNonColorableBody 10 3 golombEdges (by omega) (by simp [golombEdges]) pCore
  certWrapAllVars (List.range 10) _ List.nodup_range (by
    simp only [isQuantFreeNNF, Bool.and_eq_true]
    exact ⟨disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
        exact notInColorsList_quantFree v (List.range 3)),
      disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl)⟩) pBody

theorem certGolombNot3Colorable_sound (env : Env) :
    holdsNNF env golombNot3ColorableForm := by
  have h := rwProof_sound_sequent certGolombNot3Colorable.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

/-! ## Part 3: Parametric 2-Color-Avoidance 5-Color Moser Spindle (`certMoser5ColorAvoidPair`)
    & Exact E11 18-Flag Exclusion (`certSpindle18Flags5Color`) -/

/-- Parametric 3-color diamond forcing over ANY palette `[r0, r1, r2]`. -/
def certDiamondForcesEqColors (r0 r1 r2 a b c d : Nat) :
    CertRW [notInColorsList a [r0, r1, r2], notInColorsList b [r0, r1, r2],
            notInColorsList c [r0, r1, r2], notInColorsList d [r0, r1, r2],
            .eq (.var a) (.var b), .eq (.var a) (.var c), .eq (.var b) (.var c),
            .eq (.var b) (.var d), .eq (.var c) (.var d), .eq (.var a) (.var d)] :=
  let cs : List Nat := [r0, r1, r2]
  let base : List NNFForm :=
    [notInColorsList a cs, notInColorsList b cs,
     notInColorsList c cs, notInColorsList d cs,
     .eq (.var a) (.var b), .eq (.var a) (.var c), .eq (.var b) (.var c),
     .eq (.var b) (.var d), .eq (.var c) (.var d), .eq (.var a) (.var d)]
  have hnsBase : noShadowSeq base := fun f hf => by
    simp only [base, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  let splitA : CertRW (notInColorsList a cs :: base) :=
    certSplitNotInColors a cs base (by simp [cs]) hnsBase fun ca hca =>
      let sA := .neq (.var a) (numTerm ca) :: base
      have hnsA : noShadowSeq sA := noShadowSeq_cons_of rfl hnsBase
      let splitB : CertRW (notInColorsList b cs :: sA) :=
        certSplitNotInColors b cs sA (by simp [cs]) hnsA fun cb hcb =>
          let sB := .neq (.var b) (numTerm cb) :: sA
          have hnsB : noShadowSeq sB := noShadowSeq_cons_of rfl hnsA
          if hba : cb = ca then
            certWk (fun f hf => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
              rcases hf with rfl | rfl | rfl
              · simp [sA]
              · rw [← hba]; simp
              · simp [sA, base]) hnsB (certSameColorCollision a b ca)
          else
            let splitC : CertRW (notInColorsList c cs :: sB) :=
              certSplitNotInColors c cs sB (by simp [cs]) hnsB fun cc hcc =>
                let sC := .neq (.var c) (numTerm cc) :: sB
                have hnsC : noShadowSeq sC := noShadowSeq_cons_of rfl hnsB
                if hca' : cc = ca then
                  certWk (fun f hf => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl | rfl
                    · simp [sB, sA]
                    · rw [← hca']; simp
                    · simp [sB, sA, base]) hnsC (certSameColorCollision a c ca)
                else if hcb' : cc = cb then
                  certWk (fun f hf => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                    rcases hf with rfl | rfl | rfl
                    · simp [sB]
                    · rw [← hcb']; simp
                    · simp [sB, sA, base]) hnsC (certSameColorCollision b c cb)
                else
                  let splitD : CertRW (notInColorsList d cs :: sC) :=
                    certSplitNotInColors d cs sC (by simp [cs]) hnsC fun cd hcd =>
                      let sD := .neq (.var d) (numTerm cd) :: sC
                      have hnsD : noShadowSeq sD := noShadowSeq_cons_of rfl hnsC
                      if hdb : cd = cb then
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sC, sB]
                          · rw [← hdb]; simp
                          · simp [sC, sB, sA, base]) hnsD (certSameColorCollision b d cb)
                      else if hdc : cd = cc then
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sC]
                          · rw [← hdc]; simp
                          · simp [sC, sB, sA, base]) hnsD (certSameColorCollision c d cc)
                      else
                        have hda : cd = ca := by
                          simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at hca hcb hcc hcd
                          omega
                        certWk (fun f hf => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
                          rcases hf with rfl | rfl | rfl
                          · simp [sC, sB, sA]
                          · rw [← hda]; simp
                          · simp [sC, sB, sA, base]) hnsD (certSameColorCollision a d ca)
                  certWk (fun f hf => by
                    simp only [List.mem_cons] at hf
                    rcases hf with rfl | ht
                    · simp [sB, sA, base]
                    · exact ht) hnsC splitD
            certWk (fun f hf => by
              simp only [List.mem_cons] at hf
              rcases hf with rfl | ht
              · simp [sA, base]
              · exact ht) hnsB splitC
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf
        rcases hf with rfl | ht
        · simp [base]
        · exact ht) hnsA splitB
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | ht
    · simp [cs]
    · exact ht) hnsBase splitA

/-- Closed 3-color Moser spindle non-colorability sentence over arbitrary palette `[r0, r1, r2]`.
    Note: `moserNot3ColorableColorsForm 0 1 2 = moserNot3ColorableForm` definitionally (`rfl`)! -/
def moserNot3ColorableColorsForm (r0 r1 r2 : Nat) : NNFForm :=
  wrapAllVars (List.range 7)
    (.or (disjList ((List.range 7).map (fun v => notInColorsList v [r0, r1, r2])))
         (disjList (moserEdges.map (fun e => .eq (.var e.1) (.var e.2)))))

theorem moserNot3ColorableColorsForm_012 :
    moserNot3ColorableColorsForm 0 1 2 = moserNot3ColorableForm := rfl

theorem moserNot3ColorableColorsForm_noShadowing (r0 r1 r2 : Nat) :
    noShadowingNNF [] [] (moserNot3ColorableColorsForm r0 r1 r2) = true := by
  apply noShadowingNNF_wrapAllVars (List.range 7) [] _ List.nodup_range (fun _ _ h => by cases h)
  simp only [isQuantFreeNNF, Bool.and_eq_true]
  refine ⟨disjList_quantFree _ ?_, disjList_quantFree _ ?_⟩
  · intro f hf
    rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
    exact notInColorsList_quantFree v [r0, r1, r2]
  · intro f hf
    rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl

/-- Certified non-3-colorability of the Moser spindle on ANY 3-color palette `[r0, r1, r2]`.
    When `[r0, r1, r2] = [0, 1, 2]`, reuses `FiniteGraphColoringRW.certMoserNot3Colorable`
    directly with ZERO duplication! -/
def certMoserNot3ColorableOnColors (r0 r1 r2 : Nat) :
    CertRW [moserNot3ColorableColorsForm r0 r1 r2] :=
  if h012 : r0 = 0 ∧ r1 = 1 ∧ r2 = 2 then
    certCast (by rcases h012 with ⟨rfl, rfl, rfl⟩; rfl) certMoserNot3Colorable
  else
    let vsForms := (List.range 7).map (fun v => notInColorsList v [r0, r1, r2])
    let edForms := moserEdges.map (fun e => .eq (.var e.1) (.var e.2))
    let core := vsForms ++ edForms
    have hvsNs : ∀ f ∈ vsForms, noShadowingNNF [] [] f = true := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
      exact noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree v [r0, r1, r2])
    have hedNs : ∀ f ∈ edForms, noShadowingNNF [] [] f = true := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl
    have hnsCore : noShadowSeq core := fun f hf => by
      simp only [core, List.mem_append] at hf
      rcases hf with h1 | h2
      · exact hvsNs f h1
      · exact hedNs f h2
    have hmemVert : ∀ v < 7, notInColorsList v [r0, r1, r2] ∈ core := by
      intro v hv
      simp only [core, vsForms, List.mem_append, List.mem_map]
      exact Or.inl ⟨v, List.mem_range.mpr hv, rfl⟩
    have hmemEdge : ∀ e ∈ moserEdges, .eq (.var e.1) (.var e.2) ∈ core := by
      intro e he
      simp only [core, edForms, List.mem_append, List.mem_map]
      exact Or.inr ⟨e, he, rfl⟩
    let pLeft : CertRW (.eq (.var 0) (.var 3) :: core) :=
      certWk (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ (hmemVert 0 (by omega))
        · exact List.mem_cons_of_mem _ (hmemVert 1 (by omega))
        · exact List.mem_cons_of_mem _ (hmemVert 2 (by omega))
        · exact List.mem_cons_of_mem _ (hmemVert 3 (by omega))
        · exact List.mem_cons_of_mem _ (hmemEdge (0, 1) (by decide))
        · exact List.mem_cons_of_mem _ (hmemEdge (0, 2) (by decide))
        · exact List.mem_cons_of_mem _ (hmemEdge (1, 2) (by decide))
        · exact List.mem_cons_of_mem _ (hmemEdge (1, 3) (by decide))
        · exact List.mem_cons_of_mem _ (hmemEdge (2, 3) (by decide))
        · exact List.mem_cons_self)
        (noShadowSeq_cons_of rfl hnsCore) (certDiamondForcesEqColors r0 r1 r2 0 1 2 3)
    let pRight : CertRW (.eq (.var 0) (.var 6) :: core) :=
      certWk (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ (hmemVert 0 (by omega))
        · exact List.mem_cons_of_mem _ (hmemVert 4 (by omega))
        · exact List.mem_cons_of_mem _ (hmemVert 5 (by omega))
        · exact List.mem_cons_of_mem _ (hmemVert 6 (by omega))
        · exact List.mem_cons_of_mem _ (hmemEdge (0, 4) (by decide))
        · exact List.mem_cons_of_mem _ (hmemEdge (0, 5) (by decide))
        · exact List.mem_cons_of_mem _ (hmemEdge (4, 5) (by decide))
        · exact List.mem_cons_of_mem _ (hmemEdge (4, 6) (by decide))
        · exact List.mem_cons_of_mem _ (hmemEdge (5, 6) (by decide))
        · exact List.mem_cons_self)
        (noShadowSeq_cons_of rfl hnsCore) (certDiamondForcesEqColors r0 r1 r2 0 4 5 6)
    let pFork : CertRW (.neq (.var 0) (.var 3) :: .neq (.var 0) (.var 6) :: core) :=
      certWk (fun f hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hmemEdge (3, 6) (by decide))))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hnsCore)) (certEqForkTrans 0 3 6)
    let pLeft' : CertRW (.eq (.var 0) (.var 3) :: .neq (.var 0) (.var 6) :: core) :=
      certWk (fun f hf => by
        simp only [List.mem_cons] at hf
        rcases hf with rfl | ht
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
        (noShadowSeq_cons_of rfl (noShadowSeq_cons_of rfl hnsCore)) pLeft
    let pMid : CertRW (.neq (.var 0) (.var 6) :: core) :=
      certCut (.eq (.var 0) (.var 3)) (noShadowSeq_cons_of rfl hnsCore) pLeft' pFork
    let pCore : CertRW core := certCut (.eq (.var 0) (.var 6)) hnsCore pRight pMid
    let p1 : CertRW (disjList vsForms :: edForms) :=
      certPackDisjListAux vsForms edForms (by simp [vsForms]) hvsNs hedNs pCore
    have hdisjVsNs : noShadowingNNF [] [] (disjList vsForms) = true :=
      noShadowingNNF_of_quantFree [] [] _ (disjList_quantFree vsForms (fun f hf => by
        rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
        exact notInColorsList_quantFree v [r0, r1, r2]))
    have hdisjEdNs : noShadowingNNF [] [] (disjList edForms) = true :=
      noShadowingNNF_of_quantFree [] [] _ (disjList_quantFree edForms (fun f hf => by
        rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl))
    let pMove : CertRW (edForms ++ [disjList vsForms]) :=
      certWk (fun x hx => by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | ht
        · exact Or.inr rfl
        · exact Or.inl ht)
        (fun x hx => by
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with h1 | rfl
          · exact hedNs x h1
          · exact hdisjVsNs) p1
    let p2 : CertRW [disjList edForms, disjList vsForms] :=
      certPackDisjListAux edForms [disjList vsForms] (by simp [edForms, moserEdges])
        hedNs (noShadowSeq_singleton hdisjVsNs) pMove
    let pSwap : CertRW [disjList vsForms, disjList edForms] :=
      certWk (fun x hx => by simp at hx ⊢; exact hx.symm) (noShadowSeq_pair hdisjVsNs hdisjEdNs) p2
    let pBody := certPackOr hdisjVsNs hdisjEdNs pSwap
    certWrapAllVars (List.range 7) _ List.nodup_range (by
      simp only [isQuantFreeNNF, Bool.and_eq_true]
      exact ⟨disjList_quantFree _ (fun f hf => by
          rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
          exact notInColorsList_quantFree v [r0, r1, r2]),
        disjList_quantFree _ (fun f hf => by
          rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl)⟩) pBody

/-- Forbidden-color site flag `c_v = a ∨ c_v = b` matching flags `0..6` of
    `MoserSpindleAndThreeCover.spindleFlag`. -/
def siteFlag (a b v : Nat) : NNFForm :=
  .or (.eq (.var v) (numTerm a)) (.eq (.var v) (numTerm b))

/-- Exact 18-flag disjunction list matching `MoserSpindleAndThreeCover.spindleFlag`:
    - indices `0..6`: `c_i = a ∨ c_i = b`,
    - indices `7..17`: `c_{e.1} = c_{e.2}` for all `11` edges `e ∈ moserEdges`. -/
def spindle18FlagList (a b : Nat) : List NNFForm :=
  (List.range 7).map (siteFlag a b) ++ moserEdges.map (fun e => .eq (.var e.1) (.var e.2))

theorem spindle18FlagList_length (a b : Nat) : (spindle18FlagList a b).length = 18 := rfl

/-- Unpacked sequent for 5-color 18-flag Moser spindle exclusion avoiding `{a, b}`. -/
def spindle18FlagsSeq (a b : Nat) : List NNFForm :=
  (List.range 7).map (fun v => notInColorsList v (List.range 5)) ++ spindle18FlagList a b

/-- **Closed 5-Color 18-Flag Moser Spindle Sentence (`spindle18FlagsForm a b`)**:
    `∀ c0..c6, (⋀_{i<7} c_i ∈ {0..4}) → (⋁_{j<18} flag_j(a, b, c))`,
    directly encoding `MoserSpindleAndThreeCover.spindle_18_flags_cover_all` in `TargetCalculus`! -/
def spindle18FlagsForm (a b : Nat) : NNFForm :=
  wrapAllVars (List.range 7)
    (.or (disjList ((List.range 7).map (fun v => notInColorsList v (List.range 5))))
         (disjList (spindle18FlagList a b)))

theorem spindle18FlagsForm_noShadowing (a b : Nat) :
    noShadowingNNF [] [] (spindle18FlagsForm a b) = true := by
  apply noShadowingNNF_wrapAllVars (List.range 7) [] _ List.nodup_range (fun _ _ h => by cases h)
  simp only [isQuantFreeNNF, Bool.and_eq_true]
  refine ⟨disjList_quantFree _ ?_, disjList_quantFree _ ?_⟩
  · intro f hf
    rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
    exact notInColorsList_quantFree v (List.range 5)
  · intro f hf
    simp only [spindle18FlagList, List.mem_append, List.mem_map] at hf
    rcases hf with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩
    · rfl
    · rfl

/-- Remaining 3 colors in `{0, 1, 2, 3, 4} \ {a, b}`. -/
def remaining3Colors (a b : Nat) : List Nat :=
  [0, 1, 2, 3, 4].filter (fun c => c != a && c != b)

theorem mem_or_remaining3Colors {a b c : Nat} (hc : c ∈ [0, 1, 2, 3, 4]) :
    c = a ∨ c = b ∨ c ∈ remaining3Colors a b := by
  by_cases hca : c = a
  · exact Or.inl hca
  · by_cases hcb : c = b
    · exact Or.inr (Or.inl hcb)
    · exact Or.inr (Or.inr (List.mem_filter.mpr ⟨hc, by simp [hca, hcb]⟩))

theorem remaining3Colors_length {a b : Nat} (ha : a < 5) (hb : b < 5) (hab : a ≠ b) :
    (remaining3Colors a b).length = 3 := by
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hb' : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases ha' with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb' with rfl | rfl | rfl | rfl | rfl <;>
    first | exact False.elim (hab rfl) | rfl

/-- **Zero-Cut 5-to-3 Color Reduction Lemma (`certReduce5To3`)**:
    Given `v ∈ {0,1,2,3,4}` and `v ∉ {a, b}`, derives `v ∈ {r0, r1, r2}` in ZERO cuts
    (5 immediate `.ax1` leaves)! -/
def certReduce5To3 (v a b r0 r1 r2 : Nat) (hrem : remaining3Colors a b = [r0, r1, r2]) :
    CertRW [inColorsList v [r0, r1, r2], notInColorsList v [0, 1, 2, 3, 4], siteFlag a b v] :=
  let base : List NNFForm :=
    [inColorsList v [r0, r1, r2], notInColorsList v [0, 1, 2, 3, 4], siteFlag a b v]
  have hnsBase : noShadowSeq base := noShadowSeq_triple rfl rfl rfl
  let pSplit : CertRW (notInColorsList v [0, 1, 2, 3, 4] :: base) :=
    certSplitNotInColors v [0, 1, 2, 3, 4] base (by simp) hnsBase fun c hc =>
      let sC := .neq (.var v) (numTerm c) :: base
      have hnsC : noShadowSeq sC := noShadowSeq_cons_of rfl hnsBase
      if hca : c = a then
        let pAx : CertRW [.eq (.var v) (numTerm a), .neq (.var v) (numTerm a)] :=
          ⟨.ax1 [] (.eq (.var v) (numTerm a)) rfl, noShadowSeq_pair rfl rfl⟩
        let pOr : CertRW [siteFlag a b v, .neq (.var v) (numTerm a)] :=
          certOrIntroLeft (.eq (.var v) (numTerm a)) (.eq (.var v) (numTerm b))
            rfl rfl (noShadowSeq_singleton rfl) pAx
        certWk (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · simp [base]
          · rw [← hca]; exact List.mem_cons_self) hnsC pOr
      else if hcb : c = b then
        let pAx : CertRW [.eq (.var v) (numTerm b), .neq (.var v) (numTerm b)] :=
          ⟨.ax1 [] (.eq (.var v) (numTerm b)) rfl, noShadowSeq_pair rfl rfl⟩
        let pOr : CertRW [siteFlag a b v, .neq (.var v) (numTerm b)] :=
          certOrIntroRight (.eq (.var v) (numTerm a)) (.eq (.var v) (numTerm b))
            rfl rfl (noShadowSeq_singleton rfl) pAx
        certWk (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · simp [base]
          · rw [← hcb]; exact List.mem_cons_self) hnsC pOr
      else
        have hmemR : c = r0 ∨ c = r1 ∨ c = r2 := by
          have h := mem_or_remaining3Colors (a := a) (b := b) hc
          rcases h with h1 | h2 | h3
          · exact False.elim (hca h1)
          · exact False.elim (hcb h2)
          · rw [hrem] at h3
            simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
            exact h3
        let pIn : CertRW [inColorsList v [r0, r1, r2], .neq (.var v) (numTerm c)] :=
          if hr0 : c = r0 then
            let pAx : CertRW [.eq (.var v) (numTerm r0), .neq (.var v) (numTerm r0)] :=
              ⟨.ax1 [] (.eq (.var v) (numTerm r0)) rfl, noShadowSeq_pair rfl rfl⟩
            let pR0 : CertRW [inColorsList v [r0, r1, r2], .neq (.var v) (numTerm r0)] :=
              certOrIntroLeft (.eq (.var v) (numTerm r0)) (inColorsList v [r1, r2])
                rfl rfl (noShadowSeq_singleton rfl) pAx
            certCast (by rw [hr0]) pR0
          else if hr1 : c = r1 then
            let pAx : CertRW [.eq (.var v) (numTerm r1), .neq (.var v) (numTerm r1)] :=
              ⟨.ax1 [] (.eq (.var v) (numTerm r1)) rfl, noShadowSeq_pair rfl rfl⟩
            let pR1 : CertRW [inColorsList v [r0, r1, r2], .neq (.var v) (numTerm r1)] :=
              certOrIntroRight (.eq (.var v) (numTerm r0)) (inColorsList v [r1, r2])
                rfl rfl (noShadowSeq_singleton rfl)
                (certOrIntroLeft (.eq (.var v) (numTerm r1)) (.eq (.var v) (numTerm r2))
                  rfl rfl (noShadowSeq_singleton rfl) pAx)
            certCast (by rw [hr1]) pR1
          else
            have hr2 : c = r2 := by
              rcases hmemR with h0 | h1 | h2
              · exact False.elim (hr0 h0)
              · exact False.elim (hr1 h1)
              · exact h2
            let pAx : CertRW [.eq (.var v) (numTerm r2), .neq (.var v) (numTerm r2)] :=
              ⟨.ax1 [] (.eq (.var v) (numTerm r2)) rfl, noShadowSeq_pair rfl rfl⟩
            let pR2 : CertRW [inColorsList v [r0, r1, r2], .neq (.var v) (numTerm r2)] :=
              certOrIntroRight (.eq (.var v) (numTerm r0)) (inColorsList v [r1, r2])
                rfl rfl (noShadowSeq_singleton rfl)
                (certOrIntroRight (.eq (.var v) (numTerm r1)) (.eq (.var v) (numTerm r2))
                  rfl rfl (noShadowSeq_singleton rfl) pAx)
            certCast (by rw [hr2]) pR2
        certWk (fun f hf => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · simp [base]
          · exact List.mem_cons_self) hnsC pIn
  certWk (fun f hf => by
    simp only [List.mem_cons] at hf
    rcases hf with rfl | ht
    · simp
    · exact ht) hnsBase pSplit

/-- **Parametric 2-Color-Avoidance 5-Color Moser Spindle Lifting Combinator
    (`certMoser5ColorAvoidPair`)**:
    For EVERY pair of distinct forbidden colors `a, b ∈ {0, 1, 2, 3, 4}` (`a ≠ b`), builds an
    actual literal `checkDomain`-certified `TargetCalculus.RWProof` of the exact 18-flag
    5-color exclusion sentence `spindle18FlagsForm a b` by reducing 5 colors to the remaining
    3 colors and invoking `certMoserNot3ColorableOnColors` (directly `certMoserNot3Colorable`
    for `{3, 4}`!) in **1 SINGLE `Cut`**! -/
def certMoser5ColorAvoidPair (a b : Nat) (ha : a < 5) (hb : b < 5) (hab : a ≠ b) :
    CertRW [spindle18FlagsForm a b] :=
  match hrem : remaining3Colors a b with
  | [r0, r1, r2] =>
    let vs5 := (List.range 7).map (fun v => notInColorsList v (List.range 5))
    let fl18 := spindle18FlagList a b
    let side := spindle18FlagsSeq a b
    have hvs5Ns : ∀ f ∈ vs5, noShadowingNNF [] [] f = true := by
      intro f hf
      rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
      exact noShadowingNNF_of_quantFree [] [] _ (notInColorsList_quantFree v (List.range 5))
    have hfl18Ns : ∀ f ∈ fl18, noShadowingNNF [] [] f = true := by
      intro f hf
      simp only [fl18, spindle18FlagList, List.mem_append, List.mem_map] at hf
      rcases hf with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩ <;> rfl
    have hnsSide : noShadowSeq side := fun f hf => by
      simp only [side, spindle18FlagsSeq, List.mem_append] at hf
      rcases hf with h1 | h2
      · exact hvs5Ns f h1
      · exact hfl18Ns f h2
    have hmemV5 : ∀ v < 7, notInColorsList v [0, 1, 2, 3, 4] ∈ side := by
      intro v hv
      simp only [side, spindle18FlagsSeq, List.mem_append, List.mem_map]
      exact Or.inl ⟨v, List.mem_range.mpr hv, rfl⟩
    have hmemSite : ∀ v < 7, siteFlag a b v ∈ side := by
      intro v hv
      simp only [side, spindle18FlagsSeq, spindle18FlagList, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl ⟨v, List.mem_range.mpr hv, rfl⟩)
    have hmemEdge : ∀ e ∈ moserEdges, .eq (.var e.1) (.var e.2) ∈ side := by
      intro e he
      simp only [side, spindle18FlagsSeq, spindle18FlagList, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr ⟨e, he, rfl⟩)
    let vs3 := (List.range 7).map (fun v => notInColorsList v [r0, r1, r2])
    let ed3 := moserEdges.map (fun e => .eq (.var e.1) (.var e.2))
    let moserBody : NNFForm := .or (disjList vs3) (disjList ed3)
    have hMoserBodyQf : isQuantFreeNNF moserBody = true := by
      simp only [moserBody, isQuantFreeNNF, Bool.and_eq_true]
      exact ⟨disjList_quantFree _ (fun f hf => by
          rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
          exact notInColorsList_quantFree v [r0, r1, r2]),
        disjList_quantFree _ (fun f hf => by
          rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl)⟩
    -- Prove dual of left conjunct: ⋀_{v<7} inColorsList v [r0, r1, r2]
    let vs3Dual := vs3.map dualNNF
    have hvs3DualEq : vs3Dual = (List.range 7).map (fun v => inColorsList v [r0, r1, r2]) := by
      simp only [vs3Dual, vs3, List.map_map]
      apply List.map_congr_left
      intro v _
      exact dualNNF_notInColorsList v [r0, r1, r2]
    let pSites : CertRW (conjList vs3Dual :: side) :=
      certCast (by rw [hvs3DualEq])
        (certConjListMapIntro (List.range 7) (fun v => inColorsList v [r0, r1, r2]) side
          (by simp) (fun v _ => rfl) hnsSide (fun v hv =>
            have hv7 : v < 7 := List.mem_range.mp hv
            certWk (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hmemV5 v hv7)
              · exact List.mem_cons_of_mem _ (hmemSite v hv7))
              (noShadowSeq_cons_of rfl hnsSide)
              (certReduce5To3 v a b r0 r1 r2 hrem)))
    -- Prove dual of right conjunct: ⋀_{e ∈ moserEdges} c_{e.1} ≠ c_{e.2}
    let ed3Dual := ed3.map dualNNF
    have hed3DualEq : ed3Dual = moserEdges.map (fun e => .neq (.var e.1) (.var e.2)) := by
      simp only [ed3Dual, ed3, List.map_map]; rfl
    let pEdges : CertRW (conjList ed3Dual :: side) :=
      certCast (by rw [hed3DualEq])
        (certConjListMapIntro moserEdges (fun e => .neq (.var e.1) (.var e.2)) side
          (by simp [moserEdges]) (fun _ _ => rfl) hnsSide (fun e he =>
            let pAx : CertRW [.eq (.var e.1) (.var e.2), .neq (.var e.1) (.var e.2)] :=
              ⟨.ax1 [] (.eq (.var e.1) (.var e.2)) rfl, noShadowSeq_pair rfl rfl⟩
            certWk (fun x hx => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact List.mem_cons_of_mem _ (hmemEdge e he)
              · exact List.mem_cons_self)
              (noShadowSeq_cons_of rfl hnsSide) pAx))
    -- Combine into dualNNF moserBody and wrap ∃ c0..c6 with self-instantiation
    have hDualBodyEq :
        dualNNF moserBody = .and (conjList vs3Dual) (conjList ed3Dual) := by
      simp only [moserBody, dualNNF, dualNNF_disjList vs3 (by simp [vs3]),
        dualNNF_disjList ed3 (by simp [ed3, moserEdges]), vs3Dual, ed3Dual]
    have hnsLeft : noShadowingNNF [] [] (conjList vs3Dual) = true :=
      noShadowingNNF_of_quantFree [] [] _ (conjList_quantFree vs3Dual (fun f hf => by
        rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
        rcases List.mem_map.mp hg with ⟨v, _, rfl⟩
        rw [dualNNF_notInColorsList]; exact inColorsList_quantFree v [r0, r1, r2]))
    have hnsRight : noShadowingNNF [] [] (conjList ed3Dual) = true :=
      noShadowingNNF_of_quantFree [] [] _ (conjList_quantFree ed3Dual (fun f hf => by
        rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
        rcases List.mem_map.mp hg with ⟨e, _, rfl⟩; rfl))
    let pDualBody : CertRW (dualNNF moserBody :: side) :=
      certCast (by rw [hDualBodyEq]) (certAndIntro hnsLeft hnsRight hnsSide pSites pEdges)
    let pDualClosed : CertRW (dualNNF (moserNot3ColorableColorsForm r0 r1 r2) :: side) :=
      certCast (by rw [moserNot3ColorableColorsForm, dualNNF_wrapAllVars])
        (certWrapExVarsSelf (List.range 7) (dualNNF moserBody) side List.nodup_range
          (by rw [isQuantFreeNNF_dualNNF]; exact hMoserBodyQf) hnsSide pDualBody)
    -- 1 SINGLE CUT directly against `certMoserNot3ColorableOnColors r0 r1 r2`
    -- (which IS `certMoserNot3Colorable` when `[r0, r1, r2] = [0, 1, 2]`!)
    let pMoserWk : CertRW (moserNot3ColorableColorsForm r0 r1 r2 :: side) :=
      certWk (fun f hf => by simp at hf; subst hf; exact List.mem_cons_self)
        (noShadowSeq_cons_of (moserNot3ColorableColorsForm_noShadowing r0 r1 r2) hnsSide)
        (certMoserNot3ColorableOnColors r0 r1 r2)
    let pSide : CertRW side :=
      certCut (moserNot3ColorableColorsForm r0 r1 r2) hnsSide pMoserWk pDualClosed
    -- Pack side into `spindle18FlagsForm a b`
    let p1 : CertRW (disjList vs5 :: fl18) :=
      certPackDisjListAux vs5 fl18 (by simp [vs5]) hvs5Ns hfl18Ns pSide
    have hdisjVs5Ns : noShadowingNNF [] [] (disjList vs5) = true :=
      noShadowingNNF_of_quantFree [] [] _ (disjList_quantFree vs5 (fun f hf => by
        rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
        exact notInColorsList_quantFree v (List.range 5)))
    have hdisjFl18Ns : noShadowingNNF [] [] (disjList fl18) = true :=
      noShadowingNNF_of_quantFree [] [] _ (disjList_quantFree fl18 (fun f hf => by
        simp only [fl18, spindle18FlagList, List.mem_append, List.mem_map] at hf
        rcases hf with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩ <;> rfl))
    let pMove : CertRW (fl18 ++ [disjList vs5]) :=
      certWk (fun x hx => by
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with rfl | ht
        · exact Or.inr rfl
        · exact Or.inl ht)
        (fun x hx => by
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with h1 | rfl
          · exact hfl18Ns x h1
          · exact hdisjVs5Ns) p1
    let p2 : CertRW [disjList fl18, disjList vs5] :=
      certPackDisjListAux fl18 [disjList vs5] (by simp [fl18, spindle18FlagList])
        hfl18Ns (noShadowSeq_singleton hdisjVs5Ns) pMove
    let pSwap : CertRW [disjList vs5, disjList fl18] :=
      certWk (fun x hx => by simp at hx ⊢; exact hx.symm)
        (noShadowSeq_pair hdisjVs5Ns hdisjFl18Ns) p2
    let pBody := certPackOr hdisjVs5Ns hdisjFl18Ns pSwap
    certWrapAllVars (List.range 7) _ List.nodup_range (by
      simp only [isQuantFreeNNF, Bool.and_eq_true]
      exact ⟨disjList_quantFree _ (fun f hf => by
          rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
          exact notInColorsList_quantFree v (List.range 5)),
        disjList_quantFree _ (fun f hf => by
          simp only [spindle18FlagList, List.mem_append, List.mem_map] at hf
          rcases hf with ⟨v, _, rfl⟩ | ⟨e, _, rfl⟩ <;> rfl)⟩) pBody
  | [] => False.elim (by have := remaining3Colors_length ha hb hab; rw [hrem] at this; simp at this)
  | [_] => False.elim (by have := remaining3Colors_length ha hb hab; rw [hrem] at this; simp at this)
  | [_, _] => False.elim (by have := remaining3Colors_length ha hb hab; rw [hrem] at this; simp at this)
  | _ :: _ :: _ :: _ :: _ =>
    False.elim (by have := remaining3Colors_length ha hb hab; rw [hrem] at this; simp at this)

/-- **Canonical E11 Uniform 18-Flag 5-Color Moser Spindle Certificate (`certSpindle18Flags5Color`)**:
    Instantiates `certMoser5ColorAvoidPair 3 4` (directly cutting against
    `FiniteGraphColoringRW.certMoserNot3Colorable` for the canonical `{3, 4}` forbidden pair!). -/
def certSpindle18Flags5Color : CertRW [spindle18FlagsForm 3 4] :=
  certMoser5ColorAvoidPair 3 4 (by omega) (by omega) (by omega)

/-- Parametric soundness of `certMoser5ColorAvoidPair` in `(ℕ, 𝒫(ℕ))`. -/
theorem certMoser5ColorAvoidPair_sound (a b : Nat) (ha : a < 5) (hb : b < 5) (hab : a ≠ b)
    (env : Env) : holdsNNF env (spindle18FlagsForm a b) := by
  have h := rwProof_sound_sequent (certMoser5ColorAvoidPair a b ha hb hab).1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

/-- Soundness of `certSpindle18Flags5Color` in `(ℕ, 𝒫(ℕ))`. -/
theorem certSpindle18Flags5Color_sound (env : Env) :
    holdsNNF env (spindle18FlagsForm 3 4) :=
  certMoser5ColorAvoidPair_sound 3 4 (by omega) (by omega) (by omega) env

/-! ### Direct Semantic Bridge to `ProtocolC.MoserSpindleAndThreeCover` -/

/-- Exact edge-list identity between `FiniteGraphColoringRW.moserEdges` and
    `MoserSpindleAndThreeCover.moserEdges`. -/
theorem moserEdges_match_threeCover :
    moserEdges = MoserSpindleAndThreeCover.moserEdges.map (fun e => (e.1.val, e.2.val)) := rfl

private theorem evalTerm_numTerm (ρ : Nat → Nat) : ∀ k : Nat, evalTerm ρ (numTerm k) = k
  | 0 => rfl
  | k + 1 => by simp [numTerm, numeral, evalTerm, evalTerm_numTerm ρ k]

/-- Semantic extraction: `TargetCalculus` soundness of `certMoser5ColorAvoidPair` directly
    implies `MoserSpindleAndThreeCover.spindleFlag` for EVERY 5-coloring `c : Fin 7 → Fin 5`
    and EVERY distinct forbidden pair `f1 ≠ f2`! -/
theorem certMoser5ColorAvoidPair_implies_spindleFlag
    (c : Fin 7 → Fin 5) (f1 f2 : Fin 5) (hf : f1 ≠ f2) :
    ∃ j : Fin 18, MoserSpindleAndThreeCover.spindleFlag f1 f2 c j := by
  have hne : f1.val ≠ f2.val := fun h => hf (Fin.ext h)
  let e0 : Env := (fun _ => 0, fun _ _ => False)
  let e7 : Env :=
    envUpdateNum (envUpdateNum (envUpdateNum (envUpdateNum
      (envUpdateNum (envUpdateNum (envUpdateNum e0 0 (c 0).val) 1 (c 1).val) 2 (c 2).val)
      3 (c 3).val) 4 (c 4).val) 5 (c 5).val) 6 (c 6).val
  have hv0 : e7.1 0 = (c 0).val := rfl
  have hv1 : e7.1 1 = (c 1).val := rfl
  have hv2 : e7.1 2 = (c 2).val := rfl
  have hv3 : e7.1 3 = (c 3).val := rfl
  have hv4 : e7.1 4 = (c 4).val := rfl
  have hv5 : e7.1 5 = (c 5).val := rfl
  have hv6 : e7.1 6 = (c 6).val := rfl
  have hSound := certMoser5ColorAvoidPair_sound f1.val f2.val f1.isLt f2.isLt hne e0
  have hInst :
      holdsNNF e7 (disjList ((List.range 7).map (fun v => notInColorsList v (List.range 5)))) ∨
      holdsNNF e7 (disjList (spindle18FlagList f1.val f2.val)) :=
    hSound (c 0).val (c 1).val (c 2).val (c 3).val (c 4).val (c 5).val (c 6).val
  rcases hInst with hLeft | hRight
  · simp only [disjList, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, holdsNNF, notInColorsList, evalTerm, evalTerm_numTerm,
      hv0, hv1, hv2, hv3, hv4, hv5, hv6] at hLeft
    have h0 := (c 0).isLt; have h1 := (c 1).isLt; have h2 := (c 2).isLt
    have h3 := (c 3).isLt; have h4 := (c 4).isLt; have h5 := (c 5).isLt; have h6 := (c 6).isLt
    rcases hLeft with h | h | h | h | h | h | h <;> omega
  · simp only [spindle18FlagList, moserEdges, siteFlag, disjList,
      List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.map_cons, List.map_nil, holdsNNF, evalTerm, evalTerm_numTerm,
      hv0, hv1, hv2, hv3, hv4, hv5, hv6] at hRight
    simp only [MoserSpindleAndThreeCover.spindleFlag]
    rcases hRight with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨⟨0, by decide⟩, by rcases h with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Fin.ext h2)⟩
    · exact ⟨⟨1, by decide⟩, by rcases h with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Fin.ext h2)⟩
    · exact ⟨⟨2, by decide⟩, by rcases h with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Fin.ext h2)⟩
    · exact ⟨⟨3, by decide⟩, by rcases h with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Fin.ext h2)⟩
    · exact ⟨⟨4, by decide⟩, by rcases h with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Fin.ext h2)⟩
    · exact ⟨⟨5, by decide⟩, by rcases h with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Fin.ext h2)⟩
    · exact ⟨⟨6, by decide⟩, by rcases h with h1 | h2; exact Or.inl (Fin.ext h1); exact Or.inr (Fin.ext h2)⟩
    · exact ⟨⟨7, by decide⟩, Fin.ext h⟩
    · exact ⟨⟨8, by decide⟩, Fin.ext h⟩
    · exact ⟨⟨9, by decide⟩, Fin.ext h⟩
    · exact ⟨⟨10, by decide⟩, Fin.ext h⟩
    · exact ⟨⟨11, by decide⟩, Fin.ext h⟩
    · exact ⟨⟨12, by decide⟩, Fin.ext h⟩
    · exact ⟨⟨13, by decide⟩, Fin.ext h⟩
    · exact ⟨⟨14, by decide⟩, Fin.ext h⟩
    · exact ⟨⟨15, by decide⟩, Fin.ext h⟩
    · exact ⟨⟨16, by decide⟩, Fin.ext h⟩
    · exact ⟨⟨17, by decide⟩, Fin.ext h⟩

/-- Corollary: `certSpindle18Flags5Color` directly implies E11's base-5 word 18-flag exclusion
    for EVERY natural number `w` (`5^7 = 78,125` words covered uniformly!). -/
theorem certSpindle18Flags5Color_implies_base5_word (w : Nat) :
    ∃ j : Fin 18, MoserSpindleAndThreeCover.spindleFlag 3 4
      (MoserSpindleAndThreeCover.base5ColorWord w) j :=
  certMoser5ColorAvoidPair_implies_spindleFlag
    (MoserSpindleAndThreeCover.base5ColorWord w) 3 4 (by decide)

/-! ## Part 4: Hexagonal Wheel `H_7` (`χ(H_7) = 3`): Non-2-Colorability & Proper 3-Coloring Witness -/

/-- Exact 12 unit-distance edges of the 7-vertex hexagonal wheel `H_7` (`W_6`):
    hub `0` connected to regular hexagon `1-2-3-4-5-6-1` (first 12 edges of `golombEdges`). -/
def wheelH7Edges : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
   (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (1, 6)]

theorem wheelH7Edges_length : wheelH7Edges.length = 12 := rfl

/-- Closed NNF sentence asserting `H_7` is NOT 2-colorable. -/
def wheelH7Not2ColorableForm : NNFForm :=
  nonColorableForm 7 2 wheelH7Edges

theorem certWheelH7Not2Colorable_noShadowing :
    noShadowingNNF [] [] wheelH7Not2ColorableForm = true :=
  nonColorableForm_noShadowing 7 2 wheelH7Edges

/-- **Literal `checkDomain`-Certified `TargetCalculus.RWProof` That `H_7` Is NOT 2-Colorable
    (`certWheelH7Not2Colorable`)**:
    Reuses `FiniteGraphColoringRW.certK3Not2Colorable` directly in **1 SINGLE `Cut`**
    via the triangle `{0, 1, 2}` embedded in `wheelH7Edges`! -/
def certWheelH7Not2Colorable : CertRW [wheelH7Not2ColorableForm] :=
  let core := nonColorableSeq 7 2 wheelH7Edges
  have hnsCore : noShadowSeq core := nonColorableSeq_noShadow 7 2 wheelH7Edges
  have hmemVert : ∀ v < 3, notInColorsList v [0, 1] ∈ core := by
    intro v hv
    simp only [core, nonColorableSeq, List.mem_append, List.mem_map]
    exact Or.inl ⟨v, List.mem_range.mpr (by omega), rfl⟩
  have hmemEdge : ∀ e ∈ completeEdges 3, .eq (.var e.1) (.var e.2) ∈ core := by
    intro e he
    simp only [core, nonColorableSeq, List.mem_append, List.mem_map]
    refine Or.inr ⟨e, ?_, rfl⟩
    simp only [completeEdges, orderedPairs, List.range_succ, List.range_zero,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  let k3Vs := (List.range 3).map (fun v => notInColorsList v (List.range 2))
  let k3Ed := (completeEdges 3).map (fun e => .eq (.var e.1) (.var e.2))
  let k3Body : NNFForm := .or (disjList k3Vs) (disjList k3Ed)
  have hk3BodyQf : isQuantFreeNNF k3Body = true := by
    simp only [k3Body, isQuantFreeNNF, Bool.and_eq_true]
    exact ⟨disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
        exact notInColorsList_quantFree v (List.range 2)),
      disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl)⟩
  let k3VsDual := k3Vs.map dualNNF
  let k3EdDual := k3Ed.map dualNNF
  have hk3VsDualEq : k3VsDual = (List.range 3).map (fun v => inColorsList v [0, 1]) := by
    simp only [k3VsDual, k3Vs, List.map_map]
    apply List.map_congr_left
    intro v _
    exact dualNNF_notInColorsList v [0, 1]
  have hk3EdDualEq : k3EdDual = (completeEdges 3).map (fun e => .neq (.var e.1) (.var e.2)) := by
    simp only [k3EdDual, k3Ed, List.map_map]; rfl
  let pVerts : CertRW (conjList k3VsDual :: core) :=
    certCast (by rw [hk3VsDualEq])
      (certConjListMapIntro (List.range 3) (fun v => inColorsList v [0, 1]) core
        (by simp) (fun _ _ => rfl) hnsCore (fun v hv =>
          have hv3 : v < 3 := List.mem_range.mp hv
          let pTaut : CertRW [inColorsList v [0, 1], notInColorsList v [0, 1]] :=
            certCast (by rw [dualNNF_notInColorsList])
              (rwProof_alpha_tautology (notInColorsList v [0, 1]) rfl)
          certWk (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hmemVert v hv3))
            (noShadowSeq_cons_of rfl hnsCore) pTaut))
  let pEdges : CertRW (conjList k3EdDual :: core) :=
    certCast (by rw [hk3EdDualEq])
      (certConjListMapIntro (completeEdges 3) (fun e => .neq (.var e.1) (.var e.2)) core
        (by decide) (fun _ _ => rfl) hnsCore (fun e he =>
          let pAx : CertRW [.eq (.var e.1) (.var e.2), .neq (.var e.1) (.var e.2)] :=
            ⟨.ax1 [] (.eq (.var e.1) (.var e.2)) rfl, noShadowSeq_pair rfl rfl⟩
          certWk (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact List.mem_cons_of_mem _ (hmemEdge e he)
            · exact List.mem_cons_self)
            (noShadowSeq_cons_of rfl hnsCore) pAx))
  have hDualBodyEq : dualNNF k3Body = .and (conjList k3VsDual) (conjList k3EdDual) := by
    have hk3EdNe : k3Ed ≠ [] := by decide
    simp only [k3Body, dualNNF, dualNNF_disjList k3Vs (by simp [k3Vs]),
      dualNNF_disjList k3Ed hk3EdNe, k3VsDual, k3EdDual]
  have hnsLeft : noShadowingNNF [] [] (conjList k3VsDual) = true :=
    noShadowingNNF_of_quantFree [] [] _ (conjList_quantFree k3VsDual (fun f hf => by
      rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
      rcases List.mem_map.mp hg with ⟨v, _, rfl⟩
      rw [dualNNF_notInColorsList]; rfl))
  have hnsRight : noShadowingNNF [] [] (conjList k3EdDual) = true :=
    noShadowingNNF_of_quantFree [] [] _ (conjList_quantFree k3EdDual (fun f hf => by
      rcases List.mem_map.mp hf with ⟨g, hg, rfl⟩
      rcases List.mem_map.mp hg with ⟨e, _, rfl⟩; rfl))
  let pDualBody : CertRW (dualNNF k3Body :: core) :=
    certCast (by rw [hDualBodyEq]) (certAndIntro hnsLeft hnsRight hnsCore pVerts pEdges)
  let pDualClosed : CertRW (dualNNF (nonColorableForm 3 2 (completeEdges 3)) :: core) :=
    certCast (by rw [nonColorableForm, dualNNF_wrapAllVars])
      (certWrapExVarsSelf (List.range 3) (dualNNF k3Body) core List.nodup_range
        (by rw [isQuantFreeNNF_dualNNF]; exact hk3BodyQf) hnsCore pDualBody)
  let pK3Wk : CertRW (nonColorableForm 3 2 (completeEdges 3) :: core) :=
    certWk (fun f hf => by simp at hf; subst hf; exact List.mem_cons_self)
      (noShadowSeq_cons_of (nonColorableForm_noShadowing 3 2 (completeEdges 3)) hnsCore)
      certK3Not2Colorable
  let pCore : CertRW core :=
    certCut (nonColorableForm 3 2 (completeEdges 3)) hnsCore pK3Wk pDualClosed
  let pBody := certPackNonColorableBody 7 2 wheelH7Edges (by omega) (by simp [wheelH7Edges]) pCore
  certWrapAllVars (List.range 7) _ List.nodup_range (by
    simp only [isQuantFreeNNF, Bool.and_eq_true]
    exact ⟨disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨v, _, rfl⟩
        exact notInColorsList_quantFree v (List.range 2)),
      disjList_quantFree _ (fun f hf => by
        rcases List.mem_map.mp hf with ⟨e, _, rfl⟩; rfl)⟩) pBody

theorem certWheelH7Not2Colorable_sound (env : Env) :
    holdsNNF env wheelH7Not2ColorableForm := by
  have h := rwProof_sound_sequent certWheelH7Not2Colorable.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

/-- Body of the `H_7` proper 3-coloring existence sentence:
    `(⋀_{i<7} c_i ∈ {0, 1, 2}) ∧ (⋀_{(u,v) ∈ wheelH7Edges} c_u ≠ c_v)`. -/
def wheelH7ColorBody : NNFForm :=
  .and (conjList ((List.range 7).map (fun v => inColorsList v [0, 1, 2])))
       (conjList (wheelH7Edges.map (fun e => .neq (.var e.1) (.var e.2))))

/-- Closed `H_7` proper 3-coloring sentence:
    `∃ c0 ∃ c1 ∃ c2 ∃ c3 ∃ c4 ∃ c5 ∃ c6, (⋀_{i<7} c_i ∈ {0, 1, 2}) ∧ (⋀_{e ∈ H_7} c_{e.1} ≠ c_{e.2})`. -/
def wheelH7Proper3ColorableForm : NNFForm :=
  wrapExVars [0, 1, 2, 3, 4, 5, 6] wheelH7ColorBody

theorem certWheelH7Proper3Colorable_noShadowing :
    noShadowingNNF [] [] wheelH7Proper3ColorableForm = true := rfl

private theorem substTerm_numTerm_id (v : Nat) (s : Term) : ∀ k : Nat, substTerm v s (numTerm k) = numTerm k
  | 0 => rfl
  | k + 1 => by simp [numTerm, numeral, substTerm, substTerm_numTerm_id v s k]

private theorem substNNF_inColorsList3_self (v col : Nat) :
    substNNF v (numTerm col) (inColorsList v [0, 1, 2]) =
      .or (.eq (numTerm col) (numTerm 0))
        (.or (.eq (numTerm col) (numTerm 1)) (.eq (numTerm col) (numTerm 2))) := by
  simp [inColorsList, substNNF, substTerm, substTerm_numTerm_id]

/-- Helper: prove `numTerm col ∈ {0, 1, 2}` for `col ∈ {0, 1, 2}`. -/
private def certInColors3Num (v : Nat) : (col : Nat) → col < 3 →
    CertRW [substNNF v (numTerm col) (inColorsList v [0, 1, 2])]
  | 0, _ =>
    certCast (by rw [substNNF_inColorsList3_self])
      (certOrIntroLeft _ _ rfl rfl noShadowSeq_nil (certEqRefl (numTerm 0)))
  | 1, _ =>
    certCast (by rw [substNNF_inColorsList3_self])
      (certOrIntroRight _ _ rfl rfl noShadowSeq_nil
        (certOrIntroLeft _ _ rfl rfl noShadowSeq_nil (certEqRefl (numTerm 1))))
  | 2, _ =>
    certCast (by rw [substNNF_inColorsList3_self])
      (certOrIntroRight _ _ rfl rfl noShadowSeq_nil
        (certOrIntroRight _ _ rfl rfl noShadowSeq_nil (certEqRefl (numTerm 2))))
  | _ + 3, h => False.elim (by omega)

/-- **Literal `checkDomain`-Certified `TargetCalculus.RWProof` Witnessing `H_7` Is Properly
    3-Colorable (`certWheelH7Proper3Colorable`)**, witnessing `(0, 1, 2, 1, 2, 1, 2)`! -/
def certWheelH7Proper3Colorable : CertRW [wheelH7Proper3ColorableForm] :=
  let sub6 := substNNF 6 (numTerm 2)
  let sub5 := substNNF 5 (numTerm 1)
  let sub4 := substNNF 4 (numTerm 2)
  let sub3 := substNNF 3 (numTerm 1)
  let sub2 := substNNF 2 (numTerm 2)
  let sub1 := substNNF 1 (numTerm 1)
  let sub0 := substNNF 0 (numTerm 0)
  let pDom : CertRW [conjList [substNNF 0 (numTerm 0) (inColorsList 0 [0, 1, 2]),
                               substNNF 1 (numTerm 1) (inColorsList 1 [0, 1, 2]),
                               substNNF 2 (numTerm 2) (inColorsList 2 [0, 1, 2]),
                               substNNF 3 (numTerm 1) (inColorsList 3 [0, 1, 2]),
                               substNNF 4 (numTerm 2) (inColorsList 4 [0, 1, 2]),
                               substNNF 5 (numTerm 1) (inColorsList 5 [0, 1, 2]),
                               substNNF 6 (numTerm 2) (inColorsList 6 [0, 1, 2])]] :=
    certAndIntro rfl rfl noShadowSeq_nil (certInColors3Num 0 0 (by omega))
      (certAndIntro rfl rfl noShadowSeq_nil (certInColors3Num 1 1 (by omega))
        (certAndIntro rfl rfl noShadowSeq_nil (certInColors3Num 2 2 (by omega))
          (certAndIntro rfl rfl noShadowSeq_nil (certInColors3Num 3 1 (by omega))
            (certAndIntro rfl rfl noShadowSeq_nil (certInColors3Num 4 2 (by omega))
              (certAndIntro rfl rfl noShadowSeq_nil (certInColors3Num 5 1 (by omega))
                (certInColors3Num 6 2 (by omega)))))))
  let p01 := certNumeralNe 0 1 (by decide)
  let p02 := certNumeralNe 0 2 (by decide)
  let p12 := certNumeralNe 1 2 (by decide)
  let p21 := certNumeralNe 2 1 (by decide)
  let pEdges : CertRW [conjList [.neq (numTerm 0) (numTerm 1), .neq (numTerm 0) (numTerm 2),
                                 .neq (numTerm 0) (numTerm 1), .neq (numTerm 0) (numTerm 2),
                                 .neq (numTerm 0) (numTerm 1), .neq (numTerm 0) (numTerm 2),
                                 .neq (numTerm 1) (numTerm 2), .neq (numTerm 2) (numTerm 1),
                                 .neq (numTerm 1) (numTerm 2), .neq (numTerm 2) (numTerm 1),
                                 .neq (numTerm 1) (numTerm 2), .neq (numTerm 1) (numTerm 2)]] :=
    certAndIntro rfl rfl noShadowSeq_nil p01
      (certAndIntro rfl rfl noShadowSeq_nil p02
        (certAndIntro rfl rfl noShadowSeq_nil p01
          (certAndIntro rfl rfl noShadowSeq_nil p02
            (certAndIntro rfl rfl noShadowSeq_nil p01
              (certAndIntro rfl rfl noShadowSeq_nil p02
                (certAndIntro rfl rfl noShadowSeq_nil p12
                  (certAndIntro rfl rfl noShadowSeq_nil p21
                    (certAndIntro rfl rfl noShadowSeq_nil p12
                      (certAndIntro rfl rfl noShadowSeq_nil p21
                        (certAndIntro rfl rfl noShadowSeq_nil p12 p12))))))))))
  let pGround : CertRW [sub6 (sub5 (sub4 (sub3 (sub2 (sub1 (sub0 wheelH7ColorBody))))))] :=
    certCast (by rfl) (certAndIntro rfl rfl noShadowSeq_nil pDom pEdges)
  let pEx6 := certExNumIntroClosed 6 2 (sub5 (sub4 (sub3 (sub2 (sub1 (sub0 wheelH7ColorBody)))))) rfl pGround
  let pEx5 := certExNumIntroClosed 5 1 (.ex 6 (sub4 (sub3 (sub2 (sub1 (sub0 wheelH7ColorBody)))))) rfl
    (certCast (by rfl) pEx6)
  let pEx4 := certExNumIntroClosed 4 2 (.ex 5 (.ex 6 (sub3 (sub2 (sub1 (sub0 wheelH7ColorBody)))))) rfl
    (certCast (by rfl) pEx5)
  let pEx3 := certExNumIntroClosed 3 1 (.ex 4 (.ex 5 (.ex 6 (sub2 (sub1 (sub0 wheelH7ColorBody)))))) rfl
    (certCast (by rfl) pEx4)
  let pEx2 := certExNumIntroClosed 2 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 (sub1 (sub0 wheelH7ColorBody)))))) rfl
    (certCast (by rfl) pEx3)
  let pEx1 := certExNumIntroClosed 1 1 (.ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 (sub0 wheelH7ColorBody)))))) rfl
    (certCast (by rfl) pEx2)
  certExNumIntroClosed 0 0 (.ex 1 (.ex 2 (.ex 3 (.ex 4 (.ex 5 (.ex 6 wheelH7ColorBody)))))) rfl
    (certCast (by rfl) pEx1)

theorem certWheelH7Proper3Colorable_sound (env : Env) :
    holdsNNF env wheelH7Proper3ColorableForm := by
  have h := rwProof_sound_sequent certWheelH7Proper3Colorable.1 env
  rcases h with ⟨f, hf, hhold⟩
  simp only [List.mem_singleton] at hf; subst hf; exact hhold

/-! ## Part 5: Exact Kernel-Verified `rwLen` Theorems & Unified Certification -/

section KernelRwLen

/-- Exact additive `rwLen` overhead of `certPackDisjListAux` (depends ONLY on the sequent, NOT `p`!). -/
def packDisjOverhead : List NNFForm → List NNFForm → Nat
  | [], _ => 0
  | [_], _ => 0
  | f :: g :: rest, side =>
    let o := NNFForm.or f (disjList (g :: rest))
    (3 + seqWidth (o :: side) + (2 + nnfLen o) + seqWidth (o :: o :: side) + 2) +
    ((3 + seqWidth (f :: side) + (2 + nnfLen o) + seqWidth (o :: f :: side) + 2) +
     packDisjOverhead (g :: rest) (f :: side))

theorem certPackDisjListAux_rwLen :
    ∀ (fs side : List NNFForm) (hne : fs ≠ [])
      (hfs : ∀ f ∈ fs, noShadowingNNF [] [] f = true) (hside : noShadowSeq side)
      (p : CertRW (fs ++ side)),
      rwLen (certPackDisjListAux fs side hne hfs hside p).1 =
        packDisjOverhead fs side + rwLen p.1
  | [], _, hne, _, _, _ => False.elim (hne rfl)
  | [_], _, _, _, _, _ => by simp [certPackDisjListAux, packDisjOverhead]; rfl
  | f :: g :: rest, side, _, hfs, hside, p => by
    unfold certPackDisjListAux
    dsimp only
    rw [certWk_rwLen, certOrIntroLeft_rwLen, certWk_rwLen, certOrIntroRight_rwLen,
        certPackDisjListAux_rwLen (g :: rest) (f :: side), certWk_rwLen]
    simp only [packDisjOverhead, Nat.add_assoc]

/-- Exact additive `rwLen` overhead of `certWrapAllVars` (depends ONLY on `vs, body`!). -/
def wrapAllVarsOverhead : List Nat → NNFForm → Nat
  | [], _ => 0
  | v :: vs, body =>
    (14 + v + 2 * nnfLen (.all v (wrapAllVars vs body))) + wrapAllVarsOverhead vs body

theorem certWrapAllVars_rwLen :
    ∀ (vs : List Nat) (body : NNFForm) (hnd : vs.Nodup) (hqf : isQuantFreeNNF body = true)
      (p : CertRW [body]),
      rwLen (certWrapAllVars vs body hnd hqf p).1 =
        wrapAllVarsOverhead vs body + rwLen p.1
  | [], _, _, _, _ => by simp [certWrapAllVars, wrapAllVarsOverhead]; rfl
  | v :: vs, body, hnd, hqf, p => by
    unfold certWrapAllVars
    dsimp only
    erw [certAllNumIntro_rwLen]
    rw [certWrapAllVars_rwLen vs body]
    simp only [wrapAllVarsOverhead, Nat.add_assoc]

theorem certPackNonColorableBody_rwLen (nVerts k : Nat) (edges : List (Nat × Nat))
    (hn : 1 ≤ nVerts) (he : edges ≠ [])
    (p : CertRW (nonColorableSeq nVerts k edges)) :
    let vsForms := (List.range nVerts).map (fun v => notInColorsList v (List.range k))
    let edForms := edges.map (fun e => .eq (.var e.1) (.var e.2))
    rwLen (certPackNonColorableBody nVerts k edges hn he p).1 =
      24 + 6 * nnfLen (.or (disjList vsForms) (disjList edForms)) +
      2 * nnfLen (disjList edForms) +
      packDisjOverhead edForms [disjList vsForms] +
      packDisjOverhead vsForms edForms +
      rwLen p.1 := by
  unfold certPackNonColorableBody
  dsimp only
  rw [certPackOr_rwLen, certWk_rwLen, certPackDisjListAux_rwLen, certWk_rwLen,
      certPackDisjListAux_rwLen, certCast_rwLen]
  omega

/-- Exact component `rwLen` of `certHubFanForcesEq 0 1 2 3` (`by rfl`): `22,161`. -/
theorem certHubFanForcesEq_0123_rwLen : rwLen (certHubFanForcesEq 0 1 2 3).1 = 22161 := rfl

/-- Exact component `rwLen` of `certHubFanForcesEq 0 3 4 5` (`by rfl`): `26,883`. -/
theorem certHubFanForcesEq_0345_rwLen : rwLen (certHubFanForcesEq 0 3 4 5).1 = 26883 := rfl

/-- Exact component `rwLen` of `certTriangleAvoidSharedMid 1 3 5 7 8 9` (`by rfl`): `44,558`. -/
theorem certTriangleAvoidSharedMid_rwLen :
    rwLen (certTriangleAvoidSharedMid 1 3 5 7 8 9).1 = 44558 := rfl

/-- Exact algebraic kernel-verified `rwLen` of the 10-vertex, 18-edge Golomb graph
    non-3-colorability proof (composing the 3 small component `rfl`s with zero full-tree
    kernel expansion!): **`186,527`** characters (`< 2^18`). -/
theorem certGolombNot3Colorable_rwLen_eq : rwLen certGolombNot3Colorable.1 = 186527 := by
  unfold certGolombNot3Colorable
  dsimp only
  erw [certWrapAllVars_rwLen]
  rw [certPackNonColorableBody_rwLen]
  erw [certCut_rwLen, certCut_rwLen]
  rw [certWk_rwLen, certHubFanForcesEq_0345_rwLen]
  erw [certWk_rwLen, certWk_rwLen]
  rw [certHubFanForcesEq_0123_rwLen]
  erw [certWk_rwLen]
  rw [certTriangleAvoidSharedMid_rwLen]
  rfl

/-- Explicit power-of-2 upper bound on the Golomb graph non-3-colorability proof: `186,527 < 2^18`. -/
theorem certGolombNot3Colorable_rwLen_bound : rwLen certGolombNot3Colorable.1 < 2 ^ 18 := by
  rw [certGolombNot3Colorable_rwLen_eq]; omega

theorem certMoserNot3ColorableOnColors_012_rwLen :
    rwLen (certMoserNot3ColorableOnColors 0 1 2).1 = 86875 := by
  unfold certMoserNot3ColorableOnColors
  simp only [and_self, ↓reduceDIte, certCast_rwLen]
  exact certMoserNot3Colorable_rwLen_eq

/-- Exact algebraic kernel-verified `rwLen` of the canonical E11 18-flag 5-color Moser spindle
    exclusion (reusing `certMoserNot3Colorable_rwLen_eq = 86,875` across the single `Cut`!):
    **`230,875`** characters (`< 2^18`). -/
theorem certSpindle18Flags5Color_rwLen_eq : rwLen certSpindle18Flags5Color.1 = 230875 := by
  unfold certSpindle18Flags5Color certMoser5ColorAvoidPair
  dsimp only [remaining3Colors]
  erw [certWrapAllVars_rwLen]
  rw [certPackOr_rwLen, certWk_rwLen,
      certPackDisjListAux_rwLen, certWk_rwLen, certPackDisjListAux_rwLen]
  erw [certCut_rwLen, certWk_rwLen]
  rw [certMoserNot3ColorableOnColors_012_rwLen]
  rfl

/-- Explicit power-of-2 upper bound on the 18-flag 5-color Moser spindle proof: `230,875 < 2^18`. -/
theorem certSpindle18Flags5Color_rwLen_bound : rwLen certSpindle18Flags5Color.1 < 2 ^ 18 := by
  rw [certSpindle18Flags5Color_rwLen_eq]; omega

/-- Exact algebraic kernel-verified `rwLen` of `H_7` non-2-colorability (reusing
    `certK3Not2Colorable_rwLen_eq = 4,981` across the single `Cut`!): **`39,714`** (`< 2^16`). -/
theorem certWheelH7Not2Colorable_rwLen_eq : rwLen certWheelH7Not2Colorable.1 = 39714 := by
  unfold certWheelH7Not2Colorable
  dsimp only
  erw [certWrapAllVars_rwLen]
  rw [certPackNonColorableBody_rwLen,
      certCut_rwLen, certWk_rwLen, certK3Not2Colorable_rwLen_eq]
  rfl

/-- Explicit power-of-2 upper bound on `H_7` non-2-colorability: `39,714 < 2^16`. -/
theorem certWheelH7Not2Colorable_rwLen_bound : rwLen certWheelH7Not2Colorable.1 < 2 ^ 16 := by
  rw [certWheelH7Not2Colorable_rwLen_eq]; omega

/-- Exact kernel-verified `rwLen` of `H_7` proper 3-coloring witness (`by rfl`): **`20,183`** (`< 2^15`). -/
theorem certWheelH7Proper3Colorable_rwLen_eq : rwLen certWheelH7Proper3Colorable.1 = 20183 := rfl

/-- Explicit power-of-2 upper bound on `H_7` proper 3-coloring witness: `20,183 < 2^15`. -/
theorem certWheelH7Proper3Colorable_rwLen_bound : rwLen certWheelH7Proper3Colorable.1 < 2 ^ 15 := by
  rw [certWheelH7Proper3Colorable_rwLen_eq]; omega

/-- Unified certification theorem across Golomb (`10v, 18e`), 18-flag 5-color Moser Spindle,
    and Hexagonal Wheel `H_7` (`χ = 3`)! -/
theorem all_golomb_18flag_wheel_rw_certified :
    golombEdges.length = 18 ∧
    (spindle18FlagList 3 4).length = 18 ∧
    wheelH7Edges.length = 12 ∧
    noShadowingNNF [] [] golombNot3ColorableForm = true ∧
    noShadowingNNF [] [] (spindle18FlagsForm 3 4) = true ∧
    noShadowingNNF [] [] wheelH7Not2ColorableForm = true ∧
    noShadowingNNF [] [] wheelH7Proper3ColorableForm = true ∧
    rwLen certGolombNot3Colorable.1 = 186527 ∧
    rwLen certGolombNot3Colorable.1 < 2 ^ 18 ∧
    rwLen certSpindle18Flags5Color.1 = 230875 ∧
    rwLen certSpindle18Flags5Color.1 < 2 ^ 18 ∧
    rwLen certWheelH7Not2Colorable.1 = 39714 ∧
    rwLen certWheelH7Not2Colorable.1 < 2 ^ 16 ∧
    rwLen certWheelH7Proper3Colorable.1 = 20183 ∧
    rwLen certWheelH7Proper3Colorable.1 < 2 ^ 15 ∧
    checkDomain certGolombNot3Colorable.1 ∧
    checkDomain certSpindle18Flags5Color.1 ∧
    checkDomain certWheelH7Not2Colorable.1 ∧
    checkDomain certWheelH7Proper3Colorable.1 :=
  ⟨rfl, rfl, rfl,
   certGolombNot3Colorable_noShadowing,
   spindle18FlagsForm_noShadowing 3 4,
   certWheelH7Not2Colorable_noShadowing,
   certWheelH7Proper3Colorable_noShadowing,
   certGolombNot3Colorable_rwLen_eq,
   certGolombNot3Colorable_rwLen_bound,
   certSpindle18Flags5Color_rwLen_eq,
   certSpindle18Flags5Color_rwLen_bound,
   certWheelH7Not2Colorable_rwLen_eq,
   certWheelH7Not2Colorable_rwLen_bound,
   certWheelH7Proper3Colorable_rwLen_eq,
   certWheelH7Proper3Colorable_rwLen_bound,
   certGolombNot3Colorable.2,
   certSpindle18Flags5Color.2,
   certWheelH7Not2Colorable.2,
   certWheelH7Proper3Colorable.2⟩

end KernelRwLen

end ProtocolC.GolombAndEighteenFlagRW
